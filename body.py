import sys
import os
import random
import math
import platform
import ctypes
import pickle
from PyQt6.QtWidgets import (
	QApplication,QWidget,QVBoxLayout,QHBoxLayout,QLineEdit,QPushButton,QLabel,
	QScrollArea,QFrame,QSystemTrayIcon,QMenu,QComboBox,QColorDialog,QGridLayout,
	QGroupBox,QCheckBox,QTabWidget,QSpacerItem,QSizePolicy,QFileDialog,QMessageBox
)
from PyQt6.QtCore import QTimer,Qt,QPointF,QObject,pyqtSignal
from PyQt6.QtGui import QPainter,QColor,QBrush,QPen,QPixmap,QPolygonF,QIcon
from pynput import mouse as pynput_mouse
from pynput import keyboard as pynput_keyboard

def _app_dir():
	try:
		p=os.path.abspath(os.path.dirname(__file__))
	except Exception:
		p=os.path.abspath(os.path.dirname(sys.argv[0] if sys.argv and sys.argv[0] else "."))
	return p

SAVE_PATH=os.path.join(_app_dir(),"body.pickle")

class PhysicsConfig:
	G=0.5
	DT=0.1
	SOFT=35
	TRAIL_SEC=8.0
	TRAIL_MAX=1200
	WAVE_S=10.0
	SHOW_TRAIL=True
	SHOW_WAVES=True
	SHOW_DEBUG=True

class Vector2D:
	def __init__(self,x,y):
		self.x,self.y=float(x),float(y)
	def __add__(self,o): return Vector2D(self.x+o.x,self.y+o.y)
	def __sub__(self,o): return Vector2D(self.x-o.x,self.y-o.y)
	def __mul__(self,s): return Vector2D(self.x*s,self.y*s)
	def __truediv__(self,s): return Vector2D(self.x/s,self.y/s)
	def length_sq(self): return self.x*self.x+self.y*self.y
	def length(self): return math.sqrt(self.length_sq())
	def norm(self):
		l=self.length()
		if l<=1e-12:
			return Vector2D(1.0,0.0)
		return self/l

def clamp(v,a,b):
	if v<a: return a
	if v>b: return b
	return v

def _parse_float(txt,allow_neg=True,allow_zero=True):
	try:
		v=float(str(txt).strip())
	except Exception:
		return None,False
	if (not allow_neg) and v<0:
		return None,False
	if (not allow_zero) and abs(v)<=1e-18:
		return None,False
	return v,True

def _parse_int(txt,min_v=None,max_v=None):
	try:
		v=int(float(str(txt).strip()))
	except Exception:
		return None,False
	if min_v is not None and v<min_v:
		return None,False
	if max_v is not None and v>max_v:
		return None,False
	return v,True

def _set_bad(w,bad:bool):
	if bad:
		w.setStyleSheet("background:#1a1a1f;border:1px solid #aa4444;color:#00adb5;padding:4px;border-radius:6px;")
	else:
		w.setStyleSheet("background:#1a1a1f;border:1px solid #333;color:#00adb5;padding:4px;border-radius:6px;")

class Body:
	def __init__(self,mass_input,density,is_star,color,pos,vel):
		self.is_star=is_star
		self.mass_input=float(mass_input)
		self.density=max(0.1,float(density))
		self.color=color
		self.pos=pos
		self.vel=vel
		self.acc=Vector2D(0,0)
		self.history=[]
		self.waves=[]
		self.update_mass()
		self.update_size()
	def update_mass(self):
		self.mass=self.mass_input*10000.0 if self.is_star else self.mass_input
	def update_size(self):
		volume=self.mass/max(0.1,self.density)
		if self.is_star:
			self.size=max(6.0,math.pow(volume,1/3)*0.22)
		else:
			self.size=max(3.0,math.pow(volume,1/3)*0.9)
	def apply_config(self,mass_input,density,is_star,color):
		self.is_star=is_star
		self.mass_input=float(mass_input)
		self.density=max(0.1,float(density))
		self.color=color
		self.update_mass()
		self.update_size()
		if not self.is_star:
			self.waves.clear()
	def update_physics(self,config: PhysicsConfig,now_t: float):
		self.vel=self.vel+self.acc*config.DT
		self.pos=self.pos+self.vel*config.DT

		if config.SHOW_TRAIL:
			self.history.append((Vector2D(self.pos.x,self.pos.y),now_t))
			cut=now_t-config.TRAIL_SEC
			while self.history and self.history[0][1]<cut:
				self.history.pop(0)
			if len(self.history)>config.TRAIL_MAX:
				self.history=self.history[-config.TRAIL_MAX:]
		else:
			self.history.clear()

		if self.is_star and config.SHOW_WAVES:
			if self.acc.length()>config.WAVE_S:
				if random.random()>0.90:
					self.waves.append([self.size*0.7,80])
		for w in self.waves[:]:
			w[0]+=1.4
			w[1]-=3.2
			if w[1]<=0:
				self.waves.remove(w)

class GlobalInput(QObject):
	wheel=pyqtSignal(float,float,float)
	mouse_press=pyqtSignal(str,float,float)
	mouse_release=pyqtSignal(str,float,float)
	mouse_move=pyqtSignal(float,float,float,float)
	viewkey_changed=pyqtSignal(str)
	ctrlkey_changed=pyqtSignal(str)
	def __init__(self):
		super().__init__()
		self._kb_listener=None
		self._ms_listener=None
		self.shift=False
		self.alt=False
		self.ctrl=False
		self.meta=False
		self.viewkey={"shift","alt"}
		self.ctrlkey={"meta","alt"}		# 默认win+alt
		self._last_pos=None

		self._is_win=(platform.system().lower()=="windows")
		if self._is_win:
			self._user32=ctypes.windll.user32
			self._VK_SHIFT=0x10
			self._VK_CTRL=0x11
			self._VK_ALT=0x12
			self._VK_LWIN=0x5B
			self._VK_RWIN=0x5C

	def _vk_down(self,vk:int)->bool:
		try:
			return (self._user32.GetAsyncKeyState(vk)&0x8000)!=0
		except Exception:
			return False

	def _sync_mods_now(self):
		if not self._is_win:
			return
		self.shift=self._vk_down(self._VK_SHIFT)
		self.ctrl=self._vk_down(self._VK_CTRL)
		self.alt=self._vk_down(self._VK_ALT)
		self.meta=(self._vk_down(self._VK_LWIN) or self._vk_down(self._VK_RWIN))

	def _set_mod(self,key,down: bool):
		try:
			if key in (pynput_keyboard.Key.shift,pynput_keyboard.Key.shift_l,pynput_keyboard.Key.shift_r):
				self.shift=down
				return
			if key in (pynput_keyboard.Key.alt,pynput_keyboard.Key.alt_l,pynput_keyboard.Key.alt_r,pynput_keyboard.Key.alt_gr):
				self.alt=down
				return
			if key in (pynput_keyboard.Key.ctrl,pynput_keyboard.Key.ctrl_l,pynput_keyboard.Key.ctrl_r):
				self.ctrl=down
				return
			if key in (pynput_keyboard.Key.cmd,pynput_keyboard.Key.cmd_l,pynput_keyboard.Key.cmd_r,
						 pynput_keyboard.Key.super_l,pynput_keyboard.Key.super_r):
				self.meta=down
				return
			if hasattr(key,"vk") and key.vk in (91,92):
				self.meta=down
				return
		except Exception:
			pass

	def _need_down(self,need:set)->bool:
		self._sync_mods_now()
		if "shift" in need and not self.shift: return False
		if "alt" in need and not self.alt: return False
		if "ctrl" in need and not self.ctrl: return False
		if "meta" in need and not self.meta: return False
		return True

	def view_down(self)->bool:
		return self._need_down(self.viewkey)
	def ctrl_down(self)->bool:
		return self._need_down(self.ctrlkey)

	def set_viewkey(self,keys_set: set):
		self.viewkey=set(keys_set)
		self.viewkey_changed.emit(self.key_text(self.viewkey))
	def set_ctrlkey(self,keys_set: set):
		self.ctrlkey=set(keys_set)
		self.ctrlkey_changed.emit(self.key_text(self.ctrlkey))

	def key_text(self,keys_set:set)->str:
		order=["ctrl","shift","alt","meta"]
		names={"ctrl":"Ctrl","shift":"Shift","alt":"Alt","meta":"Win"}
		picked=[names[k] for k in order if k in keys_set]
		return "+".join(picked) if picked else "无"

	def start(self):
		def on_press(key):
			self._set_mod(key,True)
		def on_release(key):
			self._set_mod(key,False)
			self._last_pos=None

		def on_scroll(x,y,dx,dy):
			self.wheel.emit(float(dy),float(x),float(y))

		def on_click(x,y,button,pressed):
			btn=None
			if button==pynput_mouse.Button.left:
				btn="left"
			elif button==pynput_mouse.Button.right:
				btn="right"
			elif button==pynput_mouse.Button.middle:
				btn="middle"
			if btn is None:
				return
			if pressed:
				self.mouse_press.emit(btn,float(x),float(y))
			else:
				self.mouse_release.emit(btn,float(x),float(y))
				self._last_pos=None

		def on_move(x,y):
			if self._last_pos is None:
				self._last_pos=(x,y)
				return
			lx,ly=self._last_pos
			dx,dy=(x-lx),(y-ly)
			self._last_pos=(x,y)
			self.mouse_move.emit(float(x),float(y),float(dx),float(dy))

		self._kb_listener=pynput_keyboard.Listener(on_press=on_press,on_release=on_release)
		self._ms_listener=pynput_mouse.Listener(on_move=on_move,on_click=on_click,on_scroll=on_scroll)
		self._kb_listener.daemon=True
		self._ms_listener.daemon=True
		self._kb_listener.start()
		self._ms_listener.start()
		self.viewkey_changed.emit(self.key_text(self.viewkey))
		self.ctrlkey_changed.emit(self.key_text(self.ctrlkey))

	def stop(self):
		try:
			if self._kb_listener: self._kb_listener.stop()
		except Exception:
			pass
		try:
			if self._ms_listener: self._ms_listener.stop()
		except Exception:
			pass

class BodyConfigItem(QFrame):
	changed=pyqtSignal()
	def __init__(self,index,on_remove,color,is_star=True):
		super().__init__()
		self.color=color
		self.on_remove=on_remove
		self.setObjectName("ConfigCard")
		self.setStyleSheet("#ConfigCard { background:#25252b;border:1px solid #3d3d45;border-radius:10px;margin-bottom:6px;}")
		layout=QVBoxLayout(self)
		layout.setContentsMargins(8,8,8,8)
		head=QHBoxLayout()
		self.title_label=QLabel(f"天体 #{index}")
		self.title_label.setStyleSheet("color:#eee;font-weight:bold;font-size:13px;")
		head.addWidget(self.title_label)
		self.color_btn=QPushButton()
		self.color_btn.setFixedSize(16,16)
		self.color_btn.setStyleSheet(f"background:{self.color.name()};border-radius:8px;border:1px solid #555;")
		self.color_btn.clicked.connect(self.pick_color)
		head.addWidget(self.color_btn)
		self.toggle_btn=QPushButton("参数")
		self.toggle_btn.setStyleSheet("color:#888;border:none;font-size:11px;")
		self.toggle_btn.clicked.connect(lambda: self.details.setVisible(not self.details.isVisible()))
		head.addWidget(self.toggle_btn)
		layout.addLayout(head)
		self.details=QWidget()
		det_layout=QGridLayout(self.details)
		det_layout.setContentsMargins(0,5,0,0)
		det_layout.addWidget(QLabel("类型:"),0,0)
		self.type_combo=QComboBox()
		self.type_combo.addItems(["恒星","行星"])
		self.type_combo.setCurrentIndex(0 if is_star else 1)
		self.type_combo.currentIndexChanged.connect(self._on_any_change)
		det_layout.addWidget(self.type_combo,0,1,1,2)
		det_layout.addWidget(QLabel("质量:"),1,0)
		self.m_in=QLineEdit("10" if is_star else "100")
		self.m_in.textChanged.connect(self._on_any_change)
		det_layout.addWidget(self.m_in,1,1)
		self.unit_label=QLabel("万单位" if is_star else "单位")
		self.unit_label.setStyleSheet("color:#666;font-size:10px;")
		det_layout.addWidget(self.unit_label,1,2)
		det_layout.addWidget(QLabel("密度:"),2,0)
		self.d_in=QLineEdit("1.0")
		self.d_in.textChanged.connect(self._on_any_change)
		det_layout.addWidget(self.d_in,2,1)
		self.rm_btn=QPushButton("移除此天体")
		self.rm_btn.setStyleSheet("background:#433;color:#f88;margin-top:5px;height:25px;")
		self.rm_btn.clicked.connect(lambda: on_remove(self))
		det_layout.addWidget(self.rm_btn,3,0,1,3)
		layout.addWidget(self.details)
		self.details.hide()
	def _on_any_change(self):
		is_star=self.type_combo.currentText()=="恒星"
		self.unit_label.setText("万单位" if is_star else "单位")
		self.changed.emit()
	def pick_color(self):
		dlg=QColorDialog(self.color,self)
		dlg.setWindowTitle("选择颜色")
		if dlg.exec():
			c=dlg.currentColor()
			if c.isValid():
				self.color=c
				self.color_btn.setStyleSheet(f"background:{c.name()};border-radius:8px;border:1px solid #555;")
				self.changed.emit()

class SimulationCanvas(QWidget):
	dt_changed=pyqtSignal(float)
	def __init__(self):
		super().__init__()
		self.setWindowFlags(
			Qt.WindowType.FramelessWindowHint |
			Qt.WindowType.WindowStaysOnBottomHint |
			Qt.WindowType.Tool
		)
		self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
		self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents,True)
		self.showFullScreen()
		self.bodies=[]
		self.cfg=PhysicsConfig()
		self.view_scale=1.0
		self.camera_center_world=Vector2D(self.width()/2,self.height()/2)
		self.follow_body=None
		self.MAX_SCALE=50.0
		self.SCALE_EPS=1e-9
		self.timer=QTimer()
		self.timer.timeout.connect(self.step)
		self.paused=False
		self.sim_t=0.0

		self.ginput=GlobalInput()
		self.ginput.wheel.connect(self.on_wheel)
		self.ginput.mouse_press.connect(self.on_mouse_press)
		self.ginput.mouse_release.connect(self.on_mouse_release)
		self.ginput.mouse_move.connect(self.on_mouse_move)
		self.ginput.start()

		self._panning=False
		self._drag_body=None

		self.debug_bodies=set()
		self._edit_arrow=False
		self._edit_body=None
		self._arrow_btn=None
		self._saved_mag=None
		self._saved_dir=None

	def closeEvent(self,event):
		try:
			self.ginput.stop()
		except Exception:
			pass
		super().closeEvent(event)

	def reset_view(self):
		self.view_scale=1.0
		self.camera_center_world=Vector2D(self.width()/2,self.height()/2)
		self.follow_body=None
		self._panning=False
		self._drag_body=None
		self._stop_edit_arrow()
		self.update()

	def _stop_edit_arrow(self):
		self._edit_arrow=False
		self._edit_body=None
		self._arrow_btn=None
		self._saved_mag=None
		self._saved_dir=None

	def set_paused(self,p: bool):
		self.paused=bool(p)
		if self.paused:
			self.timer.stop()
		else:
			if not self.timer.isActive():
				self.timer.start(16)
		self.update()

	def toggle_pause(self):
		self.set_paused(not self.paused)

	def _safe_scale(self)->float:
		return self.view_scale if abs(self.view_scale)>self.SCALE_EPS else (self.SCALE_EPS if self.view_scale>=0 else -self.SCALE_EPS)

	def world_to_screen(self,w: Vector2D)->QPointF:
		s=self._safe_scale()
		sx=(w.x-self.camera_center_world.x)*s+self.width()/2
		sy=(w.y-self.camera_center_world.y)*s+self.height()/2
		return QPointF(sx,sy)

	def screen_to_world(self,sx: float,sy: float)->Vector2D:
		s=self._safe_scale()
		wx=(sx-self.width()/2)/s+self.camera_center_world.x
		wy=(sy-self.height()/2)/s+self.camera_center_world.y
		return Vector2D(wx,wy)

	def _rand_world_in_view(self)->Vector2D:
		s=self._safe_scale()
		rx=random.uniform(-self.width()*0.22,self.width()*0.22)/s
		ry=random.uniform(-self.height()*0.22,self.height()*0.22)/s
		return Vector2D(self.camera_center_world.x+rx,self.camera_center_world.y+ry)

	def add_body_from_config(self,cfg: dict,at_view=True,keep_vel=False,pos=None,vel=None):
		is_star=cfg['type']=="恒星"
		if pos is None:
			pos=self._rand_world_in_view() if at_view else Vector2D(self.width()/2,self.height()/2)
		if vel is None:
			vel=Vector2D(random.uniform(-0.18,0.18),random.uniform(-0.18,0.18))
		if keep_vel and ('vel' in cfg):
			v=cfg['vel']
			vel=Vector2D(v[0],v[1])
		b=Body(cfg['mass'],cfg['density'],is_star,cfg['color'],pos,vel)
		self.bodies.append(b)
		self.update()

	def remove_body_index(self,idx:int):
		if idx<0 or idx>=len(self.bodies):
			return
		b=self.bodies[idx]
		if self.follow_body is b:
			self.follow_body=None
		if b in self.debug_bodies:
			self.debug_bodies.remove(b)
		if self._drag_body is b:
			self._drag_body=None
		if self._edit_body is b:
			self._stop_edit_arrow()
		self.bodies.pop(idx)
		self.update()

	def resimulate_random(self,configs,global_cfg):
		self.cfg=global_cfg
		self.reset_view()
		self.sim_t=0.0
		self.bodies=[]
		self.debug_bodies.clear()
		self._stop_edit_arrow()
		cx,cy=self.width()/2,self.height()/2
		for c in configs:
			is_star=c['type']=="恒星"
			pos=Vector2D(cx+random.uniform(-520,520),cy+random.uniform(-380,380))
			vel=Vector2D(random.uniform(-0.18,0.18),random.uniform(-0.18,0.18))
			b=Body(c['mass'],c['density'],is_star,c['color'],pos,vel)
			self.bodies.append(b)
		self.set_paused(False)
		self.update()

	def _hit_test_body(self,sx: float,sy: float):
		best=None
		best_d2=1e18
		for b in self.bodies:
			p=self.world_to_screen(b.pos)
			dx=p.x()-sx
			dy=p.y()-sy
			d2=dx*dx+dy*dy
			r=b.size+6.0
			if d2<=r*r and d2<best_d2:
				best=b
				best_d2=d2
		return best

	def _vel_arrow_len(self,b: Body)->float:
		r=b.size
		max_len=r*5.0
		min_len=r*0.9
		sp=b.vel.length()
		want=sp*(r*8.0)
		return clamp(want,min_len,max_len)

	def _acc_arrow_len(self,b: Body)->float:
		r=b.size
		max_len=r*5.0
		min_len=r*0.9
		ap=b.acc.length()
		want=ap*(r*6.0)
		return clamp(want,min_len,max_len)

	def _vel_arrow_tip_world(self,b: Body)->Vector2D:
		L=self._vel_arrow_len(b)
		dir=b.vel.norm()
		return b.pos+dir*L

	def _acc_arrow_tip_world(self,b: Body)->Vector2D:
		L=self._acc_arrow_len(b)
		dir=b.acc.norm()
		return b.pos+dir*L

	def _hit_test_vel_arrow_tip_body(self,sx: float,sy: float):
		r2=16.0*16.0
		best=None
		best_d2=1e18
		for b in self.debug_bodies:
			tip=self.world_to_screen(self._vel_arrow_tip_world(b))
			dx=tip.x()-sx
			dy=tip.y()-sy
			d2=dx*dx+dy*dy
			if d2<=r2 and d2<best_d2:
				best=b
				best_d2=d2
		return best

	def on_wheel(self,wheel_dy: float,mouse_x: float,mouse_y: float):
		if self.ginput.view_down():
			factor=1.08 if wheel_dy>0 else (1.0/1.08)
			old_scale=self.view_scale
			new_scale=self.view_scale*factor
			if factor>1.0 and new_scale>self.MAX_SCALE:
				new_scale=self.MAX_SCALE
			if factor<1.0 and new_scale<0.02:
				new_scale=0.02
			self.view_scale=new_scale
			if abs(old_scale)<=self.SCALE_EPS:
				return
			anchor_world=Vector2D(
				(mouse_x-self.width()/2)/old_scale+self.camera_center_world.x,
				(mouse_y-self.height()/2)/old_scale+self.camera_center_world.y
			)
			s=self._safe_scale()
			self.camera_center_world=Vector2D(
				anchor_world.x-(mouse_x-self.width()/2)/s,
				anchor_world.y-(mouse_y-self.height()/2)/s
			)
			self.update()
			return

		if self.ginput.ctrl_down():
			f=1.06 if wheel_dy>0 else (1.0/1.06)
			self.cfg.DT=clamp(self.cfg.DT*f,0.001,1.0)
			self.dt_changed.emit(self.cfg.DT)
			self.update()
			return

	def on_mouse_press(self,btn: str,x: float,y: float):
		if self.ginput.view_down():
			if btn=="middle":
				self.reset_view()
				return
			if btn=="left":
				self._panning=True
				return
			if btn=="right":
				b=self._hit_test_body(x,y)
				if b is not None:
					self.follow_body=b
				else:
					if self.follow_body is not None:
						self.follow_body=None
				self.update()
				return

		if self.ginput.ctrl_down():
			arrow_body=self._hit_test_vel_arrow_tip_body(x,y)
			if arrow_body is not None:
				self._edit_arrow=True
				self._edit_body=arrow_body
				self._arrow_btn=btn
				v=arrow_body.vel
				self._saved_mag=v.length()
				self._saved_dir=v.norm()
				return

			if btn=="middle":
				b=self._hit_test_body(x,y)
				if b is None:
					self.toggle_pause()
				return

			b=self._hit_test_body(x,y)
			if b is None:
				return

			if btn=="right":
				if b in self.debug_bodies:
					self.debug_bodies.remove(b)
				else:
					self.debug_bodies.add(b)
				self.update()
				return

			if btn=="left":
				self._drag_body=b
				return

	def on_mouse_release(self,btn: str,x: float,y: float):
		if btn=="left":
			self._panning=False
			self._drag_body=None
		if self._edit_arrow and btn==self._arrow_btn:
			self._stop_edit_arrow()

	def on_mouse_move(self,x: float,y: float,dx: float,dy: float):
		if self.follow_body is not None:
			self._apply_follow(self.follow_body)

		s=self._safe_scale()

		if self.ginput.view_down():
			if self._panning:
				self.camera_center_world=Vector2D(
					self.camera_center_world.x-dx/s,
					self.camera_center_world.y-dy/s
				)
				self.update()
			return

		if self.ginput.ctrl_down():
			if self._edit_arrow and self._edit_body is not None:
				b=self._edit_body
				world=self.screen_to_world(x,y)
				vec=world-b.pos
				r=b.size
				vec_len=vec.length()
				new_mag=clamp(vec_len/(r*8.0),0.0,999999.0)
				if self._arrow_btn=="left":
					mag=self._saved_mag if self._saved_mag is not None else b.vel.length()
					dir=vec.norm()
					b.vel=dir*mag
				elif self._arrow_btn=="right":
					dir=self._saved_dir if self._saved_dir is not None else b.vel.norm()
					b.vel=dir*new_mag
				else:
					dir=vec.norm()
					b.vel=dir*new_mag
				self.update()
				return

			if self._drag_body is not None:
				b=self._drag_body
				b.pos=Vector2D(b.pos.x+dx/s,b.pos.y+dy/s)
				self.update()
				return

	def _apply_follow(self,body: Body):
		margin=140
		w=self.width()
		h=self.height()
		sp=self.world_to_screen(body.pos)
		tx,ty=sp.x(),sp.y()
		s=self._safe_scale()
		shift_world_x=0.0
		shift_world_y=0.0
		if tx<margin:
			shift_world_x=(tx-margin)/s
		elif tx>(w-margin):
			shift_world_x=(tx-(w-margin))/s
		if ty<margin:
			shift_world_y=(ty-margin)/s
		elif ty>(h-margin):
			shift_world_y=(ty-(h-margin))/s
		desired=Vector2D(body.pos.x+shift_world_x,body.pos.y+shift_world_y)
		alpha=0.10
		self.camera_center_world=Vector2D(
			self.camera_center_world.x*(1-alpha)+desired.x*alpha,
			self.camera_center_world.y*(1-alpha)+desired.y*alpha
		)

	def step(self):
		if self.paused:
			return
		self.sim_t+=self.cfg.DT

		if self.follow_body is not None:
			self._apply_follow(self.follow_body)

		n=len(self.bodies)
		for i in range(n):
			self.bodies[i].acc=Vector2D(0,0)

		G=self.cfg.G
		soft2=self.cfg.SOFT*self.cfg.SOFT
		for i in range(n):
			b1=self.bodies[i]
			for j in range(i+1,n):
				b2=self.bodies[j]
				dx=b2.pos.x-b1.pos.x
				dy=b2.pos.y-b1.pos.y
				d2=dx*dx+dy*dy+soft2
				inv_d=1.0/math.sqrt(d2)
				inv_d2=1.0/d2
				fmag=G*b1.mass*b2.mass*inv_d2
				fx=dx*inv_d*fmag
				fy=dy*inv_d*fmag
				b1.acc=Vector2D(b1.acc.x+fx/b1.mass,b1.acc.y+fy/b1.mass)
				b2.acc=Vector2D(b2.acc.x-fx/b2.mass,b2.acc.y-fy/b2.mass)

		for b in self.bodies:
			b.update_physics(self.cfg,self.sim_t)

		self.update()

	def _draw_arrow(self,painter:QPainter,origin:QPointF,tip:QPointF,color:QColor,thick:float):
		pen=QPen(color,thick)
		pen.setCapStyle(Qt.PenCapStyle.RoundCap)
		painter.setPen(pen)
		painter.setBrush(Qt.BrushStyle.NoBrush)
		painter.drawLine(origin,tip)

		dx=tip.x()-origin.x()
		dy=tip.y()-origin.y()
		L=math.sqrt(dx*dx+dy*dy)
		if L<1e-6:
			return
		ux,uy=dx/L,dy/L
		px,py=-uy,ux
		head_len=clamp(L*0.22,8.0,18.0)
		head_w=clamp(L*0.14,6.0,14.0)
		p1=QPointF(tip.x()-ux*head_len+px*head_w,tip.y()-uy*head_len+py*head_w)
		p2=QPointF(tip.x()-ux*head_len-px*head_w,tip.y()-uy*head_len-py*head_w)
		poly=QPolygonF([tip,p1,p2])
		painter.setBrush(QBrush(color))
		painter.setPen(Qt.PenStyle.NoPen)
		painter.drawPolygon(poly)

	def paintEvent(self,event):
		painter=QPainter(self)
		painter.setRenderHint(QPainter.RenderHint.Antialiasing)

		for b in self.bodies:
			if self.cfg.SHOW_TRAIL and len(b.history)>2:
				total=len(b.history)-1
				if total>0:
					for i in range(total):
						p1=self.world_to_screen(b.history[i][0])
						p2=self.world_to_screen(b.history[i+1][0])
						t=float(i)/float(max(1,total))
						alpha=int(10+70*t)
						c=QColor(b.color)
						c.setAlpha(clamp(alpha,0,120))
						painter.setPen(QPen(c,1.0))
						painter.drawLine(p1,p2)

			center=self.world_to_screen(b.pos)

			if b.is_star and self.cfg.SHOW_WAVES:
				for r,opacity in b.waves:
					c=QColor(b.color)
					c.setAlpha(max(0,min(255,int(opacity*3.0))))
					painter.setPen(QPen(c,1.0))
					painter.setBrush(Qt.BrushStyle.NoBrush)
					painter.drawEllipse(center,r,r)

			painter.setPen(Qt.PenStyle.NoPen)
			if b.is_star:
				glow=QColor(b.color)
				glow.setAlpha(40)
				painter.setBrush(QBrush(glow))
				painter.drawEllipse(center,b.size*1.4,b.size*1.4)
			painter.setBrush(QBrush(b.color))
			painter.drawEllipse(center,b.size,b.size)

		if self.follow_body is not None:
			b=self.follow_body
			c=self.world_to_screen(b.pos)
			r=b.size+22
			ring=QColor("#00ffd0")
			ring.setAlpha(140)
			pen=QPen(ring,1.4)
			pen.setDashPattern([4.0,4.0])
			painter.setPen(pen)
			painter.setBrush(Qt.BrushStyle.NoBrush)
			painter.drawEllipse(c,r,r)

		if self.cfg.SHOW_DEBUG and self.debug_bodies:
			for b in list(self.debug_bodies):
				origin=self.world_to_screen(b.pos)

				vel_tip=self.world_to_screen(self._vel_arrow_tip_world(b))
				vel_c=QColor(b.color)
				vel_c.setAlpha(220)
				self._draw_arrow(painter,origin,vel_tip,vel_c,2.2)

				acc_tip=self.world_to_screen(self._acc_arrow_tip_world(b))
				cc=b.color
				comp=QColor(255-cc.red(),255-cc.green(),255-cc.blue())
				comp.setAlpha(200)
				self._draw_arrow(painter,origin,acc_tip,comp,1.8)

class MainMenu(QWidget):
	def __init__(self,canvas: SimulationCanvas):
		super().__init__()
		self.canvas=canvas
		self._loading=True	# 注意：创建任何tab之前先定义，防止回调出错
		self._autosave_timer=QTimer()
		self._autosave_timer.timeout.connect(self.autosave_now)

		self.setWindowTitle("控制台")
		self.resize(430,820)
		self.setStyleSheet("""
			QWidget { background:#121214;color:#e1e1e6;font-family:'Segoe UI';}
			QLineEdit,QComboBox { background:#1a1a1f;border:1px solid #333;color:#00adb5;padding:4px;border-radius:6px;}
			QLabel { font-size:11px;}
			QGroupBox { border:1px solid #2d2d33; border-radius:12px; margin-top:8px; padding:10px; }
			QGroupBox:title { subcontrol-origin: margin; left: 10px; padding:0 4px; color:#cfcfd6; }
			QTabWidget::pane { border:1px solid #2d2d33;border-radius:12px; }
			QTabBar::tab { background:#1a1a1f;border:1px solid #2d2d33;padding:8px 12px;border-top-left-radius:10px;border-top-right-radius:10px;margin-right:4px;color:#cfcfd6; }
			QTabBar::tab:selected { background:#25252b;color:#fff; }
			QCheckBox { spacing:6px; }
			QPushButton { border:none; }
		""")
		main_layout=QVBoxLayout(self)
		main_layout.setContentsMargins(10,10,10,10)

		self.tabs=QTabWidget()
		main_layout.addWidget(self.tabs)

		self.tab_bodies=self._build_tab_bodies()
		self.tab_hotkeys=self._build_tab_hotkeys()
		self.tab_display=self._build_tab_display()
		self.tab_params=self._build_tab_params()
		self.tab_save=self._build_tab_save()

		self.tabs.addTab(self.tab_bodies,"天体")
		self.tabs.addTab(self.tab_hotkeys,"热键")
		self.tabs.addTab(self.tab_display,"显示")
		self.tabs.addTab(self.tab_params,"参数")
		self.tabs.addTab(self.tab_save,"保存")
		self.tabs.setCurrentIndex(0)

		self.setup_tray()

		self.canvas.ginput.viewkey_changed.connect(lambda txt: self.viewkey_label.setText(f"当前视角键：{txt}"))
		self.canvas.ginput.ctrlkey_changed.connect(lambda txt: self.ctrlkey_label.setText(f"当前控制键：{txt}"))
		self.canvas.dt_changed.connect(self._sync_dt_box)

		self._loading=False
		if not self.try_load_on_open():
			self._init_default_bodies()
			self.apply_all_and_maybe_restart(force_restart=True)

		self._apply_autosave_interval_live()

	def _sync_dt_box(self,dt: float):
		if self._loading:
			return
		try:
			self.dt_val.blockSignals(True)
			self.dt_val.setText(f"{dt:.6g}")
		finally:
			self.dt_val.blockSignals(False)

	def _build_tab_bodies(self):
		w=QWidget()
		lay=QVBoxLayout(w)

		self.scroll=QScrollArea()
		self.scroll.setWidgetResizable(True)
		self.scroll.setStyleSheet("QScrollArea { border:none;background:transparent;}")
		self.list_widget=QWidget()
		self.list_layout=QVBoxLayout(self.list_widget)
		self.list_layout.setAlignment(Qt.AlignmentFlag.AlignTop)
		self.scroll.setWidget(self.list_widget)
		lay.addWidget(self.scroll)

		btns=QHBoxLayout()
		self.add_btn=QPushButton("添加天体")
		self.add_btn.setStyleSheet("background:#2d2d33;padding:10px;border-radius:10px;")
		self.add_btn.clicked.connect(self.add_item)
		self.resim_btn=QPushButton("重新模拟")
		self.resim_btn.setStyleSheet("background:#2d2d33;padding:10px;border-radius:10px;color:#bdf;")
		self.resim_btn.clicked.connect(self.resimulate)
		self.rm_all_btn=QPushButton("清空")
		self.rm_all_btn.setStyleSheet("background:#2d2d33;padding:10px;border-radius:10px;color:#f99;")
		self.rm_all_btn.clicked.connect(self.clear_items)
		btns.addWidget(self.add_btn)
		btns.addWidget(self.resim_btn)
		btns.addWidget(self.rm_all_btn)
		lay.addLayout(btns)

		tip=QLabel("提示：修改天体参数会立即生效；添加/删除不会重启；点击“重新模拟”会回到初始视角并随机重置所有天体。")
		tip.setStyleSheet("color:#777;")
		tip.setWordWrap(True)
		lay.addWidget(tip)
		lay.addItem(QSpacerItem(10,10,QSizePolicy.Policy.Minimum,QSizePolicy.Policy.Expanding))
		return w

	def _build_tab_hotkeys(self):
		w=QWidget()
		lay=QVBoxLayout(w)

		box1=QGroupBox("视角键（只改变视角）")
		b1=QVBoxLayout(box1)
		row=QHBoxLayout()
		self.v_cb_shift=QCheckBox("Shift"); self.v_cb_shift.setChecked(True)
		self.v_cb_alt=QCheckBox("Alt"); self.v_cb_alt.setChecked(True)
		self.v_cb_ctrl=QCheckBox("Ctrl"); self.v_cb_ctrl.setChecked(False)
		self.v_cb_win=QCheckBox("Win"); self.v_cb_win.setChecked(False)
		row.addWidget(self.v_cb_ctrl)
		row.addWidget(self.v_cb_shift)
		row.addWidget(self.v_cb_alt)
		row.addWidget(self.v_cb_win)
		row.addStretch(1)
		b1.addLayout(row)
		self.viewkey_label=QLabel("当前视角键：")
		self.viewkey_label.setStyleSheet("color:#9aa;")
		b1.addWidget(self.viewkey_label)
		t1=QLabel("· 视角键+左键拖动：移动视角\n· 视角键+右键点星体：进入跟随\n· 视角键+右键空白：退出跟随\n· 视角键+滚轮：缩放\n· 视角键+中键：回默认视角")
		t1.setStyleSheet("color:#777;")
		t1.setWordWrap(True)
		b1.addWidget(t1)
		lay.addWidget(box1)

		box2=QGroupBox("控制键（影响星体/时间）")
		b2=QVBoxLayout(box2)
		row2=QHBoxLayout()
		self.c_cb_shift=QCheckBox("Shift"); self.c_cb_shift.setChecked(False)
		self.c_cb_alt=QCheckBox("Alt"); self.c_cb_alt.setChecked(True)
		self.c_cb_ctrl=QCheckBox("Ctrl"); self.c_cb_ctrl.setChecked(False)
		self.c_cb_win=QCheckBox("Win"); self.c_cb_win.setChecked(True)
		row2.addWidget(self.c_cb_ctrl)
		row2.addWidget(self.c_cb_shift)
		row2.addWidget(self.c_cb_alt)
		row2.addWidget(self.c_cb_win)
		row2.addStretch(1)
		b2.addLayout(row2)
		self.ctrlkey_label=QLabel("当前控制键：")
		self.ctrlkey_label.setStyleSheet("color:#9aa;")
		b2.addWidget(self.ctrlkey_label)
		t2=QLabel("· 控制键+左键点星体：拖动星体\n· 控制键+右键点星体：调试模式(可多选)\n· 调试：仅点击速度箭头头部才可拖动\n	- 左拖：只改方向\n	- 右拖：只改大小\n	- 中拖：大小+方向\n· 控制键+滚轮：调整步长DT\n· 控制键+中键点空白：暂停/继续")
		t2.setStyleSheet("color:#777;")
		t2.setWordWrap(True)
		b2.addWidget(t2)
		lay.addWidget(box2)

		def apply_hotkeys():
			if self._loading:
				return
			v=set()
			if self.v_cb_shift.isChecked(): v.add("shift")
			if self.v_cb_alt.isChecked(): v.add("alt")
			if self.v_cb_ctrl.isChecked(): v.add("ctrl")
			if self.v_cb_win.isChecked(): v.add("meta")
			c=set()
			if self.c_cb_shift.isChecked(): c.add("shift")
			if self.c_cb_alt.isChecked(): c.add("alt")
			if self.c_cb_ctrl.isChecked(): c.add("ctrl")
			if self.c_cb_win.isChecked(): c.add("meta")
			self.canvas.ginput.set_viewkey(v)
			self.canvas.ginput.set_ctrlkey(c)
			self.autosave_hint()

		for cb in (self.v_cb_shift,self.v_cb_alt,self.v_cb_ctrl,self.v_cb_win,
					self.c_cb_shift,self.c_cb_alt,self.c_cb_ctrl,self.c_cb_win):
			cb.stateChanged.connect(apply_hotkeys)

		apply_hotkeys()
		lay.addItem(QSpacerItem(10,10,QSizePolicy.Policy.Minimum,QSizePolicy.Policy.Expanding))
		return w

	def _build_tab_display(self):
		w=QWidget()
		lay=QVBoxLayout(w)

		box=QGroupBox("显示选项")
		g=QGridLayout(box)
		g.setContentsMargins(12,12,12,12)
		g.setSpacing(10)

		self.cb_trail=QCheckBox("显示轨迹"); self.cb_trail.setChecked(True)
		self.cb_waves=QCheckBox("显示波纹"); self.cb_waves.setChecked(True)
		self.cb_debug=QCheckBox("显示调试箭头"); self.cb_debug.setChecked(True)
		g.addWidget(self.cb_trail,0,0,1,2)
		g.addWidget(self.cb_waves,0,2,1,2)
		g.addWidget(self.cb_debug,0,4,1,2)

		g.addWidget(QLabel("<b>轨迹保留(秒)</b>"),1,0)
		self.trail_sec=QLineEdit("8.0")
		g.addWidget(self.trail_sec,1,1)
		g.addWidget(QLabel("<b>轨迹上限(点)</b>"),1,2)
		self.trail_max=QLineEdit("1200")
		g.addWidget(self.trail_max,1,3)

		g.addWidget(QLabel("<b>波感度</b>"),2,0)
		self.wave_val=QLineEdit("10")
		g.addWidget(self.wave_val,2,1)

		lay.addWidget(box)

		def apply_display_live():
			if self._loading:
				return
			self.canvas.cfg.SHOW_TRAIL=self.cb_trail.isChecked()
			self.canvas.cfg.SHOW_WAVES=self.cb_waves.isChecked()
			self.canvas.cfg.SHOW_DEBUG=self.cb_debug.isChecked()

			v,ok=_parse_float(self.trail_sec.text(),allow_neg=False,allow_zero=False)
			if ok:
				self.canvas.cfg.TRAIL_SEC=clamp(v,0.1,120.0)
				_set_bad(self.trail_sec,False)
			else:
				_set_bad(self.trail_sec,True)

			v,ok=_parse_int(self.trail_max.text(),min_v=50,max_v=20000)
			if ok:
				self.canvas.cfg.TRAIL_MAX=int(v)
				_set_bad(self.trail_max,False)
			else:
				_set_bad(self.trail_max,True)

			v,ok=_parse_float(self.wave_val.text(),allow_neg=False,allow_zero=False)
			if ok:
				self.canvas.cfg.WAVE_S=float(v)
				_set_bad(self.wave_val,False)
			else:
				_set_bad(self.wave_val,True)

			self.canvas.update()
			self.autosave_hint()

		for wdg in (self.cb_trail,self.cb_waves,self.cb_debug):
			wdg.stateChanged.connect(apply_display_live)
		for ed in (self.trail_sec,self.trail_max,self.wave_val):
			ed.textChanged.connect(apply_display_live)

		apply_display_live()
		lay.addItem(QSpacerItem(10,10,QSizePolicy.Policy.Minimum,QSizePolicy.Policy.Expanding))
		return w

	def _build_tab_params(self):
		w=QWidget()
		lay=QVBoxLayout(w)

		box=QGroupBox("物理参数（即时生效）")
		g=QGridLayout(box)
		g.setContentsMargins(12,12,12,12)
		g.setSpacing(10)

		g.addWidget(QLabel("<b>万有引力常数 G</b>"),0,0)
		self.g_val=QLineEdit("0.5"); g.addWidget(self.g_val,0,1)
		g.addWidget(QLabel("<b>步长 DT</b>"),0,2)
		self.dt_val=QLineEdit("0.1"); g.addWidget(self.dt_val,0,3)

		g.addWidget(QLabel("<b>软化因子</b>"),1,0)
		self.soft_val=QLineEdit("35"); g.addWidget(self.soft_val,1,1)

		lay.addWidget(box)

		def apply_params_live():
			if self._loading:
				return

			v,ok=_parse_float(self.g_val.text(),allow_neg=False,allow_zero=False)
			if ok:
				self.canvas.cfg.G=float(v)
				_set_bad(self.g_val,False)
			else:
				_set_bad(self.g_val,True)

			v,ok=_parse_float(self.dt_val.text(),allow_neg=False,allow_zero=False)
			if ok:
				self.canvas.cfg.DT=clamp(float(v),0.001,1.0)
				_set_bad(self.dt_val,False)
			else:
				_set_bad(self.dt_val,True)

			v,ok=_parse_float(self.soft_val.text(),allow_neg=False,allow_zero=False)
			if ok:
				self.canvas.cfg.SOFT=float(v)
				_set_bad(self.soft_val,False)
			else:
				_set_bad(self.soft_val,True)

			self.canvas.update()
			self.autosave_hint()

		for ed in (self.g_val,self.dt_val,self.soft_val):
			ed.textChanged.connect(apply_params_live)

		apply_params_live()
		lay.addItem(QSpacerItem(10,10,QSizePolicy.Policy.Minimum,QSizePolicy.Policy.Expanding))
		return w

	def _build_tab_save(self):
		w=QWidget()
		lay=QVBoxLayout(w)

		box=QGroupBox("自动保存")
		g=QGridLayout(box)
		g.setContentsMargins(12,12,12,12)
		g.setSpacing(10)

		g.addWidget(QLabel("<b>自动保存间隔(秒)</b>"),0,0)
		self.autosave_sec=QLineEdit("1.0")
		g.addWidget(self.autosave_sec,0,1)

		self.save_now_btn=QPushButton("立即保存")
		self.save_now_btn.setStyleSheet("background:#2d2d33;padding:10px;border-radius:10px;")
		self.save_now_btn.clicked.connect(self.autosave_now)
		g.addWidget(self.save_now_btn,0,2)

		self.save_path_label=QLabel(f"保存文件：{SAVE_PATH}")
		self.save_path_label.setStyleSheet("color:#777;")
		self.save_path_label.setWordWrap(True)
		g.addWidget(self.save_path_label,1,0,1,3)

		lay.addWidget(box)

		box2=QGroupBox("导入/导出")
		v=QVBoxLayout(box2)
		row=QHBoxLayout()
		self.import_btn=QPushButton("导入配置")
		self.import_btn.setStyleSheet("background:#2d2d33;padding:10px;border-radius:10px;")
		self.import_btn.clicked.connect(self.import_config)
		self.export_btn=QPushButton("导出配置")
		self.export_btn.setStyleSheet("background:#2d2d33;padding:10px;border-radius:10px;")
		self.export_btn.clicked.connect(self.export_config)
		row.addWidget(self.import_btn)
		row.addWidget(self.export_btn)
		v.addLayout(row)
		t=QLabel("说明：导入/导出包含一切信息（天体参数、位置、速度、视角、跟随、调试列表、全局参数等）。")
		t.setStyleSheet("color:#777;")
		t.setWordWrap(True)
		v.addWidget(t)

		lay.addWidget(box2)

		self.save_status=QLabel("")
		self.save_status.setStyleSheet("color:#6a7;")
		self.save_status.setWordWrap(True)
		lay.addWidget(self.save_status)

		def on_interval_change():
			if self._loading:
				return
			self._apply_autosave_interval_live()

		self.autosave_sec.textChanged.connect(on_interval_change)

		lay.addItem(QSpacerItem(10,10,QSizePolicy.Policy.Minimum,QSizePolicy.Policy.Expanding))
		return w

	def _apply_autosave_interval_live(self):
		v,ok=_parse_float(self.autosave_sec.text(),allow_neg=False,allow_zero=False)
		if ok:
			_set_bad(self.autosave_sec,False)
			sec=clamp(float(v),0.2,60.0)
			ms=int(sec*1000)
			self._autosave_timer.stop()
			self._autosave_timer.start(ms)
			self.save_status.setText(f"自动保存已启用：每 {sec:g} 秒")
		else:
			_set_bad(self.autosave_sec,True)
			self._autosave_timer.stop()
			self.save_status.setText("自动保存已暂停：间隔数值不合法")

	def autosave_hint(self):
		if self._loading:
			return
		if self.save_status.text().startswith("自动保存已启用"):
			return
		if self._autosave_timer.isActive():
			return

	def _init_default_bodies(self):
		colors=[QColor("#ff4d4d"),QColor("#ffb347"),QColor("#f0e68c")]
		for i in range(3):
			self.add_item(True,colors[i],auto_spawn=False)
		self.add_item(False,QColor("#87ceeb"),auto_spawn=False)

	def _get_item_index(self,item)->int:
		idx=0
		for i in range(self.list_layout.count()):
			w=self.list_layout.itemAt(i).widget()
			if isinstance(w,BodyConfigItem):
				if w is item:
					return idx
				idx+=1
		return -1

	def add_item(self,is_star=True,color=None,auto_spawn=True):
		if not color:
			color=QColor(random.randint(150,255),random.randint(150,255),random.randint(150,255))
		item=BodyConfigItem(self._body_item_count()+1,self.remove_item,color,is_star)
		item.changed.connect(self.apply_bodies_live)
		self.list_layout.addWidget(item)
		if auto_spawn and not self._loading:
			cfg=self._read_item_cfg(item,mark_bad=True)
			if cfg is not None:
				self.canvas.add_body_from_config(cfg,at_view=True)
		self._reindex_titles()
		self.canvas.update()
		self.autosave_hint()

	def _body_item_count(self)->int:
		n=0
		for i in range(self.list_layout.count()):
			w=self.list_layout.itemAt(i).widget()
			if isinstance(w,BodyConfigItem):
				n+=1
		return n

	def remove_item(self,item):
		idx=self._get_item_index(item)
		item.setParent(None)
		item.deleteLater()
		if idx>=0:
			self.canvas.remove_body_index(idx)
		self._reindex_titles()
		self.canvas.update()
		self.autosave_hint()

	def clear_items(self):
		for i in reversed(range(self.list_layout.count())):
			w=self.list_layout.itemAt(i).widget()
			if w:
				w.setParent(None)
				w.deleteLater()
		self.canvas.bodies=[]
		self.canvas.follow_body=None
		self.canvas.debug_bodies.clear()
		self.canvas._stop_edit_arrow()
		self.canvas.update()
		self.autosave_hint()

	def _reindex_titles(self):
		idx=1
		for i in range(self.list_layout.count()):
			w=self.list_layout.itemAt(i).widget()
			if isinstance(w,BodyConfigItem):
				w.title_label.setText(f"天体 #{idx}")
				idx+=1

	def _read_item_cfg(self,w:BodyConfigItem,mark_bad=False):
		m,okm=_parse_float(w.m_in.text(),allow_neg=False,allow_zero=False)
		d,okd=_parse_float(w.d_in.text(),allow_neg=False,allow_zero=False)
		if mark_bad:
			_set_bad(w.m_in,not okm)
			_set_bad(w.d_in,not okd)
		if not okm or not okd:
			return None
		return {
			'type': w.type_combo.currentText(),
			'mass': float(m),
			'density': float(d),
			'color': w.color
		}

	def get_configs(self,mark_bad=False):
		configs=[]
		for i in range(self.list_layout.count()):
			w=self.list_layout.itemAt(i).widget()
			if isinstance(w,BodyConfigItem):
				c=self._read_item_cfg(w,mark_bad=mark_bad)
				if c is None:
					return None
				configs.append(c)
		return configs

	def apply_bodies_live(self):
		if self._loading:
			return
		cfgs=self.get_configs(mark_bad=True)
		if cfgs is None:
			self.canvas.update()
			return
		if len(cfgs)!=len(self.canvas.bodies):
			self.canvas.update()
			return
		for i,c in enumerate(cfgs):
			b=self.canvas.bodies[i]
			is_star=c['type']=="恒星"
			b.apply_config(c['mass'],c['density'],is_star,c['color'])
		self.canvas.update()
		self.autosave_hint()

	def apply_all_and_maybe_restart(self,force_restart=False):
		if self._loading:
			return

		self._validate_and_apply_globals()

		cfgs=self.get_configs(mark_bad=True)
		if cfgs is None:
			return
		if force_restart:
			self.canvas.resimulate_random(cfgs,self.canvas.cfg)
		else:
			self.apply_bodies_live()
		self.canvas.update()
		self.autosave_hint()

	def _validate_and_apply_globals(self):
		v,ok=_parse_float(self.g_val.text(),allow_neg=False,allow_zero=False)
		if ok:
			self.canvas.cfg.G=float(v); _set_bad(self.g_val,False)
		else:
			_set_bad(self.g_val,True)

		v,ok=_parse_float(self.dt_val.text(),allow_neg=False,allow_zero=False)
		if ok:
			self.canvas.cfg.DT=clamp(float(v),0.001,1.0); _set_bad(self.dt_val,False)
		else:
			_set_bad(self.dt_val,True)

		v,ok=_parse_float(self.soft_val.text(),allow_neg=False,allow_zero=False)
		if ok:
			self.canvas.cfg.SOFT=float(v); _set_bad(self.soft_val,False)
		else:
			_set_bad(self.soft_val,True)

		v,ok=_parse_float(self.wave_val.text(),allow_neg=False,allow_zero=False)
		if ok:
			self.canvas.cfg.WAVE_S=float(v); _set_bad(self.wave_val,False)
		else:
			_set_bad(self.wave_val,True)

		v,ok=_parse_float(self.trail_sec.text(),allow_neg=False,allow_zero=False)
		if ok:
			self.canvas.cfg.TRAIL_SEC=clamp(float(v),0.1,120.0); _set_bad(self.trail_sec,False)
		else:
			_set_bad(self.trail_sec,True)

		v,ok=_parse_int(self.trail_max.text(),min_v=50,max_v=20000)
		if ok:
			self.canvas.cfg.TRAIL_MAX=int(v); _set_bad(self.trail_max,False)
		else:
			_set_bad(self.trail_max,True)

		self.canvas.cfg.SHOW_TRAIL=self.cb_trail.isChecked()
		self.canvas.cfg.SHOW_WAVES=self.cb_waves.isChecked()
		self.canvas.cfg.SHOW_DEBUG=self.cb_debug.isChecked()

	def resimulate(self):
		self.apply_all_and_maybe_restart(force_restart=True)

	def setup_tray(self):
		self.tray=QSystemTrayIcon(self)
		pix=QPixmap(32,32)
		pix.fill(Qt.GlobalColor.transparent)
		p=QPainter(pix)
		p.setBrush(QBrush(QColor("#00adb5")))
		p.setPen(Qt.PenStyle.NoPen)
		p.drawEllipse(4,4,24,24)
		p.end()
		self.tray.setIcon(QIcon(pix))
		self.tray.show()
		m=QMenu()
		m.addAction("配置菜单").triggered.connect(self.show_normal)
		m.addAction("退出程序").triggered.connect(self.quit_all)
		self.tray.setContextMenu(m)
		self.tray.activated.connect(lambda r: self.show_normal() if r==QSystemTrayIcon.ActivationReason.Trigger else None)

	def quit_all(self):
		try:
			self.autosave_now()
		except Exception:
			pass
		QApplication.instance().quit()

	def show_normal(self):
		self.show()
		self.setWindowState(Qt.WindowState.WindowActive)
		self.raise_()
		self.activateWindow()

	def changeEvent(self,event):
		if event.type()==event.Type.WindowStateChange and self.isMinimized():
			self.hide()
			event.accept()

	def closeEvent(self,event):
		self.quit_all()

	def _pack_state(self):
		cfg={
			'G':self.canvas.cfg.G,
			'DT':self.canvas.cfg.DT,
			'SOFT':self.canvas.cfg.SOFT,
			'TRAIL_SEC':self.canvas.cfg.TRAIL_SEC,
			'TRAIL_MAX':self.canvas.cfg.TRAIL_MAX,
			'WAVE_S':self.canvas.cfg.WAVE_S,
			'SHOW_TRAIL':self.canvas.cfg.SHOW_TRAIL,
			'SHOW_WAVES':self.canvas.cfg.SHOW_WAVES,
			'SHOW_DEBUG':self.canvas.cfg.SHOW_DEBUG
		}
		state={
			'version':2,
			'cfg':cfg,
			'view_scale':self.canvas.view_scale,
			'camera_center_world':(self.canvas.camera_center_world.x,self.canvas.camera_center_world.y),
			'follow_index':(self.canvas.bodies.index(self.canvas.follow_body) if self.canvas.follow_body in self.canvas.bodies else None),
			'paused':self.canvas.paused,
			'sim_t':self.canvas.sim_t,
			'viewkey':list(self.canvas.ginput.viewkey),
			'ctrlkey':list(self.canvas.ginput.ctrlkey),
			'debug_indexes':[self.canvas.bodies.index(b) for b in self.canvas.debug_bodies if b in self.canvas.bodies],
			'autosave_sec':self.autosave_sec.text(),
			'bodies':[]
		}
		for b in self.canvas.bodies:
			state['bodies'].append({
				'is_star':bool(b.is_star),
				'mass_input':float(b.mass_input),
				'density':float(b.density),
				'color':(b.color.red(),b.color.green(),b.color.blue(),b.color.alpha()),
				'pos':(b.pos.x,b.pos.y),
				'vel':(b.vel.x,b.vel.y)
			})
		return state

	def _unpack_to_ui_and_sim(self,state:dict):
		self._loading=True
		try:
			cfg=state.get('cfg',{})
			def set_ed(ed,val):
				try:
					ed.blockSignals(True)
					ed.setText(str(val))
				finally:
					ed.blockSignals(False)

			set_ed(self.g_val,cfg.get('G',0.5))
			set_ed(self.dt_val,cfg.get('DT',0.1))
			set_ed(self.soft_val,cfg.get('SOFT',35))
			set_ed(self.trail_sec,cfg.get('TRAIL_SEC',8.0))
			set_ed(self.trail_max,cfg.get('TRAIL_MAX',1200))
			set_ed(self.wave_val,cfg.get('WAVE_S',10.0))

			self.cb_trail.setChecked(bool(cfg.get('SHOW_TRAIL',True)))
			self.cb_waves.setChecked(bool(cfg.get('SHOW_WAVES',True)))
			self.cb_debug.setChecked(bool(cfg.get('SHOW_DEBUG',True)))

			try:
				self.autosave_sec.blockSignals(True)
				self.autosave_sec.setText(str(state.get('autosave_sec',"1.0")))
			finally:
				self.autosave_sec.blockSignals(False)

			vk=set(state.get('viewkey',["shift","alt"]))
			ck=set(state.get('ctrlkey',["meta","alt"]))
			self.v_cb_shift.setChecked("shift" in vk)
			self.v_cb_alt.setChecked("alt" in vk)
			self.v_cb_ctrl.setChecked("ctrl" in vk)
			self.v_cb_win.setChecked("meta" in vk)
			self.c_cb_shift.setChecked("shift" in ck)
			self.c_cb_alt.setChecked("alt" in ck)
			self.c_cb_ctrl.setChecked("ctrl" in ck)
			self.c_cb_win.setChecked("meta" in ck)

			self.canvas.ginput.set_viewkey(vk)
			self.canvas.ginput.set_ctrlkey(ck)

			self.clear_items()
			bodies=state.get('bodies',[])
			for bd in bodies:
				col=bd.get('color',(255,255,255,255))
				color=QColor(int(col[0]),int(col[1]),int(col[2]),int(col[3]))
				item=BodyConfigItem(self._body_item_count()+1,self.remove_item,color,bd.get('is_star',True))
				item.changed.connect(self.apply_bodies_live)
				item.type_combo.setCurrentIndex(0 if bd.get('is_star',True) else 1)
				item.m_in.setText(str(bd.get('mass_input',10)))
				item.d_in.setText(str(bd.get('density',1.0)))
				self.list_layout.addWidget(item)
			self._reindex_titles()

			self._validate_and_apply_globals()

			self.canvas.reset_view()
			self.canvas.bodies=[]
			self.canvas.debug_bodies.clear()
			for bd in bodies:
				col=bd.get('color',(255,255,255,255))
				color=QColor(int(col[0]),int(col[1]),int(col[2]),int(col[3]))
				c={
					'type':"恒星" if bd.get('is_star',True) else "行星",
					'mass':float(bd.get('mass_input',10)),
					'density':float(bd.get('density',1.0)),
					'color':color
				}
				pos_t=bd.get('pos',(self.canvas.width()/2,self.canvas.height()/2))
				vel_t=bd.get('vel',(0.0,0.0))
				self.canvas.add_body_from_config(c,at_view=False,pos=Vector2D(pos_t[0],pos_t[1]),vel=Vector2D(vel_t[0],vel_t[1]))

			self.canvas.view_scale=float(state.get('view_scale',1.0))
			cc=state.get('camera_center_world',(self.canvas.width()/2,self.canvas.height()/2))
			self.canvas.camera_center_world=Vector2D(cc[0],cc[1])
			self.canvas.sim_t=float(state.get('sim_t',0.0))
			fidx=state.get('follow_index',None)
			self.canvas.follow_body=self.canvas.bodies[fidx] if (isinstance(fidx,int) and 0<=fidx<len(self.canvas.bodies)) else None
			self.canvas.set_paused(bool(state.get('paused',False)))

			for idx in state.get('debug_indexes',[]):
				if isinstance(idx,int) and 0<=idx<len(self.canvas.bodies):
					self.canvas.debug_bodies.add(self.canvas.bodies[idx])

			self.canvas.update()
		finally:
			self._loading=False
			self._apply_autosave_interval_live()

	def autosave_now(self):
		if self._loading:
			return
		try:
			st=self._pack_state()
			tmp=SAVE_PATH+".tmp"
			with open(tmp,"wb") as f:
				pickle.dump(st,f,protocol=pickle.HIGHEST_PROTOCOL)
			try:
				os.replace(tmp,SAVE_PATH)
			except Exception:
				os.remove(SAVE_PATH) if os.path.exists(SAVE_PATH) else None
				os.rename(tmp,SAVE_PATH)
			self.save_status.setText(self.save_status.text().split("\n")[0]+f"\n已保存：{SAVE_PATH}")
		except Exception as e:
			self.save_status.setText(f"保存失败：{e}")

	def try_load_on_open(self):
		if not os.path.exists(SAVE_PATH):
			return False
		try:
			with open(SAVE_PATH,"rb") as f:
				st=pickle.load(f)
			if not isinstance(st,dict):
				return False
			self._unpack_to_ui_and_sim(st)
			return True
		except Exception:
			return False

	def export_config(self):
		try:
			path,_=QFileDialog.getSaveFileName(self,"导出配置",_app_dir(),"Pickle (*.pickle);;All Files (*)")
			if not path:
				return
			st=self._pack_state()
			with open(path,"wb") as f:
				pickle.dump(st,f,protocol=pickle.HIGHEST_PROTOCOL)
			self.save_status.setText(f"已导出：{path}")
		except Exception as e:
			QMessageBox.warning(self,"导出失败",str(e))

	def import_config(self):
		try:
			path,_=QFileDialog.getOpenFileName(self,"导入配置",_app_dir(),"Pickle (*.pickle);;All Files (*)")
			if not path:
				return
			with open(path,"rb") as f:
				st=pickle.load(f)
			if not isinstance(st,dict):
				QMessageBox.warning(self,"导入失败","文件内容不是有效配置")
				return
			self._unpack_to_ui_and_sim(st)
			self.save_status.setText(f"已导入：{path}")
			self.autosave_now()
		except Exception as e:
			QMessageBox.warning(self,"导入失败",str(e))

if __name__=="__main__":
	app=QApplication(sys.argv)
	app.setQuitOnLastWindowClosed(False)
	canvas=SimulationCanvas()
	menu=MainMenu(canvas)
	menu.show()
	sys.exit(app.exec())
