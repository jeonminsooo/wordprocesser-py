import tkinter as tk
from tkinter import ttk, filedialog, messagebox, colorchooser, font, simpledialog
from tkinter import Canvas
import os
import webbrowser
import re
from datetime import datetime
import subprocess
import platform
import tempfile

class HangeulWordProcessor:
    def __init__(self, root):
        self.root = root
        self.root.title("한글 워드프로세서")
        self.root.geometry("1200x800")
        self._configure_theme()
        # 앱 아이콘 설정 (icons/app.ico 우선, 실패 시 icons/app.png를 iconphoto로 시도)
        try:
            base_dir = os.path.dirname(os.path.abspath(__file__))
            ico_path = os.path.join(base_dir, 'icons', 'app.ico')
            if os.path.exists(ico_path):
                self.root.iconbitmap(ico_path)
            else:
                png_path = os.path.join(base_dir, 'icons', 'app.png')
                if os.path.exists(png_path):
                    try:
                        from PIL import Image, ImageTk
                        img = Image.open(png_path)
                        photo = ImageTk.PhotoImage(img)
                        self.root.iconphoto(True, photo)
                        # 참조 유지
                        self._app_icon_ref = photo
                    except Exception:
                        pass
        except Exception:
            pass
        
        # 현재 문서 상태
        self.current_file = None
        self.is_dirty = False
        self.last_saved_text = ""
        
        # 하이퍼링크용
        self.link_counter = 0
        self.link_tags = {}
        

        # 아이콘 캐시
        self.icons = {}
        
        # 최근 문서
        self.recent_files = []
        
        # 자동 저장
        self.autosave_enabled = False
        self.autosave_interval_ms = 60000  # 1분
        self._autosave_job = None
        
        # 문서 설정
        self.page_margins = {"top": 25.4, "bottom": 25.4, "left": 25.4, "right": 25.4}  # mm
        self.page_size = {"width": 210, "height": 297}  # A4 in mm
        self.line_spacing = 1.0
        
        # 머리말/꼬리말
        self.header_text = ""
        self.footer_text = ""
        
        # 찾기/바꾸기 상태
        self.find_replace_window = None
        self.last_search_text = ""
        self.last_replace_text = ""
        
        # 줄 번호 상태
        self.line_numbers_enabled = False
        self.line_numbers_widget = None
        
        # 페이지 번호 추적
        self.page_number_counters = {}
        
        self.setup_ui()
        self._update_window_title()
        
    def _configure_theme(self):
        self.style = ttk.Style()
        try:
            self.style.theme_use("vista")
        except tk.TclError:
            try:
                self.style.theme_use("clam")
            except tk.TclError:
                pass
        self.palette = {
            "window": "#f4f6fb",
            "toolbar": "#ffffff",
            "toolbar_border": "#d9e1f4",
            "accent": "#3a65ff",
            "accent_dark": "#2448d8",
            "text_border": "#ccd5ec",
            "status": "#eef1fb"
        }
        self.root.configure(bg=self.palette["window"])
        self.style.configure('Main.TFrame', background=self.palette["window"])
        self.style.configure('Toolbar.TFrame', background=self.palette["toolbar"])
        self.style.configure('Toolbar.TButton',
                             background=self.palette["toolbar"],
                             foreground="#0066cc",
                             padding=(10, 6),
                             relief="flat",
                             borderwidth=1,
                             bordercolor="#c0d0e8")
        self.style.map('Toolbar.TButton',
                       background=[('active', '#0066cc'), ('pressed', '#0052a3')],
                       foreground=[('active', 'white'), ('pressed', 'white'), ('disabled', '#a0a5b5')],
                       bordercolor=[('active', '#0052a3'), ('pressed', '#003d7a')])
        self.style.configure('Toolbar.TSeparator', background=self.palette["toolbar_border"])
        self.style.configure('Toolbar.TLabel',
                             background=self.palette["toolbar"],
                             foreground="#5f6477")
        self.style.configure('Toolbar.TCombobox',
                             fieldbackground="white",
                             background="white",
                             padding=2)
        self.style.map('Toolbar.TCombobox',
                       fieldbackground=[('readonly', 'white')],
                       background=[('readonly', 'white')])
        self.style.configure('Status.TFrame',
                             background=self.palette["status"],
                             borderwidth=0)
        self.style.configure('StatusLeft.TLabel',
                             background=self.palette["status"],
                             foreground="#3c4054",
                             padding=(10, 4))
        self.style.configure('StatusRight.TLabel',
                             background=self.palette["status"],
                             foreground="#3c4054",
                             padding=(10, 4))
        self.style.configure('Brand.TLabel',
                             background=self.palette["window"],
                             foreground="#1b2544",
                             font=("맑은 고딕", 16, "bold"))
        self.style.configure('SubBrand.TLabel',
                             background=self.palette["window"],
                             foreground="#6c738c",
                             font=("맑은 고딕", 10))
        self.style.configure('Editor.Vertical.TScrollbar',
                             gripcount=0,
                             troughcolor=self.palette["window"],
                             background=self.palette["accent"],
                             bordercolor=self.palette["window"],
                             arrowcolor=self.palette["toolbar"])
        self.style.map('Editor.Vertical.TScrollbar',
                       background=[('active', self.palette["accent_dark"]),
                                   ('pressed', self.palette["accent_dark"])])
        
    def setup_ui(self):
        self.create_menu_bar()
        self.create_branding_bar()
        self.create_toolbar()
        self.create_status_bar()
        
        self.main_frame = ttk.Frame(self.root, style='Main.TFrame')
        self.main_frame.pack(fill=tk.BOTH, expand=True, padx=24, pady=(0, 24))
        
        # 텍스트 위젯
        self.text_container = tk.Frame(self.main_frame, bg=self.palette["window"])
        self.text_container.pack(fill=tk.BOTH, expand=True)
        self.editor_wrapper = tk.Frame(self.text_container, bg=self.palette["window"], padx=10, pady=15)
        self.editor_wrapper.pack(fill=tk.BOTH, expand=True)
        self.text_frame = tk.Frame(
            self.editor_wrapper,
            bg="white",
            highlightthickness=1,
            highlightbackground=self.palette["text_border"],
            bd=0
        )
        self.text_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        
        # 눈금자 상태
        self.ruler_enabled = False
        self.ruler_canvas = None
        
        self.base_font = font.Font(family="맑은 고딕", size=12)
        base_props = self.base_font.actual()
        self.bold_font = font.Font(**base_props)
        self.bold_font.configure(weight="bold")
        self.italic_font = font.Font(**base_props)
        self.italic_font.configure(slant="italic")
        
        # 줄 번호 위젯 (숨김 상태로 시작)
        self.line_numbers_widget = tk.Text(
            self.text_frame,
            width=4,
            bg="#f3f5fd",
            relief=tk.FLAT,
            bd=0,
            state=tk.DISABLED,
            font=("Consolas", 10),
            wrap=tk.NONE
        )
        
        self.text_widget = tk.Text(
            self.text_frame,
            wrap=tk.WORD,
            font=self.base_font,
            bg="white",
            relief=tk.FLAT,
            bd=0,
            undo=True,
            autoseparators=True,
            maxundo=1000,
            tabs=('1c', '2c', '3c', '4c', '5c', '6c', '7c', '8c'),  # 탭 간격 설정
            insertbackground=self.palette["accent_dark"],
            selectbackground="#dfe5ff",
            selectforeground="#1b1f2d",
            spacing1=4,
            spacing3=4
        )
        self.scrollbar = ttk.Scrollbar(self.text_frame, orient=tk.VERTICAL, command=self._on_scroll, style='Editor.Vertical.TScrollbar')
        self.text_widget.configure(yscrollcommand=self._on_text_scroll)
        self.line_numbers_widget.configure(yscrollcommand=self._on_line_scroll)
        
        self._layout_editor_widgets()
        
        # 스크롤 동기화
        self.text_widget.bind('<KeyRelease>', self._update_line_numbers)
        self.text_widget.bind('<Button-1>', self._update_line_numbers)
        self.text_widget.bind('<Configure>', lambda e: self._update_line_numbers())
        
        # 마우스 휠 이벤트 (Windows/Linux)
        def on_mousewheel(event):
            self.text_widget.yview_scroll(int(-1 * (event.delta / 120)), "units")
            self._update_line_numbers()
        
        # Windows
        self.text_widget.bind('<MouseWheel>', on_mousewheel)
        # Linux
        self.text_widget.bind('<Button-4>', lambda e: (self.text_widget.yview_scroll(-1, "units"), self._update_line_numbers()))
        self.text_widget.bind('<Button-5>', lambda e: (self.text_widget.yview_scroll(1, "units"), self._update_line_numbers()))
        
        # 바인딩 - 모든 단축키 추가
        self.text_widget.bind('<Control-z>', lambda e: (self.undo(), 'break'))
        self.text_widget.bind('<Control-y>', lambda e: (self.redo(), 'break'))
        self.text_widget.bind('<Control-f>', lambda e: (self.find_replace(), 'break'))
        self.text_widget.bind('<Control-h>', lambda e: (self.find_replace(), 'break'))
        self.text_widget.bind('<Control-s>', lambda e: (self.save_file(), 'break'))
        self.text_widget.bind('<Control-n>', lambda e: (self.new_document(), 'break'))
        self.text_widget.bind('<Control-o>', lambda e: (self.open_file(), 'break'))
        self.text_widget.bind('<Control-p>', lambda e: (self.print_document(), 'break'))
        self.text_widget.bind('<Control-x>', lambda e: (self.cut(), 'break'))
        self.text_widget.bind('<Control-c>', lambda e: (self.copy(), 'break'))
        self.text_widget.bind('<Control-v>', lambda e: (self.paste(), 'break'))
        self.text_widget.bind('<Control-a>', lambda e: (self.select_all(), 'break'))
        self.text_widget.bind('<Control-b>', lambda e: (self.bold_text(), 'break'))
        self.text_widget.bind('<Control-i>', lambda e: (self.italic_text(), 'break'))
        self.text_widget.bind('<Control-u>', lambda e: (self.underline_text(), 'break'))
        self.text_widget.bind('<F1>', lambda e: (self.show_shortcuts(), 'break'))
        self.text_widget.bind('<F5>', lambda e: (self.show_word_count(), 'break'))
        self.text_widget.bind('<KeyRelease>', self._update_status_bar)
        self.text_widget.bind('<Button-1>', self._update_status_bar)
        self.text_widget.bind('<<Modified>>', self._on_text_modified)
        self.root.protocol("WM_DELETE_WINDOW", self.on_window_close)
        # 우클릭 컨텍스트 메뉴
        self._init_context_menu()
        self.text_widget.bind('<Button-3>', self._show_context_menu)
        self.text_widget.bind('<Button-2>', self._show_context_menu)
        
        # 초기 줄 번호는 숨김
        self._update_line_numbers()
        
    def _layout_editor_widgets(self):
        if not hasattr(self, "text_widget"):
            return
        container = self.text_widget.master
        for child in container.winfo_children():
            child.pack_forget()
        if self.line_numbers_enabled:
            self.line_numbers_widget.pack(side=tk.LEFT, fill=tk.Y, padx=(15, 0), pady=15)
            text_padx = (10, 15)
        else:
            text_padx = (15, 15)
        self.text_widget.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=text_padx, pady=15)
        self.scrollbar.pack(side=tk.RIGHT, fill=tk.Y, padx=(0, 15), pady=15)
        
    def create_branding_bar(self):
        self.branding_bar = tk.Frame(self.root, bg=self.palette["window"])
        self.branding_bar.pack(fill=tk.X, padx=24, pady=(10, 0))
        ttk.Label(self.branding_bar, text="한글 워드프로세서", style='Brand.TLabel').pack(side=tk.LEFT)
        self.doc_name_var = tk.StringVar(value="새 문서 · 저장됨")
        ttk.Label(self.branding_bar, textvariable=self.doc_name_var, style='SubBrand.TLabel').pack(side=tk.LEFT, padx=(12, 0))
        ttk.Label(self.branding_bar, text="Hancom 스타일 레이아웃", style='SubBrand.TLabel').pack(side=tk.RIGHT)
        
    def create_menu_bar(self):
        menubar = tk.Menu(self.root)
        self.root.config(menu=menubar)
        
        # 파일 메뉴
        file_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="파일", menu=file_menu)
        file_menu.add_command(label="새 문서", command=self.new_document, accelerator="Ctrl+N")
        file_menu.add_command(label="열기", command=self.open_file, accelerator="Ctrl+O")
        file_menu.add_command(label="저장", command=self.save_file, accelerator="Ctrl+S")
        file_menu.add_command(label="다른 이름으로 저장", command=self.save_as_file)
        file_menu.add_separator()
        # 최근 문서 서브메뉴
        self.recent_menu = tk.Menu(file_menu, tearoff=0)
        file_menu.add_cascade(label="최근 문서", menu=self.recent_menu)
        self._rebuild_recent_menu()
        file_menu.add_separator()
        # 자동 저장 서브메뉴
        autosave_menu = tk.Menu(file_menu, tearoff=0)
        file_menu.add_cascade(label="자동 저장", menu=autosave_menu)
        self.autosave_var = tk.BooleanVar(value=self.autosave_enabled)
        autosave_menu.add_checkbutton(label="사용", variable=self.autosave_var, command=self._toggle_autosave)
        autosave_menu.add_command(label="주기 설정...", command=self._set_autosave_interval)
        file_menu.add_separator()
        file_menu.add_command(label="페이지 설정", command=self.page_setup)
        file_menu.add_command(label="인쇄 미리보기", command=self.print_preview)
        file_menu.add_command(label="인쇄", command=self.print_document, accelerator="Ctrl+P")
        file_menu.add_separator()
        file_menu.add_command(label="종료", command=self.root.quit)
        
        # 편집 메뉴
        edit_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="편집", menu=edit_menu)
        edit_menu.add_command(label="실행 취소", command=self.undo, accelerator="Ctrl+Z")
        edit_menu.add_command(label="다시 실행", command=self.redo, accelerator="Ctrl+Y")
        edit_menu.add_separator()
        edit_menu.add_command(label="잘라내기", command=self.cut, accelerator="Ctrl+X")
        edit_menu.add_command(label="복사", command=self.copy, accelerator="Ctrl+C")
        edit_menu.add_command(label="붙여넣기", command=self.paste, accelerator="Ctrl+V")
        edit_menu.add_separator()
        edit_menu.add_command(label="모두 선택", command=self.select_all, accelerator="Ctrl+A")
        edit_menu.add_separator()
        edit_menu.add_command(label="찾기", command=self.find_replace, accelerator="Ctrl+F")
        edit_menu.add_command(label="바꾸기", command=self.find_replace, accelerator="Ctrl+H")
        
        # 서식 메뉴
        format_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="서식", menu=format_menu)
        format_menu.add_command(label="글꼴", command=self.change_font)
        format_menu.add_command(label="글자 색", command=self.change_text_color)
        format_menu.add_separator()
        format_menu.add_command(label="굵게", command=self.bold_text, accelerator="Ctrl+B")
        format_menu.add_command(label="기울임", command=self.italic_text, accelerator="Ctrl+I")
        format_menu.add_command(label="밑줄", command=self.underline_text, accelerator="Ctrl+U")
        format_menu.add_separator()
        format_menu.add_command(label="단락", command=self.format_paragraph)
        format_menu.add_command(label="들여쓰기", command=self.indent_paragraph)
        format_menu.add_command(label="내어쓰기", command=self.outdent_paragraph)
        format_menu.add_separator()
        format_menu.add_command(label="글머리표 토글", command=self.toggle_bullets)
        format_menu.add_command(label="번호 매기기 토글", command=self.toggle_numbering)
        format_menu.add_separator()
        format_menu.add_command(label="왼쪽 정렬", command=lambda: self.align_text("left"))
        format_menu.add_command(label="가운데 정렬", command=lambda: self.align_text("center"))
        format_menu.add_command(label="오른쪽 정렬", command=lambda: self.align_text("right"))
        format_menu.add_command(label="양쪽 정렬", command=lambda: self.align_text("justify"))
        
        # 삽입 메뉴
        insert_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="삽입", menu=insert_menu)
        insert_menu.add_command(label="그림", command=self.insert_image)
        insert_menu.add_command(label="하이퍼링크", command=self.insert_hyperlink)
        insert_menu.add_separator()
        insert_menu.add_command(label="날짜/시간", command=self.insert_datetime)
        insert_menu.add_command(label="페이지 번호", command=self.insert_page_number)
        insert_menu.add_separator()
        insert_menu.add_command(label="머리말/꼬리말 편집", command=self.edit_header_footer)
        
        # 보기 메뉴
        view_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="보기", menu=view_menu)
        view_menu.add_command(label="줄 번호", command=self.toggle_line_numbers)
        view_menu.add_command(label="줄간격", command=self.change_line_spacing)
        view_menu.add_command(label="눈금자", command=self.toggle_ruler)
        
        # 도구 메뉴
        tools_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="도구", menu=tools_menu)
        tools_menu.add_command(label="단어 수", command=self.show_word_count, accelerator="F5")
        tools_menu.add_command(label="맞춤법 검사", command=self.spell_check)
        
        # 도움말 메뉴
        help_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="도움말", menu=help_menu)
        help_menu.add_command(label="단축키", command=self.show_shortcuts, accelerator="F1")
        help_menu.add_command(label="프로그램 정보", command=self.show_about)
        
    def _add_recent_file(self, path: str):
        """최근 문서 목록 갱신"""
        try:
            norm = os.path.abspath(path)
        except Exception:
            norm = path
        # 중복 제거 후 맨 앞으로
        self.recent_files = [p for p in self.recent_files if p != norm]
        self.recent_files.insert(0, norm)
        # 최대 10개 유지
        if len(self.recent_files) > 10:
            self.recent_files = self.recent_files[:10]
        self._rebuild_recent_menu()

    def _rebuild_recent_menu(self):
        """최근 문서 서브메뉴 재구성"""
        try:
            self.recent_menu.delete(0, tk.END)
        except Exception:
            return
        if not self.recent_files:
            self.recent_menu.add_command(label="(없음)", state=tk.DISABLED)
            return
        for idx, path in enumerate(self.recent_files, start=1):
            display = f"{idx}. {os.path.basename(path)}"
            self.recent_menu.add_command(
                label=display,
                command=lambda p=path: self._open_recent(p)
            )
        self.recent_menu.add_separator()
        self.recent_menu.add_command(label="목록 지우기", command=self._clear_recent_files)

    def _open_recent(self, path: str):
        """최근 문서 열기 동작"""
        if not os.path.exists(path):
            messagebox.showwarning("최근 문서", "파일을 찾을 수 없습니다. 목록에서 제거합니다.")
            self.recent_files = [p for p in self.recent_files if p != path]
            self._rebuild_recent_menu()
            return
        try:
            with open(path, 'r', encoding='utf-8') as f:
                content = f.read()
            self.text_widget.delete('1.0', tk.END)
            self.text_widget.insert('1.0', content)
            self.current_file = path
            self.is_dirty = False
            self.last_saved_text = content
            self._update_window_title()
            self._add_recent_file(path)
        except Exception as e:
            messagebox.showerror("오류", f"파일을 여는 중 오류가 발생했습니다.\n\n{str(e)}")

    def _clear_recent_files(self):
        self.recent_files = []
        self._rebuild_recent_menu()

    def create_toolbar(self):
        toolbar = ttk.Frame(self.root, style='Toolbar.TFrame', padding=(20, 8, 20, 6))
        toolbar.pack(fill=tk.X)
        
        def load_icon(name: str, size=(18,18)):
            if name in self.icons:
                return self.icons[name]
            try:
                from PIL import Image, ImageTk
                base_dir = os.path.dirname(os.path.abspath(__file__))
                path = os.path.join(base_dir, 'icons', f'{name}.png')
                if not os.path.exists(path):
                    return None
                img = Image.open(path).convert('RGBA')
                img = img.resize(size, Image.Resampling.LANCZOS)
                photo = ImageTk.PhotoImage(img)
                self.icons[name] = photo
                return photo
            except:
                return None
        
        def add_separator():
            ttk.Separator(toolbar, orient=tk.VERTICAL, style='Toolbar.TSeparator').pack(side=tk.LEFT, fill=tk.Y, padx=6)
        
        def toolbar_button(icon_name, fallback_text, command):
            icon = load_icon(icon_name)
            return ttk.Button(toolbar,
                              image=icon,
                              text=("" if icon else fallback_text),
                              command=command,
                              style='Toolbar.TButton')
        
        # 파일 관련 버튼
        toolbar_button('new', "새 문서", self.new_document).pack(side=tk.LEFT, padx=2)
        toolbar_button('open', "열기", self.open_file).pack(side=tk.LEFT, padx=2)
        toolbar_button('save', "저장", self.save_file).pack(side=tk.LEFT, padx=2)
        
        add_separator()
        
        # 편집 관련 버튼
        toolbar_button('undo', "실행 취소", self.undo).pack(side=tk.LEFT, padx=2)
        toolbar_button('redo', "다시 실행", self.redo).pack(side=tk.LEFT, padx=2)
        
        add_separator()
        
        # 글자 서식 버튼
        toolbar_button('bold', "굵게", self.bold_text).pack(side=tk.LEFT, padx=2)
        toolbar_button('italic', "기울임", self.italic_text).pack(side=tk.LEFT, padx=2)
        toolbar_button('underline', "밑줄", self.underline_text).pack(side=tk.LEFT, padx=2)
        
        add_separator()
        
        # 정렬 버튼
        toolbar_button('align-left', "왼쪽", lambda: self.align_text("left")).pack(side=tk.LEFT, padx=2)
        toolbar_button('align-center', "가운데", lambda: self.align_text("center")).pack(side=tk.LEFT, padx=2)
        toolbar_button('align-right', "오른쪽", lambda: self.align_text("right")).pack(side=tk.LEFT, padx=2)
        
        add_separator()
        
        # 폰트 크기 콤보박스
        ttk.Label(toolbar, text="글꼴 크기", style='Toolbar.TLabel').pack(side=tk.LEFT, padx=(0, 6))
        self.font_size_var = tk.StringVar(value="12")
        font_size_combo = ttk.Combobox(
            toolbar,
            textvariable=self.font_size_var,
            width=5,
            values=["8","9","10","11","12","14","16","18","20","24","28","32","36","48"],
            style='Toolbar.TCombobox',
            state="readonly"
        )
        font_size_combo.pack(side=tk.LEFT, padx=(0, 8))
        font_size_combo.bind('<<ComboboxSelected>>', self._on_font_size_change)
        
    def create_status_bar(self):
        self.status_bar = ttk.Frame(self.root, style='Status.TFrame', padding=(18, 4))
        self.status_bar.pack(side=tk.BOTTOM, fill=tk.X)
        
        # 왼쪽 상태 정보
        self.status_left = ttk.Label(self.status_bar, text="준비", anchor=tk.W, style='StatusLeft.TLabel')
        self.status_left.pack(side=tk.LEFT, fill=tk.X, expand=True)
        
        # 오른쪽 문서 정보
        self.status_right = ttk.Label(self.status_bar, text="페이지 1 | 줄 1, 열 1 | 단어 0", anchor=tk.E, style='StatusRight.TLabel')
        self.status_right.pack(side=tk.RIGHT)
        
    # ---------- 파일 관련 ----------
    def new_document(self):
        if not self._confirm_discard_or_save():
            return
        self.text_widget.delete('1.0', tk.END)
        self.current_file = None
        self.is_dirty = False
        self.last_saved_text = ""
        self._update_window_title()
        
    def open_file(self):
        file_path = filedialog.askopenfilename(filetypes=[
            ("텍스트 파일", "*.txt"),
            ("한글 문서(HWP 형식, 텍스트)", "*.hwp;*.hwptxt"),
            ("모든 파일", "*.*")
        ])
        if file_path:
            with open(file_path, 'r', encoding='utf-8') as f:
                content = f.read()
            self.text_widget.delete('1.0', tk.END)
            self.text_widget.insert('1.0', content)
            self.current_file = file_path
            self.is_dirty = False
            self.last_saved_text = content
            self._update_window_title()
            self._add_recent_file(file_path)
            
    def save_file(self):
        if self.current_file:
            content = self.text_widget.get('1.0', tk.END)
            with open(self.current_file, 'w', encoding='utf-8') as f:
                f.write(content)
            self.is_dirty = False
            self.last_saved_text = content
            self._update_window_title()
            self._add_recent_file(self.current_file)
        else:
            self.save_as_file()
            
    def save_as_file(self):
        file_path = filedialog.asksaveasfilename(
            defaultextension=".txt",
            filetypes=[
                ("텍스트 파일", "*.txt"),
                ("한글 문서(HWP 형식, 텍스트)", "*.hwp;*.hwptxt"),
                ("모든 파일", "*.*")
            ]
        )
        if file_path:
            content = self.text_widget.get('1.0', tk.END)
            with open(file_path, 'w', encoding='utf-8') as f:
                f.write(content)
            self.current_file = file_path
            self.is_dirty = False
            self.last_saved_text = content
            self._update_window_title()
            self._add_recent_file(file_path)
            
    def print_document(self):
        """인쇄 기능"""
        text_content = self.text_widget.get('1.0', tk.END).rstrip('\n')
        if not text_content.strip():
            messagebox.showwarning("인쇄", "인쇄할 내용이 없습니다.")
            return
        
        # 전체 페이지 수 계산 (A4 기준, 폰트 크기와 줄 간격 고려)
        lines = text_content.split('\n')
        lines_per_page = max(40, int(50 / self.line_spacing))  # 줄 간격 고려
        total_pages = max(1, (len(lines) + lines_per_page - 1) // lines_per_page)
        
        # 인쇄 옵션 다이얼로그 (한글 스타일)
        print_dlg = tk.Toplevel(self.root)
        print_dlg.title("인쇄")
        print_dlg.transient(self.root)
        print_dlg.grab_set()
        print_dlg.geometry("550x650")
        print_dlg.resizable(False, False)
        
        # 프린터 목록 가져오기
        printers_list = []
        default_printer_name = ""
        try:
            system = platform.system()
            if system == "Windows":
                try:
                    import win32print
                    default_printer_name = win32print.GetDefaultPrinter()
                    # 사용 가능한 모든 프린터 목록 가져오기
                    printers = win32print.EnumPrinters(win32print.PRINTER_ENUM_LOCAL | win32print.PRINTER_ENUM_CONNECTIONS)
                    printers_list = [printer[2] for printer in printers]
                    if default_printer_name not in printers_list:
                        printers_list.insert(0, default_printer_name)
                except ImportError:
                    printers_list = ["기본 프린터"]
                    default_printer_name = "기본 프린터"
                except Exception:
                    printers_list = [default_printer_name if default_printer_name else "기본 프린터"]
            elif system == "Darwin":  # macOS
                try:
                    result = subprocess.run(["lpstat", "-p"], capture_output=True, text=True)
                    if result.returncode == 0:
                        printers_list = [line.split()[1] for line in result.stdout.split('\n') if line.startswith('printer')]
                    if not printers_list:
                        printers_list = ["기본 프린터"]
                    default_printer_name = printers_list[0] if printers_list else "기본 프린터"
                except:
                    printers_list = ["기본 프린터"]
                    default_printer_name = "기본 프린터"
            else:  # Linux
                try:
                    result = subprocess.run(["lpstat", "-p"], capture_output=True, text=True)
                    if result.returncode == 0:
                        printers_list = [line.split()[1] for line in result.stdout.split('\n') if line.startswith('printer')]
                    if not printers_list:
                        printers_list = ["기본 프린터"]
                    default_printer_name = printers_list[0] if printers_list else "기본 프린터"
                except:
                    printers_list = ["기본 프린터"]
                    default_printer_name = "기본 프린터"
        except:
            printers_list = ["기본 프린터"]
            default_printer_name = "기본 프린터"
        
        if not printers_list:
            printers_list = ["기본 프린터"]
        if not default_printer_name:
            default_printer_name = printers_list[0]
        
        # 메인 프레임 (좌우 레이아웃)
        main_content = ttk.Frame(print_dlg)
        main_content.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # 왼쪽 프레임 (프린터 및 기본 설정)
        left_frame = ttk.Frame(main_content)
        left_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 5))
        
        # 오른쪽 프레임 (인쇄 범위 및 옵션)
        right_frame = ttk.Frame(main_content)
        right_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True, padx=(5, 0))
        
        # 프린터 선택
        printer_frame = ttk.LabelFrame(left_frame, text="프린터")
        printer_frame.pack(fill=tk.X, pady=(0, 10))
        
        printer_info_frame = ttk.Frame(printer_frame)
        printer_info_frame.pack(fill=tk.X, padx=5, pady=5)
        
        ttk.Label(printer_info_frame, text="이름:").pack(side=tk.LEFT, padx=2)
        selected_printer = tk.StringVar(value=default_printer_name)
        printer_combo = ttk.Combobox(printer_info_frame, textvariable=selected_printer, 
                                    values=printers_list, state="readonly", width=30)
        printer_combo.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=2)
        
        def show_printer_properties():
            """프린터 속성 대화상자"""
            printer_name = selected_printer.get()
            props_dlg = tk.Toplevel(print_dlg)
            props_dlg.title(f"프린터 속성 - {printer_name}")
            props_dlg.transient(print_dlg)
            props_dlg.grab_set()
            props_dlg.geometry("400x300")
            
            ttk.Label(props_dlg, text=f"프린터: {printer_name}", font=("맑은 고딕", 10, "bold")).pack(pady=10)
            
            info_text = tk.Text(props_dlg, height=10, wrap=tk.WORD, font=("맑은 고딕", 9))
            info_text.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
            
            info_text.insert('1.0', f"프린터 이름: {printer_name}\n")
            info_text.insert(tk.END, f"상태: 준비\n")
            info_text.insert(tk.END, f"위치: 로컬 또는 네트워크\n")
            info_text.insert(tk.END, f"기본 프린터: {'예' if printer_name == default_printer_name else '아니오'}\n\n")
            info_text.insert(tk.END, "※ 프린터 상세 속성은 Windows 설정에서 확인하실 수 있습니다.")
            info_text.config(state=tk.DISABLED)
            
            ttk.Button(props_dlg, text="확인", command=props_dlg.destroy).pack(pady=10)
        
        properties_btn = ttk.Button(printer_info_frame, text="속성", command=show_printer_properties, width=8)
        properties_btn.pack(side=tk.LEFT, padx=2)
        
        # 프린터 상태 정보
        status_frame = ttk.Frame(printer_frame)
        status_frame.pack(fill=tk.X, padx=5, pady=5)
        
        ttk.Label(status_frame, text="상태:").pack(side=tk.LEFT, padx=2)
        status_label = ttk.Label(status_frame, text="준비", foreground="green")
        status_label.pack(side=tk.LEFT, padx=2)
        
        ttk.Label(status_frame, text="| 위치:").pack(side=tk.LEFT, padx=(10, 2))
        location_label = ttk.Label(status_frame, text="로컬")
        location_label.pack(side=tk.LEFT, padx=2)
        
        # 페이지 범위 (오른쪽 프레임으로 이동)
        range_frame = ttk.LabelFrame(right_frame, text="인쇄 범위")
        range_frame.pack(fill=tk.X, pady=(0, 10))
        
        range_var = tk.StringVar(value="all")
        ttk.Radiobutton(range_frame, text="전체", variable=range_var, value="all", 
                       command=lambda: self._toggle_page_range(range_var.get(), page_from_entry, page_to_entry)).pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(range_frame, text="현재 페이지", variable=range_var, value="current",
                       command=lambda: self._toggle_page_range(range_var.get(), page_from_entry, page_to_entry)).pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(range_frame, text="선택 영역", variable=range_var, value="selection",
                       command=lambda: self._toggle_page_range(range_var.get(), page_from_entry, page_to_entry)).pack(anchor=tk.W, padx=5)
        
        # 페이지 범위 지정
        page_range_frame = ttk.Frame(range_frame)
        page_range_frame.pack(fill=tk.X, padx=5, pady=5)
        
        ttk.Radiobutton(page_range_frame, text="페이지 범위:", variable=range_var, value="range",
                       command=lambda: self._toggle_page_range(range_var.get(), page_from_entry, page_to_entry)).pack(side=tk.LEFT, padx=5)
        
        page_from_var = tk.StringVar(value="1")
        page_from_entry = ttk.Entry(page_range_frame, textvariable=page_from_var, width=5)
        page_from_entry.pack(side=tk.LEFT, padx=2)
        page_from_entry.config(state=tk.DISABLED)
        
        ttk.Label(page_range_frame, text="~").pack(side=tk.LEFT, padx=2)
        
        page_to_var = tk.StringVar(value=str(total_pages))
        page_to_entry = ttk.Entry(page_range_frame, textvariable=page_to_var, width=5)
        page_to_entry.pack(side=tk.LEFT, padx=2)
        page_to_entry.config(state=tk.DISABLED)
        
        ttk.Label(page_range_frame, text=f"(총 {total_pages}페이지)").pack(side=tk.LEFT, padx=5)
        
        # 복사 수 (오른쪽 프레임으로 이동)
        copies_frame = ttk.LabelFrame(right_frame, text="복사")
        copies_frame.pack(fill=tk.X, pady=(0, 10))
        
        copies_var = tk.StringVar(value="1")
        copies_spin = ttk.Spinbox(copies_frame, from_=1, to=99, textvariable=copies_var, width=10)
        copies_spin.pack(side=tk.LEFT, padx=5, pady=5)
        ttk.Label(copies_frame, text="부").pack(side=tk.LEFT, padx=5)
        
        collate_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(copies_frame, text="모아찍기", variable=collate_var).pack(side=tk.LEFT, padx=20)
        
        # 인쇄 옵션 (왼쪽 프레임으로 이동)
        options_frame = ttk.LabelFrame(left_frame, text="인쇄 옵션")
        options_frame.pack(fill=tk.X, pady=(0, 10))
        
        print_headers_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(options_frame, text="머리말/꼬리말 인쇄", variable=print_headers_var).pack(anchor=tk.W, padx=5, pady=2)
        
        print_background_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(options_frame, text="배경색 및 이미지 인쇄", variable=print_background_var).pack(anchor=tk.W, padx=5, pady=2)
        
        # 방향 (왼쪽 프레임으로 이동)
        orientation_frame = ttk.LabelFrame(left_frame, text="방향")
        orientation_frame.pack(fill=tk.X)
        
        orient_var = tk.StringVar(value="세로")
        ttk.Radiobutton(orientation_frame, text="세로", variable=orient_var, value="세로").pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(orientation_frame, text="가로", variable=orient_var, value="가로").pack(anchor=tk.W, padx=5)
        
        # 인쇄할 내용 결정 및 인쇄 실행
        def do_print():
            try:
                copies = int(copies_var.get())
                if copies < 1 or copies > 99:
                    messagebox.showerror("오류", "복사 수는 1~99 사이의 숫자여야 합니다.")
                    return
            except ValueError:
                messagebox.showerror("오류", "올바른 복사 수를 입력해주세요.")
                return
            
            content_to_print = ""
            pages_to_print = []
            
            if range_var.get() == "selection":
                try:
                    start = self.text_widget.index(tk.SEL_FIRST)
                    end = self.text_widget.index(tk.SEL_LAST)
                    content_to_print = self.text_widget.get(start, end)
                except tk.TclError:
                    messagebox.showwarning("인쇄", "인쇄할 텍스트를 선택해주세요.")
                    return
            elif range_var.get() == "current":
                # 현재 페이지 계산
                cursor_pos = self.text_widget.index(tk.INSERT)
                current_line = int(cursor_pos.split('.')[0])
                current_page = max(1, (current_line + lines_per_page - 1) // lines_per_page)
                start_line = (current_page - 1) * lines_per_page
                end_line = min(current_page * lines_per_page, len(lines))
                content_to_print = '\n'.join(lines[start_line:end_line])
                pages_to_print = [current_page]
            elif range_var.get() == "range":
                try:
                    from_page = int(page_from_var.get())
                    to_page = int(page_to_var.get())
                    if from_page < 1 or to_page > total_pages or from_page > to_page:
                        messagebox.showerror("오류", f"페이지 범위가 올바르지 않습니다. (1-{total_pages})")
                        return
                    
                    # 선택된 페이지들 추출
                    start_line = (from_page - 1) * lines_per_page
                    end_line = min(to_page * lines_per_page, len(lines))
                    content_to_print = '\n'.join(lines[start_line:end_line])
                    pages_to_print = list(range(from_page, to_page + 1))
                except ValueError:
                    messagebox.showerror("오류", "올바른 페이지 번호를 입력해주세요.")
                    return
            else:  # "all"
                content_to_print = text_content
                pages_to_print = list(range(1, total_pages + 1))
            
            if not content_to_print.strip():
                messagebox.showwarning("인쇄", "인쇄할 내용이 없습니다.")
                return
            
            # 머리말/꼬리말 추가 (토큰 지원)
            if print_headers_var.get():
                filename = os.path.basename(self.current_file) if self.current_file else '새 문서'
                now_str = datetime.now().strftime('%Y-%m-%d %H:%M:%S')
                first_page = pages_to_print[0] if pages_to_print else 1
                last_page = pages_to_print[-1] if pages_to_print else total_pages
                header_tpl = self.header_text or "문서: {filename} | 인쇄일: {datetime}\n" + "-" * 50
                footer_tpl = self.footer_text or "-" * 50 + "\n페이지 {page} / {total}"
                header = header_tpl.format(filename=filename, datetime=now_str, page=first_page, total=total_pages)
                footer = footer_tpl.format(filename=filename, datetime=now_str, page=(f"{first_page}-{last_page}" if last_page != first_page else first_page), total=total_pages)
                content_to_print = header + "\n" + content_to_print + "\n" + footer
            
            # 복사 수만큼 반복 인쇄
            try:
                with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', suffix='.txt', delete=False) as f:
                    if collate_var.get() and copies > 1 and pages_to_print:
                        # 모아찍기: 각 페이지를 복사 수만큼 반복
                        for copy_num in range(copies):
                            f.write(f"\n=== 복사본 {copy_num + 1} ===\n")
                            f.write(content_to_print)
                            if copy_num < copies - 1:
                                f.write("\n\n")
                    else:
                        # 일반 인쇄: 전체를 복사 수만큼 반복
                        for copy_num in range(copies):
                            f.write(content_to_print)
                            if copy_num < copies - 1:
                                f.write("\n\n" + "=" * 50 + "\n\n")
                    temp_path = f.name
                
                # 선택된 프린터 이름 가져오기
                selected_printer_name = selected_printer.get()
                
                # 운영체제에 따라 인쇄
                system = platform.system()
                if system == "Windows":
                    # Windows: 선택된 프린터로 인쇄
                    try:
                        # 방법 1: os.startfile을 사용한 직접 인쇄 (기본 프린터)
                        if selected_printer_name == default_printer_name:
                            os.startfile(temp_path, "print")
                            messagebox.showinfo("인쇄", f"인쇄 작업이 시작되었습니다.\n프린터: {selected_printer_name}\n복사 수: {copies}부\n\nWindows 인쇄 대화상자에서 설정을 확인하고 인쇄해주세요.")
                        else:
                            # 특정 프린터로 인쇄 (PowerShell 사용)
                            try:
                                import win32print
                                import win32api
                                # win32api를 사용한 인쇄
                                win32api.ShellExecute(0, "print", temp_path, f'/d:"{selected_printer_name}"', ".", 0)
                                messagebox.showinfo("인쇄", f"인쇄 작업이 시작되었습니다.\n프린터: {selected_printer_name}\n복사 수: {copies}부")
                            except ImportError:
                                # PowerShell을 통한 인쇄
                                ps_command = f'Get-Content "{temp_path}" | Out-Printer -Name "{selected_printer_name}"'
                                subprocess.run(['powershell.exe', '-Command', ps_command], check=True)
                                messagebox.showinfo("인쇄", f"인쇄 작업이 시작되었습니다.\n프린터: {selected_printer_name}\n복사 수: {copies}부")
                    except Exception as e:
                        # 방법 2: 메모장을 통한 인쇄 (대체)
                        try:
                            subprocess.Popen(['notepad.exe', '/p', temp_path])
                            messagebox.showinfo("인쇄", f"인쇄 대화상자가 열렸습니다.\n프린터: {selected_printer_name}\n복사 수: {copies}부\n\n메모장에서 프린터를 선택하고 인쇄를 진행해주세요.")
                        except Exception as e2:
                            # 방법 3: 직접 프린터로 전송 (최후 수단)
                            try:
                                ps_command = f'Get-Content "{temp_path}" | Out-Printer'
                                if selected_printer_name != default_printer_name:
                                    ps_command = f'Get-Content "{temp_path}" | Out-Printer -Name "{selected_printer_name}"'
                                subprocess.run(['powershell.exe', '-Command', ps_command], check=True)
                                messagebox.showinfo("인쇄", f"인쇄 작업이 시작되었습니다.\n프린터: {selected_printer_name}\n복사 수: {copies}부")
                            except Exception as e3:
                                messagebox.showerror("오류", f"인쇄에 실패했습니다.\n프린터: {selected_printer_name}\n\n오류: {str(e3)}\n\n임시 파일 위치:\n{temp_path}\n\n이 파일을 직접 프린터로 인쇄해주세요.")
                elif system == "Darwin":  # macOS
                    printer_flag = ["-P", selected_printer_name] if selected_printer_name != default_printer_name else []
                    if copies > 1:
                        for _ in range(copies):
                            subprocess.run(["lpr"] + printer_flag + [temp_path], check=True)
                    else:
                        subprocess.run(["lpr"] + printer_flag + [temp_path], check=True)
                    messagebox.showinfo("인쇄", f"인쇄 작업이 시작되었습니다.\n프린터: {selected_printer_name}\n복사 수: {copies}부")
                else:  # Linux
                    printer_flag = ["-d", selected_printer_name] if selected_printer_name != default_printer_name else []
                    if copies > 1:
                        for _ in range(copies):
                            subprocess.run(["lp"] + printer_flag + [temp_path], check=True)
                    else:
                        subprocess.run(["lp"] + printer_flag + [temp_path], check=True)
                    messagebox.showinfo("인쇄", f"인쇄 작업이 시작되었습니다.\n프린터: {selected_printer_name}\n복사 수: {copies}부")
                
                print_dlg.destroy()
                
                # 임시 파일은 운영체제가 자동으로 삭제하도록 (Windows의 경우)
                if system != "Windows":
                    import time
                    time.sleep(2)  # 인쇄 작업 완료 대기
                    try:
                        os.unlink(temp_path)
                    except:
                        pass
            except Exception as e:
                messagebox.showerror("오류", f"인쇄 중 오류가 발생했습니다:\n{str(e)}")
        
        def _toggle_page_range(range_type, from_entry, to_entry):
            """페이지 범위 입력 필드 활성/비활성"""
            if range_type == "range":
                from_entry.config(state=tk.NORMAL)
                to_entry.config(state=tk.NORMAL)
            else:
                from_entry.config(state=tk.DISABLED)
                to_entry.config(state=tk.DISABLED)
        
        self._toggle_page_range = _toggle_page_range
        
        # 버튼 프레임
        btn_frame = ttk.Frame(print_dlg)
        btn_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=10, pady=10)
        
        # 미리보기 버튼 (한글 스타일)
        def show_preview():
            print_dlg.withdraw()  # 인쇄 창 숨기기
            self.print_preview()
            print_dlg.deiconify()  # 다시 표시
        
        ttk.Button(btn_frame, text="미리보기", command=show_preview).pack(side=tk.LEFT, padx=2)
        
        # 오른쪽 정렬 버튼들
        right_buttons = ttk.Frame(btn_frame)
        right_buttons.pack(side=tk.RIGHT)
        
        ttk.Button(right_buttons, text="설정", command=show_printer_properties).pack(side=tk.LEFT, padx=2)
        ttk.Button(right_buttons, text="인쇄", command=do_print).pack(side=tk.LEFT, padx=2)
        ttk.Button(right_buttons, text="취소", command=print_dlg.destroy).pack(side=tk.LEFT, padx=2)
    
    def page_setup(self):
        """페이지 설정"""
        dlg = tk.Toplevel(self.root)
        dlg.title("페이지 설정")
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.geometry("400x300")
        
        # 여백 설정
        margin_frame = ttk.LabelFrame(dlg, text="여백 (mm)")
        margin_frame.pack(fill=tk.X, padx=10, pady=10)
        
        ttk.Label(margin_frame, text="위:").grid(row=0, column=0, padx=5, pady=5)
        top_var = tk.StringVar(value=str(self.page_margins["top"]))
        ttk.Entry(margin_frame, textvariable=top_var, width=10).grid(row=0, column=1, padx=5, pady=5)
        
        ttk.Label(margin_frame, text="아래:").grid(row=0, column=2, padx=5, pady=5)
        bottom_var = tk.StringVar(value=str(self.page_margins["bottom"]))
        ttk.Entry(margin_frame, textvariable=bottom_var, width=10).grid(row=0, column=3, padx=5, pady=5)
        
        ttk.Label(margin_frame, text="왼쪽:").grid(row=1, column=0, padx=5, pady=5)
        left_var = tk.StringVar(value=str(self.page_margins["left"]))
        ttk.Entry(margin_frame, textvariable=left_var, width=10).grid(row=1, column=1, padx=5, pady=5)
        
        ttk.Label(margin_frame, text="오른쪽:").grid(row=1, column=2, padx=5, pady=5)
        right_var = tk.StringVar(value=str(self.page_margins["right"]))
        ttk.Entry(margin_frame, textvariable=right_var, width=10).grid(row=1, column=3, padx=5, pady=5)
        
        # 용지 크기
        paper_frame = ttk.LabelFrame(dlg, text="용지 크기")
        paper_frame.pack(fill=tk.X, padx=10, pady=10)
        
        paper_var = tk.StringVar(value="A4")
        ttk.Radiobutton(paper_frame, text="A4 (210 × 297 mm)", variable=paper_var, value="A4").pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(paper_frame, text="A3 (297 × 420 mm)", variable=paper_var, value="A3").pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(paper_frame, text="Letter (216 × 279 mm)", variable=paper_var, value="Letter").pack(anchor=tk.W, padx=5)
        
        # 방향
        orient_frame = ttk.LabelFrame(dlg, text="방향")
        orient_frame.pack(fill=tk.X, padx=10, pady=10)
        
        orient_var = tk.StringVar(value="세로")
        ttk.Radiobutton(orient_frame, text="세로", variable=orient_var, value="세로").pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(orient_frame, text="가로", variable=orient_var, value="가로").pack(anchor=tk.W, padx=5)
        
        # 버튼
        btn_frame = ttk.Frame(dlg)
        btn_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=10, pady=10)
        
        def on_ok():
            try:
                self.page_margins["top"] = float(top_var.get())
                self.page_margins["bottom"] = float(bottom_var.get())
                self.page_margins["left"] = float(left_var.get())
                self.page_margins["right"] = float(right_var.get())
                
                # 용지 크기 설정
                if paper_var.get() == "A4":
                    self.page_size = {"width": 210, "height": 297}
                elif paper_var.get() == "A3":
                    self.page_size = {"width": 297, "height": 420}
                elif paper_var.get() == "Letter":
                    self.page_size = {"width": 216, "height": 279}
                
                # 방향 설정
                if orient_var.get() == "가로":
                    self.page_size["width"], self.page_size["height"] = self.page_size["height"], self.page_size["width"]
                
                messagebox.showinfo("페이지 설정", "페이지 설정이 저장되었습니다.")
                dlg.destroy()
            except ValueError:
                messagebox.showerror("오류", "올바른 숫자를 입력해주세요.")
        
        ttk.Button(btn_frame, text="확인", command=on_ok).pack(side=tk.RIGHT, padx=5)
        ttk.Button(btn_frame, text="취소", command=dlg.destroy).pack(side=tk.RIGHT)
    
    def print_preview(self):
        """인쇄 미리보기"""
        text_content = self.text_widget.get('1.0', tk.END)
        if not text_content.strip():
            messagebox.showwarning("인쇄 미리보기", "미리볼 내용이 없습니다.")
            return
        
        preview_window = tk.Toplevel(self.root)
        preview_window.title("인쇄 미리보기")
        preview_window.geometry("800x900")
        
        # 페이지 크기 계산 (A4 기준)
        # A4: 210mm x 297mm (72 DPI 기준 약 794 x 1123 픽셀)
        page_width = 794
        page_height = 1123
        margin = 50
        
        canvas_frame = ttk.Frame(preview_window)
        canvas_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        preview_canvas = tk.Canvas(canvas_frame, bg="gray", highlightthickness=1)
        scrollbar_preview = ttk.Scrollbar(canvas_frame, orient=tk.VERTICAL, command=preview_canvas.yview)
        preview_canvas.configure(yscrollcommand=scrollbar_preview.set)
        
        # 페이지 그리기
        lines = text_content.split('\n')
        y_position = margin
        current_page = 1
        
        def draw_page(page_num, start_y):
            # 페이지 배경 (흰색)
            x1 = margin
            y1 = start_y
            x2 = margin + page_width - 2 * margin
            y2 = start_y + page_height - 2 * margin
            preview_canvas.create_rectangle(x1, y1, x2, y2, fill="white", outline="black", width=2)
            
            # 페이지 번호
            preview_canvas.create_text(x2 - 30, y2 - 20, text=f"페이지 {page_num}", font=("맑은 고딕", 10))
            return y2 + margin
        
        # 텍스트를 페이지에 맞춰 배치
        line_height = 20
        page_y = margin
        page_y = draw_page(1, page_y)
        text_y = margin + 30
        
        # 머리말/꼬리말 텍스트 생성
        filename = os.path.basename(self.current_file) if self.current_file else '새 문서'
        now_str = datetime.now().strftime('%Y-%m-%d %H:%M:%S')
        header_tpl = self.header_text or "문서: {filename} | 인쇄일: {datetime}"
        footer_tpl = self.footer_text or "페이지 {page} / {total}"
        total_pages_est = 1  # 간단 미리보기에서는 1로 표기
        header_text = header_tpl.format(filename=filename, datetime=now_str, page=1, total=total_pages_est)
        footer_text = footer_tpl.format(filename=filename, datetime=now_str, page=1, total=total_pages_est)
        
        # 머리말/꼬리말 표시
        preview_canvas.create_text(margin + 20, margin + 10, text=header_text[:80], anchor=tk.NW, font=("맑은 고딕", 10), fill="#333333")
        preview_canvas.create_text(page_width - margin - 120, page_height - margin - 30, text=footer_text[:80], anchor=tk.NW, font=("맑은 고딕", 10), fill="#333333")
        
        for line in lines[:50]:  # 최대 50줄만 미리보기
            if text_y + line_height > page_y - margin - 20:
                current_page += 1
                page_y = draw_page(current_page, page_y)
                text_y = page_y - page_height + margin + 30
            
            # 텍스트 그리기 (간단한 버전)
            preview_canvas.create_text(margin + 20, text_y, text=line[:80], anchor=tk.W, font=("맑은 고딕", 11))
            text_y += line_height
        
        # 캔버스 스크롤 영역 설정
        preview_canvas.configure(scrollregion=preview_canvas.bbox("all"))
        preview_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar_preview.pack(side=tk.RIGHT, fill=tk.Y)
        
        # 버튼
        btn_frame = ttk.Frame(preview_window)
        btn_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=10, pady=10)
        ttk.Button(btn_frame, text="인쇄", command=lambda: (preview_window.destroy(), self.print_document())).pack(side=tk.RIGHT, padx=5)
        ttk.Button(btn_frame, text="닫기", command=preview_window.destroy).pack(side=tk.RIGHT)
    
    def find_replace(self):
        """찾기/바꾸기"""
        if self.find_replace_window and self.find_replace_window.winfo_exists():
            self.find_replace_window.lift()
            return
            
        self.find_replace_window = tk.Toplevel(self.root)
        self.find_replace_window.title("찾기 및 바꾸기")
        self.find_replace_window.transient(self.root)
        self.find_replace_window.grab_set()
        self.find_replace_window.geometry("400x200")
        
        # 찾기
        find_frame = ttk.Frame(self.find_replace_window)
        find_frame.pack(fill=tk.X, padx=10, pady=5)
        
        ttk.Label(find_frame, text="찾을 내용:").pack(anchor=tk.W)
        self.find_var = tk.StringVar(value=self.last_search_text)
        find_entry = ttk.Entry(find_frame, textvariable=self.find_var)
        find_entry.pack(fill=tk.X, pady=2)
        
        # 바꾸기
        replace_frame = ttk.Frame(self.find_replace_window)
        replace_frame.pack(fill=tk.X, padx=10, pady=5)
        
        ttk.Label(replace_frame, text="바꿀 내용:").pack(anchor=tk.W)
        self.replace_var = tk.StringVar(value=self.last_replace_text)
        replace_entry = ttk.Entry(replace_frame, textvariable=self.replace_var)
        replace_entry.pack(fill=tk.X, pady=2)
        
        # 옵션
        options_frame = ttk.Frame(self.find_replace_window)
        options_frame.pack(fill=tk.X, padx=10, pady=5)
        
        self.case_sensitive_var = tk.BooleanVar()
        ttk.Checkbutton(options_frame, text="대소문자 구분", variable=self.case_sensitive_var).pack(anchor=tk.W)
        
        self.whole_word_var = tk.BooleanVar()
        ttk.Checkbutton(options_frame, text="단어 단위로", variable=self.whole_word_var).pack(anchor=tk.W)
        
        # 버튼
        btn_frame = ttk.Frame(self.find_replace_window)
        btn_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=10, pady=10)
        
        ttk.Button(btn_frame, text="다음 찾기", command=self.find_next).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="바꾸기", command=self.replace_one).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="모두 바꾸기", command=self.replace_all).pack(side=tk.LEFT, padx=2)
        ttk.Button(btn_frame, text="닫기", command=self.find_replace_window.destroy).pack(side=tk.RIGHT, padx=2)
        
        find_entry.focus_set()
    
    def find_next(self):
        """다음 찾기 (Text.search 사용)"""
        search_text = self.find_var.get()
        if not search_text:
            return
        self.last_search_text = search_text

        # 시작 위치: 현재 선택의 끝 또는 커서 위치
        start_index = self.text_widget.index(tk.SEL_LAST) if self.text_widget.tag_ranges(tk.SEL) else self.text_widget.index(tk.INSERT)

        # 옵션 구성
        nocase = not self.case_sensitive_var.get()
        # whole word는 정규식 경계로 처리 (Text.search는 정규식 미지원이므로 대안)
        # 간단히 공백/구두점 경계 확인을 위해 앞/뒤 문자를 검사

        idx = self.text_widget.search(search_text, start_index, nocase=nocase, stopindex=tk.END)
        while idx:
            # 찾은 구간의 끝 인덱스 계산
            end_idx = f"{idx}+{len(search_text)}c"
            if self.whole_word_var.get():
                prev_char = self.text_widget.get(f"{idx}-1c", idx)
                next_char = self.text_widget.get(end_idx, f"{end_idx}+1c")
                is_left_boundary = (not prev_char) or (not prev_char.isalnum() and prev_char != '_')
                is_right_boundary = (not next_char) or (not next_char.isalnum() and next_char != '_')
                if not (is_left_boundary and is_right_boundary):
                    # 경계 아니면 다음 위치부터 재검색
                    idx = self.text_widget.search(search_text, end_idx, nocase=nocase, stopindex=tk.END)
                    continue
            # 선택 적용
            self.text_widget.tag_remove(tk.SEL, '1.0', tk.END)
            self.text_widget.tag_add(tk.SEL, idx, end_idx)
            self.text_widget.mark_set(tk.INSERT, end_idx)
            self.text_widget.see(idx)
            return

        messagebox.showinfo("찾기", "더 이상 찾을 수 없습니다.")
    
    def replace_one(self):
        """하나 바꾸기"""
        # 선택이 없으면 현재 위치에서 먼저 찾음
        if not self.text_widget.tag_ranges(tk.SEL):
            self.find_next()
            # 그래도 선택이 없으면 종료
            if not self.text_widget.tag_ranges(tk.SEL):
                return
        
        # 선택된 텍스트를 바꿀 내용으로 교체
        start_idx = self.text_widget.index(tk.SEL_FIRST)
        end_idx = self.text_widget.index(tk.SEL_LAST)
        self.text_widget.delete(start_idx, end_idx)
        self.text_widget.insert(start_idx, self.replace_var.get())
        
        # 커서를 치환된 텍스트 뒤로 이동하고 다음 찾기
        after_idx = f"{start_idx}+{len(self.replace_var.get())}c"
        self.text_widget.tag_remove(tk.SEL, '1.0', tk.END)
        self.text_widget.mark_set(tk.INSERT, after_idx)
        self.find_next()
    
    def replace_all(self):
        """모두 바꾸기"""
        search_text = self.find_var.get()
        replace_text = self.replace_var.get()
        
        if not search_text:
            return
            
        self.last_search_text = search_text
        self.last_replace_text = replace_text
        
        # 전체 텍스트 가져오기
        text_content = self.text_widget.get('1.0', tk.END)
        
        # 검색 옵션에 따른 정규식 패턴 생성
        if self.whole_word_var.get():
            pattern = r'\b' + re.escape(search_text) + r'\b'
        else:
            pattern = re.escape(search_text)
        
        flags = 0 if self.case_sensitive_var.get() else re.IGNORECASE
        
        # 바꾸기 실행
        new_text = re.sub(pattern, replace_text, text_content, flags=flags)
        
        # 텍스트 위젯 업데이트
        self.text_widget.delete('1.0', tk.END)
        self.text_widget.insert('1.0', new_text)
        
        # 바꾼 횟수 표시
        count = len(re.findall(pattern, text_content, flags=flags))
        messagebox.showinfo("바꾸기 완료", f"{count}개를 바꾸었습니다.")
        
    # ---------- 편집 ----------
    def undo(self):
        try:
            self.text_widget.edit_undo()
        except tk.TclError:
            pass

    def redo(self):
        try:
            self.text_widget.edit_redo()
        except tk.TclError:
            pass

    def cut(self):
        self.text_widget.event_generate("<<Cut>>")

    def copy(self):
        self.text_widget.event_generate("<<Copy>>")

    def paste(self):
        self.text_widget.event_generate("<<Paste>>")
    
    def select_all(self):
        """모두 선택"""
        self.text_widget.tag_add(tk.SEL, '1.0', tk.END)
        self.text_widget.mark_set(tk.INSERT, '1.0')
        self.text_widget.see(tk.INSERT)
    
    def delete_selection(self):
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
            self.text_widget.delete(start, end)
        except tk.TclError:
            pass

    # ---------- 우클릭 컨텍스트 메뉴 ----------
    def _init_context_menu(self):
        self.context_menu = tk.Menu(self.root, tearoff=0)
        self.context_menu.add_command(label="잘라내기", command=self.cut)
        self.context_menu.add_command(label="복사", command=self.copy)
        self.context_menu.add_command(label="붙여넣기", command=self.paste)
        self.context_menu.add_command(label="지우기", command=self.delete_selection)
        self.context_menu.add_separator()
        self.context_menu.add_command(label="모두 선택", command=self.select_all)

    def _show_context_menu(self, event):
        try:
            self.context_menu.tk_popup(event.x_root, event.y_root)
        finally:
            self.context_menu.grab_release()
        
    # ---------- 서식 ----------
    def bold_text(self):
        self._toggle_tag("bold", self.bold_font)

    def italic_text(self):
        self._toggle_tag("italic", self.italic_font)

    def underline_text(self):
        self._toggle_tag("underline", None, underline=True)
        
    def _toggle_tag(self, tag_name, font_obj=None, underline=False):
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
        except tk.TclError:
            return
        if font_obj:
            self.text_widget.tag_configure(tag_name, font=font_obj)
        if underline:
            self.text_widget.tag_configure(tag_name, underline=True)
        if tag_name in self.text_widget.tag_names(start):
            self.text_widget.tag_remove(tag_name, start, end)
        else:
            self.text_widget.tag_add(tag_name, start, end)
        
    def change_font(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("글꼴")
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.geometry("520x380")

        # 좌: 글꼴 검색/목록, 우: 크기, 하단: 미리보기/버튼
        left = ttk.Frame(dlg)
        right = ttk.Frame(dlg, width=120)
        bottom = ttk.Frame(dlg)
        left.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=8, pady=8)
        right.pack(side=tk.LEFT, fill=tk.Y, padx=(0,8), pady=8)
        bottom.pack(side=tk.BOTTOM, fill=tk.X, padx=8, pady=(0,8))

        # 글꼴 목록 준비
        try:
            families_all = sorted(set(font.families()))
        except Exception:
            families_all = [self.base_font.cget("family"), "굴림", "돋움", "바탕", "궁서", "Arial", "Times New Roman"]

        search_var = tk.StringVar()
        ttk.Label(left, text="검색:").pack(anchor=tk.W)
        search_entry = ttk.Entry(left, textvariable=search_var)
        search_entry.pack(fill=tk.X, pady=(0,6))

        family_var = tk.StringVar(value=self.base_font.cget("family"))
        family_list = tk.Listbox(left, height=12)
        family_scroll = ttk.Scrollbar(left, orient=tk.VERTICAL, command=family_list.yview)
        family_list.configure(yscrollcommand=family_scroll.set)
        family_list.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        family_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        def refresh_list():
            q = search_var.get().lower().strip()
            family_list.delete(0, tk.END)
            for fam in families_all:
                if q in fam.lower():
                    family_list.insert(tk.END, fam)
            # 현재 폰트 선택 이동
            current = self.base_font.cget("family")
            try:
                idx = list(family_list.get(0, tk.END)).index(current)
                family_list.selection_clear(0, tk.END)
                family_list.selection_set(idx)
                family_list.see(idx)
            except ValueError:
                pass

        refresh_list()
        search_entry.bind("<KeyRelease>", lambda e: refresh_list())

        # 크기 선택
        ttk.Label(right, text="크기").pack(anchor=tk.W)
        size_var = tk.StringVar(value=str(self.base_font.cget("size") or 12))
        size_values = ["8","9","10","11","12","14","16","18","20","24","28","32","36","48"]
        size_list = tk.Listbox(right, height=12)
        for s in size_values:
            size_list.insert(tk.END, s)
        size_list.pack(fill=tk.Y)
        # 현재 크기 선택
        try:
            idx = size_values.index(size_var.get())
            size_list.selection_set(idx)
            size_list.see(idx)
        except ValueError:
            pass

        # 미리보기
        preview_frame = ttk.LabelFrame(bottom, text="미리보기")
        preview_frame.pack(fill=tk.X)
        preview_label = ttk.Label(preview_frame, text="가나다 ABC abc 123 !@#", anchor=tk.CENTER)
        preview_label.pack(fill=tk.X, padx=8, pady=8)

        def update_preview_from_selection():
            # 선택값 읽기
            try:
                sel = family_list.curselection()
                fam = family_list.get(sel[0]) if sel else self.base_font.cget("family")
            except Exception:
                fam = self.base_font.cget("family")
            try:
                sel_s = size_list.curselection()
                sz = int(size_list.get(sel_s[0])) if sel_s else int(size_var.get())
            except Exception:
                sz = int(self.base_font.cget("size") or 12)
            try:
                prev_font = font.Font(family=fam, size=sz)
                preview_label.configure(font=prev_font)
            except Exception:
                pass

        family_list.bind("<<ListboxSelect>>", lambda e: update_preview_from_selection())
        size_list.bind("<<ListboxSelect>>", lambda e: update_preview_from_selection())
        update_preview_from_selection()

        # 버튼들
        btns = ttk.Frame(bottom)
        btns.pack(side=tk.RIGHT)
        def on_ok():
            try:
                fsel = family_list.curselection()
                fam = family_list.get(fsel[0]) if fsel else self.base_font.cget("family")
                ssel = size_list.curselection()
                sz = int(size_list.get(ssel[0])) if ssel else int(self.base_font.cget("size") or 12)
                self._apply_font(fam, sz)
            except Exception:
                pass
            dlg.destroy()
        ttk.Button(btns, text="확인", command=on_ok).pack(side=tk.LEFT, padx=4)
        ttk.Button(btns, text="취소", command=dlg.destroy).pack(side=tk.LEFT)
        search_entry.focus_set()

    def _apply_font(self, family: str, size: int):
        # 기본 폰트 갱신
        try:
            self.base_font.configure(family=family, size=size)
        except Exception:
            return
        # 파생 폰트 재구성
        try:
            base_props = self.base_font.actual()
            self.bold_font = font.Font(**base_props)
            self.bold_font.configure(weight="bold")
            self.italic_font = font.Font(**base_props)
            self.italic_font.configure(slant="italic")
            # 이미 존재하는 태그에 새 폰트 재적용
            self.text_widget.tag_configure("bold", font=self.bold_font)
            self.text_widget.tag_configure("italic", font=self.italic_font)
        except Exception:
            pass
        
    def change_text_color(self):
        color = colorchooser.askcolor()[1]
        if color:
            self.text_widget.tag_configure("color", foreground=color)
            try:
                start = self.text_widget.index(tk.SEL_FIRST)
                end = self.text_widget.index(tk.SEL_LAST)
                self.text_widget.tag_add("color", start, end)
            except tk.TclError:
                pass
            
    def format_paragraph(self):
        """단락 서식 설정"""
        dlg = tk.Toplevel(self.root)
        dlg.title("단락 서식")
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.geometry("400x350")
        
        # 정렬
        align_frame = ttk.LabelFrame(dlg, text="정렬")
        align_frame.pack(fill=tk.X, padx=10, pady=10)
        
        align_var = tk.StringVar(value="left")
        ttk.Radiobutton(align_frame, text="왼쪽", variable=align_var, value="left").pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(align_frame, text="가운데", variable=align_var, value="center").pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(align_frame, text="오른쪽", variable=align_var, value="right").pack(anchor=tk.W, padx=5)
        ttk.Radiobutton(align_frame, text="양쪽", variable=align_var, value="justify").pack(anchor=tk.W, padx=5)
        
        # 들여쓰기
        indent_frame = ttk.LabelFrame(dlg, text="들여쓰기")
        indent_frame.pack(fill=tk.X, padx=10, pady=10)
        
        ttk.Label(indent_frame, text="왼쪽:").grid(row=0, column=0, padx=5, pady=5)
        left_indent_var = tk.StringVar(value="0")
        ttk.Entry(indent_frame, textvariable=left_indent_var, width=10).grid(row=0, column=1, padx=5, pady=5)
        ttk.Label(indent_frame, text="cm").grid(row=0, column=2, padx=5, pady=5)
        
        ttk.Label(indent_frame, text="오른쪽:").grid(row=1, column=0, padx=5, pady=5)
        right_indent_var = tk.StringVar(value="0")
        ttk.Entry(indent_frame, textvariable=right_indent_var, width=10).grid(row=1, column=1, padx=5, pady=5)
        ttk.Label(indent_frame, text="cm").grid(row=1, column=2, padx=5, pady=5)
        
        ttk.Label(indent_frame, text="첫 줄:").grid(row=2, column=0, padx=5, pady=5)
        first_line_var = tk.StringVar(value="0")
        first_line_combo = ttk.Combobox(indent_frame, textvariable=first_line_var, width=8, 
                                       values=["0", "1", "2", "3", "4", "5"], state="readonly")
        first_line_combo.grid(row=2, column=1, padx=5, pady=5)
        ttk.Label(indent_frame, text="cm").grid(row=2, column=2, padx=5, pady=5)
        
        # 줄 간격
        spacing_frame = ttk.LabelFrame(dlg, text="줄 간격")
        spacing_frame.pack(fill=tk.X, padx=10, pady=10)
        
        spacing_var = tk.StringVar(value="1.0")
        spacing_values = ["1.0", "1.15", "1.5", "2.0", "2.5", "3.0"]
        spacing_combo = ttk.Combobox(spacing_frame, textvariable=spacing_var, width=10, 
                                    values=spacing_values, state="readonly")
        spacing_combo.pack(padx=5, pady=5)
        
        # 버튼
        btn_frame = ttk.Frame(dlg)
        btn_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=10, pady=10)
        
        def on_ok():
            try:
                # 정렬 적용
                alignment = align_var.get()
                try:
                    start = self.text_widget.index(tk.SEL_FIRST)
                    end = self.text_widget.index(tk.SEL_LAST)
                except tk.TclError:
                    # 선택 없으면 현재 줄
                    current_line = self.text_widget.index(tk.INSERT).split('.')[0]
                    start = f"{current_line}.0"
                    end = f"{current_line}.end"
                
                tag_name = f"align_{alignment}"
                self.text_widget.tag_configure(tag_name, justify=alignment)
                self.text_widget.tag_add(tag_name, start, end)
                
                # 들여쓰기 적용
                left_indent = float(left_indent_var.get()) * 37.8  # cm to pixels (대략적)
                right_indent = float(right_indent_var.get()) * 37.8
                first_line = float(first_line_var.get()) * 37.8
                
                # 들여쓰기는 탭과 공백으로 시뮬레이션
                start_line = int(start.split('.')[0])
                end_line = int(end.split('.')[0])
                
                for line_num in range(start_line, end_line + 1):
                    line_start = f"{line_num}.0"
                    current_text = self.text_widget.get(line_start, f"{line_num}.end")
                    
                    # 기존 들여쓰기 제거
                    if current_text.startswith('\t') or current_text.startswith(' '):
                        stripped = current_text.lstrip()
                        self.text_widget.delete(line_start, f"{line_num}.end")
                        # 새로운 들여쓰기 추가
                        indent_space = '\t' * max(0, int(left_indent / 37.8))
                        if line_num == start_line and first_line > 0:
                            indent_space += '\t' * max(0, int(first_line / 37.8))
                        self.text_widget.insert(line_start, indent_space + stripped)
                
                # 줄 간격 적용
                spacing = float(spacing_var.get())
                self.line_spacing = spacing
                self.text_widget.configure(spacing1=int(spacing * 2), spacing2=int(spacing * 2), spacing3=int(spacing * 2))
                
                messagebox.showinfo("단락 서식", "단락 서식이 적용되었습니다.")
                dlg.destroy()
            except ValueError:
                messagebox.showerror("오류", "올바른 숫자를 입력해주세요.")
        
        ttk.Button(btn_frame, text="확인", command=on_ok).pack(side=tk.RIGHT, padx=5)
        ttk.Button(btn_frame, text="취소", command=dlg.destroy).pack(side=tk.RIGHT)
        
    # ---------- 삽입 ----------
    def insert_image(self):
        file_path = filedialog.askopenfilename(filetypes=[("이미지","*.png;*.jpg;*.jpeg;*.bmp;*.gif")])
        if file_path:
            try:
                from PIL import Image, ImageTk
                image = Image.open(file_path)
                if image.width > 400:
                    ratio = 400 / image.width
                    image = image.resize((400, int(image.height*ratio)), Image.Resampling.LANCZOS)
                photo = ImageTk.PhotoImage(image)
                self.text_widget.image_create(tk.INSERT, image=photo)
                self.text_widget.insert(tk.INSERT, "\n")
                if not hasattr(self, 'images'):
                    self.images = []
                self.images.append(photo)
            except:
                messagebox.showerror("오류", "이미지를 삽입할 수 없습니다.")
                
    def insert_hyperlink(self):
        # 선택 영역을 표시 텍스트로 사용하고, URL만 입력 받는다
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
        except tk.TclError:
            messagebox.showinfo("하이퍼링크", "먼저 링크로 만들 텍스트를 드래그해 선택해 주세요.")
            return

        url = simpledialog.askstring("하이퍼링크", "URL:")
        if not url:
            return

        tag_name = f"link_{self.link_counter}"
        self.link_counter += 1
        self.link_tags[tag_name] = url

        # 선택 영역에 태그만 부여 (텍스트는 변경하지 않음)
        self.text_widget.tag_add(tag_name, start, end)
        self.text_widget.tag_configure(tag_name, foreground="#1a0dab", underline=True)
        # 클릭으로 열기
        self.text_widget.tag_bind(tag_name, "<Button-1>", lambda e, t=tag_name: self._on_link_click(t))
        
    def _on_link_click(self, tag_name):
        url = self.link_tags.get(tag_name)
        if url:
            webbrowser.open(url)
    
    # ---------- 새로운 서식 기능들 ----------
    def align_text(self, alignment):
        """텍스트 정렬"""
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
        except tk.TclError:
            # 선택된 텍스트가 없으면 현재 줄 전체 선택
            current_line = self.text_widget.index(tk.INSERT).split('.')[0]
            start = f"{current_line}.0"
            end = f"{current_line}.end"
        
        # 정렬 태그 설정
        tag_name = f"align_{alignment}"
        self.text_widget.tag_configure(tag_name, justify=alignment)
        self.text_widget.tag_add(tag_name, start, end)
        
    def indent_paragraph(self):
        """들여쓰기"""
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
        except tk.TclError:
            # 선택된 텍스트가 없으면 현재 줄만
            current_line = self.text_widget.index(tk.INSERT).split('.')[0]
            start = f"{current_line}.0"
            end = f"{current_line}.end"
        
        # 각 줄의 시작에 탭 추가
        start_line = int(start.split('.')[0])
        end_line = int(end.split('.')[0])
        
        for line_num in range(start_line, end_line + 1):
            line_start = f"{line_num}.0"
            self.text_widget.insert(line_start, "\t")
    
    def outdent_paragraph(self):
        """내어쓰기"""
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
        except tk.TclError:
            # 선택된 텍스트가 없으면 현재 줄만
            current_line = self.text_widget.index(tk.INSERT).split('.')[0]
            start = f"{current_line}.0"
            end = f"{current_line}.end"
        
        # 각 줄의 시작에서 탭 제거
        start_line = int(start.split('.')[0])
        end_line = int(end.split('.')[0])
        
        for line_num in range(start_line, end_line + 1):
            line_start = f"{line_num}.0"
            line_text = self.text_widget.get(line_start, f"{line_num}.1")
            if line_text == "\t":
                self.text_widget.delete(line_start, f"{line_num}.1")
    
    def toggle_bullets(self):
        """선택된 줄에 글머리표(• 또는 -) 토글"""
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
        except tk.TclError:
            current_line = self.text_widget.index(tk.INSERT).split('.')[0]
            start = f"{current_line}.0"
            end = f"{current_line}.end"
        start_line = int(start.split('.')[0])
        end_line = int(end.split('.')[0])
        
        # 이미 글머리표가 대부분 붙어 있으면 제거, 아니면 추가
        lines = []
        bullet_count = 0
        for line_num in range(start_line, end_line + 1):
            line_text = self.text_widget.get(f"{line_num}.0", f"{line_num}.end")
            lines.append(line_text)
            if line_text.lstrip().startswith("• ") or line_text.lstrip().startswith("- "):
                bullet_count += 1
        remove_mode = bullet_count >= max(1, (end_line - start_line + 1) // 2)
        
        for idx, line_num in enumerate(range(start_line, end_line + 1)):
            line_start = f"{line_num}.0"
            line_end = f"{line_num}.end"
            text = lines[idx]
            if remove_mode:
                stripped = text.lstrip()
                if stripped.startswith("• ") or stripped.startswith("- "):
                    # 선행 공백 포함 길이 계산
                    prefix_len = len(text) - len(stripped) + 2
                    self.text_widget.delete(line_start, f"{line_num}.{prefix_len}")
            else:
                # 현재 선행 공백 유지 후 "• " 추가
                leading = len(text) - len(text.lstrip(' \t'))
                insert_pos = f"{line_num}.0"
                self.text_widget.insert(insert_pos, " " * leading + "• ")
    
    def toggle_numbering(self):
        """선택된 줄에 1., 2., 3. 번호 토글"""
        try:
            start = self.text_widget.index(tk.SEL_FIRST)
            end = self.text_widget.index(tk.SEL_LAST)
        except tk.TclError:
            current_line = self.text_widget.index(tk.INSERT).split('.')[0]
            start = f"{current_line}.0"
            end = f"{current_line}.end"
        start_line = int(start.split('.')[0])
        end_line = int(end.split('.')[0])
        
        lines = []
        numbered_count = 0
        for line_num in range(start_line, end_line + 1):
            text = self.text_widget.get(f"{line_num}.0", f"{line_num}.end")
            lines.append(text)
            if re.match(r'^\s*\d+\.\s', text):
                numbered_count += 1
        remove_mode = numbered_count >= max(1, (end_line - start_line + 1) // 2)
        
        num = 1
        for idx, line_num in enumerate(range(start_line, end_line + 1)):
            line_start = f"{line_num}.0"
            text = lines[idx]
            if remove_mode:
                m = re.match(r'^(\s*)\d+\.\s', text)
                if m:
                    prefix_len = len(m.group(0))
                    self.text_widget.delete(line_start, f"{line_num}.{prefix_len}")
            else:
                leading_spaces = re.match(r'^(\s*)', text).group(1)
                prefix = f"{leading_spaces}{num}. "
                self.text_widget.insert(line_start, prefix)
                num += 1
    
    def change_line_spacing(self):
        """줄간격 변경"""
        spacing = simpledialog.askfloat("줄간격", "줄간격을 입력하세요 (1.0-3.0):", 
                                      initialvalue=self.line_spacing, minvalue=1.0, maxvalue=3.0)
        if spacing:
            self.line_spacing = spacing
            # 줄간격 적용 (간단한 구현)
            self.text_widget.configure(spacing1=int(spacing * 2), spacing2=int(spacing * 2), spacing3=int(spacing * 2))
    
    def insert_datetime(self):
        """날짜/시간 삽입"""
        now = datetime.now()
        datetime_str = now.strftime("%Y년 %m월 %d일 %H:%M")
        self.text_widget.insert(tk.INSERT, datetime_str)
    
    def insert_page_number(self):
        """페이지 번호 삽입"""
        # 현재 커서 위치의 줄 번호로 페이지 근사 계산
        cursor_pos = self.text_widget.index(tk.INSERT)
        line_num = int(cursor_pos.split('.')[0])
        
        # A4 기준으로 한 페이지당 약 50줄 (폰트 크기와 줄 간격에 따라 조정)
        estimated_page = max(1, (line_num // 50) + 1)
        
        # 페이지 번호 삽입 (필드로 삽입하여 나중에 업데이트 가능하도록)
        page_tag = f"page_num_{estimated_page}"
        self.text_widget.insert(tk.INSERT, str(estimated_page))
        
        # 페이지 번호를 특별한 태그로 표시
        start_pos = self.text_widget.index(f"{tk.INSERT}-{len(str(estimated_page))}c")
        self.text_widget.tag_add("page_number", start_pos, tk.INSERT)
        self.text_widget.tag_configure("page_number", foreground="blue", underline=True)
    
    def edit_header_footer(self):
        """머리말/꼬리말 편집"""
        dlg = tk.Toplevel(self.root)
        dlg.title("머리말/꼬리말 편집")
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.geometry("520x380")
        
        info = ttk.LabelFrame(dlg, text="도움말")
        info.pack(fill=tk.X, padx=10, pady=(10, 0))
        ttk.Label(info, text="사용 가능한 토큰: {filename}, {datetime}, {page}, {total}").pack(anchor=tk.W, padx=8, pady=6)
        
        frame_h = ttk.LabelFrame(dlg, text="머리말")
        frame_h.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        header_var = tk.StringVar(value=self.header_text)
        entry_h = ttk.Entry(frame_h, textvariable=header_var)
        entry_h.pack(fill=tk.X, padx=8, pady=8)
        
        frame_f = ttk.LabelFrame(dlg, text="꼬리말")
        frame_f.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0,10))
        footer_var = tk.StringVar(value=self.footer_text)
        entry_f = ttk.Entry(frame_f, textvariable=footer_var)
        entry_f.pack(fill=tk.X, padx=8, pady=8)
        
        btns = ttk.Frame(dlg)
        btns.pack(side=tk.BOTTOM, fill=tk.X, padx=10, pady=10)
        
        def on_ok():
            self.header_text = header_var.get().strip()
            self.footer_text = footer_var.get().strip()
            messagebox.showinfo("머리말/꼬리말", "설정이 저장되었습니다.\n인쇄 또는 미리보기에서 반영됩니다.")
            dlg.destroy()
        ttk.Button(btns, text="확인", command=on_ok).pack(side=tk.RIGHT, padx=5)
        ttk.Button(btns, text="취소", command=dlg.destroy).pack(side=tk.RIGHT)
    
    def toggle_line_numbers(self):
        """줄 번호 표시/숨김"""
        self.line_numbers_enabled = not self.line_numbers_enabled
        self._layout_editor_widgets()
        self._update_line_numbers()
    
    # ---------- 눈금자 ----------
    def toggle_ruler(self):
        """상단 가로 눈금자 표시/숨김"""
        self.ruler_enabled = not self.ruler_enabled
        if self.ruler_enabled:
            if not self.ruler_canvas:
                self.ruler_canvas = tk.Canvas(self.main_frame, height=24, bg="#f7f7f7", highlightthickness=0)
            # 눈금자를 텍스트 컨테이너 위에 배치
            self.ruler_canvas.pack(side=tk.TOP, fill=tk.X, padx=5, pady=(0,5))
            self._draw_ruler()
            # 리사이즈/폰트 변경 시 갱신
            self.text_widget.bind('<Configure>', self._on_text_configure_for_ruler, add="+")
        else:
            if self.ruler_canvas:
                self.ruler_canvas.pack_forget()
    
    def _on_text_configure_for_ruler(self, event=None):
        if self.ruler_enabled:
            self._draw_ruler()
    
    def _draw_ruler(self):
        if not self.ruler_canvas:
            return
        c = self.ruler_canvas
        c.delete("all")
        width = c.winfo_width() or self.text_widget.winfo_width() or 800
        height = int(c.cget("height"))
        c.configure(height=24)
        
        # 배경
        c.create_rectangle(0, 0, width, height, fill="#f7f7f7", outline="")
        
        # 1cm = 약 37.8px (96dpi 기준)
        px_per_cm = 37.8
        
        # 좌우 여백 표시 (대략)
        left_margin_px = int((self.page_margins.get("left", 25.4) / 10) * px_per_cm)  # mm -> cm -> px
        right_margin_px = int((self.page_margins.get("right", 25.4) / 10) * px_per_cm)
        
        # 마진 영역 음영
        c.create_rectangle(0, 0, left_margin_px, height, fill="#e9e9e9", outline="")
        c.create_rectangle(width - right_margin_px, 0, width, height, fill="#e9e9e9", outline="")
        
        # 기준선
        c.create_line(0, height-1, width, height-1, fill="#cccccc")
        
        # 눈금 표시: 0부터 가로폭까지 0.5cm 단위의 짧은 눈금, 1cm 단위의 긴 눈금과 라벨
        x = 0
        cm_index = 0
        while x <= width:
            # 긴 눈금과 숫자
            c.create_line(x, height-1, x, height-10, fill="#666666")
            c.create_text(x+2, 4, text=str(cm_index), anchor=tk.NW, font=("Consolas", 8), fill="#444444")
            # 0.5cm 중간 눈금
            mid = x + px_per_cm/2
            if mid < width:
                c.create_line(mid, height-1, mid, height-6, fill="#888888")
            x += px_per_cm
            cm_index += 1
    
    def show_word_count(self):
        """단어 수 표시"""
        text = self.text_widget.get('1.0', tk.END)
        words = len(text.split())
        chars = len(text)
        chars_no_spaces = len(text.replace(' ', '').replace('\n', '').replace('\t', ''))
        lines = text.count('\n')
        
        messagebox.showinfo("단어 수", 
                          f"단어: {words}개\n"
                          f"문자(공백 포함): {chars}개\n"
                          f"문자(공백 제외): {chars_no_spaces}개\n"
                          f"줄: {lines}개")
    
    def spell_check(self):
        """맞춤법 검사"""
        text_content = self.text_widget.get('1.0', tk.END)
        if not text_content.strip():
            messagebox.showinfo("맞춤법 검사", "검사할 텍스트가 없습니다.")
            return
        
        # 간단한 맞춤법 검사 (기본적인 오타 패턴 검사)
        # 실제 맞춤법 검사는 전문 라이브러리가 필요하므로, 기본적인 패턴 검사만 수행
        errors = []
        
        # 일반적인 오타 패턴
        common_errors = {
            'ㅏㅓ': '아',
            'ㅓㅏ': '어',
            'ㅗㅏ': '와',
            'ㅜㅓ': '워',
        }
        
        lines = text_content.split('\n')
        for line_num, line in enumerate(lines, 1):
            # 연속된 자음/모음 검사 (간단한 예시)
            # 실제로는 더 복잡한 규칙이 필요
            pass
        
        # 맞춤법 검사 결과 창
        spell_window = tk.Toplevel(self.root)
        spell_window.title("맞춤법 검사")
        spell_window.transient(self.root)
        spell_window.geometry("500x400")
        
        ttk.Label(spell_window, text="맞춤법 검사 결과", font=("맑은 고딕", 12, "bold")).pack(pady=10)
        
        result_text = tk.Text(spell_window, height=15, wrap=tk.WORD, font=("맑은 고딕", 10))
        result_text.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # 단어 수, 문자 수 등 기본 통계
        words = len(text_content.split())
        chars = len(text_content)
        chars_no_spaces = len(text_content.replace(' ', '').replace('\n', ''))
        
        result_text.insert('1.0', f"맞춤법 검사가 완료되었습니다.\n\n")
        result_text.insert(tk.END, f"단어 수: {words}개\n")
        result_text.insert(tk.END, f"문자 수 (공백 포함): {chars}개\n")
        result_text.insert(tk.END, f"문자 수 (공백 제외): {chars_no_spaces}개\n\n")
        result_text.insert(tk.END, "※ 정확한 맞춤법 검사를 위해서는 전문 맞춤법 검사 도구를 사용하시기 바랍니다.\n")
        result_text.insert(tk.END, "현재는 기본적인 텍스트 통계만 제공합니다.")
        
        result_text.config(state=tk.DISABLED)
        
        ttk.Button(spell_window, text="닫기", command=spell_window.destroy).pack(pady=10)
    
    def show_shortcuts(self):
        """단축키 표시"""
        shortcuts = """
주요 단축키:

파일:
Ctrl+N - 새 문서
Ctrl+O - 열기
Ctrl+S - 저장
Ctrl+P - 인쇄

편집:
Ctrl+Z - 실행 취소
Ctrl+Y - 다시 실행
Ctrl+X - 잘라내기
Ctrl+C - 복사
Ctrl+V - 붙여넣기
Ctrl+A - 모두 선택
Ctrl+F - 찾기
Ctrl+H - 바꾸기

서식:
Ctrl+B - 굵게
Ctrl+I - 기울임
Ctrl+U - 밑줄

기타:
F1 - 도움말
F5 - 단어 수
        """
        messagebox.showinfo("단축키", shortcuts)
    
    def show_about(self):
        """프로그램 정보"""
        about_text = """
한글 워드프로세서 v1.0

Python과 Tkinter로 만든
한글 워드프로세서입니다.

기능:
- 텍스트 편집
- 서식 지정
- 이미지 삽입
- 하이퍼링크
- 찾기/바꾸기
- 인쇄 지원
        """
        messagebox.showinfo("프로그램 정보", about_text)
    
    def _on_font_size_change(self, event=None):
        """폰트 크기 변경"""
        try:
            size = int(self.font_size_var.get())
            self._apply_font(self.base_font.cget("family"), size)
        except ValueError:
            pass
    
    # ---------- 자동 저장 ----------
    def _toggle_autosave(self):
        self.autosave_enabled = bool(self.autosave_var.get())
        if self.autosave_enabled:
            self._schedule_autosave()
            self.status_left.config(text="자동 저장: 켜짐")
        else:
            if self._autosave_job:
                try:
                    self.root.after_cancel(self._autosave_job)
                except Exception:
                    pass
                self._autosave_job = None
            self.status_left.config(text="자동 저장: 꺼짐")

    def _schedule_autosave(self):
        if not self.autosave_enabled:
            return
        # 저장 수행
        try:
            if self.current_file:
                # 변경이 있을 때만 저장
                current_text = self.text_widget.get('1.0', tk.END)
                if self.is_dirty and current_text != self.last_saved_text:
                    self.save_file()
            # 다음 예약
            self._autosave_job = self.root.after(self.autosave_interval_ms, self._schedule_autosave)
        except Exception:
            # 실패해도 다음 예약은 유지
            self._autosave_job = self.root.after(self.autosave_interval_ms, self._schedule_autosave)

    def _set_autosave_interval(self):
        try:
            ms = simpledialog.askinteger("자동 저장 주기", "밀리초 단위 주기 (예: 60000 = 1분)", initialvalue=self.autosave_interval_ms, minvalue=5000, maxvalue=3600000)
            if ms:
                self.autosave_interval_ms = ms
                # 켜져 있으면 즉시 스케줄 재설정
                if self.autosave_enabled:
                    if self._autosave_job:
                        try:
                            self.root.after_cancel(self._autosave_job)
                        except Exception:
                            pass
                        self._autosave_job = None
                    self._schedule_autosave()
        except Exception:
            pass
    
    def _on_scroll(self, *args):
        """스크롤 동기화"""
        self.text_widget.yview(*args)
        if self.line_numbers_enabled:
            self.line_numbers_widget.yview(*args)
    
    def _on_text_scroll(self, *args):
        """텍스트 위젯 스크롤 이벤트"""
        if self.line_numbers_enabled:
            self.line_numbers_widget.yview_moveto(args[0])
    
    def _on_line_scroll(self, *args):
        """줄 번호 위젯 스크롤 이벤트"""
        self.text_widget.yview_moveto(args[0])
    
    def _update_line_numbers(self, event=None):
        """줄 번호 업데이트"""
        if not self.line_numbers_enabled:
            return
        
        try:
            # 현재 보이는 줄 범위 계산
            first_visible = self.text_widget.index("@0,0")
            last_visible = self.text_widget.index(f"@0,{self.text_widget.winfo_height()}")
            
            first_line = int(first_visible.split('.')[0])
            last_line = int(last_visible.split('.')[0])
            
            # 총 줄 수
            total_lines = int(self.text_widget.index(tk.END).split('.')[0]) - 1
            
            # 줄 번호 위젯 업데이트
            self.line_numbers_widget.config(state=tk.NORMAL)
            self.line_numbers_widget.delete('1.0', tk.END)
            
            for line_num in range(first_line, min(last_line + 1, total_lines + 1)):
                self.line_numbers_widget.insert(tk.END, f"{line_num}\n")
            
            self.line_numbers_widget.config(state=tk.DISABLED)
        except Exception:
            pass
    
    def _update_status_bar(self, event=None):
        """상태바 업데이트"""
        try:
            # 현재 위치 정보
            cursor_pos = self.text_widget.index(tk.INSERT)
            line, col = cursor_pos.split('.')
            
            # 단어 수 계산
            text = self.text_widget.get('1.0', tk.END)
            word_count = len(text.split())
            
            # 상태바 업데이트
            self.status_right.config(text=f"페이지 1 | 줄 {line}, 열 {col} | 단어 {word_count}")
            
            # 왼쪽 상태바 (간단한 상태 표시)
            if self.is_dirty:
                self.status_left.config(text="편집 중")
            else:
                self.status_left.config(text="준비")
                
        except Exception:
            pass
        
    # ---------- 내부 유틸 ----------
    def _on_text_modified(self, event=None):
        try:
            self.text_widget.edit_modified(0)
        except:
            pass
        self.is_dirty = True
        self._update_window_title()
        
    def _confirm_discard_or_save(self):
        current_text = self.text_widget.get('1.0', tk.END)
        if not self.is_dirty or current_text == self.last_saved_text:
            return True
        answer = messagebox.askyesnocancel("변경 사항 저장", "변경 사항을 저장하시겠습니까?")
        if answer is True:
            self.save_file()
            return not self.is_dirty
        if answer is None:
            return False
        return True
    
    def on_window_close(self):
        if self._confirm_discard_or_save():
            self.root.destroy()
            
    def _update_window_title(self):
        name = os.path.basename(self.current_file) if self.current_file else "새 문서"
        prefix = "*" if self.is_dirty else ""
        self.root.title(f"{prefix}{name} - 한글 워드프로세서")
        if hasattr(self, "doc_name_var"):
            state = "수정됨" if self.is_dirty else "저장됨"
            self.doc_name_var.set(f"{name} · {state}")

def main():
    root = tk.Tk()
    app = HangeulWordProcessor(root)
    root.mainloop()

if __name__ == "__main__":
    main()
