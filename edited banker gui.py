import json
import tkinter as tk
from tkinter import ttk, messagebox, filedialog

# -------------------- BANKER'S ALGORITHM --------------------

def vec(text, size=None, label="Vector"):
    try:
        values = [int(x.strip()) for x in text.split(",") if x.strip() != ""]
    except ValueError:
        raise ValueError(f"{label} must contain comma-separated whole numbers.")
    if not values:
        raise ValueError(f"{label} cannot be empty.")
    if size is not None and len(values) != size:
        raise ValueError(f"{label} must contain exactly {size} values.")
    if any(value < 0 for value in values):
        raise ValueError(f"{label} cannot contain negative values.")
    return values


def resource_name(index):
    name = ""
    index += 1
    while index > 0:
        index, rem = divmod(index - 1, 26)
        name = chr(65 + rem) + name
    return name


def need_matrix(processes):
    return [
        [p["max"][j] - p["alloc"][j] for j in range(len(p["max"]))]
        for p in processes
    ]


def available_vector(total, processes):
    return [
        total[j] - sum(p["alloc"][j] for p in processes)
        for j in range(len(total))
    ]


def fits(request, available):
    return all(x <= y for x, y in zip(request, available))


def validate(total, processes):
    errors = []
    if not total:
        errors.append("Set Total Resources first (e.g. 10, 5, 7).")
    if not processes:
        errors.append("Add at least one process.")
    for p in processes:
        if len(p["alloc"]) != len(total) or len(p["max"]) != len(total):
            errors.append(f"{p['pid']} has an incorrect number of resource values.")
            continue
        if any(a > m for a, m in zip(p["alloc"], p["max"])):
            errors.append(f"{p['pid']}: Allocation cannot exceed Max.")
    for j, amount in enumerate(total):
        used = sum(p["alloc"][j] for p in processes)
        if used > amount:
            errors.append(
                f"Resource {resource_name(j)}: allocation ({used}) exceeds total ({amount})."
            )
    return errors


def safety_check(processes, available):
    allocations = [p["alloc"][:] for p in processes]
    needs = need_matrix(processes)
    work = available[:]
    finish = [False] * len(processes)
    sequence = []
    log = [
        f"Initial Work = {work}",
        f"Initial Finish = {finish}",
        ""
    ]

    while len(sequence) < len(processes):
        found = False
        for i, process in enumerate(processes):
            if not finish[i] and fits(needs[i], work):
                old_work = work[:]
                work = [work[j] + allocations[i][j] for j in range(len(work))]
                finish[i] = True
                sequence.append(process["pid"])
                log.append(f"{process['pid']} can finish: Need {needs[i]} <= Work {old_work}")
                log.append(f"Work = {old_work} + Allocation {allocations[i]} = {work}")
                log.append(f"Finish = {finish}")
                found = True
        if not found:
            break

    safe = all(finish)
    log.append("")
    if safe:
        log.extend(["SAFE STATE", "Safe sequence: <" + ", ".join(sequence) + ">"])
    else:
        unfinished = [
            processes[i]["pid"] for i, done in enumerate(finish) if not done
        ]
        log.extend(["UNSAFE STATE", "Unable to finish: " + ", ".join(unfinished)])
    return safe, log


def check_request(processes, available, process_index, request):
    process = processes[process_index]
    needs = need_matrix(processes)
    log = [f"{process['pid']} requests {request}", ""]

    if not fits(request, needs[process_index]):
        return "ERROR", log + ["Request exceeds the process's remaining Need."]
    log.append("Request <= Need: YES")

    if not fits(request, available):
        return "WAIT", log + ["Request <= Available: NO. Resources are unavailable."]
    log.append("Request <= Available: YES")

    trial = [
        {"pid": p["pid"], "alloc": p["alloc"][:], "max": p["max"][:]}
        for p in processes
    ]
    trial_available = [
        available[j] - request[j] for j in range(len(request))
    ]
    for j in range(len(request)):
        trial[process_index]["alloc"][j] += request[j]

    log.append("Resources are tentatively allocated.")
    log.append(f"New Available = {trial_available}")
    safe, safety_log = safety_check(trial, trial_available)
    log.extend(safety_log)

    if safe:
        return "GRANT", log + ["Request can be GRANTED. The state remains safe."]
    return "WAIT", log + ["Request must WAIT. The tentative allocation is rolled back."]


# -------------------- MODERN TKINTER INTERFACE --------------------

BG = "#0b1120"
SIDEBAR = "#101a2e"
PANEL = "#141f33"
PANEL_ALT = "#1b2942"
INPUT_BG = "#202e49"
TEXT = "#f4f7fb"
MUTED = "#9aabc4"
BLUE = "#7698ff"
BLUE_HOVER = "#5f80e8"
GREEN = "#42d6a0"
RED = "#ff7185"
BORDER = "#293a58"


class BankersApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Banker's Algorithm | Resource Management")
        self.geometry("1380x880")
        self.minsize(1100, 720)
        self.configure(bg=BG)

        self.total = [10, 5, 7]
        self.processes = [
            {"pid": "P0", "alloc": [0, 1, 0], "max": [7, 5, 3]},
            {"pid": "P1", "alloc": [2, 0, 0], "max": [3, 2, 2]},
            {"pid": "P2", "alloc": [3, 0, 2], "max": [9, 0, 2]},
            {"pid": "P3", "alloc": [2, 1, 1], "max": [2, 2, 2]},
            {"pid": "P4", "alloc": [0, 0, 2], "max": [4, 3, 3]},
        ]

        self.editing = None
        self.current_page = "Overview"
        self.nav_buttons = {}
        self.pages = {}
        self._setup_styles()
        self._build_shell()
        self.show_page("Overview")
        self.refresh_all()
        self.show_welcome_result()

    # ---------- Styling and reusable widgets ----------

    def _setup_styles(self):
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass

        style.configure(
            "Treeview",
            background=PANEL,
            fieldbackground=PANEL,
            foreground=TEXT,
            rowheight=36,
            borderwidth=0,
            font=("Segoe UI", 10)
        )
        style.configure(
            "Treeview.Heading",
            background=PANEL_ALT,
            foreground=MUTED,
            font=("Segoe UI", 9, "bold"),
            padding=(10, 11),
            relief="flat"
        )
        style.map(
            "Treeview",
            background=[("selected", "#344f83")],
            foreground=[("selected", "#ffffff")]
        )
        style.configure(
            "TEntry",
            fieldbackground=INPUT_BG,
            foreground=TEXT,
            insertcolor=TEXT,
            padding=9,
            borderwidth=0
        )
        style.configure(
            "TCombobox",
            fieldbackground=INPUT_BG,
            foreground=TEXT,
            padding=8,
            arrowsize=14
        )
        style.map(
            "TCombobox",
            fieldbackground=[("readonly", INPUT_BG)],
            foreground=[("readonly", TEXT)]
        )
        style.configure(
            "Vertical.TScrollbar",
            background=PANEL_ALT,
            troughcolor=PANEL,
            borderwidth=0,
            arrowsize=12
        )

    def make_label(self, parent, text, color=TEXT, size=10, bold=False, **kwargs):
        return tk.Label(
            parent,
            text=text,
            bg=kwargs.pop("bg", PANEL),
            fg=color,
            font=("Segoe UI", size, "bold" if bold else "normal"),
            **kwargs
        )

    def make_button(self, parent, text, command, primary=False, danger=False, **kwargs):
        if primary:
            background = BLUE
        elif danger:
            background = "#603044"
        else:
            background = PANEL_ALT

        return tk.Button(
            parent,
            text=text,
            command=command,
            bg=background,
            fg="#ffffff",
            activebackground=BLUE_HOVER if primary else "#344665",
            activeforeground="#ffffff",
            relief="flat",
            bd=0,
            padx=15,
            pady=10,
            font=("Segoe UI", 9, "bold"),
            cursor="hand2",
            **kwargs
        )

    def make_panel(self, parent, title, subtitle=None):
        frame = tk.Frame(
            parent,
            bg=PANEL,
            highlightthickness=1,
            highlightbackground=BORDER
        )
        header = tk.Frame(frame, bg=PANEL)
        header.pack(fill="x", padx=18, pady=(16, 12))
        tk.Frame(header, bg=BLUE, width=4, height=22).pack(side="left", padx=(0, 10))
        title_box = tk.Frame(header, bg=PANEL)
        title_box.pack(side="left", fill="x", expand=True)
        self.make_label(title_box, title, size=12, bold=True).pack(anchor="w")
        if subtitle:
            self.make_label(title_box, subtitle, color=MUTED, size=8).pack(anchor="w", pady=(3, 0))
        return frame

    def make_field(self, parent, label, variable, width=18):
        wrapper = tk.Frame(parent, bg=PANEL)
        self.make_label(wrapper, label.upper(), color=MUTED, size=8, bold=True).pack(anchor="w", pady=(0, 7))
        entry = ttk.Entry(wrapper, textvariable=variable, width=width)
        entry.pack(fill="x")
        return wrapper

    # ---------- Main shell and navigation ----------

    def _build_shell(self):
        self.grid_rowconfigure(0, weight=1)
        self.grid_columnconfigure(1, weight=1)

        sidebar = tk.Frame(self, bg=SIDEBAR, width=225)
        sidebar.grid(row=0, column=0, sticky="nsew")
        sidebar.grid_propagate(False)

        brand = tk.Frame(sidebar, bg=SIDEBAR)
        brand.pack(fill="x", padx=22, pady=(26, 35))
        self.make_label(brand, "B/", color=BLUE, size=24, bold=True, bg=SIDEBAR).pack(side="left")
        self.make_label(brand, "BANKER", color=TEXT, size=13, bold=True, bg=SIDEBAR).pack(
            side="left", padx=(8, 0), pady=(5, 0)
        )

        self.make_label(sidebar, "WORKSPACE", color="#7185a5", size=8, bold=True, bg=SIDEBAR).pack(
            anchor="w", padx=22, pady=(0, 10)
        )
        for name, icon in [
            ("Overview", "◫"),
            ("Processes", "▤"),
            ("Simulation", "▶"),
            ("Results", "▥")
        ]:
            button = tk.Button(
                sidebar,
                text=f"   {icon}    {name}",
                command=lambda page=name: self.show_page(page),
                bg=SIDEBAR,
                fg=MUTED,
                activebackground=PANEL_ALT,
                activeforeground=TEXT,
                relief="flat",
                bd=0,
                anchor="w",
                padx=12,
                pady=14,
                font=("Segoe UI", 10, "bold"),
                cursor="hand2"
            )
            button.pack(fill="x", padx=12, pady=3)
            self.nav_buttons[name] = button

        self.make_label(sidebar, "DATA", color="#7185a5", size=8, bold=True, bg=SIDEBAR).pack(
            anchor="w", padx=22, pady=(35, 10)
        )
        for label, action in [
            ("Load sample data", self.load_sample),
            ("Import JSON", self.import_data),
            ("Export JSON", self.export_data),
            ("Clear all data", self.clear_all)
        ]:
            tk.Button(
                sidebar,
                text=f"   {label}",
                command=action,
                bg=SIDEBAR,
                fg=MUTED,
                activebackground=PANEL_ALT,
                activeforeground=TEXT,
                relief="flat",
                bd=0,
                anchor="w",
                padx=12,
                pady=10,
                font=("Segoe UI", 9),
                cursor="hand2"
            ).pack(fill="x", padx=12, pady=1)

        self.make_label(
            sidebar,
            "BANKER'S ALGORITHM\nSafe resource allocation",
            color="#7185a5",
            size=8,
            bg=SIDEBAR,
            justify="left"
        ).pack(side="bottom", anchor="w", padx=24, pady=22)

        self.main = tk.Frame(self, bg=BG)
        self.main.grid(row=0, column=1, sticky="nsew", padx=24, pady=20)
        self.main.grid_rowconfigure(1, weight=1)
        self.main.grid_columnconfigure(0, weight=1)

        topbar = tk.Frame(self.main, bg=BG)
        topbar.grid(row=0, column=0, sticky="ew", pady=(0, 18))
        self.page_title = self.make_label(topbar, "Overview", size=21, bold=True, bg=BG)
        self.page_title.pack(side="left")
        self.status = tk.Label(
            topbar,
            text="SYSTEM READY",
            bg="#173b35",
            fg=GREEN,
            padx=13,
            pady=7,
            font=("Segoe UI", 8, "bold")
        )
        self.status.pack(side="right")

        self.page_host = tk.Frame(self.main, bg=BG)
        self.page_host.grid(row=1, column=0, sticky="nsew")
        self.page_host.grid_rowconfigure(0, weight=1)
        self.page_host.grid_columnconfigure(0, weight=1)

        self._build_overview_page()
        self._build_processes_page()
        self._build_simulation_page()
        self._build_results_page()

    def show_page(self, name):
        if name not in self.pages:
            return
        for page in self.pages.values():
            page.grid_remove()
        self.pages[name].grid(row=0, column=0, sticky="nsew")
        self.current_page = name
        self.page_title.config(text=name)
        for page_name, button in self.nav_buttons.items():
            selected = page_name == name
            button.config(
                bg="#24385c" if selected else SIDEBAR,
                fg=TEXT if selected else MUTED
            )
        if name == "Processes":
            self.refresh_table()
        elif name == "Overview":
            self.refresh_overview()

    # ---------- Overview page ----------

    def _build_overview_page(self):
        page = tk.Frame(self.page_host, bg=BG)
        self.pages["Overview"] = page
        page.grid_rowconfigure(2, weight=1)
        page.grid_columnconfigure(0, weight=1)

        intro = tk.Frame(page, bg=BG)
        intro.grid(row=0, column=0, sticky="ew", pady=(0, 18))
        self.make_label(
            intro,
            "Monitor resource allocation and system safety.",
            color=MUTED,
            size=10,
            bg=BG
        ).pack(anchor="w")

        cards = tk.Frame(page, bg=BG)
        cards.grid(row=1, column=0, sticky="ew", pady=(0, 18))
        for col in range(3):
            cards.grid_columnconfigure(col, weight=1)
        self.stat_values = {}
        for i, (key, title, accent) in enumerate([
            ("total", "TOTAL RESOURCES", BLUE),
            ("available", "AVAILABLE RESOURCES", GREEN),
            ("processes", "ACTIVE PROCESSES", "#b18cff")
        ]):
            card = tk.Frame(cards, bg=PANEL, highlightthickness=1, highlightbackground=BORDER)
            card.grid(row=0, column=i, sticky="ew", padx=(0 if i == 0 else 9, 0))
            tk.Frame(card, bg=accent, width=4).pack(side="left", fill="y")
            body = tk.Frame(card, bg=PANEL)
            body.pack(fill="both", expand=True, padx=17, pady=16)
            self.make_label(body, title, color=MUTED, size=8, bold=True).pack(anchor="w")
            value = self.make_label(body, "--", size=19, bold=True)
            value.pack(anchor="w", pady=(8, 0))
            self.stat_values[key] = value

        lower = tk.Frame(page, bg=BG)
        lower.grid(row=2, column=0, sticky="nsew")
        lower.grid_columnconfigure(0, weight=3)
        lower.grid_columnconfigure(1, weight=2)
        lower.grid_rowconfigure(0, weight=1)

        table_panel = self.make_panel(lower, "Process overview", "Current allocation, maximum claim, and remaining need")
        table_panel.grid(row=0, column=0, sticky="nsew", padx=(0, 10))
        self.overview_tree = self._create_tree(
            table_panel,
            [
                ("pid", "PROCESS", 90),
                ("alloc", "ALLOCATION", 125),
                ("maximum", "MAXIMUM", 125),
                ("need", "NEED", 125)
            ],
            height=9
        )

        quick = self.make_panel(lower, "Quick actions", "Common tasks")
        quick.grid(row=0, column=1, sticky="nsew")
        actions = tk.Frame(quick, bg=PANEL)
        actions.pack(fill="both", expand=True, padx=18, pady=(0, 18))
        self.make_button(actions, "＋  Build / manage dataset", lambda: self.show_page("Processes"), primary=True).pack(fill="x", pady=5)
        self.make_button(actions, "▶  Run safety check", self.run_safety).pack(fill="x", pady=5)
        self.make_button(actions, "⇄  Resource request", lambda: self.show_page("Simulation")).pack(fill="x", pady=5)
        self.make_button(actions, "View latest results", lambda: self.show_page("Results")).pack(fill="x", pady=5)

        self.overview_note = self.make_label(
            actions,
            "Run a safety check to see whether the current system is in a safe state.",
            color=MUTED,
            size=9,
            wraplength=260,
            justify="left"
        )
        self.overview_note.pack(anchor="w", pady=(18, 0))

    def refresh_overview(self):
        if not hasattr(self, "overview_tree"):
            return
        self.overview_tree.delete(*self.overview_tree.get_children())
        needs = need_matrix(self.processes) if self.processes else []
        for i, p in enumerate(self.processes):
            self.overview_tree.insert(
                "", "end",
                values=(p["pid"], p["alloc"], p["max"], needs[i])
            )
        if self.total:
            total_text = ", ".join(map(str, self.total))
            available = available_vector(self.total, self.processes) if self.processes else self.total
            avail_text = ", ".join(map(str, available))
        else:
            total_text = "Not set"
            avail_text = "Not set"

        self.stat_values["total"].config(text=total_text)
        self.stat_values["available"].config(text=avail_text)
        self.stat_values["processes"].config(text=str(len(self.processes)))

    # ---------- Processes page ----------

    def _build_processes_page(self):
        page = tk.Frame(self.page_host, bg=BG)
        self.pages["Processes"] = page
        page.grid_rowconfigure(0, weight=1)
        page.grid_columnconfigure(0, weight=3)
        page.grid_columnconfigure(1, weight=2)

        left = self.make_panel(page, "Process list", "Select a process to edit or delete it")
        left.grid(row=0, column=0, sticky="nsew", padx=(0, 12))
        self.process_tree = self._create_tree(
            left,
            [
                ("pid", "PROCESS ID", 95),
                ("alloc", "ALLOCATION", 125),
                ("maximum", "MAXIMUM", 125),
                ("need", "NEED", 125)
            ],
            height=14
        )
        buttons = tk.Frame(left, bg=PANEL)
        buttons.pack(fill="x", padx=16, pady=(0, 16))
        self.make_button(buttons, "Edit selected", self.edit_selected).pack(side="left", padx=(0, 8))
        self.make_button(buttons, "Delete selected", self.delete_selected, danger=True).pack(side="left")
        self.process_count = self.make_label(buttons, "", color=MUTED, size=8)
        self.process_count.pack(side="right")

        right = tk.Frame(page, bg=BG)
        right.grid(row=0, column=1, sticky="nsew")
        right.grid_columnconfigure(0, weight=1)

        resources = self.make_panel(right, "1. System resources", "Set any number of resource types (unlimited)")
        resources.grid(row=0, column=0, sticky="ew")
        rform = tk.Frame(resources, bg=PANEL)
        rform.pack(fill="x", padx=16, pady=(0, 16))
        self.total_var = tk.StringVar(value="10, 5, 7")
        self.make_field(rform, "Total resources (e.g. 10, 5, 7 or 8, 4, 6, 2, 9)", self.total_var, 22).pack(fill="x", pady=(0, 10))
        r_btn_row = tk.Frame(rform, bg=PANEL)
        r_btn_row.pack(fill="x")
        self.make_button(r_btn_row, "Apply resources", self.apply_resources, primary=True).pack(side="left")
        self.resource_summary = self.make_label(rform, "", color=MUTED, size=8)
        self.resource_summary.pack(anchor="w", pady=(10, 0))

        editor = self.make_panel(right, "2. Process editor", "Add unlimited processes or update the selected one")
        editor.grid(row=1, column=0, sticky="ew", pady=(12, 0))
        form = tk.Frame(editor, bg=PANEL)
        form.pack(fill="x", padx=16, pady=(0, 16))
        self.pid_var = tk.StringVar()
        self.alloc_var = tk.StringVar()
        self.max_var = tk.StringVar()
        self.make_field(form, "Process ID (auto-suggests next ID if blank)", self.pid_var, 16).pack(fill="x", pady=5)
        self.make_field(form, "Allocation (comma-separated)", self.alloc_var, 22).pack(fill="x", pady=5)
        self.make_field(form, "Maximum (comma-separated)", self.max_var, 22).pack(fill="x", pady=5)
        row = tk.Frame(form, bg=PANEL)
        row.pack(fill="x", pady=(10, 0))
        self.save_button = self.make_button(row, "Add process", self.save_process, primary=True)
        self.save_button.pack(side="left", padx=(0, 8))
        self.make_button(row, "Cancel", self.cancel_edit).pack(side="left")

    def _create_tree(self, parent, columns, height=10):
        frame = tk.Frame(parent, bg=PANEL)
        frame.pack(fill="both", expand=True, padx=14, pady=(0, 12))
        names = [column[0] for column in columns]
        tree = ttk.Treeview(frame, columns=names, show="headings", height=height)
        for key, heading, width in columns:
            tree.heading(key, text=heading)
            tree.column(key, width=width, anchor="center", stretch=True)
        scrollbar = ttk.Scrollbar(frame, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=scrollbar.set)
        tree.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        return tree

    def _next_pid(self):
        existing = {p["pid"] for p in self.processes}
        idx = 0
        while f"P{idx}" in existing:
            idx += 1
        return f"P{idx}"

    def refresh_table(self):
        if not hasattr(self, "process_tree"):
            return
        self.process_tree.delete(*self.process_tree.get_children())
        needs = need_matrix(self.processes) if self.processes else []
        for i, p in enumerate(self.processes):
            self.process_tree.insert(
                "", "end", iid=p["pid"],
                values=(p["pid"], p["alloc"], p["max"], needs[i])
            )
        self.process_count.config(text=f"{len(self.processes)} process(es)")
        if self.total:
            available = available_vector(self.total, self.processes)
            self.resource_summary.config(
                text=f"Resource types: {len(self.total)} | Total: {self.total} | Available: {available}"
            )
        else:
            self.resource_summary.config(
                text="Custom mode: Set Total Resources above, or add your first process to auto-detect resource count."
            )

    def save_process(self):
        pid = self.pid_var.get().strip().upper()
        if not pid:
            pid = self._next_pid()
        if any(p["pid"] == pid for p in self.processes) and pid != self.editing:
            messagebox.showerror("Duplicate ID", f"{pid} already exists.")
            return

        # Sync total resources if user typed them in total_var before clicking Apply
        raw_total = self.total_var.get().strip()
        if not self.processes and raw_total:
            try:
                parsed_total = vec(raw_total, None, "Total resources")
                self.total = parsed_total
            except ValueError as error:
                messagebox.showerror("Invalid resources", str(error))
                return

        expected_size = len(self.total) if self.total else None
        try:
            allocation = vec(self.alloc_var.get(), expected_size, "Allocation")
            maximum = vec(self.max_var.get(), len(allocation), "Maximum")
            if any(a > m for a, m in zip(allocation, maximum)):
                raise ValueError("Allocation cannot be greater than Maximum.")
        except ValueError as error:
            messagebox.showerror("Invalid process", str(error))
            return

        # Auto-initialize total resources if user cleared data and added a process first
        if not self.total:
            self.total = maximum[:]
            self.total_var.set(", ".join(map(str, self.total)))

        updated = [
            {"pid": p["pid"], "alloc": p["alloc"][:], "max": p["max"][:]}
            for p in self.processes
        ]
        new_process = {"pid": pid, "alloc": allocation, "max": maximum}
        if self.editing:
            index = next(i for i, p in enumerate(updated) if p["pid"] == self.editing)
            updated[index] = new_process
        else:
            updated.append(new_process)

        errors = validate(self.total, updated)
        if errors:
            messagebox.showerror("Invalid system state", "\n".join(errors))
            return

        self.processes = updated
        self.cancel_edit()
        self.refresh_all()
        self.set_status(f"{pid} SAVED", True)

    def edit_selected(self):
        selected = self.process_tree.selection()
        if not selected:
            messagebox.showinfo("Select process", "Select a process from the table first.")
            return
        pid = selected[0]
        process = next(p for p in self.processes if p["pid"] == pid)
        self.editing = pid
        self.pid_var.set(pid)
        self.alloc_var.set(", ".join(map(str, process["alloc"])))
        self.max_var.set(", ".join(map(str, process["max"])))
        self.save_button.config(text="Save changes")
        self.set_status(f"EDITING {pid}", True)

    def cancel_edit(self):
        self.editing = None
        self.pid_var.set("")
        self.alloc_var.set("")
        self.max_var.set("")
        if hasattr(self, "save_button"):
            self.save_button.config(text="Add process")

    def delete_selected(self):
        selected = self.process_tree.selection()
        if not selected:
            messagebox.showinfo("Select process", "Select a process from the table first.")
            return
        pid = selected[0]
        if messagebox.askyesno("Confirm delete", f"Delete {pid}?"):
            self.processes = [p for p in self.processes if p["pid"] != pid]
            self.cancel_edit()
            self.refresh_all()
            self.set_status(f"{pid} DELETED", True)

    def apply_resources(self):
        try:
            total = vec(self.total_var.get(), None, "Total resources")
        except ValueError as error:
            messagebox.showerror("Invalid resources", str(error))
            return

        new_dim = len(total)
        updated_processes = [
            {"pid": p["pid"], "alloc": p["alloc"][:], "max": p["max"][:]}
            for p in self.processes
        ]

        if updated_processes and any(len(p["alloc"]) != new_dim for p in updated_processes):
            resize = messagebox.askyesno(
                "Resize process vectors?",
                f"Existing processes do not have {new_dim} resource values.\n"
                f"Automatically pad with 0s or trim existing processes to {new_dim} resources?"
            )
            if not resize:
                return
            for p in updated_processes:
                if len(p["alloc"]) < new_dim:
                    pad = [0] * (new_dim - len(p["alloc"]))
                    p["alloc"].extend(pad)
                    p["max"].extend(pad)
                else:
                    p["alloc"] = p["alloc"][:new_dim]
                    p["max"] = p["max"][:new_dim]

        if updated_processes:
            errors = validate(total, updated_processes)
            if errors:
                messagebox.showerror("Invalid resources", "\n".join(errors))
                return

        self.total = total
        self.processes = updated_processes
        self.refresh_all()
        self.set_status("RESOURCES UPDATED", True)

    # ---------- Simulation page ----------

    def _build_simulation_page(self):
        page = tk.Frame(self.page_host, bg=BG)
        self.pages["Simulation"] = page
        page.grid_columnconfigure(0, weight=1)
        page.grid_rowconfigure(1, weight=1)

        intro = self.make_panel(page, "Safety simulation", "Check whether all processes can complete without deadlock")
        intro.grid(row=0, column=0, sticky="ew", pady=(0, 14))
        info = tk.Frame(intro, bg=PANEL)
        info.pack(fill="x", padx=18, pady=(0, 18))
        self.make_label(
            info,
            "The safety algorithm compares each process's Need with the currently Available resources. "
            "A safe sequence means every process can finish in some order.",
            color=MUTED,
            size=9,
            wraplength=850,
            justify="left"
        ).pack(anchor="w")
        self.make_button(info, "Run safety check", self.run_safety, primary=True).pack(anchor="w", pady=(14, 0))

        request = self.make_panel(page, "Resource request", "Test a request before granting resources")
        request.grid(row=1, column=0, sticky="new")
        form = tk.Frame(request, bg=PANEL)
        form.pack(fill="x", padx=18, pady=(0, 18))
        self.req_pid = tk.StringVar()
        self.req_var = tk.StringVar()
        self.make_label(form, "PROCESS", color=MUTED, size=8, bold=True).grid(row=0, column=0, sticky="w", pady=(0, 7))
        self.req_combo = ttk.Combobox(form, textvariable=self.req_pid, state="readonly", width=18)
        self.req_combo.grid(row=1, column=0, sticky="w", padx=(0, 16))
        self.make_label(form, "REQUEST VECTOR (comma-separated)", color=MUTED, size=8, bold=True).grid(row=0, column=1, sticky="w", pady=(0, 7))
        ttk.Entry(form, textvariable=self.req_var, width=28).grid(row=1, column=1, sticky="w", padx=(0, 16))
        self.make_button(form, "Check request", self.run_request, primary=True).grid(row=1, column=2, sticky="w")

        hint = self.make_label(
            request,
            "Enter one comma-separated number per resource type defined in your system.",
            color=MUTED,
            size=8
        )
        hint.pack(anchor="w", padx=18, pady=(0, 18))

    # ---------- Results page ----------

    def _build_results_page(self):
        page = tk.Frame(self.page_host, bg=BG)
        self.pages["Results"] = page
        page.grid_rowconfigure(0, weight=1)
        page.grid_columnconfigure(0, weight=1)

        panel = self.make_panel(page, "Algorithm results", "Safety trace and resource-request decisions")
        panel.grid(row=0, column=0, sticky="nsew")
        tools = tk.Frame(panel, bg=PANEL)
        tools.pack(fill="x", padx=16, pady=(0, 10))
        self.result_status = self.make_label(tools, "No simulation has been run yet.", color=MUTED, size=9)
        self.result_status.pack(side="left")
        self.make_button(tools, "Clear results", self.clear_output).pack(side="right")

        text_frame = tk.Frame(panel, bg=PANEL)
        text_frame.pack(fill="both", expand=True, padx=14, pady=(0, 14))
        self.output = tk.Text(
            text_frame,
            bg="#0a1221",
            fg="#dce6f5",
            insertbackground=TEXT,
            relief="flat",
            bd=0,
            font=("Consolas", 10),
            padx=16,
            pady=14,
            wrap="word"
        )
        scrollbar = ttk.Scrollbar(text_frame, orient="vertical", command=self.output.yview)
        self.output.configure(yscrollcommand=scrollbar.set)
        self.output.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        self.output.tag_configure("good", foreground=GREEN, font=("Consolas", 10, "bold"))
        self.output.tag_configure("bad", foreground=RED, font=("Consolas", 10, "bold"))
        self.output.tag_configure("heading", foreground=BLUE, font=("Consolas", 10, "bold"))

    # ---------- Shared refresh/status/output ----------

    def refresh_all(self):
        self.refresh_overview()
        self.refresh_table()
        if hasattr(self, "req_combo"):
            ids = [p["pid"] for p in self.processes]
            self.req_combo["values"] = ids
            if self.req_pid.get() not in ids:
                self.req_pid.set(ids[0] if ids else "")

    def set_status(self, text, ok=True):
        self.status.config(
            text=text,
            bg="#173b35" if ok else "#492431",
            fg=GREEN if ok else RED
        )

    def write(self, lines):
        for line in lines:
            tag = None
            if "SAFE STATE" in line or "GRANTED" in line:
                tag = "good"
            elif "UNSAFE STATE" in line or "WAIT" in line or "ERROR" in line:
                tag = "bad"
            elif line.startswith("BANKER") or line.startswith("---"):
                tag = "heading"
            self.output.insert("end", line + "\n", tag)
        self.output.see("end")

    def clear_output(self):
        self.output.delete("1.0", "end")
        self.result_status.config(text="Results cleared.", fg=MUTED)
        self.set_status("SYSTEM READY", True)

    def show_welcome_result(self):
        self.output.delete("1.0", "end")
        self.write([
            "BANKER'S ALGORITHM",
            "=" * 58,
            "Welcome. Choose Simulation and run a safety check to begin.",
            "You can also manage processes and resource totals from their pages.",
            ""
        ])

    # ---------- Algorithm actions ----------

    def run_safety(self):
        errors = validate(self.total, self.processes)
        if errors:
            messagebox.showerror("Invalid system state", "\n".join(errors))
            return
        available = available_vector(self.total, self.processes)
        safe, log = safety_check(self.processes, available)
        self.output.delete("1.0", "end")
        self.write([
            "BANKER'S SAFETY ALGORITHM",
            "=" * 58,
            f"Total Resources = {self.total}",
            f"Available = {available}",
            "Need = Max - Allocation",
            ""
        ])
        for i, process in enumerate(self.processes):
            need = [process["max"][j] - process["alloc"][j] for j in range(len(self.total))]
            self.write([
                f"{process['pid']} | Allocation {process['alloc']} | "
                f"Max {process['max']} | Need {need}"
            ])
        self.write([""] + log)
        self.result_status.config(
            text="SAFE STATE — a safe sequence exists." if safe else "UNSAFE STATE — not all processes can finish.",
            fg=GREEN if safe else RED
        )
        self.set_status("SAFE STATE" if safe else "UNSAFE STATE", safe)
        self.show_page("Results")

    def run_request(self):
        errors = validate(self.total, self.processes)
        if errors:
            messagebox.showerror("Invalid system state", "\n".join(errors))
            return
        pid_name = self.req_pid.get()
        if not pid_name:
            messagebox.showerror("Request error", "Add and select a process first.")
            return
        process_index = next(
            (i for i, p in enumerate(self.processes) if p["pid"] == pid_name),
            None
        )
        try:
            request = vec(self.req_var.get(), len(self.total), "Request")
        except ValueError as error:
            messagebox.showerror("Request error", str(error))
            return

        available = available_vector(self.total, self.processes)
        decision, log = check_request(self.processes, available, process_index, request)
        self.output.delete("1.0", "end")
        self.write([
            "BANKER'S RESOURCE-REQUEST ALGORITHM",
            "=" * 58,
            f"Available before request = {available}",
            ""
        ] + log)
        is_ok = decision == "GRANT"
        self.result_status.config(
            text=f"REQUEST: {decision}",
            fg=GREEN if is_ok else RED
        )
        self.set_status(f"REQUEST {decision}", is_ok)
        self.show_page("Results")

    # ---------- Workspace actions ----------

    def load_sample(self):
        self.total = [10, 5, 7]
        self.total_var.set("10, 5, 7")
        self.processes = [
            {"pid": "P0", "alloc": [0, 1, 0], "max": [7, 5, 3]},
            {"pid": "P1", "alloc": [2, 0, 0], "max": [3, 2, 2]},
            {"pid": "P2", "alloc": [3, 0, 2], "max": [9, 0, 2]},
            {"pid": "P3", "alloc": [2, 1, 1], "max": [2, 2, 2]},
            {"pid": "P4", "alloc": [0, 0, 2], "max": [4, 3, 3]},
        ]
        self.cancel_edit()
        self.refresh_all()
        self.clear_output()
        self.set_status("SAMPLE DATA LOADED", True)
        self.show_page("Overview")

    def clear_all(self):
        if not messagebox.askyesno("Clear all data", "Remove all processes and reset resources to build a custom dataset?"):
            return
        self.total = []
        self.total_var.set("")
        self.processes = []
        self.cancel_edit()
        self.refresh_all()
        self.clear_output()
        self.set_status("READY FOR CUSTOM DATA", True)
        self.show_page("Processes")

    def export_data(self):
        path = filedialog.asksaveasfilename(
            defaultextension=".json",
            filetypes=[("JSON files", "*.json")]
        )
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as file:
                json.dump(
                    {"total": self.total, "processes": self.processes},
                    file,
                    indent=4
                )
            messagebox.showinfo("Export complete", "Data exported successfully.")
            self.set_status("DATA EXPORTED", True)
        except OSError as error:
            messagebox.showerror("Export error", str(error))

    def import_data(self):
        path = filedialog.askopenfilename(filetypes=[("JSON files", "*.json")])
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as file:
                data = json.load(file)
            total = [int(x) for x in data["total"]]
            processes = [
                {
                    "pid": str(p["pid"]).upper(),
                    "alloc": [int(x) for x in p["alloc"]],
                    "max": [int(x) for x in p["max"]]
                }
                for p in data["processes"]
            ]
            if not total or any(x < 0 for x in total):
                raise ValueError("Resource totals must be nonnegative and contain at least 1 type.")
            if len({p["pid"] for p in processes}) != len(processes):
                raise ValueError("Process IDs must be unique.")
            errors = validate(total, processes)
            if errors:
                raise ValueError("\n".join(errors))
            self.total = total
            self.processes = processes
            self.total_var.set(", ".join(map(str, total)))
            self.cancel_edit()
            self.refresh_all()
            self.set_status("DATA IMPORTED", True)
            self.show_page("Overview")
        except (OSError, ValueError, KeyError, TypeError, json.JSONDecodeError) as error:
            messagebox.showerror("Import error", str(error))


if __name__ == "__main__":
    app = BankersApp()
    app.mainloop()