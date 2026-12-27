"""Cross-check published parameters and wording against the Lean type tests.

This is a consistency check. Use kernel.py for the proofs, replay.py and the
companion tools for the external searches. Python 3.10+, standard library.
"""
from decimal import Decimal, localcontext
from pathlib import Path
import re

from audit import parameters, require, greedy, SMALL

ROOT = Path(__file__).resolve().parents[1]
CREDIT = "由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成"


def body(path):
    return (ROOT / path).read_text(encoding="utf-8")


def has(s, *fragments):
    text = "".join(s.split())
    for fragment in fragments:
        require("".join(fragment.split()) in text, "missing text "+fragment)


def markdown():
    for name in ("", "paper", "lean", "verification", "companion"):
        f = ROOT / name / "README.md"
        content = f.read_text(encoding="utf-8")
        if name in ("", "companion"):
            require(content.count(CREDIT) == 1 and content.rstrip().endswith(CREDIT), "credit")
        require(content.count("```") % 2 == 0, "code fence")
        text = re.sub(r"```[\s\S]*?```", "", content)
        text = re.sub(r"`[^`\n]*`", "", text)
        display = False
        columns = None
        for i, line in enumerate(text.splitlines(), 1):
            loc = f"{name} README, line {i}"
            if line == "$$":
                display = not display
                continue
            if line.startswith("|"):
                columns = columns or line.count("|")
                require(line.endswith("|") and line.count("|") == columns, loc+" table")
            else:
                columns = None
            require("$$" not in line and line.count("$") % 2 == 0, loc+" dollar signs")
            if display:
                require("$" not in line, loc+" display math")
            else:
                # GitHub skips some formulas after punctuation or in link text.
                require(not re.search(r"\[[^\]]*\$[^\]]*\]\(", line), loc+" math inside link")
                for m in re.finditer(r"\$([^$]+)\$", line):
                    require(not m.start() or line[m.start()-1] in " (", loc+" math boundary")
                    require(not re.search(r"[<>]", m[1]), loc+" use TeX comparison signs")
            for math in ([line] if display else re.findall(r"\$(.*?)\$", line)):
                require(r"\," not in math, loc+" use thinspace in Markdown")
                require(math.strip() == math and math and math.count("{") == math.count("}"),
                        loc+" math delimiters")
        require(not display, "unclosed display")
        for url in re.findall(r"\]\(([^)]+)\)", content):
            if url.startswith("https://"):
                continue
            path = (f.parent/url).resolve()
            require(path.is_relative_to(ROOT) and path.is_file(), "missing link "+url)
            base = f.parent
            for part in Path(url).parts:
                if part == "..":
                    base = base.parent
                    continue
                require(part not in (".git", ".lake") and part in {p.name for p in base.iterdir()},
                        "link capitalization "+url)
                base = base / part
    print("PASS Markdown links, formulas and tables")


def imports():
    """Check our single-module import lines. The kernel audit checks actual imports."""
    root = ROOT/"lean"
    files = [root/"Pollock.lean", *(root/"Pollock").rglob("*.lean"), *root.glob("Audit*.lean")]
    graph = {}
    for path in files:
        name = ".".join(path.relative_to(root).with_suffix("").parts)
        graph[name] = set()
        for line in path.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^\s*(?:public )?(?:meta )?import\s+(.+)", line)
            if m:
                dep = m[1].strip()
                require(re.fullmatch(r"(?:Mathlib|Lean|Pollock)(?:\.\w+)*", dep), ("import", name, dep))
                if dep.split(".")[0] == "Pollock":
                    graph[name].add(dep)

    def closure(key):
        seen = set()
        pending = [key]
        while pending:
            name = pending.pop()
            if name not in seen:
                seen.add(name)
                pending.extend(graph[name])
        return {v for v in seen if v.startswith("Pollock")}

    all_modules = {v for v in graph if v.startswith("Pollock")}
    require(closure("AuditStatements") == closure("AuditAll") == all_modules, "full audits")
    short = closure("Pollock.PositiveEight")
    require(short == closure("AuditEight") and len(short) == 28, "short audit")

    def separate(name, *excluded):
        deps = closure("Pollock."+name)
        for tag in excluded:
            prefix = "Pollock."+tag
            require(prefix not in deps and not any(k.startswith(prefix+".") for k in deps),
                    ("unexpected import", name, tag))

    separate("PositiveEight", "Words", "Hundred", "Batch", "StrictLarge", "Projective", "Periods")
    for name in ("PositiveEight", "Periods", "Range", "Sharp.Result", "Sharp.Overlap",
                 "Even.Result", "Conditional", "Moment.Result"):
        separate(name, "Companion", "Switch", "Table", "Cusp")
    for name in ("Conditional", "Moment.Result"):
        separate(name, "Words")
    separate("Moment.Result", "Batch")
    for name in ("Gram.Verified", "Switch.Verified", "Table.Entries"):
        separate(name, "Companion.Board", "Periods")
    separate("Gram.Result", "Switch", "Table", "Periods")
    separate("Switch.Result", "Table", "Periods")
    print("PASS source import checks,", len(all_modules), "project modules,", len(short), "short")


def main_results():
    readme = body("README.md")
    intro = body("paper/introduction.tex")
    abstract, statements = intro.split(r"\section{Statements and scope}")
    formula = r"46900\cdot2^{189}-1"
    form = r"15x^2+19y^2+26z^2"
    has(body("paper/octahedral.tex"), r"\newcommand{\qform}{"+form+"}")
    has(body("lean/Pollock/Seven.lean"), "def ternary (x y z : ℕ) : ℕ := 15*x^2+19*y^2+26*z^2")
    has(abstract, "unconditionally", "every positive integer", "at most eight", "221", "220",
        r"1\le n\le B_7", r"B_7=\Bseven", r"n>\Nzero="+formula, "hypotheses (G)",
        r"finite interval $(B_7,\Nzero]$ open", r"n\ge56\cdot10^{29}", r"n\ge251")
    has(statements, r"\label{th:eight}", r"n\ge1$ belongs to $\Rep_8$", "221", "68", "220",
        r"\label{th:seven}", r"Under Hypothesis G, every integer $n>\Nzero$",
        r"\Nzero="+formula, r"\label{th:finite}", r"1\le n\le B_7", r"B_7=\Bseven",
        r"B_4=\Bfour", r"251\le n\le B_7", "85", "250", r"finite gap $(B_7,\Nzero]$ open",
        "14820", "even levels dividing $7410$", "quadratic twists", "symmetric squares")
    has(readme, formula, form, "每个正整数都能写成至多八个八面体数之和", "无条件", "68", "85",
        "221", "220", "251", "250", r"若 $n\gt N_0^{(7)}$", r"$1\le n\le B_7$",
        r"$251\le n\le B_7$", r"有限缺口 $(B_7,N_0^{(7)}]$", "二次扭曲", "对称平方",
        "14820", "7410", "C++", "GRH", "Lean", "Chen")
    st = body("lean/AuditStatements.lean")
    has(st, "∃ f : Fin k → ℕ, n = ∑ i, (2*(f i)^3+f i)/3",
        "(∃ x y z : ℕ, x^2+y^2+z^2 = n) ↔ ¬∃ a b : ℕ, n = 4^a*(8*b+7) := Gram.three_squares",
        "x*(x+1)/2+y*(y+1)/2+z*(z+1)/2 = k := gauss",
        "padded 7 17 ∧ ¬ padded 6 17", "¬ positive 7 250", "padded 7 0",
        "∀ a : Waibel.Average, Waibel.petersson a < 1890000000", "Gamma0 29640).index = 80640",
        "Waibel.clears n ↔ 29640 ∣ n", "Waibel.Genus q → q.gram.det = 59280",
        "∀ m, m%2 = 1 → 10^40 ≤ m → form m",
        "∀ m, (m%8 = 2 ∨ m%8 = 4) → 10^20 ≤ m → form m",
        "∃ f : Fin k → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, (2*(f i)^3+f i)/3",
        "∀ n, 1 ≤ n → padded 8 n := theorem1",
        "∀ n, 221 ≤ n → positive 8 n := theorem1_positive",
        "¬ positive 8 220 := sharp_eight",
        "Strict.exceptions8.card = 68 ∧ Strict.exceptions.card = 85 ∧ 250 ∈ Strict.exceptions",
        "N₀ = 46900*2^189-1", "B₇ < N₀", "10^44 ≤ B₇ := Sharp.overlap",
        "Words.PositivePassed 65285684 B₄ → ∀ F, Sharp.Input F → Sharp.GrenieMolteni → GRH F →"
        " ∀ n, 1 ≤ n → padded 7 n := Sharp.sieved_seven",
        "∀ F, PeriodInput F → GRH F → ∀ n, 46900*2^189-1 < n → positive 7 n := theorem2_positive",
        "Words.PositivePassed 65285684 B₄ → ∀ n, 1 ≤ n → n ≤ B₇ → padded 7 n := theorem3",
        "Words.PositivePassed 65285684 B₄ → ∀ n, 251 ≤ n → n ≤ B₇ → positive 7 n := large_interval",
        "Companion.JonesPall → Companion.Board → ∀ n, 1 ≤ n → padded 7 n := Companion.board_seven",
        "Companion.forms.length = 95 ∧ Companion.forms.Nodup",
        "Companion.Represents f 1 n ℤ := Switch.jonesPall",
        "Companion.Represents f 1 n ℤ := Gram.verified",
        "(a,b,c) ∈ Switch.triples → ∀ n : ℕ",
        "∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := Switch.congruences",
        "∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := Switch.at_powers",
        "[MOD 120*n]) ↔ (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := Switch.single",
        "[MOD C*n]) → ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) ↔ 120 ∣ C := Switch.optimal")
    for namespace, board in (("Switch", "Companion.Board"), ("Gram", "Gram.Board")):
        has(st, board+" → ∀ n, 1 ≤ n → padded 7 n := "+namespace+".board_seven",
            board+" → ∀ n, 251 ≤ n → positive 7 n := "+namespace+".board_positive",
            board+" → ∀ n, 1 ≤ n → (¬ positive 7 n ↔ n ∈ Strict.exceptions) := "
            +namespace+".board_exceptions")
    has(body("companion/checking.tex"), "finite covering test", "95 forms",
        "81 forms", "Switch.jonesPall", "Gram.verified", "remain external")
    has(body("companion/switches.tex"), "all 95", "88 transfers", "379 return matrices",
        "38982 residue vectors", "Switch.congruences", "Switch.single", "Switch.optimal")
    has(readme, "证明全部 95 个 Jones–Pall 型的正则性", "有限覆盖前提", "只需检验模 $120n$", "最小正乘数恰为 $120$",
        "有限覆盖的执行仍在 Lean 内核之外", "All 95 regularity statements are proved in Lean")
    for name, level in (("Family", "N ∣ 14820"), ("Even/Hypothesis", "2 ∣ N → N ∣ 7410")):
        source = body("lean/Pollock/"+name+".lean")
        require(source.count(level) >= 3, "levels")
        has(source, "CriticalLine χ.LFunction", "CriticalLine (F.std f)",
            "χ^2 = 1 → CriticalLine (F.twist f χ)", "CriticalLine (F.adj f)")
    has(body("lean/Pollock/Family.lean"), "0 < z.re → z.re < 1 → f z = 0 → z.re = 1/2")
    has(st, "Artin.Data D q qt qa → qt = D^2", "Artin.Data D q qt qa → 0 < q → qa ∣ q^2",
        "(P.data i).qt.factorization 2 = 6", "(P.data i).qt.factorization 2 = 2*b+2")
    has(body("lean/Pollock/Poisson/Spectrum.lean"),
        "strip : ∀ j, 0 < (z j).re ∧ (z j).re < 1", "zeros : ∀ j, F (z j) = 0")
    for mod, use in (("Periods", "Sharp/Explicit"), ("Even/Packet", "Even/Packet")):
        packet = body("lean/Pollock/"+mod+".lean")
        head = packet.split("baseSource :", 1)[1].split("def ", 1)[0]
        has(packet, "adjDerivative : ∀ i, Explicit.Derivative", "Jensen.Chi.oddSpectrum",
            "adjCompletion : ∀ i, Jensen.Completed")
        has(head, "Jensen.LData .standard (L (level i)/2)",
            "Jensen.LData .standard (L (data i).qt/2)",
            "2*(data i).c p k", "2*(data i).ct p k")
        for old_input in ("etaSpectrum : Poisson.Spectrum", "adjSpectrum :", "baseSource : ∀ i, Explicit.Source",
                          "baseContour :", "twistContour :", "Poisson.Formula", "Contour.Formula",
                          "adjEuler :", "structure Identities", "Poisson.Trace"):
            require(old_input not in packet, "unexpected explicit formula input")
        formulas = body("lean/Pollock/"+use+".lean")
        has(formulas, "theorem Identities.formula (P :", "X := 121", "X := 900",
            "((P.baseSource i).source g).trace g", "((P.twistSource i).source g).trace g",
            "(P.adjDerivative i).euler", "(Explicit.dirichlet P.eta).euler")
    has(body("lean/Pollock/Periods.lean"), "((P.baseSource i).source h₁).contour",
        "((P.twistSource i).source h₂).contour", "(P.adjDerivative i).expansions")
    has(body("lean/Pollock/Explicit/Spectrum.lean"), "def Euler", "1/2 < b → HasSum",
        "spectrum : Spectrum A C F", "derivative : Euler F c")
    has(body("lean/Pollock/Explicit/Character.lean"), "strip : ∀ j, 0 < (z j).re",
        "poleCount q * residues b", "zero : ∀ j, χ.LFunction (z j) = 0")
    has(st, "Sharp.Input F = PeriodInput F", "Explicit.Character.Hadamard.tents",
        "Explicit.Derivative.expansions", "D.Identity (H.window L)",
        "CriticalLine F → ∀ {X : ℕ}, 1 < X → Formula T.spectrum X c",
        "1 < X → Chandee.Contour.Formula q X F c")
    has(body("lean/Pollock/Jensen/Automorphic.lean"), "growth : Slow G", "symmetry :",
        "holomorphic : Differentiable ℂ F", "boundary : ∀ z : ℂ, 1 ≤ z.re → F z ≠ 0",
        "h.matching.series g h.rise")
    has(body("lean/Pollock/Jensen/Data.lean"), "produce hp hδ hc hr (slow hp hr) (g χ)",
        "(h.completed.spectrum g).some")
    has(st, "Jensen.Chi.hadamard", "Jensen.Chi.slow", "Jensen.Completed.spectrum",
        "HasSum (fun y => Jensen.terms F y u) (deriv (Jensen.height F) u)")
    has(body("lean/Pollock/Moment/Result.lean"), "Explicit.Character.Hadamard.tents (Jensen.Chi.hadamard g.dirichlet) g.dirichlet")
    has(st, "qa = (∏ p ∈ q.primeFactors, p)^2", "B.qa.factorization 2 = 2 ∧ B.qa ∣ 7410^2",
        "B.twoData.τ = .tame ∧ 4*B.qa = q^2", "2^flag A 19 * M.stab x * 3^flag A 5 ≤ 24")
    has(body("lean/Pollock/Euler/Artin.lean"), "qa.factorization p = 3 - finrank ℂ (central X)",
        "theorem adj_exact", "theorem adj_type")
    for n in ("0.73818", "1.67947"):
        for doc in ("lean/Pollock/Periods.lean", "lean/README.md", "paper/boundsL.tex", "paper/audit.tex"):
            has(body(doc), "-"+n)
    has(st, "Spin.Genus L ↔ Spin.SpinorGenus L", "Spin.DiagNorm B a ↔ Spin.SpinNorm B a",
        "Spin.Proper B → ∃ a, Spin.Word B a")
    spin = body("lean/Pollock/Spin/Genus.lean")
    has(spin, "DiagNorm (T p) 1", "baseChange R p * T p",
        "theorem genus_iff_spinor (L : Family) : Genus L ↔ SpinorGenus L")
    has(body("paper/audit.tex"), r"Spin.genus\_iff\_spinor", r"Spin.diagonal\_iff")
    mass = body("lean/Pollock/Spectral.lean")
    volume = body("lean/Pollock/Even/Volume.lean")
    require("charts :" not in mass+volume, "stabilizers must use the class action")
    has(mass, "edges : Weights.Scene transport", "Weights.with_line M.edges ha x")
    has(volume, "edges : Edges.Scene transport", "Weights.no_line M.edges ha x")
    has(body("lean/Pollock/Weights/Bound.lean"), "Fintype.card (Colors A b) * 4",
        "2^flag A 19 * Nat.card (GroupAt o) * 3^flag A 5 ≤ 24")
    geometry = body("lean/Pollock/Moment/Analytic.lean").split("structure Geometry", 1)[1]
    geometry, derived = geometry.split("theorem Geometry.target", 1)
    has(geometry, "Canonical.View P.X", "Canonical.Equations P.X",
        "theorem geometry : Geometry P", "Canonical.realization", "P.translations.degree")
    has(derived, "abbrev Input (F : LFamily) : Prop := Even.Input F")
    has(st, "Moment.Input F = Even.Input F", "View X (volume ha X F) := fun ha X F => realization",
        "Moment.Geometry P := Moment.geometry", "Nonempty (Orbit.Chart v d) := plain_exists",
        "Nonempty (Orbit.Chart v d) := marked_exists",
        "Slice K (U C) (Stabilizer.Directions A r)", "Slice (U C) K (Stabilizer.Choices A)")
    has(body("lean/Pollock/Canonical/Classes.lean"), "theorem has_chart", "theorem from_directions")
    has(body("lean/Pollock/Canonical/Measures.lean"), "plainScene standard", "markedScene standard")
    has(body("lean/Pollock/Canonical/Visits.lean"), "theorem destination_test", "def realization")
    has(body("paper/audit.tex"), r"Canonical.charts\_exist", r"Canonical.destination\_test",
        "Canonical.realization", "Orbit.Expansion")
    require("matchRoot" not in geometry, "derive the first trace from Euler data")
    for module in ("Periods", "Even/Packet"):
        packet = body("lean/Pollock/"+module+".lean")
        require(all(s not in packet for s in ("  measure :", "  period :", "  translations :")),
                "derive measure and initial periods from representatives")
        has(packet, "Toric.Equations X frame", "Toric.expansion", "Orbit.Expansion P.X P.frame P.period",
            "Toric.period", "Torus.CST.Formula X.subgroups",
            "Chandee.Tower.eigenvalue q (P.data i)", "Chandee.Tower.action q (P.data i)",
            "Chandee.Tower.same_root q (P.data i) h")
        require("  operator :" not in packet and "  hecke :" not in packet,
                "compute the normalized eigenvalue")
    has(st, "Finite (Site S C)", "t.val.val.Restricted ∧ site S C t = z",
        "Law S C ν → ∀ f, (∫ ω, f (projection S C ω) ∂ν) = mean S C f",
        "P.period = Toric.period (Toric.odd q)", "P.period = Toric.period (Toric.even q")
    has(body("paper/lattice.tex"), r"\label{eq:sites}")
    has(body("paper/audit.tex"), r"Toric.integral\_period", r"Toric.finite\_sites")
    avg = body("lean/Pollock/Orbit/Average.lean")
    data, implementation = avg.split("namespace Average", 1)
    has(data, "X.Equation", "finite : ∀ a, Action.Restricted (torus a)")
    require(all(s not in data for s in ("localValues", "afterClass", "beforeClass")),
            "derive the translated labels and values")
    has(implementation, "X.eigen", "A.X.realizes", "def localValues")
    has(st, "∑ i : Translations s", "Powers.poly p (z p) (s.factorization p)",
        "Chandee.Tower.same_root")
    has(body("paper/audit.tex"), "Orbit.Chart.eigen", "Chandee.Tower.same")
    require(all(s not in geometry for s in ("Marking", "Fibers", "Returning", " ≃ ", "Circuit.Table", "Neighbors")),
            "target and return counts must be derived")
    has(derived, "u.target.marking ha", "r.fibers ha cp", "Canonical.neighborMatrix", "u.table")
    has(body("lean/Pollock/Canonical/Rows.lean"), "theorem degree", "theorem row_eq",
        "theorem real_row")
    has(body("lean/Pollock/Canonical/Projection.lean"), "def table", "counts X M w e h b")
    table = body("lean/Pollock/Circuit/Table.lean")
    has(table, "tally : ∀ B : Local v", "∑ i : Orbit.Index v.p",
        "theorem counted : R.T.loops = Nat.card R.chart.Returning + v.p")
    has(body("lean/Pollock/Circuit/Returns.lean"),
        "W.Visits ≃ W.Returning × u.GroupAt", "Reps A v.p ≃ W.Returning × Reps A 1")
    has(body("paper/audit.tex"), "Circuit.Table.fibers", "Circuit.Window.rows")
    print("PASS main statements, form, input families and quantifiers")


def numbers():
    readme = body("README.md")
    intro = body("paper/introduction.tex")
    tex = body("paper/bounds.tex")
    st = body("lean/AuditStatements.lean")
    b4, steps = parameters()
    b7 = steps[-1][-1]
    has(st, "B₄ = oct 302 + oct 981 + oct 7184 + oct 53089 := by decide +kernel",
        "B₇ = oct 302 + oct 981 + oct 7184 + oct 53089 + oct 7071066 +"
        " oct 10855924171 + oct 653039685519817 := by decide +kernel")
    for text in (readme,body("paper/finite.tex")):
        has(text, r"B_4=O_{302}+O_{981}+O_{7184}+O_{53089}")
    has(st, f"B₄ = {b4} := by decide +kernel", f"B₇ = {b7} := by decide +kernel",
        f"N₀ = {46900*2**189-1} := by decide +kernel")
    require(10**44 <= b7 < 46900*2**189-1 < 368*10**59, "threshold comparison")
    b4tex = re.search(r"\{\\Bfour\}\{(.+)\}", tex)[1]
    has(readme, "B_4="+b4tex, "B_7="+str(b7), *[f"${j}$" for _, j, _ in steps])
    has(body("lean/Pollock/Smooth.lean"), "def threshold : ℕ := 46900*2^189")
    end8 = list(greedy(SMALL, 4))[-1][-1]
    require(end8 > 10**31, "curve overlap")
    for document in [readme, body("lean/Pollock/Hundred.lean"), body("paper/finite.tex")]:
        has(document, str(end8))
    for name, top, low in [("strict", 5743135375240498142992904298156, 56*10**29),
                           ("batch", 13892691895960432335033106033033339, 135*10**32)]:
        require(low <= top, "analytic overlap")
        has(tex, r"\newcommand{\B"+name+"}{"+str(top)+"}")
        has(readme, str(top))
        has(st, f"n ≤ {top} → positive 7 n", f"n ≤ {top} → padded 7 n")
    for name, input_name, hyp, bound, typeset in [
        ("Sharp", "GrenieMolteni", "GRH", "10^44", "10^{44}"),
        ("Even", "PrimeIdeal", "SquarefreeGRH", "135*10^32", r"135\cdot10^{32}"),
        ("Moment", None, "SquarefreeGRH", "56*10^29", r"56\cdot10^{29}")]:
        analytic = f"{name}.{input_name} → " if input_name else ""
        test = f"∀ F, {name}.Input F → {analytic}{hyp} F →"
        has(st, test+f" ∀ n, {bound}-1 < n → positive 7 n")
        if name != "Sharp":
            has(st, test+" ∀ n, 1 ≤ n → padded 7 n", test+" ∀ n, 251 ≤ n → positive 7 n")
        has(intro, typeset)
        has(readme, typeset)
    with localcontext() as ctx:
        ctx.prec = 60
        for start, ratio in [(46900*2**189, 70500), (56*10**29, 141000)]:
            require(Decimal(10**7)/Decimal(start).ln() > ratio, "logarithmic comparison")
            has(intro, ">"+str(ratio))
            has(readme, str(ratio))
    print("PASS inclusive endpoints, conditional refinements and comparisons")


def companion_results():
    st = body("lean/AuditStatements.lean")
    readme = body("README.md")
    guide = body("companion/README.md")
    tex = body("companion/checking.tex")
    has(st, "Table.triples = Switch.triples ++",
        "[(1,12,36),(1,1,21),(1,21,21),(1,9,21),(3,7,63),(3,3,7),(3,7,7)]",
        "Table.entries.length = 102 ∧ Table.entries.Nodup",
        "Companion.Represents f 1 n ℤ := Table.regular", "([2,3,5,7] : List ℕ)",
        "n = a*x^2+b*y^2+c*z^2 := Table.at_powers",
        "[MOD 840*n]) ↔ (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := Table.single",
        "[MOD C*n]) → ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) ↔ 840 ∣ C := Table.optimal")
    has(tex, r"\input{regularity}", r"\input{switches}", r"\input{table}", "all 102 entries",
        "For each list, both programs finished all 128 strips")
    has(body("companion/regularity.tex"), "152622", r"r\equiv22g\pmod h")
    has(body("companion/table.tex"), "102 triples", "Table.regular", "Table.single",
        "Table.optimal", "840", "241", "432", "15390", "Table.bounded",
        r"Table.profile\_iff")
    has(st, "Table.pass a b c n ↔ ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := Table.bounded",
        "Table.count_bound", "Table.local_iff", "Table.profile_iff",
        "¬ Table.pass 1 21 21 241", "Table.pass 1 1 1 (8*10^100+3)", "¬ Table.pass 1 1 1 (4^20*7)")
    has(st, "Table.Valid n s →", ":= Table.seven", "∃ s : Table.Certificate, Table.Valid n s",
        ":= Table.from_board", "positive 7 (B₇+1) := Table.next_integer",
        "positive 7 N₀ := Table.threshold", "positive 7 (N₀+1) := Table.above_threshold")
    has(tex, r"Table.next\_integer", "Table.threshold", r"Table.above\_threshold",
        "certificate.py", "4035610162193287740189930929")
    for doc in (readme, guide, body("lean/README.md")):
        has(doc, "102", "95", "81", "120", "840", "432", "B_7+1", "N_0^{(7)}+1")
    for count, end in [(95, ""), (81, "81")]:
        for machine, method in [("roots", "Taylor"), ("products", "Product")]:
            base = machine+end+".csv"
            lines = body("companion/"+base).splitlines()
            require(lines[-1] == "PASS", base+" incomplete")
            r = [list(map(int, line.split(","))) for line in lines[1:-1]]
            require(all(len(row) == 9 for row in r) and {v[0] for v in r} == set(range(128)),
                    base+" row shapes")
            require(max(row[1] for row in r) == 10, base+" level")
            require(all(0 <= n < 2**31 for row in r for n in row), base+" counter range")
            a, b, c, d = [sum(row[i] for row in r) for i in (2, 3, 6, 5)]
            depth = max(row[8] for row in r)
            has(guide, f"|{count}|[{method}]({base})|128|{a:,}|{c:,}|{d:,}|0|")
            data = [f"{v:,}".replace(",", r"\,") for v in (a, b, c, d, depth)]
            has(tex, f"{count}&{method}&"+"&".join(data)+r"\\")
    print("PASS statements for 102 entries and reported counts for the four external traversals")


if __name__ == "__main__":
    markdown()
    imports()
    main_results()
    numbers()
    companion_results()
