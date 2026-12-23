"""Check all manuscript locations, declarations, and the recorded replay graph."""
from pathlib import Path
from collections import Counter, defaultdict
import argparse
import csv
import gzip
import hashlib
import json
import re
import runpy
import zipfile

here = Path(__file__).resolve().parent
base = here.parent / "lean4_exit1"
MANUSCRIPT_LINK = "../../research/manuscripts/paper1_submit_20261223/"
tools = runpy.run_path(str(here / "verify.py"))
require = tools["require"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


FILES = {"forum": "P1_FORUM_PI_clean", "journal": "P1_JOURNAL_READY_clean",
         "arxiv": "P1_ARXIV_clean"}
ARCHIVE = "P1_ARXIV_SOURCE_clean.zip"
MEMBER = "main.tex"
HEADER = ["Item", "TeX label", "Title", "Forum lines", "Proof lines",
          "Library (lean4_exit1)", "Supplement (paper1_submit_20261223)", "Derivation"]


def default_manuscript_dir():
    if len(here.parents) < 2:
        raise RuntimeError("Default manuscript path unavailable from this directory; pass --manuscript-dir <path> or --lean-only")
    return here.parents[1] / "research/manuscripts/paper1_submit_20261223"


def editions(paper):
    data = {k: (paper / (stem + ".tex")).read_bytes() for k, stem in FILES.items()}
    require(b"\r" not in data["arxiv"], "arXiv source must use LF")
    with zipfile.ZipFile(paper / ARCHIVE) as z:
        require(z.namelist() == [MEMBER] and z.read(MEMBER) == data["arxiv"], "arXiv bytes")
    report = {}
    blocks = []
    for tag, raw in data.items():
        text = raw.decode("utf8")
        matches = environments(text)
        core = text[text.index(r"\paragraph{One pairing for the whole family.}"):
                    text.index(r"\subsection*{Limitations and open problems}")]
        appendix = text[text.index(r"\section{Notation at a glance}"):
                        text.index(r"\begin{thebibliography}")]
        higher = text.split(r"\item \emph{Higher-order derivative covers.}")[1].split(r"\end{enumerate}")[0]
        shared = [core, appendix, higher]
        require(all(shared) and len(matches) == 181, tag)
        report[tag] = dict(tex_sha256=sha(raw), shared_body_and_appendices=[sha(x.encode()) for x in shared])
        blocks.append(([m[0] for m in matches], shared))
    require(blocks[0] == blocks[1] == blocks[2], "Edition mismatch")
    files = [s + ".tex" for s in FILES.values()] + [ARCHIVE, "P1_ARXIV_clean_preview.pdf",
             "P1_FORUM_PI_clean.pdf", "P1_JOURNAL_READY_clean.pdf",
             "verification/order_four.py", "verification/order_four.json"]
    report["artifacts"] = {name: {"sha256": sha((paper / name).read_bytes())} for name in files}
    return report


def environments(text):
    return list(re.finditer(r"\\begin\{(theorem|proposition|lemma|example|proof)\}(.*?)\\end\{\1\}", text, re.S))


def locations(text):
    matches = environments(text)
    def lineno(offset):
        return text.count("\n", 0, offset) + 1
    def span(m):
        return f"{lineno(m.start())}-{lineno(m.end())}"
    statements, proofs = {}, {}
    counts = Counter()
    for m in matches:
        kind, body = m[1], m[2]
        if kind == "proof":
            tag = re.match(r"\[Proof of (?:Theorem|Proposition)~\\ref\{([^}]+)\}", body)
            key = tag[1] if tag else previous
            require(key not in proofs and key in statements, key)
            proofs[key] = span(m)
            continue
        counts[kind] += 1
        code = kind.title() + " " + str(counts[kind])
        label = re.search(r"\\label\{([^}]+)\}", body)
        previous = label[1] if label else code
        require(previous not in statements, previous)
        statements[previous] = (code, span(m))
        if kind == "example":
            proofs[previous] = span(m)
    require(len(statements) == len(proofs) == 94 and statements.keys() == proofs.keys(), "Environment census")
    result = {code: (key if key != code else "", place, proofs[key])
              for key, (code, place) in statements.items()}
    for code, first, last in [
        ("Intro", "To see what a dimension count misses", r"$\partial_{1j}P$ by Glynn's identity."),
        ("Order 2", r"exact Chow rank equality $\operatorname{ChowRank}_K", "lower bound two for an exact expansion."),
        ("17(4)", "For $n=4$, the minimum number of products covering", "a lower bound of four, a contradiction.")]:
        require(text.count(first) == text.count(last) == 1, code)
        place = f"{lineno(text.index(first))}-{lineno(text.index(last, text.index(first)))}"
        result[code] = ("", place, place)
    return result, counts


def markdown(entries):
    root = MANUSCRIPT_LINK
    parts = ["# Paper 1 英文证明与 Lean 4 逐项对照",
             f"[英文复验指南](README.md) · [英文 PDF]({root}P1_FORUM_PI_clean.pdf) · [表格](PROOFS.tsv) · [结构化审阅](SEMANTICS.json)",
             "按 Forum 版顺序列出 83 个引理、1 个命题、3 个定理、7 个例子和 3 处正文论证。例子和正文论证的陈述与证明共用同一行段。",
             "“吻合”指直接对应。“分步推出”指组合多条声明得到结论。“已核对”指已核查下列条件和推导，具体范围见各项说明。角色只描述依赖关系。“独立”也包括在正文主线之外另证的更一般版本和边界情形。",
             "源码标签 `文件名.声明名` 仅为文件定位简写，并非 Lean `#check` 全限定名；需要执行 `#check` 时请打开对应文件查看 `namespace`，或参考 `README.md` 与 `checks.json`。"
             "括号标出重放依赖图中的路径，含类型与定义依赖。标量指定理 1、2，覆盖指定理 3，四阶指二阶导覆盖最小值，联合指乘积见证形式的联合声明，独立指这些路径之外的证明。"]
    roles_zh = dict(scalar="标量", cover="覆盖", four="四阶", joint="联合", auxiliary="独立")
    for e in entries:
        title = e["item"]
        for en, zh in {"Lemma":"引理", "Theorem":"定理", "Proposition":"命题", "Example":"例",
                       "Intro":"引言删项", "Order 2":"二阶特例", "17(4)":"第 17 节第 (4) 项"}.items():
            title = title.replace(en, zh)
        parts.append("## " + title + "　" + e["title"])
        def link(label, span):
            return f"[{label} {span}]({root}P1_FORUM_PI_clean.tex#L{span.split('-')[0]})"
        line = link("英文原文", e["statement"])
        if e["statement"] != e["proof"]:
            line += " · " + link("证明", e["proof"])
        parts.extend([line + " · 本次核对为**" + e["review"] + "**",
                      "**前提与范围**　" + e["hypotheses"], "**推导**　" + e["derivation"]])
        for key, label, prefix in [("library", "原工程", "../lean4_exit1/"), ("supplement", "补充证明", "")]:
            links = []
            for ref in e[key]:
                path, row, name = re.fullmatch(r"(.+\.lean):(\d+) (\S+)", ref).groups()
                role = "、".join(roles_zh[t] for t in e["proof_paths"][ref])
                links.append(f"[`{Path(path).stem}.{name}`]({prefix}{path}#L{row})（{role}）")
            if links:
                parts.append("**" + label + "**　" + " · ".join(links))
    return "\n\n".join(parts) + "\n"


def documents(records, names, log, manuscript, check_alignment):
    all_names = {n for ns in names.values() for n in ns}
    axioms = {a for line in log.splitlines() if line.startswith("AUDIT|")
              for a in line.split("|")[-1].strip("[]").split(", ")}
    for path in here.rglob("*"):
        if path.is_file() and path.name not in {"checks.json", "clean-baseline.json", "replay.txt.gz"}:
            require(not re.search(rb"paper1_recheck\w+|_lean\.(?:tex|pdf)|corrections\.json", path.read_bytes()), str(path))
    links = lean_links = 0
    checked = set()
    public = ["README.md", "README_ZH.md", "PROOFS.md", "PROOFS.tsv", "SEMANTICS.json"]
    if check_alignment:
        public.append("alignment.json")
    for file in public:
        doc = (here / file).read_text("utf8")
        require(not re.search(r"paper1_recheck\w+|_lean\.(?:tex|pdf)|corrections\.json|\bR(?:[1-9]|1\d|2[01])\b"
                              r"|REVISION\.md|changes\.diff|line_edits\.json|paper1_line[_]20261223|recorded_edits|indexed_revisions|三版|原英文|原稿|原书面|英文改为", doc), file)
        if not file.endswith(".md"):
            continue
        if file == "PROOFS.md":
            require(doc == markdown(records), "Markdown correspondence")
        else:
            for name in re.findall(r"`([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+)`", doc):
                if not name.endswith((".lean", ".pdf", ".json", ".py", ".md", ".gz", ".tsv", ".tex", ".zip")):
                    require(name in all_names or name in axioms, name)
                    checked.add(name)
        for label, href in re.findall(r"\[([^\]\n]+)\]\(([^)\n]+)\)", doc):
            if href.startswith(("https://", "http://")):
                continue
            path, sep, anchor = href.partition("#")
            if path.startswith(MANUSCRIPT_LINK):
                if manuscript is None:
                    continue
                target = manuscript / path.removeprefix(MANUSCRIPT_LINK)
            else:
                local = path.removeprefix("../lean4_exit1/")
                require(not Path(local).anchor and ".." not in Path(local).parts, href)
                target = here / path
                lean_links += 1
            require(target.is_file(), href)
            links += 1
            if sep:
                lines = target.read_text("utf8").splitlines()
                require(re.fullmatch(r"L[1-9]\d*", anchor) and int(anchor[1:]) <= len(lines), href)
                if path.endswith(".lean"):
                    name = label.strip("`")
                    mod = path.removeprefix("../lean4_exit1/")[:-5].replace("/", ".")
                    simple = name.split(".")[-1]
                    if re.fullmatch(r"[A-Za-z_][\w.]*", name):
                        require(simple in lines[int(anchor[1:])-1], href)
                        if file != "PROOFS.md" and "." in name:
                            require(name in names[mod], name)
                            checked.add(name)
                        else:
                            require(any(n.split(".")[-1] == simple for n in names[mod]), name)
    return links, lean_links, sorted(checked)


def proof_paths(log, indexed=()):
    """Classify references by the replayed graph, including type dependencies."""
    graph = defaultdict(set)
    for line in log.splitlines():
        if line.startswith("LINK|"):
            _, name, dependency = line.split("|")
            graph[name].add(dependency)

    def closure(*roots):
        seen, todo = set(roots), list(roots)
        while todo:
            fresh = graph[todo.pop()] - seen
            todo.extend(fresh)
            seen.update(fresh)
        return seen

    require({"Paper1.Sampling.pinned_sizes", "Perm86.P2.repin"}
            <= closure("Paper1.Sampling.pinned_mean"), "Missing child-layer estimate")
    require("Paper1.Cross.oriented" in closure("Paper1.cross_bounds"), "Missing axis argument")
    scalar = closure("Paper1.independent_rank", "Paper1.independent_weights")
    cover = closure("Paper1Check.cover_statement", "Paper1.first_bridge",
                    "Perm86.TopLevel.Main_T")
    minimum = closure("Paper1.exact_seven_raw")
    joint = closure("Paper1.Paper.statement")
    require(scalar <= joint and cover <= joint, "Disjoint proof targets")
    return {"scalar": scalar, "cover": cover, "four": minimum, "joint": joint,
            "indexed": closure(*indexed)}


def roles(name, paths):
    result = [tag for tag in ("scalar", "cover", "four") if name in paths[tag]]
    return result or (["joint"] if name in paths["joint"] else ["auxiliary"])


def validate(lean_only=False, manuscript_dir=None, *, check_alignment=True):
    require(not (lean_only and manuscript_dir is not None), "Conflicting modes")
    manuscript = None
    if not lean_only:
        if manuscript_dir is None:
            manuscript_dir = default_manuscript_dir()
        manuscript = Path(manuscript_dir).resolve()
    for file, digest in (
        ("checks.json", "354af42b53ef12ef2b81cd87b7934b39a00e4983f06548389101e2ea49cc8e7d"),
        ("clean-baseline.json", "abc47e9346bb338d7b9c43ef229ded3b4de12dff49014f8c75514041e69194ff"),
    ):
        require(sha((here / file).read_bytes()) == digest, file)
    check = json.loads((here / "checks.json").read_bytes())
    library, supplement, hashes, _ = tools["sources"]()
    require(hashes == check["supplement_sha256"], "Lean source mismatch")
    require(check["rebuilt_library"] and check["diagnostics"] == 0, "Missing clean run")
    previous = json.loads((here / "clean-baseline.json").read_bytes())
    require(previous["rebuilt_library"] and previous["replay"] == "REPLAY|756|17073|40"
            and previous["supplement_sha256"] == {k: v for k, v in hashes.items() if k not in {"LCenter","LDiagonal","LJohnson","LSampling"}}
            and all(previous[k] == check[k] for k in ("lean", "dependencies_git", "source_tree_after_lf")),
            "Changed baseline")
    with gzip.open(here / "replay.txt.gz", "rt", encoding="utf-8") as stream:
        log = stream.read()
    summary = tools["summarize"](log, library, supplement)
    require(all(check[k] == v for k, v in summary.items()), "Replay record mismatch")
    paths = proof_paths(log)
    require(sha((here / "replay.txt.gz").read_bytes()) == "a2b8673cf2c7bb80bfaf12fedfbb5190b342b16c29464c27a1e5013dcd14be35", "Replay archive")
    names = defaultdict(list)
    helpers = set()
    for line in log.splitlines():
        if line.startswith("AUDIT|"):
            _, mod, name, *_ = line.split("|")
            names[mod].append(name)
        if line.startswith("HELPER|"):
            helpers.add(line[7:])

    places = None
    if manuscript is not None:
        report_bytes = (manuscript / "verification/checks.json").read_bytes()
        report = json.loads(report_bytes)
        require(report == editions(manuscript), "Public manuscript inventory mismatch")
        places, counts = locations((manuscript / "P1_FORUM_PI_clean.tex").read_text("utf8"))
    with (here / "PROOFS.tsv").open(encoding="utf-8-sig", newline="") as stream:
        header, *rows = csv.reader(stream, delimiter="\t")
    records = json.loads((here / "SEMANTICS.json").read_bytes())
    require(header == HEADER and len(rows) == len(records) == len({e["item"] for e in records}) == 97, "Index census")
    require(len(hashes) == 100, "Supplement census")
    links, lean_links, qualified = documents(records, names, log, manuscript, check_alignment)
    if places is not None:
        require([e["item"] for e in records] == sorted(places, key=lambda k: int(places[k][1].split("-")[0])), "Order")
    for entry, row in zip(records, rows):
        code, _, title, place, proof, old, new, note = row
        require([entry[k] for k in ("item", "title", "statement", "proof", "derivation")]
                == [code, title, place, proof, note], code)
        require(" | ".join(entry["library"]) == old and " | ".join(entry["supplement"]) == new, code)
        require(entry["hypotheses"] and entry["review"] in {"吻合", "已核对", "异证同结论", "分步推出"}, code)
        require(set(entry) == set("item title statement proof review hypotheses derivation library supplement proof_paths".split()), code)
    linked = set()
    total = 0
    for entry, (code, label, title, place, proof, old, new, note) in zip(records, rows):
        mapping = {}
        require(title and (old or new) and note, code)
        require("](" not in note, code)
        if places is not None:
            require(places.pop(code) == (label, place, proof), code)
        for folder, refs in [(base, old), (here, new)]:
            for ref in filter(None, refs.split(" | ")):
                path, row, name = re.fullmatch(r"(.+\.lean):(\d+) (\S+)", ref).groups()
                mod = path[:-5].replace("/", ".")
                modules = library if folder == base else supplement
                require(mod in modules and modules[mod] == folder / path and int(row) > 0, ref)
                src = modules[mod].read_text("utf-8").splitlines()[int(row)-1]
                decl = re.match(r"^\s*(?:(?:private|noncomputable) )?(?:theorem|def|structure) "
                                r"((?:\w+\.)*\w+)(?=\s|$)", src)
                require(decl and (decl[1] == name or decl[1].endswith("." + name)), "Wrong declaration line " + ref)
                candidates = [n for n in names[mod] if n == name or n.endswith("." + name)]
                require(len(candidates) == 1 and candidates[0] not in helpers, ref)
                total += 1
                linked.add(candidates[0])
                mapping[ref] = roles(candidates[0], paths)
        require(mapping == entry["proof_paths"], "Dependency classification " + code)
        require(len(mapping) == len(entry["library"]) + len(entry["supplement"]), "Repeated reference " + code)
    require(len(linked) == 874, "Declaration census")
    require(total == 997, "Source reference census")
    indexed = proof_paths(log, linked)["indexed"]
    require(not (indexed & helpers), "Index depends on excluded helper")
    additions = {n for m in ("LSampling", "LCenter", "LJohnson", "LDiagonal")
                 for n in names[m] if n in summary["supplement_theorems"]}
    require(len(additions) == 12 and additions <= linked, "Unindexed supplement")
    require(not places, "Unindexed text")
    require(set(tools["DETAILS"]) <= linked, "Missing new theorem")
    require("Paper1.Paper.output_four" in linked & set(summary["supplement_theorems"]),
            "Missing trace example")
    require({"Paper1.Paper.statement", "Paper1.Paper.all_relations", "Paper1.Paper.recover_slots",
             "Paper1.Paper.weighted_iff", "Paper1.Paper.complete_iff"} <= paths["joint"],
            "Joint proof without the advertised implications")
    require(not paths["four"] & {"Perm86.TopLevel.Main_M", "Perm86.TopLevel.Main_W",
                                 "Perm86.TopLevel.Main_T"}, "Order-four proof uses a threshold")
    index = {entry["item"]: entry["proof_paths"] for entry in records}
    require(index["Lemma 30"].get("PermExit1P2/RootLog.lean:74 rootEntropy") == ["scalar", "cover"],
            "Lemma 30 entropy bound")
    for number, ref in (
        (45, "PermExit1/MergeBook.lean:88 reads"),
        (45, "PermExit1P3/Order.lean:58 greedy"),
        (51, "PMark.lean:17 marked"),
        (53, "PTail.lean:20 pairing"),
        (54, "PScalarBandFull.lean:75 fullInput"),
        (55, "PScalarBandPair.lean:144 restrictPair"),
        (56, "PDirect.lean:45 of_marked"),
        (57, "PTailMaps.lean:127 input"),
        (61, "PDirectOrder.lean:90 afterVanishing"),
        (63, "PScalarOrder.lean:255 incidence"),
        (64, "PermExit1/F4Order.lean:86 everyArrow"),
        (65, "PermExit1/F4_W.lean:18 oddBlocks"),
        (66, "PDirectEquality.lean:63 coordinates"),
    ):
        require("scalar" in index["Lemma " + str(number)].get(ref, ()), "Missing scalar step " + ref)
    for number in (45, 51, 54, 56, 61, 62, 64, 66):
        bad = [ref for ref in index["Lemma " + str(number)] if ref.startswith((
            "PermExit1P2/Restore.lean:", "PermExit1/MergeSupport.lean:",
            "PermExit1/MergeBatch.lean:", "PermExit1/MergeFinish.lean:"))]
        require(not bad, "Unrelated or stronger assumptions in scalar references " + repr(bad))
    result = dict(rows=len(rows), source_references=total,
                  new_public_theorems=sorted(additions),
                  indexed_closure=len(indexed), indexed_helpers=len(indexed & helpers),
                  review_counts=dict(Counter(e["review"] for e in records)),
                  linked_detailed_theorems=len(tools["DETAILS"]), lean_hashes=len(hashes),
                  lean_markdown_links=lean_links, readme_names=qualified,
                  distinct_replayed_declarations=len(linked), replay=summary["replay"])
    if manuscript is not None:
        result.update(statements=dict(counts), proof_environments=87, prose_claims=3,
                      aligned_editions=len(FILES), markdown_links=links, environments=181,
                      shared_regions=3, manuscript_checks_sha256=sha(report_bytes))
    if check_alignment:
        saved = json.loads((here / "alignment.json").read_bytes())
        if lean_only:
            saved = {k: saved.get(k) for k in result}
        require(saved == result, "alignment.json differs from verified summary")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean-only", action="store_true", help="Check the two sibling Lean directories only")
    mode.add_argument("--manuscript-dir", type=Path, help="Override the manuscript directory in full mode")
    args = parser.parse_args()
    print(json.dumps(validate(args.lean_only, args.manuscript_dir), indent=2))
