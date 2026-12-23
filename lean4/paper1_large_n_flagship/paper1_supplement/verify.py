"""Rebuild the supplement, then replay it and the pinned Paper 1 library together."""
import argparse
import collections
import concurrent.futures as cf
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "lean4_exit1"
FROZEN = "e3c098ff1be0db66d8f1911dfa3ade7e6c213813"
LEAN = "4.36.0"
FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PRIMARY = ["Paper1.exact_seven_raw", "Paper1.paper_one",
           "Paper1.aligned", "Paper1.independent_rank", "Paper1.independent_weights",
           "Paper1.Interleaved.measured", "Paper1.Interleaved.extension",
           "Paper1Check.scalar_from_cover", "Paper1Revision.common_order",
           "Perm86.TopLevel.Main_M", "Perm86.TopLevel.Main_W", "Perm86.TopLevel.Main_T"]
DETAILS = ["Paper1." + t for t in (
    "first_rank_of_expression", "board_variable_count", "strict_two_step_shadow",
    "coarse_alternative", "slot_powers", "circuit_example", "trace_product_real",
    "both_normalizations", "exchange_row_independent", "conditional_score",
    "return_from_scores", "chosen_return", "witness_window", "signed_expansion",
    "same_iff", "common_row", "line_local", "Adjoin.invisible", "equality_data",
    "Ordered.target_split", "Ordered.kernel_identity", "Ordered.exact_quotient",
    "Tangent.normalized_exists", "Tangent.normalized_unique")]
DETAILS += ["Paper1.Paper." + t for t in (
    "products_iff", "recover_slots", "line_iff", "complete_iff", "weighted_iff",
    "all_relations", "statement")]


DETAILS += [
    "Paper1.Sampling.binomial_mgf", "Paper1.Sampling.independent_tail",
    "Paper1.Sampling.without_replacement_tail", "Paper1.Center.even_at_layer",
    "Paper1.Center.even_both", "Paper1.small_slice_influence",
    "Paper1.transposition_influence", "Paper1.Paper.diagonal_lower",
    "Paper1.Paper.tangent_dimensions", "Paper1.Paper.output_four"]


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def git_id(kind, raw):
    return hashlib.sha1(kind + b" " + str(len(raw)).encode() + b"\0" + raw).digest()


def tree(p):
    buf = bytearray()
    files = (f for f in p.iterdir() if f.name != ".lake")
    for f in sorted(files, key=lambda x: x.name + ("/" if x.is_dir() else "")):
        value = tree(f) if f.is_dir() else git_id(b"blob", f.read_bytes().replace(b"\r\n", b"\n"))
        buf.extend((b"40000 " if f.is_dir() else b"100644 ") + f.name.encode() + b"\0" + value)
    return git_id(b"tree", bytes(buf))


def sources():
    require(tree(BASE).hex() == FROZEN, "Frozen library source/configuration mismatch")
    audit = (BASE / "PermExit1/AxiomAudit.lean").read_text("utf-8")
    base = {m: BASE / (m.replace(".", "/") + ".lean")
            for m in re.findall(r"^import all (\S+)", audit, re.M)}
    require(len(base) == 660, "Library census")
    more = {p.stem: p for p in sorted(HERE.glob("*.lean"))}
    require(set(more).isdisjoint(base) and "PExact" in more, "Supplement census")
    hashes = {m: hashlib.sha256(p.read_bytes()).hexdigest() for m, p in more.items()}
    forbidden = (r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|"
                 r"ofReduceBool|ofReduceNat|trustCompiler|extern|run_cmd)\b|"
                 r"^\s*(?:partial\b|set_option\s+debug\b)")
    for m, p in (base | more).items():
        require(not re.search(forbidden, p.read_text("utf-8"), re.M), "Unexpected token in " + m)
    return base, more, hashes, audit


def environment(out, cached):
    bin_dir = Path.home() / (".elan/toolchains/leanprover--lean4---v" + LEAN) / "bin"
    exe = bin_dir / ("lean.exe" if os.name == "nt" else "lean")
    libs = [out] + ([cached] if cached else [])
    revs = {}
    for pkg in reversed(json.loads((BASE / "lake-manifest.json").read_bytes())["packages"]):
        name = pkg["name"]
        folder = BASE / ".lake/packages" / name
        rev = subprocess.check_output(["git", "-C", folder, "rev-parse", "HEAD"],
                                      creationflags=FLAGS).decode().strip()
        require(rev == pkg["rev"], f"Unexpected dependency checkout for {name}")
        revs[name] = rev
        libs.append(folder / ".lake/build/lib/lean")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)),
               PATH=str(bin_dir) + os.pathsep + os.environ["PATH"])
    env.pop("LEAN_SRC_PATH", None)
    version = subprocess.check_output([exe, "--version"], env=env, creationflags=FLAGS).decode().strip()
    require("version " + LEAN + "," in version or "version " + LEAN + " " in version, version)
    return exe, env, version, revs


def compile_sources(files, work, exe, env, jobs):
    edges = {m: set(re.findall(r"^(?:(?:public|meta) )?import (?:all )?(\S+)",
                              p.read_text("utf-8"), re.M)) & files.keys()
             for m, p in files.items()}
    order = graphlib.TopologicalSorter(edges)
    height = collections.defaultdict(int)
    for m in reversed(list(graphlib.TopologicalSorter(edges).static_order())):
        for dep in edges[m]:
            height[dep] = max(height[dep], height[m]+1)

    def build(m):
        f = files[m]
        cwd = BASE if f.is_relative_to(BASE) else HERE
        path = f.relative_to(cwd)
        dest = work / "lean" / path.with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        proc = subprocess.run([exe, "-j2", "-o", dest, path], cwd=cwd, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              creationflags=FLAGS)
        (work / (m+".log")).write_bytes(proc.stdout)
        require(not proc.returncode and dest.is_file(), f"{m} failed, see {work}/{m}.log")
        require(not re.search(rb"\b(?:error|warning):", proc.stdout, re.I), f"Diagnostic in {m}")
        return m

    order.prepare()
    ready, running = set(), set()
    count = 0
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready.update(order.get_ready())
            for m in sorted(ready, key=lambda x: (-height[x], x))[:jobs-len(running)]:
                ready.remove(m)
                running.add(pool.submit(build, m))
            done, running = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for item in done:
                m = item.result()
                order.done(m)
                count += 1
                if count % 20 == 0 or m in ("PExact", "PConclusions") or count == len(files):
                    print("Built", count, "/", len(files), m, flush=True)
    require(count == len(files), "Incomplete compilation")


def replay(work, exe, env, audit, modules):
    # The frozen run_cmd audits its entire private environment. In a non-module
    # file plain imports load the private data as well. Check the full census below.
    body = audit[audit.index("open Lean\n"):audit.index("set_option pp.funBinderTypes")]
    extra = [m for m in modules if not m.startswith("PermExit1")]
    names = "#[" + ",".join(chr(96)+m for m in extra) + "]"
    body = body.replace(".any (·.isPrefixOf m)", ".any (·.isPrefixOf m) || " + names + ".contains m")
    body = body.replace("count == 660", f"count == {len(modules)}")
    body += """
  let some a := checked.find? `Paper1.aligned | throwError "Missing direct statement"
  let some b := checked.find? `Paper1.paper_one | throwError "Missing cover-first statement"
  unless a.levelParams == b.levelParams && a.type == b.type do throwError "Different statement"
  IO.println "SAME_TYPE|Paper1.aligned|Paper1.paper_one"
"""
    code = ("import Lean\nimport Lean.Replay\n" +
            "".join(f"import {m}\n" for m in modules) + "\n" + body +
            "".join(f"\n#check @{n}\n#print axioms {n}\n" for n in PRIMARY + DETAILS))
    runner = work / "Replay.lean"
    runner.write_text(code, "utf-8")
    trace = work / "replay.txt"
    with trace.open("wb") as log:
        proc = subprocess.run([exe, "-j8", runner.name], cwd=work, env=env, stdout=log,
                              stderr=subprocess.STDOUT, creationflags=FLAGS)
    require(not proc.returncode, f"Kernel replay failed, see {trace}")
    return trace.read_text("utf-8")


def summarize(log, base, extra):
    require(not re.search(r"\b(?:error|warning):|sorryAx|trustCompiler", log, re.I), "Replay diagnostic")
    nodes, kinds, graph = {}, {}, collections.defaultdict(set)
    skipped, markers = set(), []
    for line in log.splitlines():
        if line.startswith("AUDIT|"):
            _, mod, name, kind, levels, ax = line.split("|")
            require(mod in base or mod in extra, line)
            require(name not in nodes and kind in {"theorem","def","inductive","ctor","rec","opaque"}, line)
            require(set(filter(None, ax[1:-1].split(", "))) <= ALLOWED, line)
            nodes[name] = mod
            kinds[name] = kind
        elif line.startswith("LINK|"):
            _, name, dep = line.split("|")
            graph[name].add(dep)
        elif line.startswith("HELPER|"):
            skipped.add(line[7:])
        elif line.startswith("REPLAY|"):
            markers.append(line)
    require(markers == [f"REPLAY|{len(base)+len(extra)}|{len(nodes)}|{len(skipped)}"], markers)
    require(log.count("SAME_TYPE|Paper1.aligned|Paper1.paper_one") == 1,
            "Missing comparison of replayed types")
    require(skipped <= nodes.keys() and all(n.endswith(("._unsafe_rec", ".ctorIdx._impl"))
                                           for n in skipped), sorted(skipped))
    require(all(n in nodes and edges <= nodes.keys() for n, edges in graph.items()), "Broken edge")
    require(sum(m in base for m in nodes.values()) == 15382, "Missing private library declarations")
    require(sum(nodes[n] in base for n in skipped) == 37, "Base helper count")
    require(set(extra) <= set(nodes.values()), "Missing supplemental declarations")

    def closure(roots):
        visited = set()
        todo = list(roots)
        while todo:
            x = todo.pop()
            if x not in visited:
                visited.add(x)
                todo.extend(graph.get(x, ()))
        require(not (visited & skipped), f"Reachable compiler helper {visited & skipped}")
        return visited

    paths = {}
    for root in PRIMARY:
        require(root in nodes, root)
        reached = closure([root])
        require(f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log, root)
        if root == "Paper1.exact_seven_raw":
            require({"Paper1.lower", "Paper1.saturation_each", "Paper1.perm_four_dim",
                     "Paper1.perm_four_rank", "Paper1.upper_by_deletion", "Paper1.deletion_identity",
                     "Paper1.deletion_polars", "Paper1.second_eq", "Paper1.term_second_le"} <= reached, "Order-four path")
            require(not any(n.startswith("Perm86.TopLevel.") for n in reached), "Threshold dependency")
        if root == "Paper1.paper_one":
            require(set(PRIMARY[-3:]) <= reached, "Missing main theorem")
        if root in {"Paper1.independent_rank", "Paper1.independent_weights"}:
            direct = {"Paper1.Direct.scalar_lower", "Paper1.Direct.run",
                      "Paper1.Arrange.marked", "PermExit1P3C.Scalar.partition_gaps",
                      "PermExit1P3C.Scalar.projection", "Paper1.Passage.passage_at",
                      "Paper1.ScalarBand.batch", "Paper1.Direct.physical"}
            if root == "Paper1.independent_weights":
                direct.update({"Paper1.Direct.equality", "Paper1.Direct.complete_after",
                               "Paper1.Direct.afterVanishing", "Paper1.ScalarOrder.incidence"})
            require(direct <= reached, f"Absent direct dependencies {direct - reached}")
            forbidden = set(PRIMARY[-3:]) | {"Perm86.Merge.covered", "Perm86.Merge.derivativeCover"}
            require(not reached & forbidden, f"Cover dependency {reached & forbidden}")
        if root == "Paper1.aligned":
            require({"Paper1.independent_rank", "Paper1.independent_weights", PRIMARY[-1]} <= reached
                    and not reached & set(PRIMARY[-3:-1]), "Unexpected theorem order")
        if root == "Paper1Check.scalar_from_cover":
            require(PRIMARY[-1] in reached and not (set(PRIMARY[-3:-1]) & reached), "Scalar bridge")
        paths[root] = dict(reachable=len(reached), helpers_reachable=0)
    # Ancillary statements are checked separately from the routes to Theorems 1–3.
    kernel = "PermExit1.F4_Chi.Kernel."
    for root, required in {
        "Paper1.Sampling.independent_tail": {"Paper1.Sampling.binomial_mgf", "Perm86.P2.twoPoint"},
        "Paper1.Sampling.without_replacement_tail": {"Perm86.P2.hypergeomStrong", "Perm86.P2.urn_mgf"},
        "Paper1.Center.even_both": {"Paper1.Center.even_at_layer", "Perm86.P1.SpectralData.factorApprox"},
        "Paper1.transposition_influence": {"Paper1.small_slice_influence", "Perm86.P1.johnsonBounds",
                                           "Perm86.P1.poincare", "Perm86.P1.influenceEvent"},
        "Paper1.Paper.diagonal_lower": {kernel + s for s in
            ("witness_inj", "embed_inj", "param", "row_relation", "normalFrame")},
        "Paper1.Paper.tangent_dimensions": {"Paper1.Paper.diagonal_lower",
            kernel + "upper", "Paper1.Paper.all_relations"},
    }.items():
        reached = closure([root])
        require(required <= reached, f"Missing steps for {root}: {required - reached}")
        if root == "Paper1.Paper.diagonal_lower":
            require(not reached & {kernel + s for s in ("upper", "torus", "dimensions", "tangent")},
                    "Lemma 81 must not use Lemma 82")
        paths[root] = dict(reachable=len(reached), helpers_reachable=0)
    public = [n for n, m in nodes.items() if m in extra and kinds[n] == "theorem"
              and not n.startswith("_private.") and "._" not in n]
    closure(public)
    product_path = closure(["Paper1.Paper.statement"])
    require({"Paper1.aligned", "Paper1.Paper.weighted_iff", "Paper1.Paper.complete_iff",
             "Paper1.Paper.recover_slots", "Paper1.Paper.all_relations"} <= product_path,
            "Product or relation proof missing")
    paths["Paper1.Paper.statement"] = dict(reachable=len(product_path), helpers_reachable=0)
    require(set(DETAILS) <= set(public), "Missing detailed proof")
    for name in DETAILS:
        require("'" + name + "' depends on axioms:" in log or
                "'" + name + "' does not depend on any axioms" in log, name)
    return dict(replay=markers[0], kernel_checked=len(nodes)-len(skipped),
                identical_theorem_types=["Paper1.aligned", "Paper1.paper_one"],
                library_modules=len(base), library_checked=15382-37,
                supplement_modules=len(extra), supplement_declarations=len(nodes)-15382,
                supplement_checked=len(nodes)-len(skipped)-(15382-37),
                supplement_helpers=sorted(n for n in skipped if nodes[n] in extra),
                edges=sum(map(len, graph.values())), allowed_axioms=sorted(ALLOWED),
                dependencies=paths, supplement_theorems=sorted(public), detailed_theorems=DETAILS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-build", type=Path, help="Use this existing pinned build of the 660 modules")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--work-dir", type=Path, default=None,
                        help="Optional parent directory for the isolated replay workspace; defaults to the OS temporary directory")
    args = parser.parse_args()
    require(args.jobs >= 1, "jobs must be positive")
    base, extra, hashes, audit = sources()
    cached = args.base_build.resolve() if args.base_build else None
    if cached:
        require(all((cached / f.relative_to(BASE).with_suffix(".olean")).is_file()
                    for f in base.values()), "Missing library .olean")
    if args.work_dir is not None:
        parent = args.work_dir.resolve()
        parent.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(prefix="paper1_replay_", dir=parent))
    else:
        work = Path(tempfile.mkdtemp(prefix="paper1_replay_"))
    print("Work", work, flush=True)
    (work / "lean").mkdir()
    exe, env, version, revs = environment(work / "lean", cached)
    compile_sources(extra if cached else base | extra, work, exe, env, args.jobs)
    print("Beginning combined private kernel replay", flush=True)
    log = replay(work, exe, env, audit, list(base) + list(extra))
    require(hashes == sources()[2], "Supplement changed during verification")
    summary = summarize(log, base, extra)
    summary.update(lean=version, dependencies_git=revs, source_tree_after_lf=FROZEN,
                   supplement_sha256=hashes, rebuilt_library=not cached, diagnostics=0)
    (work / "checks.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2)+"\n", "utf-8")
    print(summary["replay"], "PASS", work / "checks.json", flush=True)


if __name__ == "__main__":
    main()
