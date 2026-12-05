"""Build agf_small_refuted.json (candidates/ format) from the independent verifications of the small-graph sweeps.

  python make_small_candidates.py verified_tree.json verified_cubic14.json verified_cubic16.json ...
"""
import sys, json
LEAN = {"fc9f0a3c": "LeanSpectral.SmallTreeRefutations.refutes_fc9f0a3c",
        "7b070024": "LeanSpectral.SmallTreeRefutations.refutes_7b070024",
        "6fceba93": "LeanSpectral.SmallTreeRefutations.refutes_6fceba93",
        "cb9c78f3": "LeanSpectral.SmallTreeRefutations.refutes_cb9c78f3",
        "06ee9410": "LeanSpectral.SmallCubicRefutations.refutes_06ee9410",
        "9d5bcca6": "LeanSpectral.SmallCubicRefutations.refutes_9d5bcca6",
        "2de9139e": "LeanSpectral.SmallCubicRefutations.refutes_2de9139e"}
out = []; seen = set()
for path in sys.argv[1:]:
    for x in json.load(open(path, encoding="utf-8")):
        if x["id"] in seen: continue
        seen.add(x["id"]); concl = x["statement"].split("⇒")[1].strip()
        out.append(dict(id=x["id"], statement=x["statement"], witness="graph6:" + x["witness_g6"], n=x["n"],
                        family="connected cubic" if concl == "¬cubic" else "tree", conclusion=concl,
                        edges=x["edges"], verified_independently=x["verified_independently"],
                        brute_values=x["brute_values"], hyp_margin=x["hyp_margin"],
                        hypothesis_tight=x["hypothesis_tight"], lean=LEAN.get(x["id"])))
out.sort(key=lambda o: (o["conclusion"], o["n"], o["id"]))
json.dump(out, open("agf_small_refuted.json", "w", encoding="utf-8"), ensure_ascii=False, indent=2)
print(len(out), "candidates;", sum(o["verified_independently"] for o in out), "verified;",
      sum(o["hypothesis_tight"] for o in out), "tight;", sum(bool(o["lean"]) for o in out), "in Lean")
