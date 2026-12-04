"""Build agf_rev_refuted.json (candidates/ format) from rev_20000.json + verification logs."""
import json, re, glob
R = {x["id"]: x for x in json.load(open("rev_20000.json", encoding="utf-8")) if x["verdict"] == "refuted"}
ok = {}
for f in sorted(glob.glob("rev_verify_part*.log")):
    for l in open(f, encoding="utf-8"):
        m = re.match(r"(OK  |FAIL) (\w+) (\S+) (\{.*\})", l.strip())
        if m: ok[m.group(2)] = (m.group(1).strip() == "OK", m.group(4))
LEAN = {"079a9fcc", "8e703e05", "9d723793", "6b0b46e9", "5df4c760"}
out = []
for i, x in sorted(R.items(), key=lambda t: t[1]["n"]):
    v = ok.get(i)
    out.append(dict(id=i, statement=x["statement"], witness=x["witness"].replace("Kab", "K").replace("_", "_", 1), n=x["n"],
                    conclusion=x["statement"].split("⇒")[1].strip(), verified_independently=bool(v and v[0]),
                    brute_values=v and v[1], lean=("LeanSpectral.RevRefutations.refutes_" + i) if i in LEAN else None))
json.dump(out, open("agf_rev_refuted.json", "w", encoding="utf-8"), ensure_ascii=False, indent=2)
print(len(out), "candidates;", sum(o["verified_independently"] for o in out), "verified;", sum(bool(o["lean"]) for o in out), "in Lean")
