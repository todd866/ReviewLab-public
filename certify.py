"""Send integer tables and planner trees to the Lean verifier over stdin."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from planner import plan

ROOT = Path(__file__).resolve().parent


def encode(design, result):
    fields = sorted(design["costs"])
    rows = [dict(base=[r[k] for k in design["base"]],
                 values=[r[k] for k in fields], target=r[design["target"]])
            for r in design["rows"]]

    def node(t):
        if "ask" in t:
            return dict(field=fields.index(t["ask"]),
                        branches=[[b["value"], node(b["then"])] for b in t["branches"]])
        return dict(interval=t["interval"])

    if result["feasible"]:
        policies = [[p["base"], node(p["tree"])] for p in result["policies"]]
        budget, witness = result["adaptive_cost"], []
    else:
        policies, budget, witness = [], 0, result["witness"]
    return dict(rows=rows, prices=[design["costs"][k] for k in fields],
                span=design.get("max_span", 0), budget=budget, policies=policies,
                witness=witness)


def verify(jobs):
    stream = "".join(json.dumps(job, allow_nan=False)+"\n" for job in jobs)
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["lean", "-o", str(Path(tmp)/"Policy.olean"), "Policy.lean"],
                       cwd=ROOT, check=True, timeout=120, stdout=subprocess.DEVNULL)
        proc = subprocess.run(["lean", "--run", "Certificate.lean"], cwd=ROOT,
                              env=dict(os.environ, LEAN_PATH=tmp), input=stream,
                              text=True, capture_output=True, timeout=180)
    if proc.returncode:
        raise ValueError((proc.stdout+proc.stderr)[-1500:])
    lines = proc.stdout.splitlines()
    if not lines or lines[-1]!=f"Verified {len(jobs)} plans or impossibility witnesses" or "sorry" in proc.stdout:
        raise ValueError("Incomplete or unproved verification")
    return lines[-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("design", type=Path, nargs="+")
    inputs = [json.loads(path.read_text()) for path in parser.parse_args().design]
    print(verify([encode(d, plan(**d)) for d in inputs]))
