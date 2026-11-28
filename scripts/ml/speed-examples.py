"""Write untimed single-step rewrite examples to stdout from alternating old and new tactics.

    python3 -I speed-examples.py norm_num simp 'erw [h]' 'rw [h]' > speed-examples.jsonl
"""
import argparse
import json


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("tactics", nargs="+", help="old and new tactic for each rewrite")
    a = ap.parse_args()
    if len(a.tactics) % 2 or any(not t.strip() for t in a.tactics):
        ap.error("supply a nonempty old and new tactic for each rewrite")
    for old, new in zip(a.tactics[::2], a.tactics[1::2]):
        print(json.dumps({"kind": "speed", "steps": [old], "merged": new}, ensure_ascii=False))


if __name__ == "__main__":
    main()
