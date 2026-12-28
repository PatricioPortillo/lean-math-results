"""Recount both 28-wire Lean witnesses and the published text word offline.

Prepared for Patricio Portillo with OpenAI Codex. Python 3.10 or newer.
Run from any directory. This finite calculation is separate from the Lean
proof of the general upper bound.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

root = Path(__file__).resolve().parent
source = (root / "proofs" / "arxiv-2611.03096.lean").read_bytes()


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def packed(name, source=source):
    hits = re.findall(r"^def " + name + r" : ℕ :=\s*(0x[0-9a-fA-F]+)\s*$",
                      source.decode("utf-8"), flags=re.MULTILINE)
    require(len(hits) == 1, "Missing or repeated constant " + name)
    return int(hits[0], 16)


h3 = (root / "proofs" / "arxiv-2611.03096.R1.H3.lean").read_bytes()
require(h3 == (root.parent / "Step.lean").read_bytes(), "H3 file differs from Step.lean")
require(packed("events") == packed("events", h3), "The two sweep proofs use different words")
for author in ("PatricioPortillo", "bjquinn"):
    require(("-- Credit: @" + author) in source.decode().splitlines(), "Missing credit for " + author)
print("PASS  Both proofs use the same events. Both credit headers are present.")

# Decode the two constants in the submitted file. Work directly from the
# resulting reversals rather than from a saved list of triangle witnesses.
n = 28
events = packed("events")
require(events >> (366 * 6) == 0, "Too many event bits")
word = [((events >> (6 * j)) & 31, 2 + ((events >> (6 * j + 5)) & 1))
        for j in range(366)]
tokens = (root.parent / "counter-28.txt").read_text().split()
require(tokens == [str(s) + "*" * (w - 2) for s, w in word], "Text word differs from proof")
print("PASS  Both packed witnesses match counter-28.txt")

order, seen, groups = list(range(n)), set(), []
for j, (start, width) in enumerate(word):
    require(width in (2, 3) and 0 <= start <= n - width, f"Illegal block at {j}")
    block = order[start:start + width]
    for a, b in combinations(block, 2):
        require(a < b and (a, b) not in seen, f"Repeated or inverted pair at {j}")
        seen.add((a, b))
    groups.append(set(block))
    order[start:start + width] = reversed(block)
require(order == list(reversed(range(n))), "Final order is not reversed")
require(seen == set(combinations(range(n), 2)), "Some pair did not cross exactly once")
require(Counter(map(len, groups)) == {2: 360, 3: 6}, "Wrong multiplicities")
print("PASS  366 events, 360 ordinary and six triple crossings, all 378 pairs exactly once")

# Intervals between consecutive closures at a gap enumerate bounded faces.
# Between the endpoints a touching event adds one more side. At a triangle
# the one touched slot has two sides and the other slot has one.
triangles, face_sizes, uses = [], Counter(), Counter()
segments = set()
for slot in range(n):
    hits = [j for j, (s, w) in enumerate(word) if s <= slot < s + w]
    segments.update((slot, f, l) for f, l in zip(hits, hits[1:]))
for gap in range(n - 1):
    closures = [j for j, (s, w) in enumerate(word) if s <= gap and gap + 1 < s + w]
    for f, l in zip(closures, closures[1:]):
        contacts = [j for j in range(f + 1, l)
                    if word[j][0] == gap + 1 or sum(word[j]) == gap + 1]
        face_sizes[2 + len(contacts)] += 1
        if len(contacts) != 1:
            continue
        m = contacts[0]
        triangles.append((gap, f, l, m))
        touched = gap + 1 if word[m][0] == gap + 1 else gap
        other = 2 * gap + 1 - touched
        for edge in ((touched, f, m), (touched, m, l), (other, f, l)):
            require(edge in segments, "Triangle does not have consecutive sides")
            uses[edge] += 1
require(face_sizes == {3: 239, 5: 27, 6: 67, 7: 11, 8: 1}, "Bounded face counts disagree")
faces = packed("faces")
require(faces >> (239 * 32) == 0, "Too many certificate bits")
records = []
for i in range(239):
    value = faces >> (32 * i)
    records.append((value & 31, (value >> 5) & 511, (value >> 14) & 511, (value >> 23) & 511))
require(triangles == records, "The complete independent count disagrees with the Lean triangle witnesses")
print("PASS  345 bounded faces, 239 triangles, all 239 encoded witnesses matched in order")

incidence = Counter(uses[e] for e in segments)
require(len(segments) == 710 and incidence == {0: 5, 1: 693, 2: 12}, "Segment counts disagree")
require(incidence[1] + 2 * incidence[2] == 3 * len(triangles), "Triangle incidence error")
charge = sum(w * (w - 2) for _, w in word)
lhs, rhs = incidence[2] + n // 2 - 1, incidence[0] + charge
require((lhs, rhs) == (25, 23), "Unexpected H3 values")
print("PASS  710 bounded segments, 5 unused, 693 used once and 12 used twice")
print("PASS  H3 fails because 12 + 13 = 25 > 5 + 18 = 23")
bound = n * (n - 2) // 3 - n // 6
require(bound == 238 < len(triangles) == n * (3 * n - 7) // 9, "Numerical bound error")
print("PASS  The conjecture allows 238. The example has 239.")
print("The separate geometric theorem 9T <= n(3n - 7) gives T <= 239 at 28.")
print("This script checks that last arithmetic substitution only. See GeoThirds.lean for the theorem.")
