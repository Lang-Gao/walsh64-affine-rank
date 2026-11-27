"""Verify the finite certificates used in the proof. Run with python -B check.py."""
import argparse
import hashlib
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from connected_check import check_connected_model
from models48 import audit, indicator_support, join, rank, verify_indicator_degree
from witness import certify, seed


PINNED_BLOB = "f78e3efda69f2f2f5373714d5b2cbd98932aca9e"
REQUIRED = {24:(6,1), 28:(7,1), 32:(9,1), 36:(9,3), 40:(11,1), 44:(12,2), 48:(14,1)}


def catalogue(path):
    raw = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    if blob != PINNED_BLOB:
        raise ValueError("Index bytes differ from the pinned Git blob. Download the raw index without newline conversion.")
    index = json.loads(raw)
    assert index["data_complete"]
    entries = {row["c"]:row for row in index["lengths"]}
    assert all(s["included_classes"] >= 0 for row in entries.values() for s in row["sectors"])
    for c,expected in REQUIRED.items():
        record = entries[c]
        assert record["data_complete"]
        sectors = record["sectors"]
        assert all(s["data_complete"] and s["expected_classes"]==s["included_classes"] for s in sectors)
        counts = {s["m"]:s["included_classes"] for s in sectors if s["included_classes"]}
        assert (max(counts),counts[max(counts)]) == expected
        if c==48:
            assert (counts[12], counts[13]) == (85, 6)
        if c==32:
            assert counts[8]==3
    print("Verified input catalogue sectors and pinned Git blob:",blob)


def intermediate_sectors():
    flat = list(range(16))
    line_intersection = set(flat) ^ {x for x in range(128) if not x & 14}
    # The reduced images of the three independent 4-flats meet in two points.
    projected = set(flat) ^ {16*x for x in flat} ^ {16 ^ (256*x) for x in flat}
    examples = [
        (join(flat, indicator_support(6, "12 34"), 4), 40, 11, 97, {1:384,4:60,8:15,12:3}),
        (join(flat, sorted(line_intersection), 4), 44, 12, 65, {1:448,2:98,6:28,8:15,14:1}),
        (sorted(projected), 44, 12, 33, {1:645,6:14,7:31}),
    ]
    for points, weight, dimension, direction, expected in examples:
        assert len(set(points)) == len(points) == weight and max(points) < (1 << dimension)
        assert rank(p ^ points[0] for p in points) == dimension
        verify_indicator_degree(points, dimension)
        for degree in range(4):
            for axes in combinations(range(dimension), degree):
                mask = sum(1 << j for j in axes)
                assert sum(p & mask == mask for p in points) % 2 == 0
        counts = Counter(x ^ y for x, y in combinations(points, 2))
        assert counts[direction] == 1 and Counter(counts.values()) == expected
        print(f"weight {weight}, affine dimension {dimension}, unique-pair direction {direction}")


def rank12_common_period():
    # Three affinely independent 3-flats, each doubled along one common new axis.
    base = list(range(8)) + [512 + 8*j for j in range(8)] + [1024 + 64*j for j in range(8)]
    points = {2*y + bit for y in base for bit in (0, 1)}
    assert len(points) == 48 and rank(x ^ min(points) for x in points) == 12
    counts = Counter(x ^ y for x, y in combinations(points, 2))
    assert Counter(counts.values()) == {2:384, 8:42, 24:1}
    for degree in range(4):
        for axes in combinations(range(12), degree):
            mask = sum(1 << j for j in axes)
            assert sum(x & mask == mask for x in points) % 2 == 0
    # If w is the lone magnitude-4 frequency, the new pair {w,x} would
    # contribute a nonzero product in a direction with no other pair.
    for w in set(range(1 << 12)) - points:
        assert any(counts[w ^ x] == 0 for x in points)
    print("48-point rank-12 common-period model: all pairs even; all 4048 spike locations excluded.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=Path(__file__).resolve().parent / "catalogue" / "index.json")
    args = parser.parse_args()
    catalogue(args.index)
    audit()
    intermediate_sectors()
    flats = list(range(16)) + [4096 + 16*j for j in range(16)] + [8192 + 256*j for j in range(16)]
    assert len(set(flats)) == 48 and rank(x ^ flats[0] for x in flats) == 14
    verify_indicator_degree(flats, 14)
    assert sum((x ^ y) == 4096 for x,y in combinations(flats, 2)) == 1
    print("48-point rank-14 representative: affine span, ANF degree and unique-pair direction 4096 verified.")
    rank12_common_period()
    check_connected_model((1<<0)|(1<<5)|(1<<10),420)
    check_connected_model((1<<4)|(1<<9)|(1<<10),428)
    print("Verified the independent structural check on the two connected models.")
    print("Endpoint witness:",certify(seed(),14))
