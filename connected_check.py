"""Audit the small connected models and the catalogue counts used in the proof."""

import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return len(pivots)


def fold(vector, relation):
    pivot = relation.bit_length() - 1
    return vector ^ relation if vector >> pivot & 1 else vector


def affine_four_flat(offset):
    return [((1 << 4) | value) << offset for value in range(16)]


def check_connected_model(relation, expected_circuits):
    blocks = [tuple(fold(x, relation) for x in affine_four_flat(5 * i)) for i in range(3)]
    columns = [x for block in blocks for x in block]
    assert len(set(columns)) == 48
    assert rank(columns) == 14
    assert all((x & 0x4210).bit_count() % 2 == 1 for x in columns)

    # Evaluation of affine monomials through degree 3 in the quotient coordinates.
    for degree in range(4):
        for coordinates in combinations(range(15), degree):
            monomial = sum(1 << coordinate for coordinate in coordinates)
            assert sum(x & monomial == monomial for x in columns) % 2 == 0

    pair_counts = Counter(x ^ y for x, y in combinations(columns, 2))
    num_circuits = sum(count * (count - 1) // 2 for count in pair_counts.values()) // 3
    assert num_circuits == expected_circuits

    directions = [{block[0] ^ x for x in block} for block in blocks]
    assert all(first & second == {0} for first, second in combinations(directions, 2))
    union = set.union(*directions)
    assert len(union) == 46
    assert all(count <= 3 for difference, count in pair_counts.items() if difference not in union)

    # Each quotient point is represented by its pivot-zero vector.
    pivot = relation.bit_length() - 1
    for point in range(1 << 15):
        if point >> pivot & 1 or (point & 0x4210).bit_count() % 2 == 0:
            continue
        if point not in columns:
            assert any(pair_counts[point ^ x] < 4 for x in columns)


def check_index(path):
    index = json.loads(path.read_text(encoding="utf-8"))
    assert index["data_complete"]
    selected_lengths = {16, 24, 32, 40, 44, 48}
    records = [length for length in index["lengths"] if length["c"] in selected_lengths]
    assert {length["c"] for length in records} == selected_lengths
    assert all(length["data_complete"] for length in records)
    assert all(
        sector["data_complete"] and sector["included_classes"] == sector["expected_classes"]
        for length in records
        for sector in length["sectors"]
    )
    sectors = {
        length["c"]: {
            sector["m"]: sector["expected_classes"]
            for sector in length["sectors"]
            if sector["expected_classes"]
        }
        for length in records
    }
    assert sectors[16] == {4: 1}
    assert sectors[24] == {6: 1}
    assert sectors[32][8] == 3
    assert max(sectors[40]) == 11
    assert max(sectors[44]) == 12
    assert sectors[48][13] == 6
    assert max(sectors[48]) == 14


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, help="Pinned public catalogue index.json")
    args = parser.parse_args()
    check_connected_model((1 << 0) | (1 << 5) | (1 << 10), 420)
    check_connected_model((1 << 4) | (1 << 9) | (1 << 10), 428)
    print("Verified both connected length-48 models and their pair-count obstruction.")
    if args.index:
        check_index(args.index)
        print("Verified all catalogue counts used in the proof.")
