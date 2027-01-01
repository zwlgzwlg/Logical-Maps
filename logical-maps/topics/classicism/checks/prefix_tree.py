"""Finite check of the two local symmetries used in the prefix tree.
No finite tree can verify the infinite orbit argument or the GCH conclusion.
"""
from itertools import product


def swap(path, prefix, i, j):
    n = len(prefix)
    if path[:n] != prefix:
        return path
    return prefix + ({i: j, j: i}.get(path[n], path[n]),) + path[n + 1:]


def main():
    # Each test uses actual prefixes of eventually zero sequences.
    points = set(product(range(4), repeat=3))
    blocks = [{p[:n] for p in points} for n in range(4)]
    for prefix in [(), (1,), (1, 0)]:
        f = {p: swap(p, prefix, 0, 2) for p in points}
        assert set(f.values()) == points
        for n in range(4):
            assert len({(p[:n], q[:n]) for p, q in f.items()}) == len(blocks[n])
    S = {(0, 0, 0), (2, 1, 0)}
    L = S | {(1, 0, 0)}
    D = {p for p in points if p[:2] == (1, 0)}
    # Fix the cylinder setwise while moving its distinguished point.
    inside = {p: swap(p, (1, 0), 0, 2) for p in points}
    assert {inside[p] for p in D} == D and inside[1, 0, 0] != (1, 0, 0)
    # Swap it with a sibling disjoint from L, keeping all parameters fixed.
    outside = {p: swap(p, (1,), 0, 2) for p in points}
    assert all(inside[p] == outside[p] == p for p in S)
    assert D & L and not {outside[p] for p in D} & L
    for x in points:
        for y in points:
            if x != y and x[0] == y[0] == 1:
                i = next(j for j in range(3) if x[j] != y[j])
                z = next(d for d in range(4) if d not in (x[i], y[i]))
                assert swap(y, y[:i], y[i], z) != y
                assert all(swap(p, y[:i], y[i], z) == p for p in S | {x})
    print("Prefix swaps, fixed inputs and all 240 distinct answer pairs passed.")


if __name__ == "__main__":
    main()
