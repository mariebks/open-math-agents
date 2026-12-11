"""Direct geometric checks for the two fault-free constructions.

The proof of the universal lower bound is in the accompanying article.
All coordinates below are half-open intervals of integer cells.
"""
from itertools import combinations, product

def construction(n, k):
    assert n >= 2 and 5 <= k <= 2*n + 1
    low, high, whole = (0, 1), (1, n), (0, n)
    if k == 5:
        return [(whole, low, low), (low, whole, high), (high, high, whole),
                (low, high, low), (high, low, high)]
    bottom, top = (0, n-1), (n-1, n)
    boxes = [(whole, high, bottom), (high, whole, top),
             (low, low, low), (high, low, bottom)]
    zcuts = min(n-3, k-6)
    ycuts = k-6-zcuts
    assert 0 <= zcuts <= n-3 and 0 <= ycuts <= n-2
    for axis, cuts in [(2, zcuts), (1, ycuts)]:
        ends = list(range(1, 2+cuts)) + [n]
        for left, right in zip(ends, ends[1:]):
            boxes.append((low, low, (left, right)) if axis == 2
                         else (low, (left, right), top))
    return boxes

def verify(n, k):
    boxes = construction(n,k)
    assert len(boxes) == k
    assert all(0 <= lo < hi <= n for b in boxes for lo,hi in b)
    for b,c in combinations(boxes,2):
        assert any(r <= u or v <= l for (l,r),(u,v) in zip(b,c))
    for axis in range(3):
        for cut in range(1,n):
            assert any(b[axis][0] < cut < b[axis][1] for b in boxes)
    volume, semisurface = 0,0
    for b in boxes:
        a,d,e = [r-l for l,r in b]
        volume += a*d*e
        semisurface += a*d+a*e+d*e
    assert volume == n**3
    expected = 2*n*n+n+k-6
    assert semisurface-3*n*n == expected
    if n <= 12:
        cells = {}
        for i,b in enumerate(boxes):
            for p in product(*(range(l,r) for l,r in b)):
                assert p not in cells
                cells[p] = i
        assert len(cells) == n**3
        count = 0
        for p,i in cells.items():
            for axis in range(3):
                if p[axis] + 1 < n:
                    q = list(p)
                    q[axis] += 1
                    count += cells[tuple(q)] != i
        assert count == expected

if __name__ == "__main__":
    cases = 0
    for n in range(2,33):
        for k in range(5,2*n+2):
            verify(n,k)
            cases += 1
    print(f"Verified {cases} constructions over all 2 <= n <= 32 and 5 <= k <= 2n+1.")
    print("Containment, pairwise disjointness, total volume, no fault planes, and interface passed.")
    print("For n <= 12, also verified every cell and counted internal unit faces directly.")
    print("These checks concern the upper bound. The general lower bound is proved separately.")
