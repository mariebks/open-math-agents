"""Check explicit witnesses and count their unit interfaces by adjacency."""
from itertools import combinations, product
from math import prod


def layout(n):
    if n == 5:
        return [(0,2,3,3),(3,2,2,3),(0,0,2,2),(2,1,3,1),(2,0,2,1),(4,0,1,1)]
    if n == 6:
        return [(0,2,5,4),(5,3,1,3),(5,2,1,1),(0,0,3,2),(3,0,2,2),(5,0,1,2)]
    if n == 7:
        return [(0,2,7,5),(0,0,1,2),(1,0,2,2),(3,1,4,1),(3,0,1,1),(4,0,3,1)]
    if 8 <= n <= 14:
        return [(0,2,n,n-2),(0,0,2,2),(2,0,n-5,2),
                (n-3,1,3,1),(n-3,0,1,1),(n-2,0,2,1)]
    assert n >= 15
    return [(0,1,n,n-1),(0,0,1,1),(1,0,2,1),(3,0,3,1),(6,0,4,1),(10,0,n-10,1)]


def validate(n, boxes, d, expected):
    assert len({tuple(sorted(size)) for _,size in boxes}) == len(boxes)
    for start, size in boxes:
        assert len(start) == len(size) == d
        assert all(0 <= x < x+t <= n for x,t in zip(start, size))
    for (a,b),(c,e) in combinations(boxes,2):
        assert any(x+s <= y or y+t <= x for x,s,y,t in zip(a,b,c,e))
    assert sum(prod(size) for _,size in boxes) == n**d
    if d == 2:
        assert sum(sum(size) for _,size in boxes)-2*n == expected
    else:
        assert sum(2*(w*h+w*z+h*z) for _,(w,h,z) in boxes) == expected
    if n <= 18:
        owner = {}
        for i,(start, size) in enumerate(boxes):
            for p in product(*(range(x,x+t) for x,t in zip(start,size))):
                assert p not in owner
                owner[p] = i
        assert len(owner) == n**d
        cuts = 0
        for p, i in owner.items():
            for axis in range(d):
                if p[axis]+1 < n:
                    q = p[:axis]+(p[axis]+1,)+p[axis+1:]
                    cuts += owner[q] != i
        assert (cuts if d==2 else 2*cuts+6*n*n) == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(5, 19):
        rects = [((x,y),(w,h)) for x,y,w,h in layout(n)]
        cubes = [((1,0,0),(n-1,n,n))]
        cubes += [((0,x,y),(1,w,h)) for (x,y),(w,h) in rects]
        assert len(rects) == 6 and len(cubes) == 7
        wall = n+(9 if n <= 7 else 8 if n <= 14 else 4)
        surface = 8*n*n+2*wall
        validate(n, rects, 2, wall)
        validate(n, cubes, 3, surface)
        print(f"n={n} wall={wall} internal_area={n*n+wall} surface={surface}")
    print("Verified 14 square and 14 cube layouts by unit adjacency.")
    print("This checks the witnesses. The Lean proof supplies optimality.")
