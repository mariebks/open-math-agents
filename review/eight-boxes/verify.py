"""Check explicit witnesses and count their unit interfaces by adjacency."""
from itertools import combinations, product
from math import prod


def layout(n):
    if n == 5:
        return [(0,0,1,5),(1,0,2,3),(3,0,1,4),(4,0,1,3),(1,3,2,2),(4,3,1,2),(3,4,1,1)]
    if n == 6:
        return [(0,0,4,4),(4,0,2,3),(4,3,2,2),(0,4,4,1),(0,5,3,1),(3,5,2,1),(5,5,1,1)]
    if n == 7:
        return [(0,0,5,5),(5,0,2,4),(5,4,2,3),(0,5,2,2),(2,5,3,1),(2,6,2,1),(4,6,1,1)]
    if n == 8:
        return [(0,0,6,7),(6,0,2,4),(6,4,2,2),(6,6,2,1),(0,7,4,1),(4,7,3,1),(7,7,1,1)]
    if n == 9:
        return [(0,0,6,9),(6,0,3,3),(6,3,2,4),(8,3,1,3),(8,6,1,2),(6,7,2,2),(8,8,1,1)]
    if n in (10, 11):
        return [(0,2,n,n-2),(0,0,1,2),(1,0,2,2),(3,0,n-7,2),
                (n-4,1,4,1),(n-4,0,1,1),(n-3,0,3,1)]
    if 12 <= n <= 20:
        return [(0,2,n,n-2),(0,0,2,2),(2,0,3,2),(5,0,n-8,2),
                (n-3,1,3,1),(n-3,0,1,1),(n-2,0,2,1)]
    assert n >= 21
    return [(0,1,n,n-1),(0,0,1,1),(1,0,2,1),(3,0,3,1),(6,0,4,1),(10,0,5,1),(15,0,n-15,1)]


def check_inequalities():
    for short, limit, a, c, d, e, target in [
        (9,18,0,6,0,1,13), (9,13,4,78,0,19,112), (9,14,1,21,0,5,31),
        (2,18,1,10,0,3,12), (9,18,0,6,1,0,17)
    ]:
        defect = sum(max(0,(a-d)*x*y+c-e*(x+y))
                     for x in range(1,short+1) for y in range(x,10) if x+y<=limit)
        assert defect == target, (defect,target)
    print("All five bounds on the total positive error agree with the proof.")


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
    if n <= 22:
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
    check_inequalities()
    for n in range(5, 23):
        rects = [((x,y),(w,h)) for x,y,w,h in layout(n)]
        cubes = [((1,0,0),(n-1,n,n))]
        cubes += [((0,x,y),(1,w,h)) for (x,y),(w,h) in rects]
        assert len(rects) == 7 and len(cubes) == 8
        wall = n+(14 if n == 5 else 13 if n <= 9 else 11 if n <= 11 else 10 if n <= 20 else 5)
        surface = 8*n*n+2*wall
        validate(n, rects, 2, wall)
        validate(n, cubes, 3, surface)
        print(f"n={n} wall={wall} internal_area={n*n+wall} surface={surface}")
    print("Verified 18 square and 18 cube layouts by unit adjacency.")
    print("This checks the witnesses. The Lean proof supplies optimality.")
