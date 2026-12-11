"""Independent finite checks of the construction in the next interval."""
from itertools import combinations, product
from math import prod


def triangular(k):
    return k*(k+1)//2


def rectangles(n, m):
    x = 0
    for width in [*range(1, m-4), n-4-triangular(m-5)]:
        yield (x, 0), (width, 2)
        x += width
    assert x == n-4
    yield (0, 2), (n, n-2)
    yield (x, 1), (4, 1)
    yield (x, 0), (1, 1)
    yield (x+1, 0), (3, 1)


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


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    count = direct = 0
    for m in range(7,33):
        for n in range(triangular(m-4)+4,triangular(m-3)+2):
            rects = list(rectangles(n,m))
            cubes = [((1,0,0),(n-1,n,n))]
            cubes += [((0,x,y),(1,w,h)) for (x,y),(w,h) in rects]
            assert len(rects) == m and len(cubes) == m+1
            wall = n+2*m-3
            total = 8*n*n+2*n+4*m-6
            validate(n,rects,2,wall)
            validate(n,cubes,3,total)
            if n <= 18:
                print(f'n={n} m={m} wall={wall} total_surface={total}')
                direct += 1
            count += 1
    print(f'Checked {count} square and {count} cube constructions across 7 <= m <= 32.')
    print(f'Direct unit-cell adjacency checks passed for {direct} pairs with n <= 18.')
    print('These finite checks concern the constructions. Lean proves optimality.')
