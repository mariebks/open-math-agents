"""Independent layout and interface checks. Python 3.8+, no extra packages."""
from itertools import combinations, product
from math import prod


def tri(k):
    return k*(k+1)//2


def half(s):
    return (tri(s)+1)//2


def start(m,s):
    return tri(m-s)+half(s)-1


def price(m,s):
    return 2*m-4+half(s)-s


def lengths(s):
    # Choose a subset by descending weights, independently of the Lean induction.
    left, right = [], []
    gap = half(s)
    for w in [s+tri(s)%2, *range(s-1,0,-1)]:
        if w <= gap:
            left.append(w)
            gap -= w
        else:
            right.append(w)
    assert gap == 0 and sum(left) == sum(right) == half(s)
    assert len(set(left+right)) == s
    return left, right


def layout(n,m,s):
    # Return lower-left origins and side vectors.
    assert s>=3 and m>=s+2
    assert price(m,s) <= min(n,3*m-8)
    assert start(m,s)<=n<start(m,s-1)
    a,b = lengths(s)
    rects = [((0,2),(n,n-2))]
    x = 0
    cols = list(range(2,m-s+1))
    cols[-1] += n-start(m,s)
    for w in cols:
        rects.append(((x,0),(w,2)))
        x += w
    assert x+half(s) == n
    for y,row in enumerate((a,b)):
        p = x
        for w in row:
            rects.append(((p,y),(w,1)))
            p += w
        assert p == n
    return rects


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


def check(n,m,s):
    rects = layout(n,m,s)
    cubes = [((1,0,0),(n-1,n,n))]
    cubes.extend(((0,x,y),(1,w,h)) for (x,y),(w,h) in rects)
    assert len(rects)==m and len(cubes)==m+1
    wall = n+price(m,s)
    surface = 8*n*n+2*wall
    validate(n,rects,2,wall)
    validate(n,cubes,3,surface)
    if n<=22:
        print(f"n={n} m={m} s={s} wall={wall} surface={surface}")
    return wall


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    assert check(17,9,5)==34
    assert check(18,9,5)==35
    assert check(19,9,4)==34
    count=3
    for s in range(4,17):
        m=s*s+8
        lo, hi = start(m,s), start(m,s-1)-1
        assert lo<=hi
        for n in (lo, hi):
            check(n,m,s)
            count+=1
        if s>=6 and s%2==0:
            d=(s-4)//2
            before = hi+price(m,s)
            after = check(hi+1,m,s-1)
            assert before-after==d
            print(f"drop={d} m={m} n={hi} wall={before} next={after}")
            count+=1
    print(f"Verified {count} square and {count} cube constructions.")
    print("Checked unit adjacency for sides 17, 18 and 19 and exact drops 1 through 6.")
    print("These checks concern the witnesses. Lean supplies optimality.")
