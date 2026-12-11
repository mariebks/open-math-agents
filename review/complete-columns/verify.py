"""Independent checks of witnesses and area bounds for three cube columns."""
from itertools import combinations, product
from math import prod


def layout7(n):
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


def layout8(n):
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


def layout9(n):
    if n == 6:
        return [(0,0,3,3),(3,0,2,4),(5,0,1,5),(0,3,2,2),(2,3,1,1),(2,4,3,1),(0,5,4,1),(4,5,2,1)]
    if n == 7:
        return [(0,0,4,5),(4,0,3,3),(4,3,2,3),(6,3,1,4),(0,5,2,2),(2,5,1,2),(3,5,1,1),(3,6,3,1)]
    if n == 8:
        return [(0,0,6,6),(6,0,2,4),(6,4,2,3),(0,6,4,1),(4,6,2,2),(0,7,3,1),(3,7,1,1),(6,7,2,1)]
    if n == 9:
        return [(0,0,7,8),(7,0,2,3),(7,3,1,4),(8,3,1,3),(8,6,1,1),(7,7,2,2),(0,8,5,1),(5,8,2,1)]
    if n == 10:
        return [(0,0,8,9),(8,0,2,4),(8,4,2,3),(8,7,2,2),(0,9,4,1),(4,9,3,1),(7,9,2,1),(9,9,1,1)]
    if n == 11:
        return [(0,0,8,11),(8,0,3,3),(8,3,2,4),(10,3,1,3),(10,6,1,2),(8,7,2,2),(10,8,1,1),(8,9,3,2)]
    if n == 12:
        return [(0,0,9,12),(9,0,3,4),(9,4,2,4),(11,4,1,3),
                (11,7,1,2),(9,8,2,2),(11,9,1,1),(9,10,3,2)]
    if n == 13:
        return [(0,2,13,11),(0,0,2,2),(2,0,3,2),(5,0,2,1),
                (7,0,6,1),(5,1,1,1),(6,1,3,1),(9,1,4,1)]
    if n <= 16:
        return [(0,2,n,n-2),(0,0,2,2),(2,0,3,2),(5,0,n-10,2),
                (n-5,0,1,1),(n-4,0,4,1),(n-5,1,2,1),(n-3,1,3,1)]
    if n <= 27:
        return [(0,2,n,n-2),(0,0,2,2),(2,0,3,2),(5,0,4,2),(9,0,n-12,2),
                (n-3,1,3,1),(n-3,0,1,1),(n-2,0,2,1)]
    return [(0,1,n,n-1)]+[(i*(i-1)//2,0,i,1) for i in range(1,7)]+[(21,0,n-21,1)]


tiny = {
    (4,9): (194, [((0,0,0),(1,1,4)),((0,1,0),(1,1,1)),((0,1,1),(1,1,3)),((0,2,0),(1,2,1)),((0,2,1),(1,2,3)),((1,0,0),(3,2,4)),((1,2,0),(3,2,2)),((1,2,2),(1,2,2)),((2,2,2),(2,2,2))]),
    (5,9): (270, [((0,0,0),(2,1,2)),((0,0,2),(2,1,3)),((0,1,0),(1,1,1)),((0,1,1),(1,1,4)),((1,1,0),(1,1,2)),((1,1,2),(1,1,3)),((0,2,0),(2,3,2)),((0,2,2),(2,3,3)),((2,0,0),(3,5,5))]),
    (4,7): (170, [((0,0,0),(2,4,4)),((2,0,0),(1,1,4)),((3,0,0),(1,1,1)),((3,0,1),(1,1,3)),((2,1,0),(2,1,1)),((2,2,0),(2,2,1)),((2,1,1),(2,3,3))]),
    (4,8): (180, [((0,0,0),(1,1,4)),((0,1,0),(1,1,1)),((0,1,1),(1,1,3)),((0,2,0),(1,2,4)),((1,0,0),(3,1,2)),((1,0,2),(1,1,2)),((2,0,2),(2,1,2)),((1,1,0),(3,3,4))]),
}


def offset(n,k):
    if k == 7:
        return 9 if n<=7 else 8 if n<=14 else 4
    if k == 8:
        return 14 if n==5 else 13 if n<=9 else 11 if n<=11 else 10 if n<=20 else 5
    return (18 if n==6 else 17 if n<=9 else 16 if n<=12 else 15 if n==13
            else 13 if n<=16 else 12 if n<=27 else 6)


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
    if n <= 30:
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


def inequalities():
    shapes=[(x,y) for x in range(1,6) for y in range(x,6) if x+y<=6]
    for M,D in ((8,52),(11,88),(14,124),(16,150),(19,189),(20,202),(23,241)):
        assert sum(max(0,4*x*y+6*M-(M+6)*(x+y)) for x,y in shapes)==D
    assert sum(max(0,6-x*y) for x,y in shapes)==17
    assert sum(max(0,6-x-y) for x,y in shapes)==13
    assert sum(max(0,x*y+16-4*(x+y)) for x,y in shapes)==25
    score=lambda x,y:x*y+4*((x,y)==(1,5))
    six=[(x,y) for x in range(1,7) for y in range(x,7)]
    assert sum(max(0,33-score(x,y)-4*(x+y)) for x,y in six)==87
    assert sum(max(0,score(x,y)+27-6*(x+y)) for x,y in six)==44
    print("Checked twelve rectangle inequalities.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    inequalities()
    rcount=bcount=0
    print("Side   T(n,7)   T(n,8)   T(n,9)")
    for n in range(4,31):
        vals=[]
        for k,make in [(7,layout7),(8,layout8),(9,layout9)]:
            if (n,k) in tiny:
                surface,boxes=tiny[n,k]
            else:
                rects=[((x,y),(w,h)) for x,y,w,h in make(n)]
                assert len(rects)==k-1
                w=n+offset(n,k)
                validate(n,rects,2,w)
                rcount+=1
                boxes=[((1,0,0),(n-1,n,n))]
                boxes.extend(((0,x,y),(1,a,b)) for (x,y),(a,b) in rects)
                surface=8*n*n+2*w
            assert len(boxes)==k
            validate(n,boxes,3,surface)
            bcount+=1
            vals.append(surface)
        print(f"{n:4} " + " ".join(f"{v:8}" for v in vals))
    print(f"Verified {rcount} square and {bcount} cube layouts by unit adjacency.")
    print("These checks confirm attainment. Lean also supplies optimality.")
