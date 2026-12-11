"""Small independent checks of the circle geometry and the cube face map."""
from cmath import exp, phase
from math import pi, sqrt
from itertools import combinations, product


def interval(N, s, length):
    return frozenset((s+i) % N for i in range(length))


def geometry(n):
    """Intersect each pair in Cartesian coordinates, then sample every open arc."""
    N = n+1
    centers = [exp(2j*pi*i/N) for i in range(N)]
    def background(p, skip):
        inside = set()
        for j, center in enumerate(centers):
            d = abs(p-center)
            if j in skip:
                assert abs(d-2) < 1e-8
            else:
                assert abs(d-2) > 1e-8
                if d < 2:
                    inside.add(j)
        return frozenset(inside)
    crossings, angles = {}, [[] for _ in centers]
    for i, j in combinations(range(N), 2):
        a, b = centers[i], centers[j]
        u = (a+b)/2
        normal = 1j*(a-b)/abs(a-b)
        for sign in (-1,1):
            p = u+sign*normal*sqrt(4-abs(a-b)**2/4)
            B = background(p, {i,j})
            L = len(B)+1
            possible = [s for s,t in [(i,j),(j,i)]
                        if (s+L)%N == t and interval(N,s,L)==B|{s}
                        and interval(N,s+1,L)==B|{t}]
            assert len(possible) == 1
            key = (possible[0], L)
            assert key not in crossings
            crossings[key] = p
            for m in (i,j):
                angles[m].append(phase(p-centers[m]))
    assert len(crossings) == N*n
    radii = [abs(crossings[N-2,t]) for t in range(1,n)]
    assert all(3 > r > 1 for r in radii)
    assert all(a > b for a,b in zip(radii, radii[1:]))
    arcs = set()
    for i, seq in enumerate(angles):
        seq.sort()
        seq.append(seq[0]+2*pi)
        for a,b in zip(seq,seq[1:]):
            assert b-a > 1e-8
            p = centers[i]+2*exp(1j*(a+b)/2)
            B = background(p, {i})
            arcs.add((B,B|{i}))
    assert len(arcs)==2*N*n
    for s in range(N):
        for t in range(1,n):
            assert (interval(N,s,t),interval(N,s,t+1)) in arcs
    return len(crossings),len(arcs)


def cube(n, k):
    """Find all unit interfaces directly, then label them."""
    N = n+1
    cuts = [i*(i+1)//2 for i in range(1,k-2)]
    assert 0 < cuts[-1] < n
    lengths = [b-a for a,b in zip([0]+cuts,cuts+[n])]
    sizes = [(n,n,n-1),(n,n-1,1)]+[(1,1,L) for L in lengths]
    assert len({tuple(sorted(t)) for t in sizes}) == k
    def owner(x,y,z):
        if x:
            return -2
        if y:
            return -1
        return sum(h<=z for h in cuts)
    def label(x,y,z,axis):
        if axis==0:
            assert x==0
            return interval(N,n-1-y,z+1)
        if axis==1:
            assert x==y==0
            return interval(N,n,z+1)
        assert x==y==0 and z+1 in cuts
        if z+1==cuts[-1]:
            return frozenset(range(N))
        return ('exterior',cuts.index(z+1))
    seen = set()
    for cell in product(range(n),repeat=3):
        a = owner(*cell)
        for axis in range(3):
            dest = list(cell)
            dest[axis] += 1
            if dest[axis] < n and a != owner(*dest):
                item = label(*cell,axis)
                assert item not in seen
                seen.add(item)
    expected = {interval(N,s,t) for s in range(N) for t in range(1,N)}
    expected.add(frozenset(range(N)))
    expected.update(('exterior',i) for i in range(k-4))
    assert seen == expected and len(seen) == n*n+n+k-3
    return len(seen)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    stats = [geometry(n) for n in range(3,22)]
    cases = [(n,k,cube(n,k)) for n in range(3,22) for k in range(4,9)
             if (k-2)*(k-1)//2<=n]
    print('Circle arrangements:', len(stats))
    print('Crossings:',sum(x for x,y in stats))
    print('Open arcs:',sum(y for x,y in stats))
    print('Canonical cubes:',len(cases))
    print('Unit faces:',sum(w for n,k,w in cases))
    print('Smallest example at each piece count:')
    for k in range(4,9):
        print('n=%d k=%d faces=%d'%next(item for item in cases if item[1]==k))
