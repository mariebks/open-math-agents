"""Independent finite checks for the strip construction and center estimates.

No enumeration of tilings. For small examples, count contacts directly.
For large examples, test the numerical conditions in the two inequalities.
"""


def tri(r):
    return r * (r + 1) // 2


def span(h, b):
    return (h - 1) * b * (2 * h + 4 * b + 1)


def cost(m, h, b):
    return h * (m - 2) + (h - 1) * b * (4 * b + 1)


def layout(h, b, f, slack):
    d = h - 1
    n = tri(f) + span(h, b) + slack
    assert 2 * h < n
    tiles = [(0, h, n, n - h)]
    x = 0
    # Permute cut heights within each batch to test another layout.
    for i in range(b):
        p = h + 4 * i + 1
        for j in range(d, 0, -1):
            tiles.extend([(x, 0, p, j), (x + p, 0, p + 3, j),
                          (x, j, p + 1, h - j), (x + p + 1, j, p + 2, h - j)])
            x += 2 * p + 3
    assert x == span(h, b)
    for t in range(1, f + 1):
        w = t if t < f else t + slack
        tiles.append((x, 0, w, h))
        x += w
    assert x == n
    m = 1 + f + 4 * d * b
    assert len(tiles) == len({tuple(sorted(t[2:])) for t in tiles}) == m
    assert sum(w * l for x, y, w, l in tiles) == n * n
    wall = 0
    for i, (x, y, w, l) in enumerate(tiles):
        assert w > 0 and l > 0 and 0 <= x <= n - w and 0 <= y <= n - l
        for X, Y, W, L in tiles[:i]:
            dx = min(x + w, X + W) - max(x, X)
            dy = min(y + l, Y + L) - max(y, Y)
            assert min(dx, dy) <= 0
            if dx == 0:
                wall += max(dy, 0)
            if dy == 0:
                wall += max(dx, 0)
    assert wall == n + cost(m, h, b)
    return m


def center(d, z):
    assert z >= 10 * (d + 1)
    m, s = 4 * z * z, 4 * d * z + 1
    h, b = d + 1, z + 1
    f = m - 1 - 4 * d * b
    r = m - s
    # Smallest side in the interval is hardest for the construction.
    assert f >= 1 and tri(f) + span(h, b) <= tri(r)
    assert 2 * h < tri(r)
    u = cost(m, h, b)
    p = (2 * d + 1) * m
    k = 4 * d + 2
    v = p - 2 * k * (2 * d * z + 1)
    assert 0 <= v <= u <= p + 9 * d * z + 5 * d <= tri(r)
    a = 4 * z
    for height in range(2, k):
        assert 2 * height <= a
        assert (4 * v + min(height - 1, a) * a * (a - 1)
                <= 4 * height * (m - 2) + 2 * (a - 2 * height) * (s - 1))
    assert 4 * v + 2 * k * (2 * k) * (2 * k - 1) <= 4 * k * (m - 2)
    return m, v, p, u


def main():
    counts = [layout(h, b, f, extra)
              for h in range(2, 13)
              for b in range(1, 5)
              for f in (1, 5, 12)
              for extra in (0, 23)]
    counts.extend(layout(h, 0, 10, 0) for h in range(2, 13))
    print(f"Verified {len(counts)} layouts by pairwise contact lengths.")
    print(f"Checked {sum(counts)} rectangles in total.")
    rows = [center(d, z) for d in range(1, 61)
            for z in (10 * (d + 1), 1000, 10000)]
    print(f"Verified the numerical bounds for {len(rows)} center intervals.")
    print("   d          m         lower       target        upper")
    for d in (1, 2, 3, 5, 10, 50):
        print(f"{d:4d}", *(f"{x:12d}" for x in center(d, 1000)))


if __name__ == "__main__":
    main()
