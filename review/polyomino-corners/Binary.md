# A rectangular base with equal-length projections

Written proof for the fixed-axis case of [MO 510284](https://mathoverflow.net/questions/510284).

Let `B,D,h,W,H` be positive integers, put `A = B + D`, and take a nonempty
proper subset `S` of the rows `[0,h)`. All intervals below are half-open
intervals of integer cell indices. The tile is

    P = ([0,B) × [0,h)) ∪ ([B,A) × S).

Call the first part the base and the second part the tip, even when the
tip consists of several strips. Copies may be translated and reflected
in either coordinate independently. The two axes may not be exchanged
on individual copies.

**Claim.** If these copies tile `[0,W) × [0,H)`, then the board contains
a rectangle tiled by two such copies. Here containment concerns dimensions.
The two-copy tiling need not be part of the given tiling.

This also applies if all copies exchange axes, by transposing the board.
It does not address tilings mixing the two choices of axes.

## Starts and the top edge

Row numbers increase downwards. Write `R(S) = {h−1−j : j ∈ S}`.
A copy has vertical span `[v,v+h)` and its tip occupies the rows
`v+S` or `v+R(S)`. Every nonempty row of a copy is an interval.
In particular, if a cell in column `x` belongs to a copy and the cell
immediately to its left cannot belong to the same copy, then the row
interval starts at `x`. If the copy has a leftward tip, this row interval
could start at its base while the tip projects left in other rows. When
using such a contact below, we explicitly exclude that possibility.

Say a copy *starts* at column `x` when its bounding box starts there.
All copies starting at `x` with their tips pointing left have full bases
at `x+D`. Their vertical spans are therefore disjoint. In particular at
most one of these spans can meet the first `h` rows, since every such
span contains row `h−1`.

Suppose a top-edge copy exposes only width `B` on row zero. Reflect the
whole board horizontally if necessary so that this copy has its tip to
the right. Let `x` be the first column of its tip. Its base fills the
first `h` rows at `x−1`. The copy covering `(x,0)` has exactly the same
vertical span. It cannot extend to `x−1` in any row, so it starts at
`x`. It cannot present a base there because the old tip is nonempty.
It presents a leftward tip. The two tip row sets are disjoint, and hence
must be vertical reversals of one another. Their union contains row zero
and, by symmetry, row `h−1`.

No third copy can fill a remaining hole in these first `h` rows at `x`.
Indeed, a base there would cover row `h−1`. A tip pointing left covering
such a hole would have to start at `x`, as its row is blocked at `x−1`.
A rightward tip cannot occur because the cell immediately to its left
would be in the same copy. The uniqueness of the leftward start rules
out the only remaining possibility. Thus the two tips are complementary,
and the copies themselves tile a `(2B+D) × h` rectangle inside the board.

Henceforth assume this case did not occur. Every top-edge copy now
exposes length `A` and these intervals partition the top edge.

## A tip with an internal gap

Suppose `S` is not an interval. At column zero no copy can present a
leftward tip. Indeed such copies start there and have disjoint vertical
spans by the simultaneous-base argument. An internal hole between two
rows of one tip would have to be covered by a full base of height `h`,
which cannot fit between those rows. Thus column zero consists of
rightward-pointing copies presenting full bases, with spans aligned in
blocks of height `h`. They fill the whole strip `[0,B)`.

At column `B` the first block has an old tip supported on `T`, equal
to `S` or `R(S)`. Take an internal hole `j` of `T`. Its occupant starts
at `B`, since the whole previous strip is full. A base reaching `j`
would also meet an old tip row below `j`. The occupant therefore presents
a leftward tip with span `[r,r+h)`, where `0 ≤ r ≤ j < h`. It is the
unique such start meeting the first block. Any new full base at `B`
meeting that block must start below `j`, by the same obstruction.
Consequently the first `r` rows at `B` all belong to the old tip.

If `r>0`, those rows stay occupied through column `A−1`. At column
`A` the new base fills `[r,r+h)`. The cell `(A,0)` must be covered by
a copy of span `[0,h)`. It cannot present a base, and a rightward tip
is blocked on the left. Its leftward tip starts at `A` and can occupy
only rows in `[0,r)`. Every other cell of that initial segment must
likewise be covered by a leftward tip starting there, since a base
would hit row `r`. By uniqueness this would make the tip precisely
`[0,r)`, contrary to the internal gap.

Thus `r=0`. The two disjoint tip supports in the first block must be
vertical reversals, with symmetric union. Row zero is covered by one
of them because a full base meeting row zero would hit the old tip.
So row `h−1` is also covered, excluding any other full base in this
block. Uniqueness of the leftward start shows the supports cover the
block. Again the two copies themselves form a `(2B+D) × h` rectangle.

## The L-shaped case

It remains to treat an interval `S`. If it meets neither endpoint,
the top edge necessarily exposes a short copy, already handled. After
a vertical reflection take `S=[0,s)`, with `h=s+t` and `s,t>0`.
The L has a horizontal arm of length `A` and thickness `s`, and a
vertical arm of length `h` and thickness `B`.

Apply the top-edge argument also to the transposed board and transposed
tile. Its parameters `(B,D,s,t)` are `(s,t,B,D)`. A two-copy conclusion
there transposes back to the desired conclusion. We can assume all
copies along the top expose full width and all along the left expose
full height. In particular the corner copy has both arms along the
edges. Reflecting the board gives the same alternatives at the other
edges, so we may assume the analogous condition on every edge.

The top copies fill rows `[0,s)`. On row `s` their bases leave gaps
of length `D` or `2D`, since each top copy leaves a length `D` at one
end of its interval. Every gap is filled by copies whose top row is
`s`, because all higher rows are occupied. Call these fresh copies
short or long according to whether they expose `B` or `A` on that row.
Each has height `h`, so `H ≥ s+h`. There is at least one gap because
each top copy contributes positive missing length. By transposition
we also have `W ≥ B+A`.

If `D=B`, two copies tile width `2B` and height `h+s`. Place one base
in the left half starting at row zero with its tip at the top, and the
other in the right half starting at row `s` with its tip at the bottom.
The dimension bounds give containment. The case `t=s` follows by
transposition. We henceforth exclude both equalities.

### Restricting the two ratios

Put `d=D/B` and `e=t/s`. We show that `d` must be `1/2` or `2`. The
same will hold for `e` by transposition.

If `d<1`, a gap must have length `2D`, and this is less than both
`2B` and `A`. It must equal `B`, giving `d=1/2`.

Suppose `d>1`. On row `h=s+t` every fresh short copy occupies its
full width `A`, since its horizontal arm is at the bottom. Every
fresh long copy occupies at least its base width `B`. Thus a run of
consecutive short copies on row `s` has at most two members. Indeed
the tip of each must point away from any immediately neighboring
short copy, whose base persists to row `h`.

A gap of length `D` contains only shorts and hence forces `d=2`.
Otherwise every gap has length `2D`. Each contains at most one long,
and it must contain one, since `2D>2B` excludes a run of shorts alone.
The remaining width is `D−B`, so there are `d−1` shorts and `d` is an
integer. For `q` gaps there are exactly `2q` top copies, by summing
their missing lengths. Counting the fresh copies on row `h` gives

    q ((d−1) A + B) ≤ W = 2q A,
    d² ≤ 2(d+1).

This excludes every integer `d ≥ 3`, proving the restriction.

### Excluding the remaining ratios

If `d=2` and `e=1/2`, then `t<s`. Fresh long copies also occupy
their full width on row `h`, as `s ≤ h < 2s`. Consequently a fresh
short must point out of its gap, since it cannot project into any
neighbor from that gap. A gap of length `2B` has two shorts pointing
outwards. A gap of length `4B` has one long and one outward short.
Thus every gap has an outward short at one or both ends.

The first gap starts at `B` and the last ends at `W−B` by the corner
orientations. The first cannot have a leftward short and the last
cannot have a rightward short, because the projection has length
`2B`. Successive gaps are separated by at most two top bases, hence
at most `2B`. A rightward short at the end of one gap and a leftward
short at the start of the next would overlap on row `h`. Starting
with the first gap therefore forces a rightward short at every gap,
a contradiction. Transposition excludes the other mixed ratio.

For the two equal-ratio cases rescale the horizontal and vertical
coordinates separately. This is legitimate because every row interval
in the tiling has length `A` or `B`, so every endpoint is a multiple
of `gcd(A,B)` by counting from the left edge. Likewise column interval
endpoints are multiples of `gcd(h,s)`. All copies therefore consist
of whole blocks of these two side lengths.

If both ratios are `1/2`, the scaled tile is a three-by-three square
missing one corner. The top-left copy leaves the cell `(2,2)` empty.
The gap containing it in row 2 has length at most 2, and so does the
gap in column 2. But every cell of its occupant belongs to a row or
column of that copy of length 3. This is impossible.

If both ratios are `2`, the scaled tile has two arms of length 3 and
thickness 1. The first gap on row 1 has length 4. Indeed a length 2
gap would require two outward shorts and the left one would project
past the board. Likewise the first gap on column 1 has length 4.
Both gaps thus run over indices `[1,5)`, each filled by one long and
one short. The copy covering `(1,1)` has a long row or column there.
Transpose if necessary to make its row long. The row covers columns
1 through 3, and its vertical arm points downwards in column 1 or 3.

* If that arm is in column 1, the two shorts at `(4,1)` and `(1,4)`
  have bases extending downwards and rightwards respectively. Thus
  on row 2 the cells in columns 1 and 4 are occupied, and on column
  2 the cells in rows 1 and 4 are occupied. None of these copies
  covers `(2,2)`, which cannot fit a length 3 arm in either direction.
* If that arm is in column 3, the long in column 1 covers rows 2
  through 4. Its horizontal arm must point right and cannot be at
  row 2 because it would hit `(3,2)`. Hence it is at row 4. Now
  `(2,2)` is free but bounded on row 2 by columns 1 and 3 and on
  column 2 by rows 1 and 4. Again no length 3 arm fits.

This exhausts the possibilities and proves the claim.
