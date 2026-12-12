# From a bounded partition to the tape output

The [algorithm](Algorithm.md) proves the original statement on paper. The Lean reduction for [MO 509623](https://mathoverflow.net/questions/509623) deliberately separates the existence of a bounded description from finding it and printing the full partition.

**What has been verified.** The research file [FrameProof.lean](FrameProof.lean) and its [verification report](verification.json) cover the new geometric construction. The last two geometric results are `compressed_frame` and `normalize_diameter`. They apply to all compact convex bodies in the plane with nonempty interior. The first returns four to thirty-two equal-diameter convex pieces outside a distinguished rectangle in normalized coordinates. The second constructs the similarity needed for normalization. The count lemma `strip_diagonals` gives the exact number of diagonal cuts for any admissible exterior count and any $n\ge64$.

**What remains.** Below are mathematical arguments for the three remaining formal steps. No machine implementation is claimed in this file.

### H1. Bounded counts

Apply Section 3 of the algorithm with $1\le n<64$. Use the actual closed cells in peel order as the list of convex bodies. The attained common diameter is positive because every cell has interior. This part requires no tape or running-time analysis.

### H2. Selecting a bounded list

The selector must work whenever the finite geometric description is feasible. It need not know the history of the cuts. It suffices to search for at most 63 cells for the small case and at most 33 cells including the central rectangle for the large case.

Here is why arbitrary convex bodies in the feasibility condition admit descriptions with boundedly many additional lines. Work in the normalized plane and include the rectangle among the cells. For every pair of different cells, weakly separate their disjoint open convex interiors by a line. These half-plane inclusions extend to the closed cells since a convex body is the closure of its interior. A cell is exactly the parent intersected with the assigned closed sides of its separating lines. Indeed, mix any point of that intersection a little toward an interior point of the cell. The mixture lies strictly on the assigned side of every separator for that cell, excluding it from every other cell. Coverage forces it to belong to the chosen cell, and closedness gives the original point.

Thus a bounded collection of separator coefficients suffices even if the given certificate does not use a cut tree. Each cell is a polygon. Encode any similarity as an affine map with orthogonal columns of equal positive length. To see this directly, subtract the image of the origin and divide by the scale. Distances and polarization show that the images of the standard basis are orthonormal and determine both coordinates of every image. This representation permits reflections. The rectangle equality, union, interior, disjointness and diameter tests use a bounded number of real variables. Search over exterior counts by finite branching. The squared-diameter test uses the nonzero integer $\lfloor n/2\rfloor$ only for $n\ge64$.

Section 4 of the algorithm now gives samples in polynomial time. For each sampled cell enumerate its vertices by intersecting pairs of nonparallel boundary lines. Transform back to input coordinates. Print $n$, the bounded list length, and the length-prefixed polygons. There is no need to output the similarity itself.

### H3. Postprocessing a producer with write-only output

For each fixed producer program, simulate it while recording its emissions. Do not assume that previously emitted values are readable. The postprocessor may receive an arbitrary input list of unknown length. In $t$ simulated steps the producer can touch only addresses within $t$ plus the largest absolute instruction offset of the origin. Keep the original nonnegative tape intact. Use negative addresses for a virtual tape, bookkeeping, registers and the intercepted output. A previously unseen virtual input address can be initialized on demand from the untouched original tape if nonnegative, and from zero otherwise. The head position, finite program control, offsets and branching are all reproducible by the same instruction set, including identical indexed-root calls. Scans and register transport over $O_p(t+1)$ physical positions per simulated step suffice. A halt is intercepted before the instruction executes.

The recorded output has length at most $t$. For small counts remove its two headers. For large counts the first polygon is a rectangle in the original coordinates, possibly with redundant entries. Find its two diagonals as the pairs realizing the maximum squared distance in that list, ignoring duplicate points. The only such pairs in a nondegenerate rectangle are its opposite corners, as is seen from its two coordinate ranges. All four extreme corners occur in every finite list with that hull. The long direction is unambiguous since $H\le1/16<5/16$ in normalized coordinates. Split the short edges into $k=\lfloor n/2\rfloor$ equal intervals and connect corresponding points. If $q$ exterior polygons follow the rectangle, split exactly $n-q-k$ strips diagonally. This lies between zero and $k$. These operations commute with similarities and all resulting pieces have the required diameter. Replacing just the first polygon preserves coverage and interior disjointness.

The list scans, explicit corner interpolation and writing therefore have polynomial cost in $t+n+1$. The hidden constants may depend on the fixed producer. The reduction composes the two polynomial bounds.
