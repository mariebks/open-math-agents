# How often can the number of equal-length factorizations occur?

A negative answer to [Salvo Tringali's question on MathOverflow, 277883](https://mathoverflow.net/questions/277883). Written for @mariebks with Codex, 13 December 2026.

For a nonzero nonunit $x$ in the ring of integers of a number field $K$, let $f(x)$ count its factorizations into irreducibles up to associates and order. Let $S_K$ be the set of values $f(x)$ for which all factorizations of $x$ have the same length.

**Theorem.** If the class number of $K$ is five, then
$$
                  \sum_{m\in S_K} \frac1m <\infty .
$$
In particular, infinitely many positive integers are missing from $S_K$. One example is the [field of discriminant $-47$](https://www.lmfdb.org/NumberField/2.0.47.1).

## 1. Prime ideals as labels

Factor the principal ideal $(x)$ uniquely into prime ideals. Record this as a multiset of labels, each label being an actual prime ideal, with a color given by its ideal class in the additive group $\mathbb Z/5$. An atom is a nonempty multiset of total color zero which has no proper nonempty submultiset of total color zero.

Factorizations of $x$ up to associates and order correspond bijectively to partitions of the multiset into atoms. Indeed, zero total color is equivalent to being a principal ideal. A generator is irreducible exactly when the multiset is an atom, by unique factorization of ideals. Generators of one ideal are associates, and a unit in the product can be absorbed into one factor. This correspondence preserves length.

Any zero-sum remainder can be partitioned into atoms by repeatedly removing a smallest nonempty zero-sum submultiset. Labels of color zero are forced singleton atoms, so we delete them. This subtracts a constant from every length and leaves the count unchanged. The empty remainder has one partition.

## 2. At most one abundant color

Assume all partitions have the same length. At most one nonzero color can have five or more occurrences, counted with multiplicity. Otherwise take five of each of two such colors $g,h$. There is a partition into two monochromatic atoms. If $h=-g$, pairing them instead gives five atoms. In the remaining cases we may exchange the colors to get $h=2g$. We can then use one atom of type $gggh$ and two of type $ghh$. Each is minimal since the positive weights $1$ and $2$ sum to exactly five within each block. Both alternative partitions extend by the same partition of the remainder, contradicting equality of lengths.

Choose a most frequent nonzero color, called the main color, and let $s$ be the total number of occurrences in the other colors. We have $s\le12$. There are only finitely many possibilities for the main color and the colored multiplicities of all other labels, up to renaming. Call these the auxiliary data. If no labels survive, the count is one.

## 3. Capping the largest multiplicity

Order the distinct main-color labels $P_0,\ldots,P_k$ by decreasing multiplicity
$$
                          a\ge t_1\ge\cdots\ge t_k\ge1 .
$$
Write $B=s+\sum_i t_i$. The only atom consisting solely of $P_0$ is $P_0^5$. Every other atom has at most four copies of $P_0$ and uses at least one of the other $B$ occurrences. Thus, if $a>4B$, every partition contains $P_0^5$. Removing one such block gives a bijection with the partitions after deleting five occurrences. Its inverse adds the block.

Repeat until the first multiplicity is bounded by $4B$, keeping the same labels and order fixed. The resulting first multiplicity $a'$ may be zero. Consequently the count is determined by the auxiliary data, the ordered tuple $(t_1,\ldots,t_k)$, and an integer
$$
                        0\le a'\le100(1+\sum_i t_i).
$$
We use the original multiplicities, before deletion, for the next lower bound.

## 4. Independent choices of blocks

Set $t_0=a$, $q_i=\lfloor(t_i-1)/100\rfloor$ for $1\le i\le k$, and $j=\lfloor k/5\rfloor$. For each adjacent pair $P_{i-1},P_i$, reserve $50q_i$ copies of each endpoint. No label is overdrawn. For an interior label the total reservation is at most $100q_i\le t_i-1$, by the ordering. The endpoint estimates follow as well. This leaves at least one unused copy of every label.

For each pair and each $h=1,2,3,4$, independently choose an integer $u_{i,h}\in[0,q_i]$ and use $5u_{i,h}$ blocks of type
$$
                       P_{i-1}^{h}P_i^{5-h}.
$$
At either endpoint these blocks consume a multiple of five, at most $5q_i(1+2+3+4)=50q_i$. Fill the rest of that pair's reservation with pure blocks of five. All these blocks are atoms because their five labels have the same nonzero color.

Next take one free copy of each of $5j$ distinct labels among $P_1,\ldots,P_k$. Split them into $j$ fixed, disjoint groups of four and $j$ distinct extra labels. Each of the $j!$ matchings of extras to groups supplies $j$ more atoms. Partition the remaining fixed multiset once and for all. Its total color is zero because we removed only atoms.

The choices are recoverable from the resulting unordered partition. Cancel the fixed remainder as multisets of atoms. Blocks with five distinct labels recover the matching. Blocks on exactly two distinct labels determine their adjacent pair, their type $h$, and their count $5u_{i,h}$. Hence
$$
          f(x)\ge j!\prod_{i=1}^k(q_i+1)^4
               \ge \frac{j!}{100^{4k}}\prod_{i=1}^k t_i^4 .
$$

## 5. Summing over the possible counts

Use one code from Section 3 for each distinct $m\in S_K$ other than one. Different counts require different codes. For fixed auxiliary data and fixed tuple of length $k$, the first multiplicity has at most $101(1+\sum_i t_i)$ possible values. Since $1+\sum_i t_i\le(k+1)\prod_i t_i$, the sum of reciprocals contributed by these codes is at most
$$
              101(k+1)\frac{100^{4k}}{\lfloor k/5\rfloor!}\prod_i t_i^{-3}.
$$
Dropping the ordering restriction on the positive tuple and summing over its entries gives at most
$$
              101(k+1)\frac{(100^4\zeta(3))^k}{\lfloor k/5\rfloor!}.
$$
The sum over $k$ converges by grouping according to $k\bmod 5$ and applying the ratio test. The auxiliary data have only finitely many possibilities. The theorem follows, since the harmonic series diverges.

## 6. Verifying an example field

For $K=\mathbb Q(\sqrt{-47})$ put $\alpha=(1+\sqrt{-47})/2$. The integral basis $1,\alpha$ has discriminant $-47$, and the norm of $u+v\alpha$ is $(u+v/2)^2+47v^2/4$. In particular there is no element of norm two.

The imaginary quadratic Minkowski bound $2\sqrt{47}/\pi$ is less than five. Thus the ideal classes are generated by primes over two and three. Both split, since $X^2-X+12$ reduces modulo each to $X(X-1)$. Let $P=(2,\alpha)$ and $Q=(3,\alpha)$. Norms and reduction modulo the conjugate primes give
$$
                    (\alpha)=P^2Q,\qquad(\alpha+4)=P^5 .
$$
Indeed the norms are 12 and 32, and $\alpha$ is 1 at either conjugate prime. The class of $P$ generates the group, has order dividing five, and is nontrivial because $P$ has norm two. The class number is therefore five.

This is a written proof. Its Lean verification and any official submission are tracked separately.
