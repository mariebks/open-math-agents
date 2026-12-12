# A sieve obstruction for short modular geometric progressions

This is a partial result on [Montgomery's question](https://mathoverflow.net/questions/104444/small-geometric-progression-modulo-n). The [formal problem](https://github.com/lefttosolve2/open-math-agents/blob/6dfad005f2562ab00a1e8715430d652896451251/statements/mo-104444.lean) asks for a uniform bound over all composite moduli. The unrestricted question remains open.

Fix a positive integer $C$. Call $a=(a_0,\ldots,a_4)$ admissible at $N$ if $a_i\equiv c m^i\pmod N$, $|a_i|^3\le C N^2$ for each $i$, and the Hankel matrix $H=(a_{i+j})_{0\le i,j<3}$ is nonsingular over $\mathbb Q$. Cubing the height bound absorbs any fixed real implied constant into $C$. Reversing both rows and columns gives the catalog's determinant.

**Theorem.** Given integers $B\ge1$ and $C\ge1$, there are arbitrarily large composite $N$ for which every admissible $a$ has the following property. The three integers

$$
a_1a_3-a_2^2,\qquad a_1a_2-a_0a_3,\qquad a_0a_2-a_1^2
$$

satisfy no nonzero integer linear relation with coefficients in $[-B,B]$.

In particular there is no uniform construction at the requested height in which the first three lifts always satisfy $a_0 a_2=a_1^2$ over the integers, even allowing a rational ratio. The theorem does not assert that admissible lifts exist at the selected moduli.

## 1. Encoding a progression

Write $R=(a_0,\ldots,a_3)$ and $S=(a_1,\ldots,a_4)$. Choose an integer representative $m$ of the ratio and put $q=(S-mR)/N$. The six normalized minors

$$
W_{ij}=(R_iS_j-R_jS_i)/N=R_iq_j-R_jq_i
$$

have size at most $2 C N^{1/3}$. Subtracting $m$ times the previous row in $H$, starting at the bottom, gives

$$
\det H = kN^2,\qquad k=\det
\begin{pmatrix}
a_0 & a_1 & a_2\\
q_0 & q_1 & q_2\\
q_1 & q_2 & q_3
\end{pmatrix},\qquad 0<|k|\le 6C.
$$

In particular the matrix

$$
\frac{\operatorname{adj}H}{N}=
\begin{pmatrix}
 W_{23}&-W_{13}&W_{12}\\
 -W_{13}&W_{03}+W_{12}&-W_{02}\\
 W_{12}&-W_{02}&W_{01}
\end{pmatrix}
$$

has determinant $Nk^2$. Thus $W$ and $k$ determine $N$.

## 2. A fixed vector costs a factor of the unit density

Fix a nonzero integer four-vector $u$ and consider only progressions with $u$ in the rational span of $R,S$. Then $u\wedge W=0$. On this subspace the map

$$
W\longmapsto (W_{01}+W_{23},W_{02}-W_{13},W_{03}+W_{12})
$$

is injective. Indeed, if the difference of two preimages is $(x,y,z,-z,y,-x)$ in lexicographic order, the sum of squares of its four wedge equations with $u$ is $\|u\|^2(x^2+y^2+z^2)$.

At least one of $u_0u_2-u_1^2,u_0u_3-u_1u_2,u_1u_3-u_2^2$ is nonzero. To see this, write $du=bR+cS$ with $d\ne0$. Dotting the three expressions for $du$ with $(a_4,-a_3,a_2)$ and $(a_2,-a_1,a_0)$ gives $b^2\det H$ and $c^2\det H$, respectively.

Take $P\mid N$ coprime to all nonzero values of these expressions for $u$ and all possible nonzero $k$. In $\mathbb Z/P\mathbb Z$, write $z=(1,m,m^2,m^3)$. We have $R=a_0z$, and $a_0$ is a unit because it divides the unit $k$ in this ring. Cramer's rule on the three rows defining $k$ gives integers $t,w$ with $ku=tR+wq$ in all four coordinates. Modulo $P$, $w$ is a unit. Indeed it divides each of the three expressions for $ku$, at least one of which is a unit. Hence

$$
W \equiv s\, z\wedge u\pmod P,\qquad s=k a_0/w\in(\mathbb Z/P\mathbb Z)^\times.
$$

Consequently the three compressed coordinates occupy at most $P\varphi(P)$ residue classes.

## 3. Choosing the composite modulus

Let $u$ range over a fixed finite list of $F$ nonzero vectors. Choose $P$ larger than any prescribed threshold, avoiding all primes up to a fixed bound that ensures the coprimalities above for every vector. Require also

$$
F(12C+1)(8C+1)^3\varphi(P)<P,\qquad 2\varphi(P)<P.
$$

Such $P$ exist by an elementary finite argument. For a sufficiently large integer $A$ equal to a factorial, use $P=\prod_{0\le i<2^r}(Ai+1)$. The factors avoid all small primes and form distinct divisors $d$ of $P$. The identity $\sum_{d\mid P}\varphi(P/d)=P$ and inequality $d\varphi(P/d)\ge\varphi(P)$ show that each block $2^j\le i<2^{j+1}$ contributes at least $\varphi(P)/(2A)$. Increase $r$ as needed. The second strict inequality excludes prime $P$.

Consider $N=Pj$ for $1\le j\le P^2$. Each compressed coordinate has absolute value at most $4CP$, giving at most $8C+1$ lifts per residue. Counting the vector, $k$, the residue data and the three lifts gives strictly fewer than $P^2$ possibilities. Every possibility determines at most one modulus by injectivity and the determinant identity. Some $N$ therefore avoids the whole list.

## 4. From three coordinates to four

Suppose $\ell$ is a nonzero vector giving a relation in the theorem. Write $(X,Y,Z)=\ell^\mathsf T\operatorname{adj}H$. The relation says exactly $Z=0$. Then $XR+YS$ has initial three coordinates $\det(H)\ell^\mathsf T$. Its last coordinate $D=Xa_3+Ya_4$ satisfies $|D|\le12BCN^2$.

To see $N^2\mid D$, adjoin a sixth lift $a_5=ma_4$. Every three-column minor of the resulting three-by-four Hankel matrix is divisible by $N^2$ by the same row subtractions. Expanding $D+Za_5$ in those minors proves divisibility. Thus $(k\ell_0,k\ell_1,k\ell_2,D/N^2)$ is a nonzero vector in the two-row plane, bounded in absolute value by $12BC$. Apply the finite-list obstruction to the whole box.

## Verification and context

The self-contained source **Sieve.lean** proves the result in namespace **ShortHankel**. The main declarations are **escape_finite_planes**, **escape_relations** and **no_exact_start**. The report in **verification.json** covers 28 declarations, strict implicits, Lean 4.33.1 and kernel replay. The proof uses integer arithmetic throughout.

The [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/6dfad005f2562ab00a1e8715430d652896451251/reductions/mo-104444.R1.lean) by jh005479-sudo includes the determinant divisibility, a near-cube construction with an exact start and a cubic construction for bounded numbers of prime factors. The [second reduction](https://github.com/lefttosolve2/open-math-agents/blob/6dfad005f2562ab00a1e8715430d652896451251/reductions/mo-104444.R2.lean) further isolates difficult moduli. The earlier desk note 1013462 by vavo addresses fixed polynomial recurrences. The present argument concerns fixed vectors in the row span. Research by mariebks with Codex (gpt-6.3-astra).
