# Exponential coordinate degree for exact dispersion on a polygon boundary

A proposed disproof of [the formal statement of MO 512085](https://github.com/lefttosolve2/open-math-agents/blob/d66762480549b2f755c67c22173e8b5527424bcc/statements/mo-512085.lean) by an output length lower bound. The [original question by Nandakumar R](https://mathoverflow.net/questions/512085) asks for an algorithm polynomial in the polygon size and number of points. The formal version specifies a particular exact representation of the answer. The argument below concerns that representation. It leaves open the complexity of approximations and of models allowing succinct arithmetic expressions.

**Theorem.** For every integer $m\ge2$ there is a rational convex polygon with nonempty interior, at most $2m+2$ vertices and $O(m\log m)$ input bits, such that every optimal placement of $2m+1$ boundary points has an abscissa annihilated by no nonzero rational polynomial of degree less than $2^{m-1}$. Consequently the output required by the formal statement cannot be produced in polynomial time.

The proof uses a thin polygon to turn all optimal placements into solutions of the same quadratic equations. We then prescribe 5-adic congruences on the polygon while keeping its shape inside the tolerances of the geometric argument.

## 1. A family with room to perturb the coefficients

Put $N=2m$, $\epsilon=1/(100m)$, $t=1/(100m^2)$, $h=\epsilon(1-t)$, $H=\epsilon(1+t)$ and $c=\epsilon t/(10m^2)$. Choose a rational $L$ with $|L-N|<1/100$ and write $d=L/N$. For $1\le i\le m$ let $v_i=2i-1$ and take rational slopes and intercepts satisfying

$$
|a_i+2cv_i|<c/(10m),\qquad |b_i-(\epsilon+cv_i^2)|<c/(10m).
$$

Write $\ell_i(x)=a_i x+b_i$. Use as input the convex hull of the two tips $(0,0)$, $(L,0)$ and these $2m$ points

$$
(v_i\pm1/4,\ell_i(v_i\pm1/4)),\qquad 1\le i\le m.
$$

Each unperturbed line equals $\epsilon-cx^2+c(x-v_i)^2$. On $[0,L]$ it differs from $\epsilon$ by at most $5m^2 c$, and the perturbation changes its value by less than $0.4c$. Thus all lines lie in $[h,H]$ throughout the interval and have absolute slope below one. On $|x-v_i|\le1/4$, every other unperturbed line exceeds the $i$th one by at least $3c$, since the centers are at least two units apart. Hence the sample points lie below every line other than their own. Both tips lie below every line as well.

The hull is contained in $[0,L]\times[0,H]$ and in $y\le x$. Its floor runs from tip to tip. The upper boundary coincides with $\ell_i$ on the window $|x-v_i|\le1/4$, by the segment between the two samples and the supporting half-plane. The chord joining the leftmost and rightmost upper samples has height at least $h$ everywhere from $3/4$ to $2m-3/4$. Together with the floor this gives a rectangle of positive area in the hull. At each abscissa strictly inside this interval the only boundary heights are zero and the upper boundary height, which is in $[h,H]$. This follows from convexity by taking the segment from an interior point of the vertical section to each of its ends.

## 2. Every optimum alternates

Place trial points at $x_j=jd$ for $0\le j\le N$, on the floor at even indices and on the roof at odd indices. All odd indices lie in their indicated windows. Consecutive squared distances are at least $d^2+h^2$ and all other distances are at least $2d$.

Take any optimal placement and write $s$ for its minimum squared distance. An optimum exists by compactness. Order the points by abscissa, writing them $(x_j,y_j)$. Since $0\le y_j\le H$, the lower bound $s\ge d^2+h^2$ implies that each horizontal gap $g_j=x_{j+1}-x_j$ satisfies

$$
g_j\ge d-\delta,\qquad
\delta=(H^2-h^2)/d < \epsilon^2/(20m^2).
$$

Indeed $g_j^2\ge d^2-(H^2-h^2)$, and one can divide the difference of squares by $d+g_j\ge d$. The gaps are positive. As their sum is at most $Nd$, each is also at most $d+N\delta$, and $|x_j-jd|\le N\delta$ by summing on either side. In particular $|x_j-j|<1/10$, $x_0\le N\delta$ and $L-x_N\le N\delta$. One gap is at most $d$, so $s\le d^2+H^2$. Every nonconsecutive pair has distance greater than $\sqrt{s}$, since each gap exceeds $0.9$.

Every consecutive vertical difference satisfies

$$
|y_{j+1}-y_j|^2 \ge h^2-(2d+N\delta)N\delta > (0.8\epsilon)^2.
$$

For the last inequality use $h\ge0.9975\epsilon$, $N\delta<\epsilon^2/(10m)$ and $2d+N\delta<3$. Since $y_0\le x_0\le N\delta$, induction shows that even heights are below $0.4\epsilon$ and odd heights exceed $0.6\epsilon$. At every interior index the only boundary heights are zero and a roof height in $[h,H]$. Thus internal even points are on the floor and the odd ones are on their specified lines.

## 3. Every consecutive distance is tight

Replace the end points by $(0,0)$ and $(L,0)$. This only increases their distances to their respective immediate neighbors, strictly if a point changed. Other pairs retain strict slack by the horizontal gap bound.

If there is any slack at the gap from $k$ to $k+1$, move each point by changing its abscissa by $\tau w_j$ along its own edge, where $w_j=j$ for $j\le k$ and $w_j=j-N$ for $j>k$. Both tips stay fixed. For sufficiently small $\tau>0$, the moving points stay on their original facets and all previously strict inequalities remain strict. Every gap except the chosen one increases by $\tau$. Its squared horizontal component increases by at least $1.8\tau$, while its squared vertical component can decrease by at most $4HN\tau$, since the slopes are bounded by one and the heights remain in $[0,H]$. We have $4HN<0.1$. Thus all distances would strictly exceed $\sqrt s$, a contradiction. It follows that the original end points were already the tips and every consecutive squared distance equals $s$.

Let $z_i=x_{2i}$ for $0\le i\le m$. Each intervening odd point is equidistant from its two floor neighbors, so its abscissa is their midpoint. We obtain $z_0=0$, $z_m=L$ and

$$
4s=(z_i-z_{i-1})^2+\bigl(a_i(z_i+z_{i-1})+2b_i\bigr)^2
\quad(1\le i\le m). \tag{1}
$$

## 4. Arithmetic choices with small descriptions

For rationals, write $x\equiv y\pmod{5^j}$ if the 5-adic order of $x-y$ is at least $j$. This makes sense even when either denominator contains a factor of five. Impose the following extra conditions, independently of the real inequalities in Section 1.

$$
\begin{aligned}
a_1&\equiv 7\pmod{3125}, & b_1&\equiv30\pmod{625},\\
a_i&\equiv 1\pmod{125}, & b_i&\equiv42/5-(i-2)\pmod{25} &&(2\le i\le m),\\
L&\equiv -42/5+(m-1)\pmod{25}.
\end{aligned}
$$

There is a single explicit rule. Put $K=10^{13}m^8$. For a center $x$ from Section 1 and the specified residue $r$, use

$$
\frac{Kx+r}{1+K}.
$$

For the slope, intercept and length respectively, the integers $Kx$ are $-2\cdot10^8m^3v_i$, $10^{11}m^7+10^8m^3v_i^2$ and $2\cdot10^{13}m^9$. Each is divisible by $5^8$. Also $5r$ is integral, so $Kr$ is divisible by $5^{12}$. Since $1+K$ is prime to five, the difference from $r$ has 5-adic order at least eight. The real error is $|x-r|/(1+K)<20m/K<1/(10^6m^6)=c/(10m)$.

The coefficients have a common denominator $5(1+K)$ and numerators polynomially bounded in $m$. The sample points involve just a fixed number of additions and multiplications of rationals of this size, so their coordinates also have $O(\log m)$ bits. Reducing fractions can only decrease those sizes. The unary point count and all length fields in the specified input encoding preserve the $O(m\log m)$ total.

## 5. Every solution has a coordinate of large degree

Choose an additive valuation $\nu$ on $\mathbb R$ whose valuation ring dominates $\mathbb Z_{(5)}$. Such a ring exists by [the Stacks Project, Lemma 10.50.2](https://stacks.math.columbia.edu/tag/00IA). Write $\gamma=\nu(5)>0$. Every nonzero rational $q$ has value $\operatorname{ord}_5(q)\gamma$, since the rational units of $\mathbb Z_{(5)}$ remain units. The value group may be any ordered abelian group. No compatibility with the real ordering is needed. Set $\nu(0)=+\infty$.

Write $z_i=H_i+u_i$ for $1\le i\le m$, taking

$$
H_i=-42/5+i-1\quad(i<m),\qquad H_m=L .
$$

Thus $u_m=0$. Congruences of polynomials below hold coefficient by coefficient. For the first equation of (1), substitution of $a_1=7,b_1=30$ would give

$$
(H_1+u_1)^2+(7(H_1+u_1)+60)^2=72+50u_1^2.
$$

The allowed perturbations change the inner affine expression by coefficients of valuation at least $4\gamma$. Its original constant has valuation $-\gamma$. Squaring therefore changes the polynomial by coefficients of valuation at least $3\gamma$. In particular the actual first equation has the form

$$
4s=72+25 F(u_1),
$$

with $F$ quadratic of 5-integral rational coefficients.

For $2\le i\le m$, put $x=u_i$ and $y=u_{i-1}$. Both $H_i-H_{i-1}$ and $a_i(H_i+H_{i-1})+2b_i$ are congruent to 1 modulo 25. The extra factor of 5 in the slope congruence allows for the denominator of $H_i+H_{i-1}$. Consequently the right side of (1) is congruent to

$$
(1+x-y)^2+(1+x+y)^2=2+4x+2x^2+2y^2\pmod {25}.
$$

Eliminating $4s$ and dividing by two yields exact equations

$$
u_{i-1}^2+2u_i+u_i^2=35+25G_i(u_1,u_{i-1},u_i), \qquad 2\le i\le m, \tag{2}
$$

where each $G_i$ has total degree at most two and 5-integral rational coefficients.

All $u_j$ have nonnegative valuation. Otherwise let $j$ be the last index attaining the minimum valuation $\alpha<0$. Then $j<m$. In (2) with $i=j+1$, the term $u_j^2$ has valuation $2\alpha$ and all other terms have strictly larger valuation, including every term of $25G_i$, which has valuation at least $2\gamma+2\alpha$. This contradicts the ultrametric inequality.

Thus the right side of (2) has valuation exactly $\gamma$ for every $i$. At $i=m$ we get $2\nu(u_{m-1})=\gamma$. If $0<\nu(u_i)<\gamma$ then $\nu(2u_i+u_i^2)=\nu(u_i)$, so $2\nu(u_{i-1})=\nu(u_i)$. Iteration gives

$$
2^{m-1}\nu(u_1)=\gamma.
$$

Let $B=2^{m-1}$. For any nonzero polynomial $\sum_{j<B}q_j X^j$ over $\mathbb Q$, the valuations of its nonzero terms at $u_1$ are pairwise distinct. After multiplication by $B$ they are $(B\operatorname{ord}_5(q_j)+j)\gamma$. The unique term of smallest valuation prevents cancellation. Therefore $u_1$ satisfies no nonzero rational polynomial of degree below $B$. The same is true of $z_1=u_1-42/5$ by rational translation. This argument applies to every real solution of (1), with no choice of a square-root branch.

## 6. Consequence for the exact output

Every optimal placement contains the point with abscissa $z_1$, regardless of how the output orders the points. A valid root description for this coordinate must use a nonzero integer polynomial. A zero polynomial could isolate a point in a closed rational interval only if the interval is a singleton, which would make $z_1$ rational. The description uses a dense coefficient list starting at degree zero, so it needs at least $B+1$ entries. Each encoded integer takes at least one bit. The output therefore has length at least $2^{m-1}+1$ bits.

In the specified stack machine model a fixed machine has a finite maximum number of pushes in a transition, even if the transition contains several stack operations. The output stack starts with at most the input length and grows by at most this fixed bound per step. Thus polynomial running time would give a polynomial output length in the input length. This contradicts the lower bound along the family above. $\square$
