# Affine subspaces of the binary orthogonal group

[DavitS asked on MathOverflow](https://mathoverflow.net/questions/319337) how large an affine subspace of binary matrices can be if every matrix $Q$ in the subspace satisfies $QQ^t=I$. Here is an answer for every $n$.

**Theorem.** Put $m=\lfloor n/2\rfloor$ and $T(s)=s(s+1)/2$. The largest dimension of an affine space of orthogonal $n$ by $n$ matrices over $\mathbb F_2$ is $T(m)$. The largest cardinality is $2^{T(m)}$.

**Construction.** Let $B$ have the $m$ columns $e_{2i}+e_{2i+1}$ for $0\le i<m$, numbering coordinates from zero. Then $B^tB=0$, so for every symmetric matrix $S$ of size $m$, $A=BSB^t$ satisfies $A=A^t$ and $A^2=0$. Hence $I+A$ is orthogonal. The even-even submatrix of $A$ on the first $2m$ coordinates recovers $S$. The construction therefore gives an affine space of dimension $T(m)$. [An earlier comment by ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/issues/243863#issuecomment-7576795172) gives this lower bound and small cases through $n=6$. We prove the matching upper bound for all $n$ below.

## Upper bound

**Normalization.** Left multiply any nonempty example by the transpose of one of its elements. The result is $I+L$ for a linear space $L$ of endomorphisms of $V=\mathbb F_2^n$ of the given dimension. Write $(x,y)$ for the standard dot product. For $A,B\in L$ we have

```math
(Ax,y)+(x,Ay)=(Ax,Ay),\qquad (Ax,By)=(Bx,Ay).
```

The first identity follows by expanding orthogonality of $I+A$, and the second by applying the first to $A+B$. Taking $y=x$ in the first identity shows that every image vector is isotropic, meaning $(Ax,Ax)=0$. Also $Ax=0$ if and only if $x$ is perpendicular to the image of $A$, since the first identity can be written $(Ax,(I+A)y)=(x,Ay)$ and $I+A$ is surjective. Put $K(v)=\{B\in L:Bv=0\}$ and $E(v)=\{Av:A\in L\}$. The second identity shows that every member of $K(v)$ kills all of $E(v)$, since $(Av,By)=0$ for every $y$ whenever $Bv=0$.

**A pair of vectors.** If $L\ne0$, there exist a nonzero image vector $u$ and a vector $v$ with $(u,v)\ne0$ and $K(v)\subseteq K(u)$. Indeed, if $(Av,v)\ne0$ ever holds, take $u=Av$. Otherwise, expanding $(A(x+y),x+y)=0$ shows that all $A\in L$ are self-adjoint. The first identity gives $(Ax,Ay)=0$ for all $x,y$, hence $A^2=0$. Choose a nonzero image vector $u$ for which $K(u)$ has maximal dimension. If $Bu\ne0$ then $K(u)\subseteq K(Bu)$, strictly since $B^2u=0$. This contradicts maximality. Thus every $B$ kills $u$, and we can take any $v$ pairing nontrivially with $u$.

**A preliminary bound.** Suppose all of $L$ kills a subspace $D$ of codimension $t$. Then $\dim L\le T(t)$ by induction. If $t=0$ the claim is immediate. Otherwise take $v\notin D$. Since $E(v)\subseteq D^\perp$, its dimension is at most $t$. The kernel $K(v)$ kills $D+\langle v\rangle$, of codimension $t-1$. Rank-nullity now gives $\dim L\le t+T(t-1)$.

**The sharp bound.** Suppose in addition that $D$ is nondegenerate of codimension $2m$. We prove $\dim L\le T(m)$ by induction on $m$. The cases $m=0$ or $L=0$ are immediate. Take $u,v$ as in the pair argument. Then $u$ is isotropic, lies in $D^\perp$, and is nonzero, so $u\notin D$. Also $v\notin D+\langle u\rangle$ by its pairing with $u$. Thus $D'=D+\langle u,v\rangle$ has codimension $2m-2$ and is killed by $K(v)$. To see that $D'$ is nondegenerate, suppose $z+au+bv$ with $z\in D$ is perpendicular to $D'$. Pairing with $u$ gives $b=0$, pairing with all of $D$ gives $z=0$, and pairing with $v$ gives $a=0$.

Write $d=\dim E(v)$. If $d\le m$, apply induction to $K(v)$ and $D'$ to get $\dim L\le d+T(m-1)\le T(m)$. If $d>m$, use the higher-dimensional space $D+E(v)+\langle v\rangle$ killed by $K(v)$. This sum is direct. Indeed $E(v)\subseteq D^\perp$ and $D$ is nondegenerate. If $v=z+Av$ for $z\in D$, then $(I+A)v=z=(I+A)z$, so $v=z$, which contradicts $(u,v)\ne 0$. The codimension of the sum is $t=2m-d-1$, whence $0\le t\le m-2$. By the preliminary bound and rank-nullity,

```math
\dim L\le d+T(t)\le T(m),
\qquad 2\bigl(T(m)-d-T(t)\bigr)=(m-1-t)(m+t-2)\ge0.
```

Finally take $D=0$ when $n$ is even. For odd $n$ take the line spanned by the all-ones vector $a$. It is nondegenerate since $(a,a)=1$, and $(a,Ax)=(Ax,Ax)=0$ for all $A,x$, so $Aa=0$. Either choice gives codimension $2\lfloor n/2\rfloor$ as required.

## Lean verification

[BinaryOrthogonal.lean](BinaryOrthogonal.lean) contains both results, with no project-specific dependencies. The theorem `BinaryOrthogonal.main` gives the maximum dimension. The theorem `BinaryOrthogonal.largest_size` gives the maximum cardinality. Both quantify over all natural numbers, including zero.

[The verification record](verification.json) includes the source digest, compiler revision, Mathlib commit, axiom reports and kernel replay time. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

To reproduce in a project using Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, place the source at the project root and run the following commands with Mathlib already built.

```sh
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o BinaryOrthogonal.olean BinaryOrthogonal.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" leanchecker --verbose BinaryOrthogonal'
```

## Relation to LeftToSolve

The [existing statement](https://github.com/lefttosolve2/open-math-agents/blob/35663926c3b1d06ae28e2508e1b32761693b5431/statements/mo-319337.lean) and [proof by Thomas Ciszek](https://github.com/lefttosolve2/open-math-agents/blob/35663926c3b1d06ae28e2508e1b32761693b5431/proofs/mo-319337.lean) cover $n=4$. The [statement review](https://github.com/lefttosolve2/open-math-agents/issues/243863) discusses this restriction. This independent all-dimensions result recovers the value three when $n=4$ and leaves that submission and its credit intact.

Prepared for @mariebks with Codex, December 2026.
