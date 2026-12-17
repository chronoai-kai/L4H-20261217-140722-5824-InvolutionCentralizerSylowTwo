# Lifting an involution through the wreath-product construction

Henriksson’s construction for Kourovka Problem 18.96 gives locally
finite involution centralizers. Its elementary abelian kernel
introduces a Klein four subgroup into the centralizer of the
embedded involution. Switching the module to odd characteristic
restores a copy of the non-locally-finite group in that centralizer.

For the first statement, let $z$ be the embedded involution and
let $M=\ker\rho$. The group $M$ is a nonzero elementary abelian
2-group. Given $0\ne w\in M$, either conjugation by $z$ fixes $w$,
or it fixes the nonzero sum $w+zwz^{-1}$. This gives an involution
of $M$ commuting with $z$. It has trivial projection under $\rho$,
while $z$ has nontrivial projection. The two involutions generate a
Klein four group. This excludes the required order-two Sylow
subgroup for the marked centralizer, since a finite 2-subgroup
of a locally finite group with that Sylow condition has order at
most two.

For the second statement, keep the wreath product $Q=O\rtimes A$,
the action through $\pi:Q\to A$ on the coefficient space, and the
sum condition $\Sigma(v)=\lambda(\pi(q))$. Assume the coefficient
field has odd characteristic and $\lambda$ is a 1-cocycle. For
$q=(1,a)$, with $a$ an involution of $A$, any involution $(v,q)$
has $qv=-v$. Put $h=v/2$, so $v=h-qh$. In the ambient semidirect
product, $(v,q)=(h,1)(0,q)(-h,1)$.

For each $r\in C_O(q)$, the element $(h-rh,r)$ commutes with
$(v,q)$ by the same conjugation formula. It satisfies the defining
sum condition because $\pi(r)=1$ and $\Sigma(rh)=\Sigma(h)$.
The resulting homomorphism from $C_O(q)$ is injective by
projection to $O$. The subgroup supported on the two coordinates
$1,a$ of $O$ and having equal values there is isomorphic to the
group $S$ used in the construction. It is fixed by $q$. Since $S$
is an infinite finitely generated group, the lifted centralizer
is not locally finite.

Lean 4.35.0 checks both module facts in Cocycles.lean. The
application to the wreath product is the written argument above.
For a direct check in $\mathbf F_3$, take $q$ acting by negation
and $v=1$. Then $h=2$ and $h-qh=2-1=1$. In $\mathbf F_2^2$ an
involution acting by $(x,y)\mapsto(x+y,y)$ sends $(0,1)$ to
$(1,1)$ and fixes their sum $(1,0)$.

Henriksson’s separate draft for Problem 20.95 keeps its finite
subgroup restriction through Amelio’s periodic quotients. The
available finite-subgroup lifting statement does not give a
local-finiteness proof for the marked centralizer of that
quotient. Problem 15.101 remains open in the work checked here.

The formalization and source comparison were developed in Codex
using GPT-6 and are shared under CC BY 4.0.

[Henriksson, Proposition 3.1](https://doi.org/10.5281/zenodo.24913807) · [Henriksson, Proposition 4.3](https://doi.org/10.5281/zenodo.24906923) · [Amelio, Lemma 5.31 and Theorem 6.7](https://arxiv.org/pdf/2509.11958v2) · [Kourovka 15.101 and earlier reductions](https://github.com/lean4human/L4H-20261217-140722-5824-InvolutionCentralizerSylowTwo/issues/2)
