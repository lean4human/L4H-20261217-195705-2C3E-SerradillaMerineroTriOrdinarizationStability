# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eventual stabilization of tri-ordinarization counts at fixed deficit

## Original statement

    Prove that for every fixed nonnegative integer $j$, the number $t_{g,\lfloor g/2\rfloor-2-j}$ is eventually constant as the genus $g$ tends to infinity. Equivalently, prove that
    $$
    \forall j\in\mathbb N_0\ \exists G,c\in\mathbb N_0\ \forall g\ge G,\qquad
    t_{g,\lfloor g/2\rfloor-2-j}=c.
    $$
    The depth in this formula is positive for all sufficiently large $g$.

## Source or original work

    José Miguel Serradilla-Merinero, Beyond quasi-ordinarization: swapping the multiplicity for a large gap, arXiv:2612.26281v1, 16 December 2026. Section 8, Question 8.1, second clause, p. 18. The count is defined in Section 6, pp. 13–14.

## Definitions and assumptions

    A numerical semigroup is an additive submonoid $S$ of $\mathbb N_0$ with finite complement. Its genus is the number of gaps $g=\#(\mathbb N_0\setminus S)$ and its multiplicity $m$ is its least positive element. For $g\ge3$, write $F_1>F_2>F_3$ for its three largest gaps. The count $t_{g,r}$ includes exactly the semigroups of genus $g$ with $m\le g-2$ for which $(S\setminus\{m\})\cup\{F_3\}$ is a numerical semigroup and $\#\{s\in S:0<s\le g-2\}=r$. The swap already contains zero and has finite complement, so its validity is equivalent to additive closure.
