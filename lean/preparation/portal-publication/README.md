# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bala’s eventual totient period conjecture for OEIS A281428

## Original statement

    In the ring $\mathbb{Q}[[x]]$ of formal power series, the equation
    $$
    C(x)=\cosh\!\left(\int_0^x C(t)^4\,dt\right),\qquad C(0)=1,
    $$
    has a solution. For any such solution, the coefficients $a(n)=(2n)![x^{2n}]C(x)$ are integers. For every positive integer $N$ divisible by $2$ or by $3$, there exist a nonnegative integer $n_0$ and a positive integer $T$ such that $T\mid\varphi(N)$ and, for every integer $n\ge n_0$,
    $$
    a(n+T)\equiv a(n)\pmod{N}.
    $$

## Source or original work

    Paul D. Hanna’s OEIS entry A281428. Peter Bala proposed the second conjecture in the Comments section on March 3, 2026.

## Definitions and assumptions

    The formal integral is taken coefficientwise with constant term zero. The sequence index starts at zero. The notation $[x^k]C(x)$ denotes the coefficient of $x^k$, and $\varphi$ is Euler’s totient function.
