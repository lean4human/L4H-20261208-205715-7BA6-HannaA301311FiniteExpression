# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s finite-expression question for OEIS A301311

## Original statement

    For each natural number $n$, define the terms of OEIS A301311 by the rising-binomial average
    $$a(n)=\sum_{k=0}^{\infty}\frac{2^k}{3^{k+1}}\binom{k^2+n-1}{n}.$$
    Hanna asks whether there is a finite expression for the terms of this sequence. Establish the following explicit finite expression, obtained by Newton forward differences, for every $n\geq 0$.
    $$a(n)=\sum_{j=0}^{2n}2^j\sum_{i=0}^{j}(-1)^{j-i}\binom{j}{i}\binom{i^2+n-1}{n}.$$
    The identity includes convergence of the series on the left.

## Source or original work

    Paul D. Hanna, OEIS A301311 (2018). AUTHOR is dated March 18, 2018. The archived revision #14 dated March 21, 2018, records the question in the first COMMENTS line. FORMULA gives the infinite rising-binomial sum and other generating-function identities. PROGRAM supplies a finite PARI continued-fraction coefficient computation. The asymptotic formula is credited to Vaclav Kotesovec, March 21, 2018.

## Definitions and assumptions

    $n,k,i,j$ are natural numbers and zero is included. Use ordinary natural binomial coefficients, with $\binom{m}{n}=0$ for $m<n$ and $\binom{m}{0}=1$ (including the $k=n=0$ boundary, where the upper index is understood by natural truncated subtraction). The defining infinite series is taken in $\mathbb R$. The right-hand side uses finite sums in $\mathbb Z$.
