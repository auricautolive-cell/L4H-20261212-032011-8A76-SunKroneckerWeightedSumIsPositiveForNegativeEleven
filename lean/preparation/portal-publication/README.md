# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sun’s positivity conjecture for the Kronecker-weighted sum of discriminant negative eleven

## Original statement

    For each positive integer $n$, let $\Omega(n)$ count the prime factors of $n$ with multiplicity, with $\Omega(1)=0$. For real $x$, define
    
    $$
    S_{-11}(x)=\sum_{1\le n\le x}(-1)^{n-\Omega(n)}\left(\frac{-11}{n}\right).
    $$
    
    Here $\left(\frac{-11}{n}\right)$ is the Kronecker symbol. Prove or disprove that $S_{-11}(x)>0$ for every real $x\ge 771862$.

## Source or original work

    Zhi-Wei Sun, On a Pair of Zeta Functions, thirteenth arXiv version, 20 October 2016. Page nine, Conjecture One dot Three, the strict positivity assertion for discriminant negative eleven.

## Definitions and assumptions

    The sum ranges over positive integers $n$. As a function of $n$, the Kronecker symbol $\left(\frac{-11}{n}\right)$ is the quadratic character modulo $11$. It is $0$ on residue class $0$, $1$ on residue classes $1,3,4,5,9$, and $-1$ on the other classes modulo $11$.
