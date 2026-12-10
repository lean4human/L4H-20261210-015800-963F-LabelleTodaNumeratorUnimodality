# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Labelle’s Toda numerator unimodality conjecture

## Original statement

    Let $\mathfrak g$ be a split semisimple Lie algebra over $\mathbb Q$ with simple roots $\alpha_1,\ldots,\alpha_r$. For $\alpha=\sum_i a_i\alpha_i$ with $a_i\in\mathbb N$, put $d_i=(\alpha_i,\alpha_i)/2$ and
    $$
    (q)_\alpha=\prod_{i=1}^r\prod_{j=1}^{a_i}(1-q^{d_i j}).
    $$
    Define $\mathfrak J_0=1$ and, for $\alpha\ne 0$, define the rational function $\mathfrak J_\alpha$ by
    $$
    \mathfrak J_\alpha(q)=
    \frac{1}{1-q^{(\alpha,\alpha)/2}}
    \sum_{0\le\beta<\alpha}
    \frac{q^{(\beta,\beta)/2}}{(q)_{\alpha-\beta}}\,\mathfrak J_\beta(q).
    $$
    
    Conjecture 7.3 asserts that for every such $\mathfrak g$ and every $\alpha$, the polynomial $(q)_\alpha^2\mathfrak J_\alpha(q)$ is unimodal. Its coefficients, from degree zero through its degree, must weakly increase up to some index and weakly decrease thereafter.

## Source or original work

    Antoine Labelle, On a specialization of Toda eigenfunctions, arXiv:2502.10655v3 (28 July 2026). §7, p. 21, Conjecture 7.3. The setup and recursion are in §1, p. 1, Definition 1.1 and equation (2).

## Definitions and assumptions

    Normalize the invariant form on each simple component so that short roots have squared length $2$. The variable $q$ is an indeterminate. In the recursion, $0\le\beta<\alpha$ means that the simple-root coordinates of $\beta$ lie between $0$ and those of $\alpha$ and that $\beta\ne\alpha$. Theorem 1.1 gives an integral polynomial, and the Lean target compares its image in $\mathbb Q(q)$ with the recursive expression.
