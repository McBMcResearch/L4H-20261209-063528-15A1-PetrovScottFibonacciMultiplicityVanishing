# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Petrov–Scott Problem 8.23 on vanishing Fibonacci multiplicities

## Original statement

    For each integer $n\ge 1$, let $YF_n$ be the words in the letters $1,2$ whose letter sum is $n$. For a word $w\in YF_n$, let $h(w)$ count its twos. For $1\le j\le h(w)$, let $r_j(w)$ be the number of consecutive ones immediately after the $j$-th two, stopping at the next two or the end of the word.
    
    Prove that for every $n\ge 1$ and $u,v\in YF_n$, the multiplicity $N_{u,v}$ vanishes exactly when $h(u)\ne h(v)$ or there exists $1\le j\le\min(h(u),h(v))$ such that $r_j(u)<r_j(v)$. The runs may have length zero, and the second condition has no index when either word contains no two.

## Source or original work

    Leonid Petrov and Jeanne Scott, Random Fibonacci words via clone Schur functions, arXiv:2412.21126v2 (14 August 2025), p. 47, Problem 8.23, final sentence. The paper recalls the problem in §18 on p. 85.

## Definitions and assumptions

    For a composition $\kappa=(\kappa_1,\ldots,\kappa_m)$ of $n$ into positive parts, form the two ribbon row compositions $A(\kappa),B(\kappa)$ from Definition 8.12. Use the weight-preserving reading of $B$. For $m=2p+1\ge 5$, include $\kappa_{2p+1}$ in the sum for its first part, so that $\beta_1=1-p+\sum_{j=1}^{p+1}\kappa_{2j-1}$. This is the unique first part that preserves the weight with the other parts as printed. For example, $\kappa=(1,1,1,1,1)$ gives $(u(\kappa),v(\kappa))=(221,122)$ as in Figure 8. Let $u(\kappa)=\operatorname{Fib}(A(\kappa))$ and $v(\kappa)=\operatorname{Fib}(B(\kappa))$, where $\operatorname{Fib}$ is the inverse ribbon map of Definition 8.10.
    
    Let $N(\kappa)$ count the noncrossing partitions $\pi$ of $\{1,\ldots,n\}$ with $z(\pi)=\kappa$. Arcs join consecutive elements of a block. An arc $(a,b)$ is active at $i$ if $a<i\le b$. As in Eq. (8.1), $\ell_k(\pi)$ counts positions with $k$ active arcs, and $g_k(\pi)$ counts positions whose block predecessor ranks $k$ among the active left endpoints in increasing order. With $p$ the largest occupied level, $z(\pi)$ is the list $\ell_0,g_1,\ell_1-g_1,\ldots,g_p,\ell_p-g_p$ with the final term omitted when it is zero. Set $N_{u,v}=N(\kappa)$ for the unique matching composition with $(u(\kappa),v(\kappa))=(u,v)$, and set $N_{u,v}=0$ when there is no match.
