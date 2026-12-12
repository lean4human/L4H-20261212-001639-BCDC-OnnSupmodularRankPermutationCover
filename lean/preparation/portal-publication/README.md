# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum rank-permutation cover for supmodular matrices

## Original statement

    Determine $p(m,n)$ for every pair of positive integers $m\le n$, including the pairs for which it is finite.
    
    Prove the following finite arithmetic formula for the exact value. Put $d=mn$, $N=d!$, and $B=2^d d!$. Let $X$ be the set of nondecreasing integer tuples $(x_1,\ldots,x_d)$ with $0\le x_1\le\cdots\le x_d\le B$. For $T\subseteq X$, let $a(T)$ count the rank arrays $\sigma\in\mathcal R_{m,n}$ for which the matrix $(x_{\sigma_{i,j}})_{i,j}$ fails to be supmodular for every $x\in T$. Use the convention $\binom{a}{k}=0$ for $k>a$.
    
    $$
    C_k=\sum_{T\subseteq X}(-1)^{|T|}\binom{a(T)}{k},
    \qquad
    p(m,n)=
    \begin{cases}
    \infty, & C_N=0,\\
    \left|\{k\in\{0,\ldots,N-1\}:C_k=0\}\right|, & C_N\ne 0.
    \end{cases}
    $$
    
    In the Lean target, the displayed value is at most a nonnegative integer $k$ exactly when some family of at most $k$ rank arrays covers all real matrices of the given size.

## Source or original work

    Shmuel Onn, On Supmodular Matrices, arXiv:2309.07700v1, 14 September 2023, DOI 10.48550/arXiv.2309.07700. Section One, printed page three, the first item of Question One dot Four and the preceding paragraph defining the minimum cover size.

## Definitions and assumptions

    Let $m,n$ be positive integers with $m\le n$. A real $m\times n$ matrix $A$ is supmodular if
    $$
    A_{i,j}+A_{r,s}\ge A_{i,s}+A_{r,j}
    \quad\text{for every }1\le i<r\le m\text{ and }1\le j<s\le n.
    $$
    A matrix is permutable if a rearrangement of its entries is supmodular. Let $\mathcal R_{m,n}$ be the set of $m\times n$ rank arrays $\sigma$, each containing the labels $1,\ldots,mn$ exactly once. For any real matrix $A$ of this size, write $x_1\le\cdots\le x_{mn}$ for its entries in nondecreasing order, with repetitions allowed. Define $(A^\sigma)_{i,j}=x_{\sigma_{i,j}}$. A family $S\subseteq\mathcal R_{m,n}$ covers the size if, for every real $A$ of that size, there is a $\sigma\in S$ such that $A^\sigma$ is supmodular. The minimum positive cardinality of such a family is $p(m,n)$. Set $p(m,n)=\infty$ if some real matrix of that size is nonpermutable.
