# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Manna–Mandal–Tura Open Problem 14.2(ii) on equality in the cograph distance multiplicity bound

## Original statement

    For a finite connected cograph $G$, let $D(G)$ be the ordinary shortest-path distance matrix and let $m_G(\lambda)=\dim_{\mathbb R}\ker(D(G)-\lambda I)$. The Dilworth number $\nabla(G)$ is the minimum number of chains covering $V(G)$ in the vicinal preorder $u\preceq v$ if and only if $N_G(u)\subseteq N_G[v]$, where $N_G(u)$ and $N_G[v]$ are the open and closed neighborhoods.
    
    Lou and Lin’s bound, stated as Theorem 6.4 in the survey, is $m_G(\lambda)\le\nabla(G)$ for distance eigenvalues $\lambda\notin\{-1,-2\}$. Characterize the connected cographs for which equality holds at some such eigenvalue, and give an explicit infinite family of pairwise nonisomorphic connected cographs attaining the bound.

## Source or original work

    Pallabi Manna, Santanu Mandal, and Fernando C. Tura. The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix. arXiv:2611.06981v1 (2026). Open Problem 14.2(ii), p. 22. Theorem 6.4 and §6.1 “Examples and sharpness,” pp. 14–15, give the bound and discuss known examples.

## Definitions and assumptions

    Graphs are finite, simple, undirected, and connected. A cograph has no induced path $P_4$ on four vertices. The singleton is included. Eigenvalues are real, with $-1$ and $-2$ excluded from the equality test.
