# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Entropy saturation by a Lüders MIC holds exactly for SICs

## Original statement

    Let $d\ge1$. A MIC (minimal informationally complete measurement) is a family $(E_i)_{i=1}^{d^2}$ of positive semidefinite $d\times d$ complex matrices, linearly independent over $\mathbb C$, with $\sum_iE_i=I$. Put $A_i=\sqrt{E_i}$ (positive square root); its Lüders channel is $\mathcal E(X)=\sum_iA_iXA_i$. A SIC is a MIC with $E_i=\Pi_i/d$, $\Pi_i$ rank-one orthogonal projectors, and $\operatorname{tr}(E_iE_j)=(d\delta_{ij}+1)/(d^2(d+1))$. Let $S(\rho)=-\operatorname{tr}\rho\log\rho$ (with $0\log0=0$, natural logarithm), $D(\rho\|\sigma)=\operatorname{tr}\rho(\log\rho-\log\sigma)$, $B_d=\log(d+1)-\frac{2\log2}{d+1}$, $T=\sum_i(\operatorname{tr}A_i)^2$, $\sigma_P=(I+P)/(d+1)$, and let $\mu$ be the normalized unitarily invariant measure on pure states $P=|\psi\rangle\langle\psi|$. Then for every MIC (no unbiasedness or covariance assumed): $B_d-\int S(\mathcal E(P))\,d\mu(P)=\int D(\mathcal E(P)\|\sigma_P)\,d\mu(P)+\frac{(T-d)\log2}{d(d+1)}$; both terms on the right are $\ge0$; $\int S(\mathcal E(P))\,d\mu=B_d$ holds if and only if the MIC is a SIC; and in that case $\mathcal E(X)=(X+(\operatorname{tr}X)I)/(d+1)$ for all $X\in M_d(\mathbb C)$.

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    $d\ge1$; $E$ is a MIC (PSD effects, linearly independent, summing to $I$). No unbiasedness or covariance assumption.
