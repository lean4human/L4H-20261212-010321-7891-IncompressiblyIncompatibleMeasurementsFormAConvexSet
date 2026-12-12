# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the class of incompressibly incompatible measurements convex?

## Original statement

    For every finite dimension $d>2$, finite set $X$ of measurement settings, and family of finite outcome sets $(A_x)_{x\in X}$, keep the setting and outcome labels fixed. Is the set of POVM assemblages on $\mathbb C^d$ with these labels and with incompressible incompatibility convex under entrywise real convex combinations?

## Source or original work

    Uola and coauthors, Quantum measurement incompatibility in subspaces, Section Six, Conclusions, page eight, the paragraph beginning “Another direction”. The definition is in Section Three, subsection A, page two.

## Definitions and assumptions

    A POVM assemblage is a family $M=(M_{a\mid x})_{x\in X,\,a\in A_x}$ of Hermitian positive semidefinite operators satisfying $\sum_{a\in A_x}M_{a\mid x}=I_d$ for every $x$.
    
    In any ambient dimension, an assemblage is jointly measurable if it has a parent POVM $(G_g)_{g\in\prod_{x\in X} A_x}$ with marginals $M_{a\mid x}=\sum_{g:\,g(x)=a}G_g$ for every $x$ and $a\in A_x$.
    
    The assemblage $M$ has incompressible incompatibility if $M$ is incompatible on $\mathbb C^d$ and, for every integer $n$ with $2\le n<d$ and every isometry $V:\mathbb C^n\to\mathbb C^d$ with $V^\dagger V=I_n$, the compressed assemblage $(V^\dagger M_{a\mid x}V)_{a,x}$ is jointly measurable.
    
    For two assemblages with the fixed labels and any $t\in[0,1]$, their convex combination has effects $tM_{a\mid x}+(1-t)N_{a\mid x}$.

## Source attribution

Authors: Roope Uola, Tristan Kraft, Sébastien Designolle, Nikolai Miklin, Armin Tavakoli, Juha-Pekka Pellonpää, Otfried Gühne, Nicolas Brunner

Location: Page eight, Section Six, Conclusions, the convexity expectation in the paragraph beginning Another direction. See Section Three, subsection A, for the definition.

Uola and coauthors proposed convexity and supplied an incompressibly incompatible qutrit assemblage in Appendix A. Averaging its outcome relabelings gives a counterexample to convexity under the paper's definition.

Previous manuscript commit: `757dfcf1e3fa01a2509916388bc2e6e3dd87b189`

## 中文题面

任取有限维数 $d>2$、有限测量设置集 $X$ 和有限结果集族 $(A_x)_{x\in X}$，固定设置和结果的标签。在 $\mathbb C^d$ 上使用这些标签且具有不可压缩不相容性的 POVM 族，在逐项取实凸组合的运算下是否构成凸集？
