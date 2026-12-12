# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are multilinear polynomial images subspaces in the nonunital rock-paper-scissors algebra?

## Original statement

    For every such field \(F\), every integer \(m\geq 1\), and every multilinear commutative nonassociative polynomial \(p(x_1,\ldots,x_m)\) over \(F\), is the image
    
    \[\operatorname{Im}_{\widetilde M}(p)=\{p(a_1,\ldots,a_m)\mid a_1,\ldots,a_m\in\widetilde M\}\]
    
    an \(F\)-linear subspace of \(\widetilde M\)?

## Source or original work

    Sergey Malev and Coby Pines. The Images of Multilinear Non-associative Polynomials Evaluated on a Rock-Paper-Scissors Algebra with Unit over an Arbitrary Field. Preprint, 2020. Section Six, page eight, in the paragraph introducing the nonunital algebra before Lemma Eleven. See also the question immediately after Theorem Twelve on page nine.

## Definitions and assumptions

    Let \(F\) be a field of characteristic different from \(3\) that contains a primitive cube root of unity. Let \(\widetilde M\) be the three-dimensional \(F\)-algebra with basis \(P,R,S\). Multiplication is bilinear and commutative, with
    
    \[P^2=P,\quad R^2=R,\quad S^2=S,\quad PR=P,\quad RS=R,\quad PS=S.\]
    
    This is the kernel of the scalar-part map in the unital rock-paper-scissors algebra. A multilinear polynomial is a finite linear combination over the field of fully bracketed monomials. Each variable occurs exactly once in each monomial.

## Source attribution

Authors: Sergey Malev, Coby Pines

Location: Section Six, page eight, in the paragraph introducing the nonunital algebra before Lemma Eleven. See also the question immediately after Theorem Twelve on page nine.

Sergey Malev and Coby Pines posed the question and proved the classification of possible images in Lemma Eleven and Theorem Twelve of the same preprint.

Previous manuscript commit: `033937d37a09325f73c9f815e0625a029ce0fcf9`

## 中文题面

对每个满足下列假设的域 \(F\)、每个整数 \(m\geq 1\)，以及每个系数在 \(F\) 中的多线性交换非结合多项式 \(p(x_1,\ldots,x_m)\)，其像

\[\operatorname{Im}_{\widetilde M}(p)=\{p(a_1,\ldots,a_m)\mid a_1,\ldots,a_m\in\widetilde M\}\]

是否必为 \(\widetilde M\) 的 \(F\)-线性子空间？
