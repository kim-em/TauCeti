/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.HarishChandra
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
import scripts.DocRoles

set_option doc.verso true

/-!
# Harish-Chandra induction for Green's class functions $`\Xi_c`

This file expresses the restriction of Green's class function
$`\Xi_c = \operatorname{labelChar}(T, c)` to $`\operatorname{GL}_n(k)` in terms of Harish-Chandra
induction from block upper triangular parabolic subgroups, and records the resulting parabolic-index
factorization of its degree.

## Main results

* {forward}`TauCeti.HallAlgebra.toClassFunction_labelChar_mul_eq_harishChandraInd`: for polynomials
  $`c_1, c_2 \in k[X]` and index types of cardinalities $`\deg c_1` and $`\deg c_2`, the restriction
  of $`\Xi_{c_1 \cdot c_2}` to $`\operatorname{GL} (n_1 \oplus n_2) k` is the binary Harish-Chandra
  induction of $`\Xi_{c_1}` and $`\Xi_{c_2}`.
* {forward}`TauCeti.HallAlgebra.toClassFunction_labelChar_prod_eq_indClassFun`: for a finite ordered
  family of polynomials $`P : \iota \to k[X]` and a block ranking $`b : n \to \iota` whose block
  sizes equal {name}`Polynomial.natDegree` of $`P(a)`, the restriction of
  $`\Xi_{\prod_{a \in s} P(a)}` to $`\operatorname{GL}(n, k)` is the class function induced from the
  block upper triangular parabolic subgroup $`\operatorname{blockTriangularGroup}(k, b)` of the
  product of the restrictions of $`\Xi_{P a}` on the diagonal blocks.
* {forward}`TauCeti.HallAlgebra.toClassFunction_labelChar_prod_eq_indClassFun_greenTau`: when each
  $`P(a)` is irreducible, $`\Xi_{\prod_{a \in s} P(a)}` on $`\operatorname{GL}(n, k)` is the
  Harish-Chandra induction from $`\operatorname{blockTriangularGroup}(k, b)` of the product of
  Green's cuspidal functions $`\tau_{P a}` on the diagonal blocks.
* {forward}`TauCeti.HallAlgebra.toClassFunction_labelChar_prod_one_eq_index_mul_prod`: evaluating at
  $`1 \in \operatorname{GL} n k` expresses $`\Xi_{\prod_{a \in s} P(a)}(1)` as the parabolic index
  $`[\operatorname{GL}(n, k) : \operatorname{blockTriangularGroup}(k, b)]` times
  $`\prod_{a \in s} \Xi_{P(a)}(1)`.
* {forward}`TauCeti.HallAlgebra.toClassFunction_labelChar_prod_one_eq_index_mul_prod_greenTau`: for
  irreducible factors $`P(a)`, evaluates $`\Xi_{\prod_{a \in s} P(a)}(1)` as
  $`[\operatorname{GL}(n, k) : \operatorname{blockTriangularGroup}(k, b)]` times the product of the
  cuspidal degrees $`\tau_{P a}(1)`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* A. V. Zelevinsky, _Representations of finite classical groups: a Hopf algebra approach_,
  Lecture Notes in Math. 869 (1981).

## Provenance

* New comparison results built on {name}`TauCeti.HallAlgebra.labelChar`,
  {name}`TauCeti.HallAlgebra.harishChandraInd`, and
  {name}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_eq_indClassFun` (whose underlying
  {forward_lean (ns := TauCeti.HallAlgebra)}`HallAlgebra` framework is adapted from the directory
  src/Lib/LocalGL/Green/ in grh-lean, https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
  2026 Anthropic, PBC).
-/

public section

open Matrix Polynomial
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

/-- On {lean}`GL (n₁ ⊕ n₂) k`, the restriction of $`\Xi_{c_1 \cdot c_2}` is the binary
Harish-Chandra induction of the restrictions of $`\Xi_{c_1}` and $`\Xi_{c_2}` when
$`|n_1| = \deg c_1` and $`|n_2| = \deg c_2`. -/
theorem toClassFunction_labelChar_mul_eq_harishChandraInd [Fintype k] (T : MulChar K ℂ)
    {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {c₁ c₂ : k[X]} (h₁ : Fintype.card n₁ = c₁.natDegree) (h₂ : Fintype.card n₂ = c₂.natDegree) :
    (labelChar T (c₁ * c₂)).toClassFunction (n₁ ⊕ n₂) =
      harishChandraInd ((labelChar T c₁).toClassFunction n₁)
        ((labelChar T c₂).toClassFunction n₂) := by
  have hmul : labelChar T (c₁ * c₂) =
      rankPart (Fintype.card n₁) (labelChar T c₁) *
        rankPart (Fintype.card n₂) (labelChar T c₂) := by
    rw [map_mul, h₁, h₂, rankPart_labelChar, rankPart_labelChar]
  rw [hmul]
  exact toClassFunction_rankPart_mul_rankPart_eq_harishChandraInd (labelChar T c₁) (labelChar T c₂)

/-- On {lean}`GL n k`, the restriction of $`\Xi_{\prod_{a \in s} P(a)}` is the class function
induced from the parabolic subgroup {lean}`blockTriangularGroup k b` of the product of the
restrictions of $`\Xi_{P a}` on the diagonal blocks, whenever each block has cardinality
{name}`Polynomial.natDegree` of $`P(a)`. -/
theorem toClassFunction_labelChar_prod_eq_indClassFun (T : MulChar K ℂ)
    {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (P : ι → k[X]) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hdeg : ∀ a ∈ s, Fintype.card {i // b i = a} = (P a).natDegree) :
    ((labelChar T (∏ a ∈ s, P a)).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun (fun p ↦
        ∏ a ∈ s, ((labelChar T (P a)).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a p)) := by
  have hprod : labelChar T (∏ a ∈ s, P a) =
      ∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (labelChar T (P a)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun a ha ↦ by rw [hdeg a ha, rankPart_labelChar]
  rw [hprod]
  exact toClassFunction_prod_rankPart_eq_indClassFun b (fun a ↦ labelChar T (P a)) hs

/-- On {lean}`GL n k`, when $`P : \iota \to k[X]` is a family of irreducible polynomials whose
degrees match the block sizes of $`b : n \to \iota`, the restriction of
$`\Xi_{\prod_{a \in s} P(a)}` is the Harish-Chandra induction from {lean}`blockTriangularGroup k b`
of the product of Green's cuspidal functions $`\tau_{P a}` on the diagonal blocks. -/
theorem toClassFunction_labelChar_prod_eq_indClassFun_greenTau (T : MulChar K ℂ)
    {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (P : ι → k[X]) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hirr : ∀ a ∈ s, Irreducible (P a))
    (hdeg : ∀ a ∈ s, Fintype.card {i // b i = a} = (P a).natDegree) :
    ((labelChar T (∏ a ∈ s, P a)).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun (fun p ↦
        ∏ a ∈ s, ((greenTau T (P a)).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a p)) := by
  rw [toClassFunction_labelChar_prod_eq_indClassFun T b P hs hdeg]
  congr 1
  funext p
  exact Finset.prod_congr rfl fun a ha ↦ by rw [labelChar_eq_greenTau T (hirr a ha)]

/-- For any family of polynomials $`P : \iota \to k[X]` whose degrees match the block sizes of
$`b : n \to \iota` (with $`b i \in s` for all $`i`), evaluating $`\Xi_{\prod_{a \in s} P(a)}` at
$`1 \in \operatorname{GL} n k` gives the parabolic index
$`[\operatorname{GL}(n, k) : \operatorname{blockTriangularGroup}(k, b)]` times
$`\prod_{a \in s} \Xi_{P(a)}(1)`. -/
theorem toClassFunction_labelChar_prod_one_eq_index_mul_prod (T : MulChar K ℂ)
    {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (P : ι → k[X]) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hdeg : ∀ a ∈ s, Fintype.card {i // b i = a} = (P a).natDegree) :
    ((labelChar T (∏ a ∈ s, P a)).toClassFunction n).val 1 =
      ((blockTriangularGroup k b).index : ℂ) *
        ∏ a ∈ s, ((labelChar T (P a)).toClassFunction {i // b i = a}).val 1 := by
  have hprod : labelChar T (∏ a ∈ s, P a) =
      ∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (labelChar T (P a)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun a ha ↦ by rw [hdeg a ha, rankPart_labelChar]
  rw [hprod]
  exact toClassFunction_prod_rankPart_one b (fun a ↦ labelChar T (P a)) hs

/-- When $`P : \iota \to k[X]` is a family of irreducible polynomials whose degrees match the block
sizes of $`b : n \to \iota` (with $`b i \in s` for all $`i`), evaluating
$`\Xi_{\prod_{a \in s} P(a)}` at $`1 \in \operatorname{GL} n k` gives the parabolic index
$`[\operatorname{GL}(n, k) : \operatorname{blockTriangularGroup}(k, b)]` times the product of the
cuspidal degrees $`\tau_{P a}(1)`. -/
theorem toClassFunction_labelChar_prod_one_eq_index_mul_prod_greenTau (T : MulChar K ℂ)
    {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (P : ι → k[X]) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hirr : ∀ a ∈ s, Irreducible (P a))
    (hdeg : ∀ a ∈ s, Fintype.card {i // b i = a} = (P a).natDegree) :
    ((labelChar T (∏ a ∈ s, P a)).toClassFunction n).val 1 =
      ((blockTriangularGroup k b).index : ℂ) *
        ∏ a ∈ s, ((greenTau T (P a)).toClassFunction {i // b i = a}).val 1 := by
  rw [toClassFunction_labelChar_prod_one_eq_index_mul_prod T b P hs hdeg]
  congr 1
  exact Finset.prod_congr rfl fun a ha ↦ by rw [labelChar_eq_greenTau T (hirr a ha)]

end TauCeti.HallAlgebra
