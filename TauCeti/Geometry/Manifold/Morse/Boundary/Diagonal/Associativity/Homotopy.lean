/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.LinearAlgebra.Finsupp.LSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The associativity homotopy of tree counts

Let $`f_0`, $`f_1`, $`f_2` and $`f_3` be Morse functions on a compact boundaryless manifold $`M`.
The associativity homotopy of the Morse cup product counts the rigid metric flow trees from a
critical point $`p` of $`f_0` to critical points $`q`, $`r` and $`s` of $`f_1`, $`f_2` and $`f_3`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic")}`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`).
This file develops the part of it that only depends on these counts, recorded by an arbitrary
integer function $`\tau p q r s` and kept only when
$`\operatorname{ind}(p) + 1 = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`
({forward}`TauCeti.signedMorseTreeCoeff`). It is shared by the mod-two associativity homotopy
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Basic")}`TauCeti.morseTreeHomotopy`,
which takes for $`\tau` the numbers of points of a tree family) and the integral one, which counts
the trees with signs.

The *associativity homotopy* $`H` = {forward}`TauCeti.signedMorseTreeHomotopy` of $`\tau` with
coefficients in a commutative ring $`R` is the trilinear map sending linear forms $`a`, $`b` and
$`c` on the Morse chains of $`f_1`, $`f_2` and $`f_3` to the linear form on those of $`f_0` whose
value at $`p` is the sum over $`(q, r, s)` of
$`\operatorname{signedMorseTreeCoeff}(\tau, p, q, r, s) \cdot a(q) \cdot b(r) \cdot c(s)`
({forward}`TauCeti.signedMorseTreeHomotopy_apply_single`). It lowers the total degree by one
({forward}`TauCeti.signedMorseTreeHomotopy_apply_single_eq_zero`).

The terms of the associativity homotopy formula that involve $`H` compose it with a linear map: the
Morse boundary of $`f_0` at the root, or that of $`f_1`, $`f_2` or $`f_3` at a leaf. Their values at
$`p` are sums over $`(q, r, s)` of a composite coefficient times $`a(q) \cdot b(r) \cdot c(s)`
({forward}`TauCeti.signedMorseTreeHomotopy_apply` and
{forward}`TauCeti.signedMorseTreeHomotopy_comp_left_apply_single` with its analogues
{forward}`TauCeti.signedMorseTreeHomotopy_comp_middle_apply_single` and
{forward}`TauCeti.signedMorseTreeHomotopy_comp_right_apply_single`), whatever the linear map is.

## Main definitions

* {forward}`TauCeti.signedMorseTreeCoeff`: the coefficients of the associativity homotopy.
* {forward}`TauCeti.signedMorseTreeHomotopy`: the associativity homotopy of tree counts.

## Main results

* {forward}`TauCeti.signedMorseTreeHomotopy_apply_single`: the values of the homotopy.
* {forward}`TauCeti.signedMorseTreeHomotopy_apply_single_eq_zero`: the homotopy has degree $`-1`.
* {forward}`TauCeti.signedMorseTreeHomotopy_apply`,
  {forward}`TauCeti.signedMorseTreeHomotopy_comp_left_apply_single`,
  {forward}`TauCeti.signedMorseTreeHomotopy_comp_middle_apply_single`,
  {forward}`TauCeti.signedMorseTreeHomotopy_comp_right_apply_single`: the homotopy composed with a
  linear map at the root or at a leaf.

## References

* K. Fukaya, _Morse homotopy, A∞-category, and Floer homologies_, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (products and their associativity by
  counting flow trees for several Morse functions).
* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  arXiv:1611.07916, §§1–5 (metric trees with three leaves and the associativity homotopy).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f₀ f₁ f₂ f₃ : M → ℝ}
  {τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
    criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ}

variable (τ) in
/-- The coefficient of $`(q, r, s)` in the associativity homotopy of the tree counts {lean}`τ` at
{lean}`p`, for critical points {lean}`p`, {lean}`q`, {lean}`r` and {lean}`s` of {lean}`f₀`,
{lean}`f₁`, {lean}`f₂` and {lean}`f₃`: {lean}`τ p q r s` when
$`\operatorname{ind}(p) + 1 = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
and $`0` otherwise. -/
noncomputable def signedMorseTreeCoeff (p : criticalPoints 𝓘(ℝ, E) f₀)
    (q : criticalPoints 𝓘(ℝ, E) f₁) (r : criticalPoints 𝓘(ℝ, E) f₂)
    (s : criticalPoints 𝓘(ℝ, E) f₃) : ℤ :=
  if manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s then
    τ p q r s
  else 0

/-- When
$`\operatorname{ind}(p) + 1 = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
the coefficient of the associativity homotopy is the tree count. -/
theorem signedMorseTreeCoeff_of_manifoldMorseIndex_eq {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    signedMorseTreeCoeff τ p q r s = τ p q r s :=
  ite_eq_left hind

/-- When
$`\operatorname{ind}(p) + 1 \ne \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
the coefficient of the associativity homotopy vanishes. -/
@[simp]
theorem signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne {p : criticalPoints 𝓘(ℝ, E) f₀}
    {q : criticalPoints 𝓘(ℝ, E) f₁} {r : criticalPoints 𝓘(ℝ, E) f₂}
    {s : criticalPoints 𝓘(ℝ, E) f₃}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≠ manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    signedMorseTreeCoeff τ p q r s = 0 :=
  ite_eq_right hind

variable [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- *The associativity homotopy* of the tree counts {lean}`τ` with coefficients in a commutative
ring {lean}`R`: the trilinear map sending linear forms $`a`, $`b` and $`c` on the Morse chains of
{lean}`f₁`, {lean}`f₂` and {lean}`f₃` to the linear form on those of {lean}`f₀` whose value at a
critical point $`p` is the sum, over the triples $`(q, r, s)` with
$`\operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s) = \operatorname{ind}(p) + 1`,
of $`\tau(p, q, r, s) \cdot a(q) \cdot b(r) \cdot c(s)`
({forward}`TauCeti.signedMorseTreeHomotopy_apply_single`). -/
noncomputable def signedMorseTreeHomotopy (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (τ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
      criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ)
    (R : Type*) [CommRing R] :
    ((criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) →ₗ[R]
        ((criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) →ₗ[R]
          ((criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R) :=
  haveI := hf₁.finite_criticalPoints.to_subtype
  haveI := hf₂.finite_criticalPoints.to_subtype
  haveI := hf₃.finite_criticalPoints.to_subtype
  letI := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  letI := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  letI := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₃)
  -- The sum over `(q, r, s)` of the trilinear maps `(a, b, c) ↦ (a q * b r) • (c s • φ)`, for the
  -- linear form `φ` taking the value `signedMorseTreeCoeff τ p q r s` at `p`.
  ∑ q, ∑ r, ∑ s,
    ((LinearMap.mul R R).compl₁₂ (LinearMap.applyₗ (Finsupp.single q 1))
      (LinearMap.applyₗ (Finsupp.single r 1))).compr₂
      ((LinearMap.lsmul R _).compl₂
        (LinearMap.toSpanSingleton R _
            (Finsupp.linearCombination R fun p ↦ (signedMorseTreeCoeff τ p q r s : R)) ∘ₗ
          LinearMap.applyₗ (Finsupp.single s 1)))

variable {R : Type*} [CommRing R]

/-- *The associativity homotopy only depends on the tree counts in {lean}`R`.* If two tree counts
{lean}`τ` and {lean}`τ'` have the same image in {lean}`R` at every $`(p, q, r, s)` with
$`\operatorname{ind}(p) + 1 = \operatorname{ind}(q) + \operatorname{ind}(r) + \operatorname{ind}(s)`,
their associativity homotopies with coefficients in {lean}`R` are equal. -/
theorem signedMorseTreeHomotopy_congr {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
    {hf₃ : IsMorse 𝓘(ℝ, E) f₃}
    {τ' : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₁ →
      criticalPoints 𝓘(ℝ, E) f₂ → criticalPoints 𝓘(ℝ, E) f₃ → ℤ}
    (h : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
      (τ p q r s : R) = τ' p q r s) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R = signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ' R := by
  have hc (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃) :
      (signedMorseTreeCoeff τ p q r s : R) = signedMorseTreeCoeff τ' p q r s := by
    by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 = manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s
    · rw [signedMorseTreeCoeff_of_manifoldMorseIndex_eq hind,
        signedMorseTreeCoeff_of_manifoldMorseIndex_eq hind, h p q r s hind]
    · rw [signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne hind,
        signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne hind]
  simp only [signedMorseTreeHomotopy, hc]

/-- *The associativity homotopy on a critical point.* The value of $`H(a, b, c)` at a critical point
{lean}`p` of {lean}`f₀` is the sum, over the critical points $`q`, $`r` and $`s` of {lean}`f₁`,
{lean}`f₂` and {lean}`f₃`, of the coefficient {name}`signedMorseTreeCoeff` times
$`a(q) \cdot b(r) \cdot c(s)`. -/
theorem signedMorseTreeHomotopy_apply_single [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₂)] [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) (p : criticalPoints 𝓘(ℝ, E) f₀) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃, (signedMorseTreeCoeff τ p q r s : R) *
        (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  simp only [signedMorseTreeHomotopy, LinearMap.sum_apply]
  -- The definition sums with the `Fintype.ofFinite` instances, which agree with the ambient ones
  -- because `Fintype` is a subsingleton; then evaluate each summand at `p`.
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦
    Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦
      Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearMap.applyₗ_apply_apply, LinearMap.compl₂_apply, LinearMap.lsmul_apply,
          LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
          Finsupp.linearCombination_single, smul_eq_mul, one_mul]
        ring

/-- *The associativity homotopy has degree $`-1`.* If the linear forms {lean}`a`, {lean}`b` and
{lean}`c` vanish on the critical points of {lean}`f₁`, {lean}`f₂` and {lean}`f₃` of index other than
{lean}`k`, {lean}`l` and {lean}`m`, then $`H(a, b, c)` vanishes on the critical points {lean}`p` of
{lean}`f₀` with $`\operatorname{ind}(p) + 1 \ne k + l + m`. -/
theorem signedMorseTreeHomotopy_apply_single_eq_zero (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃) {k l m : ℕ}
    {a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R} {b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R}
    {c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R}
    (ha : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ k →
      a (Finsupp.single q 1) = 0)
    (hb : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ l →
      b (Finsupp.single r 1) = 0)
    (hc : ∀ s : criticalPoints 𝓘(ℝ, E) f₃, manifoldMorseIndex 𝓘(ℝ, E) f₃ s ≠ m →
      c (Finsupp.single s 1) = 0)
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≠ k + l + m) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c (Finsupp.single p 1) = 0 := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := hf₃.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₃)
  rw [signedMorseTreeHomotopy_apply_single]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  -- A term survives only if `ind q = k`, `ind r = l`, `ind s = m` and the indices fit.
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ q = k
  · by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ r = l
    · by_cases hs : manifoldMorseIndex 𝓘(ℝ, E) f₃ s = m
      · rw [signedMorseTreeCoeff_eq_zero_of_manifoldMorseIndex_ne (by rwa [hq, hr, hs]),
          Int.cast_zero, zero_mul]
      · rw [hc s hs, mul_zero, mul_zero]
    · rw [hb r hr, mul_zero, zero_mul, mul_zero]
  · rw [ha q hq, zero_mul, zero_mul, mul_zero]

/-- *The associativity homotopy on a chain.* The value of $`H(a, b, c)` on a chain {lean}`x` of
{lean}`f₀` is the sum over $`(q, r, s)` of
$`\Sigma_p(x, p) \cdot \operatorname{signedMorseTreeCoeff}(\tau, p, q, r, s)` times
$`a(q) \cdot b(r) \cdot c(s)`; on the Morse boundary of a critical point it counts trees broken at
the root. -/
theorem signedMorseTreeHomotopy_apply [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) (x : criticalPoints 𝓘(ℝ, E) f₀ →₀ R) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c x =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂,
        ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
          (∑ p, x p * (signedMorseTreeCoeff τ p q r s : R)) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  rw [(signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b c).apply_eq_sum_smul x]
  simp_rw [RingHom.id_apply, smul_eq_mul, signedMorseTreeHomotopy_apply_single]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `p, q, r, s` to `q, r, s, p`, the nesting on the right.
  refine (Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- *The associativity homotopy composed with a linear map at the first leaf.* For a linear map
{lean}`d` into the chains of a finite type {lean}`ι`, the value of $`H(a \circ d, b, c)` at
{lean}`p` is the sum over $`(i, r, s)` of
$`\sum_{q'} \operatorname{signedMorseTreeCoeff}(\tau, p, q', r, s) \cdot d(q')_i` times
$`a(i) \cdot b(r) \cdot c(s)`; for the Morse boundary of {lean}`f₁` it counts trees broken at the
first leaf. -/
theorem signedMorseTreeHomotopy_comp_left_apply_single {ι : Type*} [Fintype ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (a : (ι →₀ R) →ₗ[R] R) (d : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] (ι →₀ R))
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R)
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R (a ∘ₗ d) b c (Finsupp.single p 1) =
      ∑ i : ι, ∑ r : criticalPoints 𝓘(ℝ, E) f₂, ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
        (∑ q', (signedMorseTreeCoeff τ p q' r s : R) * d (Finsupp.single q' 1) i) *
          (a (Finsupp.single i 1) * b (Finsupp.single r 1) * c (Finsupp.single s 1)) := by
  rw [signedMorseTreeHomotopy_apply_single]
  simp_rw [LinearMap.comp_apply, a.apply_eq_sum_smul (d _), RingHom.id_apply, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q', r, s, i` to `i, r, s, q'`, the nesting on the right.
  refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle).trans <|
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.symm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- *The associativity homotopy composed with a linear map at the second leaf.* For a linear map
{lean}`d` into the chains of a finite type {lean}`ι`, the value of $`H(a, b \circ d, c)` at
{lean}`p` is the sum over $`(q, i, s)` of
$`\sum_{r'} \operatorname{signedMorseTreeCoeff}(\tau, p, q, r', s) \cdot d(r')_i` times
$`a(q) \cdot b(i) \cdot c(s)`; for the Morse boundary of {lean}`f₂` it counts trees broken at the
second leaf. -/
theorem signedMorseTreeHomotopy_comp_middle_apply_single {ι : Type*} [Fintype ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (ι →₀ R) →ₗ[R] R)
    (d : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] (ι →₀ R))
    (c : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] R) (p : criticalPoints 𝓘(ℝ, E) f₀) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a (b ∘ₗ d) c (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ i : ι, ∑ s : criticalPoints 𝓘(ℝ, E) f₃,
        (∑ r', (signedMorseTreeCoeff τ p q r' s : R) * d (Finsupp.single r' 1) i) *
          (a (Finsupp.single q 1) * b (Finsupp.single i 1) * c (Finsupp.single s 1)) := by
  rw [signedMorseTreeHomotopy_apply_single]
  simp_rw [LinearMap.comp_apply, b.apply_eq_sum_smul (d _), RingHom.id_apply, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q, r', s, i` to `q, i, s, r'`, the nesting on the right.
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm_cycle.trans <|
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

/-- *The associativity homotopy composed with a linear map at the third leaf.* For a linear map
{lean}`d` into the chains of a finite type {lean}`ι`, the value of $`H(a, b, c \circ d)` at
{lean}`p` is the sum over $`(q, r, i)` of
$`\sum_{s'} \operatorname{signedMorseTreeCoeff}(\tau, p, q, r, s') \cdot d(s')_i` times
$`a(q) \cdot b(r) \cdot c(i)`; for the Morse boundary of {lean}`f₃` it counts trees broken at the
third leaf. -/
theorem signedMorseTreeHomotopy_comp_right_apply_single {ι : Type*} [Fintype ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) f₂)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₃)]
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R)
    (c : (ι →₀ R) →ₗ[R] R) (d : (criticalPoints 𝓘(ℝ, E) f₃ →₀ R) →ₗ[R] (ι →₀ R))
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    signedMorseTreeHomotopy hf₁ hf₂ hf₃ τ R a b (c ∘ₗ d) (Finsupp.single p 1) =
      ∑ q : criticalPoints 𝓘(ℝ, E) f₁, ∑ r : criticalPoints 𝓘(ℝ, E) f₂, ∑ i : ι,
        (∑ s', (signedMorseTreeCoeff τ p q r s' : R) * d (Finsupp.single s' 1) i) *
          (a (Finsupp.single q 1) * b (Finsupp.single r 1) * c (Finsupp.single i 1)) := by
  rw [signedMorseTreeHomotopy_apply_single]
  simp_rw [LinearMap.comp_apply, c.apply_eq_sum_smul (d _), RingHom.id_apply, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums on the left from `q, r, s', i` to `q, r, i, s'`, the nesting on the right.
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦
    Fintype.sum_congr _ _ fun _ ↦ by ring

end TauCeti
