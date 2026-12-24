/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Basic
import TauCeti.LinearAlgebra.DirectSum.Finsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Morse cup product

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them and orientation data $`\mathfrak{o}_0`,
$`\mathfrak{o}_1` and $`\mathfrak{o}_2` of their unstable manifolds. The integral Morse diagonal
$`\Delta` = {name}`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap` counts the Y-shaped flow
lines from a critical point $`p` of $`f_0` to critical points $`q` of $`f_1` and $`r` of $`f_2` with
signs. This file dualizes it into the *integral Morse cup product*
({forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct`): for a commutative ring $`R`, the
product of a linear form $`a` on the Morse chains of $`f_1` and a linear form $`b` on those of
$`f_2`, both with coefficients in $`R`, is the linear form

$`a \cup b = \mu \circ (a \otimes b) \circ \Delta`

on the Morse chains of $`f_0`, for the multiplication $`\mu` of $`R`. Its value at $`p` is the sum,
over the pairs $`(q, r)` with
$`\operatorname{ind}(q) + \operatorname{ind}(r) = \operatorname{ind}(p)`, of the signed count of the
Y-slice from $`p` to $`q` and $`r` times $`a(q) \cdot b(r)`
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single)}`signedMorseCupProduct_apply_single`).
It is $`R`-bilinear and of degree zero: if $`a` has degree $`k` and $`b` has degree $`l`, that is,
they vanish on the critical points of index other than $`k` and $`l`, then $`a \cup b` vanishes on
the critical points of index other than $`k + l`
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single_eq_zero)}`signedMorseCupProduct_apply_single_eq_zero`).
In particular it vanishes when $`k + l` exceeds the dimension of $`M`
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_eq_zero_of_finrank_lt_add)}`signedMorseCupProduct_eq_zero_of_finrank_lt_add`).

*Orientations and coefficients.* Reversing the orientations at the critical points of sets $`S_0`,
$`S_1` and $`S_2` changes the cup product by the involutions {name}`Finsupp.signReversal`
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_reverse)}`signedMorseCupProduct_reverse`),
as it does the diagonal. With coefficients in {lean}`ZMod 2`, on finite transversal Y-slices, it is
the mod-two cup product {name}`TauCeti.morseCupProduct` of the Y-slices, whatever the orientations
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_zmod_two)}`signedMorseCupProduct_zmod_two`).

*The graded Leibniz rule.* The Morse coboundary of a linear form is $`\delta a = a \circ \partial`,
for the integral Morse boundary $`\partial` =
{name}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary`. The tensor product of the Morse
complexes of $`f_1` and $`f_2` carries the Koszul differential
$`\partial_1 \otimes 1 + \sigma_1 \otimes \partial_2`, where $`\sigma_1` multiplies a critical point
$`q` of $`f_1` by $`(-1)^{\operatorname{ind} q}` ({name}`Finsupp.signEquiv`), as for the Morse
complex of a product
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Integral")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseChainProdEquiv_comp_signedMorseBoundary`
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`). The cup product satisfies

$`\delta(a \cup b) = \delta a \cup b + (a \circ \sigma_1) \cup \delta b`

for all linear forms $`a` and $`b` exactly when the diagonal is a chain map for this differential,
$`\Delta \circ \partial_0 = (\partial_1 \otimes 1 + \sigma_1 \otimes \partial_2) \circ \Delta`
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq)}`signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq`).
For $`a` of degree $`k`, $`a \circ \sigma_1` is $`(-1)^k a`
({name}`LinearMap.comp_signEquiv_neg_one_pow_eq_smul`), so this is the graded Leibniz rule

$`\delta(a \cup b) = \delta a \cup b + (-1)^k a \cup \delta b`

({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_of_degree)}`signedMorseCupProduct_comp_signedMorseBoundary_of_degree`).
Over {lean}`ZMod 2` the sign disappears and the criterion has the form of the one for the mod-two
cup product,
{name}`TauCeti.morseCupProduct_comp_morseBoundary_eq_iff_morseDiagonalMap_comp_morseBoundary_eq`.

*Cohomology.* When the diagonal is a chain map, the cup product of two cocycles is a cocycle
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_eq_zero)}`signedMorseCupProduct_comp_signedMorseBoundary_eq_zero`),
and the cup product of a cocycle and a coboundary, in either order, is a coboundary
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_left)}`signedMorseCupProduct_comp_signedMorseBoundary_left`,
{forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_right)}`signedMorseCupProduct_comp_signedMorseBoundary_right`).
These are the identities by which the cup product descends to Morse cohomology; the induced product
on cohomology is
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology")}`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`,
in {module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology`.

That the integral diagonal is a chain map, which needs the oriented ends of the one-dimensional
spaces of Y-flow lines, is not proved here. The file
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken` reduces it, and
the Leibniz rule, to signed counts of broken Y-flow lines, and
{module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.ChainMap` proves both
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.ChainMap")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.signedMorseDiagonalMap_comp_signedMorseBoundary`,
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.ChainMap")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.signedMorseCupProduct_comp_signedMorseBoundary`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct`: the integral Morse cup product.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply)}`signedMorseCupProduct_apply`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single)}`signedMorseCupProduct_apply_single`:
  its values.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single_eq_zero)}`signedMorseCupProduct_apply_single_eq_zero`:
  it has degree zero.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_eq_zero_of_finrank_lt_add)}`signedMorseCupProduct_eq_zero_of_finrank_lt_add`:
  it vanishes above the dimension.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_reverse)}`signedMorseCupProduct_reverse`:
  change of orientations.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_zmod_two)}`signedMorseCupProduct_zmod_two`:
  the mod-two reduction.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq)}`signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq`:
  the Leibniz rule holds exactly when the diagonal is a chain map for the Koszul differential.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_of_degree)}`signedMorseCupProduct_comp_signedMorseBoundary_of_degree`:
  the graded Leibniz rule.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_eq_zero)}`signedMorseCupProduct_comp_signedMorseBoundary_eq_zero`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_left)}`signedMorseCupProduct_comp_signedMorseBoundary_left`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_right)}`signedMorseCupProduct_comp_signedMorseBoundary_right`:
  cocycles and coboundaries.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (signed counts) and §3 (Morse cohomology).
* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  arXiv:1611.07916, §§1–5 and Appendix A (the cup product from Y-flow lines and its Leibniz rule).
-/

public section

open Function
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)

/-! ### The cup product -/

section Definition

variable (R : Type*) [CommRing R]

/-- *The integral Morse cup product* with coefficients in a commutative ring {lean}`R`: the product
of a linear form $`a` on the Morse chains of {lean}`f₁` and a linear form $`b` on those of
{lean}`f₂` is the linear form $`a \cup b = \mu \circ (a \otimes b) \circ \Delta` on the Morse chains
of {lean}`f₀`, for the integral Morse diagonal $`\Delta`
({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap`) and the multiplication $`\mu` of
{lean}`R`. Its value at a critical point $`p` is the sum, over the pairs $`(q, r)` with
$`\operatorname{ind}(q) + \operatorname{ind}(r) = \operatorname{ind}(p)`, of the signed count of the
Y-slice from $`p` to $`q` and $`r` times $`a(q) \cdot b(r)`
({forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single`). It is the bilinear
cup product {name}`LinearMap.cupProduct` along the diagonal. -/
noncomputable def signedMorseCupProduct :
    ((criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) →ₗ[R]
        ((criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R) :=
  (hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R).cupProduct

end Definition

variable {hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂} {R : Type*} [CommRing R]

/-- The cup product $`a \cup b` is $`\mu \circ (a \otimes b) \circ \Delta`. -/
theorem signedMorseCupProduct_apply (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b =
      LinearMap.mul' R R ∘ₗ TensorProduct.map a b ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R :=
  LinearMap.cupProduct_apply _ a b

/-- *The cup product on a critical point.* The value of $`a \cup b` at a critical point {lean}`p` of
{lean}`f₀` is the sum, over the critical points $`q` of {lean}`f₁` and $`r` of {lean}`f₂`, of the
coefficient {name}`signedMorseDiagonalCoeff`, the signed count of the Y-slice when
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r)` and $`0` otherwise, times
$`a(q) \cdot b(r)`. -/
theorem signedMorseCupProduct_apply_single [Fintype (criticalPoints 𝓘(ℝ, E) f₁)]
    [Fintype (criticalPoints 𝓘(ℝ, E) f₂)] (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) (p : criticalPoints 𝓘(ℝ, E) f₀) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b (Finsupp.single p 1) =
      ∑ x : criticalPoints 𝓘(ℝ, E) f₁ × criticalPoints 𝓘(ℝ, E) f₂,
        (hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p x.1 x.2 : R) *
          (a (Finsupp.single x.1 1) * b (Finsupp.single x.2 1)) := by
  rw [signedMorseCupProduct, LinearMap.cupProduct_apply_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [finsuppTensorFinsupp'_signedMorseDiagonalMap_single_apply, one_mul]

/-- *The cup product has degree zero.* If the linear form {lean}`a` vanishes on the critical points
of {lean}`f₁` of index other than {lean}`k`, and {lean}`b` on those of {lean}`f₂` of index other
than {lean}`l`, then $`a \cup b` vanishes on the critical points of {lean}`f₀` of index other than
$`k + l`. -/
theorem signedMorseCupProduct_apply_single_eq_zero {k l : ℕ}
    {a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R} {b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R}
    (ha : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ k →
      a (Finsupp.single q 1) = 0)
    (hb : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ l →
      b (Finsupp.single r 1) = 0)
    {p : criticalPoints 𝓘(ℝ, E) f₀} (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≠ k + l) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b (Finsupp.single p 1) = 0 := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  rw [signedMorseCupProduct_apply_single]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  -- A term survives only if `ind q = k`, `ind r = l` and `ind p = ind q + ind r`.
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f₁ x.1 = k
  · by_cases hr : manifoldMorseIndex 𝓘(ℝ, E) f₂ x.2 = l
    · rw [signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne (by rwa [hq, hr]),
        Int.cast_zero, zero_mul]
    · rw [hb _ hr, mul_zero, mul_zero]
  · rw [ha _ hq, zero_mul, mul_zero]

/-- *The cup product vanishes above the dimension.* If the linear form {lean}`a` vanishes on the
critical points of {lean}`f₁` of index other than {lean}`k`, {lean}`b` on those of {lean}`f₂` of
index other than {lean}`l`, and $`k + l` exceeds the dimension of {lean}`M`, then $`a \cup b = 0`:
every critical point of {lean}`f₀` has index at most the dimension. -/
theorem signedMorseCupProduct_eq_zero_of_finrank_lt_add {k l : ℕ}
    {a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R} {b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R}
    (ha : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ k →
      a (Finsupp.single q 1) = 0)
    (hb : ∀ r : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ r ≠ l →
      b (Finsupp.single r 1) = 0)
    (hkl : Module.finrank ℝ E < k + l) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b = 0 :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring <|
    signedMorseCupProduct_apply_single_eq_zero hf₁ hf₂ ha hb
      (manifoldMorseIndex_le_finrank.trans_lt hkl).ne

/-- *Reversing orientations changes the cup product by sign reversals.* For the orientations
reversed at the critical points of {lean}`S₀`, {lean}`S₁` and {lean}`S₂`, the cup product of
{lean}`a` and {lean}`b` is the cup product, for the original orientations, of {lean}`a` and
{lean}`b` composed with the involutions {name}`Finsupp.signReversal` on {lean}`S₁` and {lean}`S₂`,
composed with the involution on {lean}`S₀`. -/
theorem signedMorseCupProduct_reverse (S₀ : Set (criticalPoints 𝓘(ℝ, E) f₀))
    [DecidablePred (· ∈ S₀)] (S₁ : Set (criticalPoints 𝓘(ℝ, E) f₁)) [DecidablePred (· ∈ S₁)]
    (S₂ : Set (criticalPoints 𝓘(ℝ, E) f₂)) [DecidablePred (· ∈ S₂)]
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₂ (𝔬₀.reverse S₀) (𝔬₁.reverse S₁) (𝔬₂.reverse S₂) hf₁ hf₂ R
        a b =
      hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ (Finsupp.signReversal R S₁).toLinearMap)
          (b ∘ₗ (Finsupp.signReversal R S₂).toLinearMap) ∘ₗ
        (Finsupp.signReversal R S₀).toLinearMap := by
  rw [signedMorseCupProduct_apply, signedMorseCupProduct_apply, signedMorseDiagonalMap_reverse,
    TensorProduct.map_comp]
  simp only [LinearMap.comp_assoc]

/-- *The integral cup product modulo two is the mod-two cup product of the Y-slices.* If every
Y-slice $`W^u_{X_0}(p) \cap W^s_{X_1}(q) \cap W^s_{X_2}(r)` with
$`\operatorname{ind}(p) = \operatorname{ind}(q) + \operatorname{ind}(r)` is finite, with an
isomorphism as comparison map at each of its points, then the integral cup product with coefficients
in {lean}`ZMod 2` is the mod-two cup product {name}`TauCeti.morseCupProduct` of the Y-slices,
whatever the orientations. -/
theorem signedMorseCupProduct_zmod_two
    (hfin : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
      (hX₀.morseYSlice hX₁ hX₂ p q r).Finite)
    (hbij : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
      (r : criticalPoints 𝓘(ℝ, E) f₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
      ∀ y ∈ hX₀.morseYSlice hX₁ hX₂ p q r,
        Bijective (hX₀.morseYComparison hX₁ hX₂ (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r) y)) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ (ZMod 2) =
      morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂) := by
  refine LinearMap.ext₂ fun a b ↦ ?_
  rw [signedMorseCupProduct_apply, morseCupProduct_apply, signedMorseDiagonalMap_zmod_two hf₁ hf₂
    hfin hbij]

/-! ### The graded Leibniz rule -/

section Leibniz

variable (hf₀ : IsMorse 𝓘(ℝ, E) f₀)

/-- *The cup product satisfies the Leibniz rule exactly when the diagonal is a chain map.* For the
integral Morse boundaries $`\partial_0`, $`\partial_1` and $`\partial_2` and the parity sign
$`\sigma_1`, which multiplies a critical point $`q` of {lean}`f₁` by $`(-1)^{\operatorname{ind} q}`,
the cup product satisfies $`\delta(a \cup b) = \delta a \cup b + (a \circ \sigma_1) \cup \delta b`
for all linear forms $`a` and $`b` on the Morse chains, where $`\delta a = a \circ \partial` is the
Morse coboundary, exactly when the integral Morse diagonal is a chain map for the Koszul
differential of the tensor product:
$`\Delta \circ \partial_0 = (\partial_1 \otimes 1 + \sigma_1 \otimes \partial_2) \circ \Delta`. -/
theorem signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq :
    (∀ (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R)
        (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R),
        hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b ∘ₗ
            hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
          hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
              (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b +
            hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
              (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
                (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap)
              (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ↔
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
        ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
            TensorProduct.map
              (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
                (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
              (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
          hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R :=
  LinearMap.cupProduct_comp_eq_iff_comp_eq_rTensor_add_map_comp _ _ _ _ _

variable {hf₀}
  (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
include hΔ

/-- *The graded Leibniz rule.* When the integral Morse diagonal is a chain map for the Koszul
differential, the cup product of a linear form {lean}`a` of degree {lean}`k`, vanishing on the
critical points of {lean}`f₁` of index other than {lean}`k`, with any linear form {lean}`b`
satisfies $`\delta(a \cup b) = \delta a \cup b + (-1)^k a \cup \delta b`, where
$`\delta a = a \circ \partial` is the Morse coboundary. -/
theorem signedMorseCupProduct_comp_signedMorseBoundary_of_degree {k : ℕ}
    {a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R}
    (ha : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ q ≠ k →
      a (Finsupp.single q 1) = 0)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b +
        (-1 : ℤ) ^ k • hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a
          (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) := by
  rw [(signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq
    hf₁ hf₂ hf₀).2 hΔ a b, a.comp_signEquiv_neg_one_pow_eq_smul ha,
    LinearMap.map_smul_of_tower, LinearMap.smul_apply]

/-- *The cup product of two cocycles is a cocycle.* When the integral Morse diagonal is a chain map
for the Koszul differential, if $`\delta a = 0` and $`\delta b = 0` then $`\delta(a \cup b) = 0`. -/
theorem signedMorseCupProduct_comp_signedMorseBoundary_eq_zero
    {a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R} {b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R}
    (ha : a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = 0)
    (hb : b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R = 0) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R = 0 := by
  rw [(signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq
    hf₁ hf₂ hf₀).2 hΔ a b, ha, hb, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- *The cup product of a coboundary and a cocycle is a coboundary.* When the integral Morse
diagonal is a chain map for the Koszul differential and $`\delta b = 0`, the cup product
$`\delta a \cup b` is the coboundary $`\delta(a \cup b)`. -/
theorem signedMorseCupProduct_comp_signedMorseBoundary_left
    (a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) {b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R}
    (hb : b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R = 0) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
        (a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R) b =
      hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a b ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  rw [(signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq
    hf₁ hf₂ hf₀).2 hΔ a b, hb, map_zero, add_zero]

/-- *The cup product of a cocycle and a coboundary is a coboundary.* When the integral Morse
diagonal is a chain map for the Koszul differential and $`\delta a = 0`, the cup product
$`a \cup \delta b` is the coboundary $`\delta((a \circ \sigma_1) \cup b)`, where the parity sign
$`\sigma_1` multiplies a critical point $`q` of {lean}`f₁` by $`(-1)^{\operatorname{ind} q}`. The
form $`a \circ \sigma_1` is again a cocycle, since the boundary anticommutes with the parity sign
({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signEquiv`). -/
theorem signedMorseCupProduct_comp_signedMorseBoundary_right
    {a : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R} (ha : a ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = 0)
    (b : (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) →ₗ[R] R) :
    hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R a
        (b ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R) =
      hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap) b ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  set σ := (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
    (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
  -- The form `a ∘ σ` is a cocycle, and `σ` is an involution.
  have hσa : (a ∘ₗ σ) ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = 0 := by
    have h : σ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = -(hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ σ) :=
      by rw [signedMorseBoundary_comp_signEquiv, neg_neg]
    rw [LinearMap.comp_assoc, h, LinearMap.comp_neg, ← LinearMap.comp_assoc, ha,
      LinearMap.zero_comp, neg_zero]
  have hσσ : (a ∘ₗ σ) ∘ₗ σ = a :=
    LinearMap.ext fun c ↦ congrArg a (Finsupp.signEquiv_signEquiv c)
  rw [(signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq
    hf₁ hf₂ hf₀).2 hΔ (a ∘ₗ σ) b, hσa, hσσ, map_zero, LinearMap.zero_apply, zero_add]

end Leibniz

end IsAdaptedPseudoGradient

end TauCeti
