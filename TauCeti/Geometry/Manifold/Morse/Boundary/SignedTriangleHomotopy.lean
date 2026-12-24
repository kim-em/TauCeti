/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Hom
public import TauCeti.Geometry.Manifold.Morse.Boundary.TriangleHomotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral triangle homotopy of a composition of continuations

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them and orientation data $`\mathfrak{o}_0`,
$`\mathfrak{o}_1` and $`\mathfrak{o}_2`. Integral continuation maps $`F_{01}`, $`F_{12}` and
$`F_{02}` ({name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) along diffeomorphisms
$`\Phi`, $`\Psi` and $`\Theta` of $`M`, from $`f_0` to $`f_1`, from $`f_1` to $`f_2` and from $`f_0`
to $`f_2`, give the composite $`F_{12} \circ F_{01}` and the direct map $`F_{02}`. Over
$`\mathbb{Z}` these differ in general, even on chains whose continuations are all transverse: on the
circle the composite and the direct map can differ by the exchange of two critical points
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Homology")}`TauCeti.IsAdaptedPseudoGradient.signedContinuationHom_circleCosTwo_ne_comp`).
The composition theorem says that they are chain homotopic, through a homotopy $`H` counting with
signs the rigid trajectories over the ordered triangle $`0 \le v \le u \le 1`
({name}`TauCeti.morseTriangleSlice`), with the boundary identity

$`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} - F_{02}`.

This file develops the integral half of that statement which does not depend on the geometry of the
triangle trajectory spaces; it is the integral counterpart of
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.TriangleHomotopy`, which treats the mod-two case.
The homotopy is the signed degree-one map
$`H = \operatorname{signedDegreeOneMap}(S, \sigma, hf_2, R)` of a slice family $`S` with signs
$`\sigma`, from the critical points of $`f_0` to those of $`f_2`; the slices meant are the triangle
slices $`\operatorname{morseTriangleSlice}(W)`, with the signs of their rigid points, but nothing
below uses what $`S` and $`\sigma` are.

* *The composite.* The coefficient of a critical point $`r` of $`f_2` in $`F_{12}(F_{01}(p))` is the
  sum, over the critical points $`q` of $`f_1`, of the products $`c_{01}(p, q) c_{12}(q, r)` of the
  coefficients of the two continuation maps
  ({forward}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap_signedContinuationMap_single_apply`);
  when the continuations are transverse, these products count with signs the continuation
  trajectories broken at the corner $`(1, 0)` of the triangle, through $`q`. The sum vanishes unless
  $`p` and $`r` have the same index
  ({forward}`TauCeti.IsAdaptedPseudoGradient.finsum_signedContinuationCoeff_mul_eq_zero_of_morseIndex_ne`).
* *The triangle identity.* When $`X_0` and $`X_2` are Morse–Smale and the slices between critical
  points whose indices differ by one are finite,
  $`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} - F_{02}` holds exactly when,
  between any critical points $`p` of $`f_0` and $`r` of $`f_2` of the same index, the signed counts
  of the trajectories broken at the target and at the source add up to
  $`\Sigma_q c_{01}(p, q) c_{12}(q, r) - c_{02}(p, r)`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_iff)}`signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_iff`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). Geometrically, these are the four kinds
  of ends of the one-dimensional triangle trajectory spaces, broken at the target, at the source, at
  the corner and along the diagonal, counted with the boundary orientation; that they are the
  oriented ends of compact one-dimensional manifolds is the geometric half of the composition
  theorem, and is not proved here.
* *The chain homotopy.* When $`F_{01}` and $`F_{12}` commute with the integral Morse boundaries and
  the triangle identity holds, $`F_{02}` commutes with them too
  ({name}`LinearMap.comp_eq_comp_of_comp_add_comp_eq_sub`), and the graded homotopy is a chain
  homotopy from the composite of the continuation morphisms to the direct one
  ({forward}`TauCeti.IsAdaptedPseudoGradient.signedTriangleHomotopy`). So the direct continuation
  induces the composite of the two continuations on Morse homology with coefficients in $`R`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.homologyMap_signedContinuationHom_eq_comp`).
* *The sign convention.* For a Morse–Smale pseudo-gradient $`X` with the same orientation data at
  all three vertices and flow maps $`\Phi`, $`\Psi` and $`\Theta`, every continuation map is the
  identity
  ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedContinuationMap_eq_id_of_coe_eq_flow`),
  and for a product field $`(X(x), Y(b))` on $`M \times \mathbb{R}^2` the triangle slices raising
  the index are empty, so the homotopy vanishes. The triangle identity then reads
  $`0 = id \circ id - id`, which holds over every ring
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_of_prodVectorField)}`IsMorseSmale.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_of_prodVectorField`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`); with the sum
  $`F_{12} \circ F_{01} + F_{02}` of the mod-two identity it would read $`0 = 2 \operatorname{id}`,
  false over $`\mathbb{Z}`.

## Main declarations

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedContinuationMap_signedContinuationMap_single_apply)}`signedContinuationMap_signedContinuationMap_single_apply`:
  the coefficients of the composite of two integral continuation maps.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_iff)}`signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_iff`:
  the integral triangle identity in terms of the signed broken trajectories.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedTriangleHomotopy)}`signedTriangleHomotopy`:
  the chain homotopy from the composite continuation morphism to the direct one.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_signedContinuationHom_eq_comp)}`homologyMap_signedContinuationHom_eq_comp`:
  the direct continuation induces the composite of the two continuations on Morse homology.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedDegreeOneMap_morseTriangleSlice_prodVectorField)}`IsMorseSmale.signedDegreeOneMap_morseTriangleSlice_prodVectorField`:
  the integral triangle homotopy of a product field vanishes.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2, Lemma 4.3 (the composition of continuation maps is
  chain homotopic to the continuation map of the concatenated path).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The composite of two integral continuation maps -/

section Composite

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  {Φ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

/-- *The composite of two continuations vanishes between different indices.* The sum over the
critical points $`q` of {lean}`f₁` of the products of the coefficients $`c_{01}(p, q)` of the
integral continuation along {lean}`Φ` and $`c_{12}(q, r)` of that along {lean}`Ψ` is zero when
{lean}`p` and {lean}`r` have different Morse indices, since each product joins critical points of
equal index. -/
theorem finsum_signedContinuationCoeff_mul_eq_zero_of_morseIndex_ne
    {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₂}
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p ≠ manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    ∑ᶠ q, hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q *
      hX₁.signedContinuationCoeff hX₂ 𝔬₁ 𝔬₂ Ψ q r = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun q ↦ by
    by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
    · rw [signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₁ 𝔬₂ (hpq ▸ hpr), mul_zero]
    · rw [signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ hpq, zero_mul]

variable (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) {R : Type*} [Ring R]

/-- *The coefficients of a composite of integral continuation maps.* The coefficient of the critical
point {lean}`r` of {lean}`f₂` in the image of $`a \cdot p` under the integral continuation along
{lean}`Φ` followed by that along {lean}`Ψ` is {lean}`a` times the sum, over the critical points $`q`
of {lean}`f₁`, of the products $`c_{01}(p, q) c_{12}(q, r)` of their coefficients. -/
theorem signedContinuationMap_signedContinuationMap_single_apply (p : criticalPoints 𝓘(ℝ, E) f₀)
    (a : R) (r : criticalPoints 𝓘(ℝ, E) f₂) :
    hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R
        (hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R (Finsupp.single p a)) r =
      a * ((∑ᶠ q, hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q *
        hX₁.signedContinuationCoeff hX₂ 𝔬₁ 𝔬₂ Ψ q r : ℤ) : R) := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  rw [signedContinuationMap_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _,
    finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [signedContinuationMap_single_apply, Int.cast_mul, mul_assoc]

end Composite

/-! ### The triangle identity -/

section Identity

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {Φ Ψ Θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (h₂ : hX₂.IsMorseSmale) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) {R : Type*} [Ring R]
  {α : Type*} {S : M → M → Set α}
  {σ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₂ → α → ℤ}

include h₀ hf₀ h₂ in
/-- *The integral triangle identity holds exactly when the broken trajectories account for it.* When
the slices $`S(p, r)` between critical points whose indices differ by one are finite, the signed
degree-one map $`H` of {lean}`S` with signs {lean}`σ`, with coefficients in a ring {lean}`R`,
satisfies $`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} - F_{02}`, for the
integral continuation maps along {lean}`Φ`, {lean}`Ψ` and {lean}`Θ`, exactly when, between any
critical point $`p` of {lean}`f₀` and any critical point $`r` of {lean}`f₂` of the same index, the
signed counts of the trajectories from $`p` to $`r` broken at the target and at the source add up in
{lean}`R` to $`\Sigma_q c_{01}(p, q) c_{12}(q, r) - c_{02}(p, r)`. -/
theorem signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_iff
    (hS : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 → (S p r).Finite) :
    hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ signedDegreeOneMap S σ hf₂ R +
        signedDegreeOneMap S σ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R -
        hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₂),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
          (((∑ᶠ x ∈ morseTargetBrokenDegreeOneSet f₀ S hX₂ p r,
              hX₂.targetBrokenDegreeOneSign 𝔬₂ σ p r x) +
            ∑ᶠ x ∈ morseSourceBrokenDegreeOneSet f₂ S hX₀ p r,
              hX₀.sourceBrokenDegreeOneSign 𝔬₀ σ p r x : ℤ) : R) =
            ((∑ᶠ q, hX₀.signedContinuationCoeff hX₁ 𝔬₀ 𝔬₁ Φ p q *
                hX₁.signedContinuationCoeff hX₂ 𝔬₁ 𝔬₂ Ψ q r -
              hX₀.signedContinuationCoeff hX₂ 𝔬₀ 𝔬₂ Θ p r : ℤ) : R) := by
  rw [signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff h₀ hf₀ h₂ hf₂ hS]
  refine forall₂_congr fun p r ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply, sub_apply,
    signedContinuationMap_signedContinuationMap_single_apply, signedContinuationMap_single_apply,
    one_mul, one_mul, ← Int.cast_add, ← Int.cast_sub]
  by_cases hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₂ r
  · exact (imp_iff_right hpr).symm
  -- Between critical points of different indices there are no broken trajectories, and both
  -- continuation coefficients vanish.
  refine iff_of_true ?_ fun h ↦ absurd h hpr
  simp [morseTargetBrokenDegreeOneSet_eq_empty_of_morseIndex_ne hX₂ hpr,
    morseSourceBrokenDegreeOneSet_eq_empty_of_morseIndex_ne hX₀ hpr,
    finsum_signedContinuationCoeff_mul_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ 𝔬₂ hpr,
    signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₂ hpr]

end Identity

/-! ### The chain homotopy -/

section Homotopy

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {Φ Ψ Θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {R : Type*} [Ring R] (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  {α : Type*} {S : M → M → Set α}
  {σ : criticalPoints 𝓘(ℝ, E) f₀ → criticalPoints 𝓘(ℝ, E) f₂ → α → ℤ}

/-- *The integral triangle homotopy.* When the integral continuation maps $`F_{01}` along {lean}`Φ`
and $`F_{12}` along {lean}`Ψ` commute with the integral Morse boundaries and the signed degree-one
map $`H` of a slice family {lean}`S` with signs {lean}`σ` satisfies
$`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} - F_{02}`, for the integral
continuation map $`F_{02}` along {lean}`Θ`, the graded degree-one maps form a chain homotopy from
the composite of the continuation morphisms of $`F_{01}` and $`F_{12}` to the continuation morphism
of $`F_{02}`. The latter is a morphism because $`F_{02}` commutes with the boundaries as well
({name}`LinearMap.comp_eq_comp_of_comp_add_comp_eq_sub`). -/
noncomputable def signedTriangleHomotopy
    (hcommΦ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hcommΨ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R)
    (hH : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ signedDegreeOneMap S σ hf₂ R +
        signedDegreeOneMap S σ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R -
        hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R) :
    Homotopy (signedContinuationHom h₀ h₁ hcommΦ ≫ signedContinuationHom h₁ h₂ hcommΨ)
      (signedContinuationHom h₀ h₂
        (LinearMap.comp_eq_comp_of_comp_add_comp_eq_sub
          (h₀.signedMorseBoundary_comp_signedMorseBoundary hf₀ 𝔬₀)
          (h₂.signedMorseBoundary_comp_signedMorseBoundary hf₂ 𝔬₂)
          (LinearMap.comp_comp_eq_comp_comp_of_comp_eq hcommΨ.symm hcommΦ) hH)) :=
  signedDegreeOneHomotopy _ _
    (φAt := fun n ↦ hX₁.signedContinuationMapAt hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R n ∘ₗ
      hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n)
    (fun n ↦ by
      rw [HomologicalComplex.comp_f, signedContinuationHom_f, signedContinuationHom_f]
      exact (ModuleCat.ofHom_comp _ _).symm)
    (signedContinuationHom_f h₀ h₂ _)
    (fun _ _ ↦ by
      rw [LinearMap.comp_apply, mapDomain_signedContinuationMapAt,
        mapDomain_signedContinuationMapAt, LinearMap.comp_apply])
    (fun _ ↦ mapDomain_signedContinuationMapAt hX₀ hX₂ 𝔬₀ 𝔬₂ Θ hf₂) hH

/-- The components of the integral triangle homotopy are the graded signed degree-one maps. -/
@[simp]
theorem signedTriangleHomotopy_hom
    (hcommΦ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hcommΨ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R)
    (hH : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ signedDegreeOneMap S σ hf₂ R +
        signedDegreeOneMap S σ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R -
        hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R) (i j : ℕ) :
    (signedTriangleHomotopy h₀ h₁ h₂ hcommΦ hcommΨ hH).hom i j =
      ModuleCat.ofHom (signedDegreeOneMapAt S σ hf₂ R i j) :=
  signedDegreeOneHomotopy_hom _ _ _ _ _ _ hH i j

/-- *Continuations compose on homology.* When the integral continuation maps along {lean}`Φ` and
{lean}`Ψ` commute with the integral Morse boundaries and a signed degree-one map $`H` satisfies the
triangle identity $`\partial_2 \circ H + H \circ \partial_0 = F_{12} \circ F_{01} - F_{02}`, the
continuation morphism along {lean}`Θ`, for any proof {lean}`hcommΘ` that it is a chain map, induces
in every degree the composite of the maps induced by the continuation morphisms along {lean}`Φ` and
{lean}`Ψ` on Morse homology with coefficients in {lean}`R`. -/
theorem homologyMap_signedContinuationHom_eq_comp
    (hcommΦ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hcommΨ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R)
    (hcommΘ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R =
      hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    (hH : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ signedDegreeOneMap S σ hf₂ R +
        signedDegreeOneMap S σ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ
          hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R -
        hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R) (n : ℕ) :
    HomologicalComplex.homologyMap (signedContinuationHom h₀ h₂ hcommΘ) n =
      HomologicalComplex.homologyMap (signedContinuationHom h₀ h₁ hcommΦ) n ≫
        HomologicalComplex.homologyMap (signedContinuationHom h₁ h₂ hcommΨ) n := by
  rw [← HomologicalComplex.homologyMap_comp,
    (signedTriangleHomotopy h₀ h₁ h₂ hcommΦ hcommΨ hH).homologyMap_eq n]

end Homotopy

/-! ### Product fields and the sign convention -/

namespace IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {R : Type*} [Ring R]
  {σ : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → M × WithLp 2 (ℝ × ℝ) → ℤ}

include h in
/-- *The integral triangle homotopy of a product field vanishes.* Under the Morse–Smale condition,
for every field {lean}`Y` on $`\mathbb{R}^2` and all signs {lean}`σ`, the signed degree-one map of
the triangle slices of the product field $`(X(x), Y(b))` on $`M \times \mathbb{R}^2` is zero: these
slices are empty between critical points whose indices increase. -/
@[simp]
theorem signedDegreeOneMap_morseTriangleSlice_prodVectorField
    (Y : (b : WithLp 2 (ℝ × ℝ)) → TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) b) :
    signedDegreeOneMap (morseTriangleSlice (Manifold.prodVectorField X Y)) σ hf R = 0 :=
  signedDegreeOneMap_eq_zero_of_slice_eq_empty hf fun _ _ hind ↦
    h.morseTriangleSlice_prodVectorField_eq_empty hf Y (by omega)

include h in
/-- *The sign convention of the integral triangle identity.* For a Morse–Smale pseudo-gradient
{lean}`X` with the same orientation data {lean}`𝔬` at all three vertices, flow maps {lean}`Φ`,
{lean}`Ψ` and {lean}`Θ` of {lean}`X`, and any field {lean}`Y` on $`\mathbb{R}^2`, the integral
triangle homotopy $`H` of the product field $`(X(x), Y(b))` satisfies
$`\partial \circ H + H \circ \partial = F_{\Psi} \circ F_{\Phi} - F_{\Theta}`, over every ring: both
sides vanish, since $`H = 0` and the three continuation maps are the identity. -/
theorem signedMorseBoundary_comp_signedDegreeOneMap_add_eq_comp_sub_of_prodVectorField
    (𝔬 : MorseOrientation f X) {Φ Ψ Θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {s t u : ℝ}
    (hΦ : ⇑Φ = hX.flow s) (hΨ : ⇑Ψ = hX.flow t) (hΘ : ⇑Θ = hX.flow u)
    (Y : (b : WithLp 2 (ℝ × ℝ)) → TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) b) :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ
          signedDegreeOneMap (morseTriangleSlice (Manifold.prodVectorField X Y)) σ hf R +
        signedDegreeOneMap (morseTriangleSlice (Manifold.prodVectorField X Y)) σ hf R ∘ₗ
          hX.signedMorseBoundary 𝔬 hf R =
      hX.signedContinuationMap hX 𝔬 𝔬 Ψ hf R ∘ₗ hX.signedContinuationMap hX 𝔬 𝔬 Φ hf R -
        hX.signedContinuationMap hX 𝔬 𝔬 Θ hf R := by
  rw [h.signedDegreeOneMap_morseTriangleSlice_prodVectorField hf Y,
    h.signedContinuationMap_eq_id_of_coe_eq_flow hf 𝔬 hΦ R,
    h.signedContinuationMap_eq_id_of_coe_eq_flow hf 𝔬 hΨ R,
    h.signedContinuationMap_eq_id_of_coe_eq_flow hf 𝔬 hΘ R]
  ext
  simp

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
