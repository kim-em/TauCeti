/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Hom
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral continuation map on Morse cochains

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them and orientation data $`\mathfrak{o}_0` and
$`\mathfrak{o}_1`, and let $`\Phi` be a diffeomorphism of $`M`. The integral continuation map along
$`\Phi` ({name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`) goes from the Morse chains
of $`f_0` to those of $`f_1`. Its transpose goes the other way on the integral Morse cochain
complexes $`C^n_M(f; R) = \operatorname{Hom}_{\mathbb{Z}}(CM_n(f; \mathbb{Z}), R)`
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`): it sends a cochain
$`a` of $`f_1` of degree $`n` to $`a \circ \Phi_*`, where $`\Phi_*` is the graded integral
continuation map ({name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMapAt`). When the
integral continuation map commutes with the integral Morse boundaries, these maps commute with the
coboundaries and form the *integral continuation cochain map*
({forward}`TauCeti.IsAdaptedPseudoGradient.signedContinuationCochainMap`), which induces the
continuation map $`H^*(f_1, X_1; R) \to H^*(f_0, X_0; R)` on Morse cohomology through
{name}`HomologicalComplex.homologyMap`.

* *The constant path.* Along a flow map of a Morse–Smale pseudo-gradient, with the same orientation
  data at both ends, it is the identity of the integral Morse cochain complex
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedContinuationCochainMap_eq_id_of_coe_eq_flow)}`IsMorseSmale.signedContinuationCochainMap_eq_id_of_coe_eq_flow`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).
* *Cochains as linear forms on all Morse chains.* For a commutative ring $`R`, integral cochains are
  read as $`R`-linear forms on all Morse chains with coefficients in $`R` by extension by zero
  ({name}`TauCeti.signedMorseCochainExtension`), and forms are read back as cochains of each degree
  by restriction ({name}`TauCeti.signedMorseCochainRestriction`). Both intertwine the transpose of
  the graded continuation map with composition with the total integral continuation map with
  coefficients in $`R`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_comp_signedContinuationMapAt`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainRestriction_comp_signedContinuationMapAt`).
  Products of cochains, such as the integral Morse cup product, are built from products of linear
  forms through extension and restriction, so these identities are what compares a product of
  cochains with continuation; see
  {module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Continuation`.

## Main definitions

* {forward}`TauCeti.IsAdaptedPseudoGradient.signedContinuationCochainMap`: the integral continuation
  cochain map.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedContinuationCochainMap_f)}`signedContinuationCochainMap_f`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedContinuationCochainMap_f_apply)}`signedContinuationCochainMap_f_apply`:
  it composes a cochain with the graded continuation map.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedContinuationCochainMap_congr)}`signedContinuationCochainMap_congr`:
  it only depends on the integral continuation map.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedContinuationCochainMap_eq_id_of_coe_eq_flow)}`IsMorseSmale.signedContinuationCochainMap_eq_id_of_coe_eq_flow`:
  the constant-path identity.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_comp_signedContinuationMapAt)}`signedMorseCochainExtension_comp_signedContinuationMapAt`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCochainRestriction_comp_signedContinuationMapAt)}`signedMorseCochainRestriction_comp_signedContinuationMapAt`:
  compatibility with cochains read as linear forms on all Morse chains.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex) and
  §4.1 (continuation maps).
-/

public section

universe u v

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The cochain map -/

section CochainMap

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  {Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁}
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ =
    hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ)
  (R : Type v) [Ring R]

/-- *The integral continuation cochain map.* An integral continuation map along {lean}`Φ` that
commutes with the integral Morse boundaries, $`\partial_1 \circ \Phi_* = \Phi_* \circ \partial_0`,
induces the morphism from the integral Morse cochain complex of $`(f_1, X_1)` to that of
$`(f_0, X_0)`, with coefficients in a ring {lean}`R`, which sends a cochain $`a` of degree $`n` to
$`a \circ \Phi_*`, its composite with the graded integral continuation map
{name}`signedContinuationMapAt` over $`\mathbb{Z}`. It induces the continuation map on Morse
cohomology with coefficients in {lean}`R`. The commutation holds when $`(X_0, \Phi^* X_1)` is a
Morse–Smale pair of Morse–Smale pseudo-gradients
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.ChainMap")}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.signedMorseBoundary_comp_signedContinuationMap`).
-/
noncomputable def signedContinuationCochainMap :
    h₁.signedMorseCochainComplex 𝔬₁ hf₁ R ⟶ h₀.signedMorseCochainComplex 𝔬₀ hf₀ R where
  f n := ModuleCat.ofHom (LinearMap.lcomp R R (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ n))
  comm' := by
    rintro n _ rfl
    rw [IsMorseSmale.signedMorseCochainComplex_d, IsMorseSmale.signedMorseCochainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ //
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n} →₀ ℤ) →ₗ[ℤ] R) ↦ ?_)
    -- The terms of the cochain complexes are the modules of additive maps on the integral chains
    -- only by definition (`signedMorseCochainComplex_X`), so the goal is stated on those maps.
    change (a ∘ₗ hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ n) ∘ₗ
        hX₀.signedMorseBoundaryAt 𝔬₀ hf₀ ℤ n =
      (a ∘ₗ hX₁.signedMorseBoundaryAt 𝔬₁ hf₁ ℤ n) ∘ₗ
        hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ (n + 1)
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc,
      signedMorseBoundaryAt_comp_signedContinuationMapAt hf₁ hf₀ hcomm n]

/-- The component of the integral continuation cochain map in degree {lean}`n` is the transpose of
the graded integral continuation map. -/
theorem signedContinuationCochainMap_f (n : ℕ) :
    (signedContinuationCochainMap h₀ h₁ hcomm R).f n =
      ModuleCat.ofHom (LinearMap.lcomp R R (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ n)) :=
  (rfl)

/-- The integral continuation cochain map composes a cochain with the graded integral continuation
map. -/
@[simp]
theorem signedContinuationCochainMap_f_apply (n : ℕ)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n} →₀ ℤ) →ₗ[ℤ] R) :
    (signedContinuationCochainMap h₀ h₁ hcomm R).f n a =
      a ∘ₗ hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ n :=
  (rfl)

/-- *The continuation cochain map only depends on the continuation map*: along two diffeomorphisms
{lean}`Φ` and {lean}`Ψ` with the same integral continuation map over $`\mathbb{Z}`, the integral
continuation cochain maps agree. -/
theorem signedContinuationCochainMap_congr {Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hcomm' : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ ℤ =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ)
    (h : hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Ψ hf₁ ℤ) :
    signedContinuationCochainMap h₀ h₁ hcomm R =
      signedContinuationCochainMap h₀ h₁ hcomm' R := by
  ext n : 1
  rw [signedContinuationCochainMap_f, signedContinuationCochainMap_f,
    signedContinuationMapAt_congr hf₁ h]

end CochainMap

/-! ### The constant path -/

namespace IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) {hf : IsMorse 𝓘(ℝ, E) f} {𝔬 : MorseOrientation f X} (R : Type v) [Ring R]

include h in
/-- *The constant-path identity on cochains.* Along a flow map of a Morse–Smale pseudo-gradient,
with the same orientation data at both ends, the integral continuation cochain map is the identity
of the integral Morse cochain complex, so it induces the identity on Morse cohomology. -/
theorem signedContinuationCochainMap_eq_id_of_coe_eq_flow
    {Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {t : ℝ} (hΨ : ⇑Ψ = hX.flow t)
    (hcomm : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedContinuationMap hX 𝔬 𝔬 Ψ hf ℤ =
      hX.signedContinuationMap hX 𝔬 𝔬 Ψ hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ) :
    signedContinuationCochainMap h h hcomm R = 𝟙 (h.signedMorseCochainComplex 𝔬 hf R) := by
  ext n : 1
  rw [signedContinuationCochainMap_f, h.signedContinuationMapAt_eq_id_of_coe_eq_flow hf 𝔬 hΨ n]
  exact ModuleCat.hom_ext (LinearMap.ext LinearMap.comp_id)

end IsMorseSmale

/-! ### Cochains as linear forms on all Morse chains -/

section Forms

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {R : Type v} [CommRing R]

/-- *Restriction and continuation.* The restriction to the chains of index {lean}`n` of a linear
form {lean}`ψ` on the Morse chains of {lean}`f₁`, composed with the graded integral continuation map
over $`\mathbb{Z}`, is the restriction of $`\psi \circ \Phi_*`, for the total integral continuation
map with coefficients in {lean}`R`. -/
theorem signedMorseCochainRestriction_comp_signedContinuationMapAt (n : ℕ)
    (ψ : (criticalPoints 𝓘(ℝ, E) f₁ →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f₁ R n ψ ∘ₗ hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ n =
      signedMorseCochainRestriction f₀ R n
        (ψ ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R) := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, signedMorseCochainRestriction_apply,
    signedMorseCochainRestriction_apply, LinearMap.comp_apply, mapRange_signedContinuationMapAt,
    mapDomain_signedContinuationMapAt]

/-- *Extension and continuation.* The extension by zero of the composite $`a \circ \Phi_*` of an
integral cochain {lean}`a` of {lean}`f₁` of index {lean}`n` with the graded integral continuation
map over $`\mathbb{Z}` is the extension of {lean}`a` composed with the total integral continuation
map with coefficients in {lean}`R`. -/
theorem signedMorseCochainExtension_comp_signedContinuationMapAt (n : ℕ)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f₀ R n (a ∘ₗ hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ ℤ n) =
      signedMorseCochainExtension f₁ R n a ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R := by
  -- Write `a` as the restriction of its extension, and move the continuation map across the
  -- restriction; the composite of the extension with the continuation map has degree `n`.
  conv_lhs => rw [← signedMorseCochainRestriction_signedMorseCochainExtension n a,
    signedMorseCochainRestriction_comp_signedContinuationMapAt]
  refine signedMorseCochainExtension_signedMorseCochainRestriction n fun p hp ↦ ?_
  rw [LinearMap.comp_apply, signedMorseCochainExtension_apply]
  -- The image of `p` is supported on the critical points of the index of `p`, which is not `n`.
  convert map_zero (Finsupp.intLinearMapEquiv _ R R a)
  refine Finsupp.ext fun q ↦ ?_
  simp [signedContinuationMap_single_apply,
    signedContinuationCoeff_eq_zero_of_morseIndex_ne 𝔬₀ 𝔬₁ (q.property.symm ▸ hp)]

end Forms

end IsAdaptedPseudoGradient

end TauCeti
