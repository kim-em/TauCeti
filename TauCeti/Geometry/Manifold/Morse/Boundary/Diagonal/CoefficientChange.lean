/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Bockstein
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Broken
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Morse cup product under a change of coefficients

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them and orientation data $`\mathfrak{o}_0`,
$`\mathfrak{o}_1` and $`\mathfrak{o}_2` of their unstable manifolds. The integral Morse cochains
$`C^n_M(f; R) = \operatorname{Hom}_{\mathbb{Z}}(CM_n(f; \mathbb{Z}), R)`
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`) carry the cup
product {name}`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct`, which counts the
Y-shaped flow lines with signs, for every commutative ring $`R`. A ring homomorphism $`\varphi` from
$`R` to $`S` acts on cochains by postcomposition, $`a \mapsto \varphi \circ a`, and induces the
change of coefficients
{name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap` on Morse
cohomology. This file shows that the change of coefficients is a homomorphism for the cup product
and preserves its unit. It makes no orientability assumption on $`M`.

* *The chain-map hypothesis.* The cup product descends to cohomology when the integral Morse
  diagonal $`\Delta` is a chain map for the Koszul differential,
  $`\Delta \circ \partial_0 = (\partial_1 \otimes 1 + \varepsilon_1 \otimes \partial_2) \circ \Delta`.
  This holds over a ring exactly when the integer defects
  {name}`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalDefect` vanish in it, so it passes from
  $`R` to $`S` along $`\varphi`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom`).
  In particular, along {name}`Int.castRingHom`, if it holds over $`\mathbb{Z}` then it holds over
  every commutative ring.
* *Cochains.* The coefficients of the cup product are the integer signed counts of Y-flow lines, so
  $`\varphi \circ (a \cup b) = (\varphi \circ a) \cup (\varphi \circ b)` for integral cochains $`a`
  and $`b`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.toIntLinearMap_comp_signedMorseCochainCupProduct`), and
  the unit cocycle, whose values are the signs $`\pm1` of the orientations at the critical points of
  index $`0`, is sent to the unit cocycle
  ({forward}`TauCeti.MorseOrientation.toIntLinearMap_comp_signedMorseCochainUnit`).
* *Cohomology.* Hence the change of coefficients carries the cup product of two classes with
  coefficients in $`R` to the cup product of their images with coefficients in $`S`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_signedMorseCohomologyCupProduct`)
  and the unit class to the unit class
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit)}`IsMorseSmale.signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).

That the diagonal is a chain map, which needs the oriented ends of the one-dimensional spaces of
Y-flow lines, remains a hypothesis, as in
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom)}`signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom`:
  the chain-map hypothesis on the diagonal passes along ring homomorphisms.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.toIntLinearMap_comp_signedMorseCochainCupProduct)}`toIntLinearMap_comp_signedMorseCochainCupProduct`:
  change of coefficients is multiplicative on cochains.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_signedMorseCohomologyCupProduct)}`signedMorseCohomologyCoeffMap_signedMorseCohomologyCupProduct`:
  change of coefficients is multiplicative on cohomology.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit)}`IsMorseSmale.signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit`:
  it preserves the unit class.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.2 (the cup product
  is natural for coefficient homomorphisms).
* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product on Morse
  cohomology induced by the Y-shaped flow trees, and its unit).
-/

public section

universe u v

open CategoryTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The chain-map hypothesis on the diagonal -/

section Diagonal

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  {R S : Type*} [CommRing R] [CommRing S]

/-- *The diagonal is a chain map after any change of coefficients.* If the integral Morse diagonal
with coefficients in {lean}`R` satisfies
$`\Delta \circ \partial_0 = (\partial_1 \otimes 1 + \varepsilon_1 \otimes \partial_2) \circ \Delta`,
for the Koszul sign $`\varepsilon_1 : q \mapsto (-1)^{\operatorname{ind} q} \cdot q`, then so does
the diagonal with coefficients in {lean}`S`, for any ring homomorphism {lean}`φ : R →+* S`: both
identities say that the integer defects {name}`signedMorseDiagonalDefect` vanish, in {lean}`R` and
in {lean}`S`. Along {name}`Int.castRingHom`, the identity over $`\mathbb{Z}` gives it over every
commutative ring. -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom (φ : R →+* S)
    (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
            (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R) :
    hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ S =
      ((hX₁.signedMorseBoundary 𝔬₁ hf₁ S).rTensor _ +
          TensorProduct.map
            (Finsupp.signEquiv (A := S) S fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
            (hX₂.signedMorseBoundary 𝔬₂ hf₂ S)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S := by
  rw [signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalDefect hf₀ hf₁
    hf₂] at hΔ ⊢
  intro p q r
  rw [← map_intCast φ, hΔ p q r, map_zero]

end Diagonal

/-! ### The cup product of cochains -/

section Cochain

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

/-- *Change of coefficients is multiplicative on Morse cochains.* For a ring homomorphism
{lean}`φ : R →+* S` and integral Morse cochains {lean}`a` of degree {lean}`i` of {lean}`f₁` and
{lean}`b` of degree {lean}`j` of {lean}`f₂` with coefficients in {lean}`R`, the cochain
$`\varphi \circ (a \cup b)` is the cup product $`(\varphi \circ a) \cup (\varphi \circ b)` with
coefficients in {lean}`S`. -/
theorem toIntLinearMap_comp_signedMorseCochainCupProduct {i j n : ℕ} (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    φ.toAddMonoidHom.toIntLinearMap ∘ₗ
        hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b =
      hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S i j n hn
        (φ.toAddMonoidHom.toIntLinearMap ∘ₗ a) (φ.toAddMonoidHom.toIntLinearMap ∘ₗ b) := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i}
  let := Fintype.ofFinite {r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j}
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  -- Both sides are sums of the integer signed counts of Y-flow lines times products of values.
  simp [signedMorseCochainCupProduct_single]

end Cochain

end IsAdaptedPseudoGradient

/-! ### The unit cocycle -/

namespace MorseOrientation

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- *Change of coefficients preserves the unit cocycle.* For a ring homomorphism
{lean}`φ : R →+* S`, the unit cocycle with coefficients in {lean}`R`, composed with {lean}`φ`, is
the unit cocycle with coefficients in {lean}`S`: both take at each critical point of index $`0` its
augmentation sign $`\pm1`. -/
-- Not `@[simp]`: `simp` rewrites `φ.toAddMonoidHom` to the coercion of `φ`, the form in which the
-- change of coefficients `signedMorseCochainComplexCoeffMap` is stated.
theorem toIntLinearMap_comp_signedMorseCochainUnit {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (𝔬 : MorseOrientation f X) {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) :
    φ.toAddMonoidHom.toIntLinearMap ∘ₗ 𝔬.signedMorseCochainUnit R = 𝔬.signedMorseCochainUnit S :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (by simp)

end MorseOrientation

namespace IsAdaptedPseudoGradient

/-! ### Cohomology -/

section CupProduct

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {R S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
  (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)

/-- *Change of coefficients is multiplicative on Morse cohomology.* For a ring homomorphism
{lean}`φ : R →+* S`, the change of coefficients $`H^*_M(f; R) \to H^*_M(f; S)` carries the integral
Morse cup product of two classes with coefficients in {lean}`R` to the cup product of their images
with coefficients in {lean}`S`. The cup product with coefficients in {lean}`S` is taken for the
chain-map identity of the diagonal transported along {lean}`φ`
({name}`signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom`). -/
@[simp]
theorem signedMorseCohomologyCoeffMap_signedMorseCohomologyCupProduct {i j n : ℕ} (hn : i + j = n)
    (x : (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).homology i)
    (y : (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).homology j) :
    h₀.signedMorseCohomologyCoeffMap 𝔬₀ hf₀ φ n
        (signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ h₀ h₁ h₂
          i j n hn x y) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ S
        (signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom hf₀ hf₁ hf₂ φ hΔ) h₀ h₁
        h₂ i j n hn (h₁.signedMorseCohomologyCoeffMap 𝔬₁ hf₁ φ i x)
        (h₂.signedMorseCohomologyCoeffMap 𝔬₂ hf₂ φ j y) := by
  obtain ⟨a, rfl⟩ :=
    (h₁.signedMorseCochainComplex 𝔬₁ hf₁ R).moduleCat_homologyπ_surjective i x
  obtain ⟨b, rfl⟩ :=
    (h₂.signedMorseCochainComplex 𝔬₂ hf₂ R).moduleCat_homologyπ_surjective j y
  -- The cocycles `φ ∘ a` and `φ ∘ b` with coefficients in `S`.
  obtain ⟨a', ha'⟩ := h₁.exists_iCycles_eq_toIntLinearMap_comp_iCycles φ a
  obtain ⟨b', hb'⟩ := h₂.exists_iCycles_eq_toIntLinearMap_comp_iCycles φ b
  rw [h₁.signedMorseCohomologyCoeffMap_homologyπ φ a a' ha',
    h₂.signedMorseCohomologyCoeffMap_homologyπ φ b b' hb',
    signedMorseCohomologyCupProduct_homologyπ, signedMorseCohomologyCupProduct_homologyπ]
  -- The cocycle `φ ∘ (a ∪ b)` is the cup product of `φ ∘ a` and `φ ∘ b`.
  refine h₀.signedMorseCohomologyCoeffMap_homologyπ φ _ _ ?_
  have hab := CochainComplex.iCycles_moduleCatCyclesMap₂
    (K₀ := h₀.signedMorseCochainComplex 𝔬₀ hf₀ R)
    (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
    (fun _ _ _ hn a b ↦
      signedMorseCochainComplex_d_signedMorseCochainCupProduct hΔ h₀ h₁ h₂ hn a b)
    i j n hn a b
  exact (CochainComplex.iCycles_moduleCatCyclesMap₂ _ _ i j n hn a' b').trans
    ((congrArg₂ (fun x y ↦ hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S i j n hn x y)
      ha' hb').trans
      ((toIntLinearMap_comp_signedMorseCochainCupProduct hf₁ hf₂ φ hn _ _).symm.trans
        (congrArg (φ.toAddMonoidHom.toIntLinearMap ∘ₗ ·) hab.symm)))

end CupProduct

/-! ### The unit class -/

namespace IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) {𝔬 : MorseOrientation f X} {hf : IsMorse 𝓘(ℝ, E) f}
  {R S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)

/-- *Change of coefficients preserves the unit class*: for a ring homomorphism {lean}`φ : R →+* S`,
the change of coefficients $`H^0_M(f; R) \to H^0_M(f; S)` sends the unit class with coefficients in
{lean}`R` to the unit class with coefficients in {lean}`S`. -/
@[simp]
theorem signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit :
    h.signedMorseCohomologyCoeffMap 𝔬 hf φ 0 (h.signedMorseCohomologyUnit 𝔬 hf R) =
      h.signedMorseCohomologyUnit 𝔬 hf S := by
  rw [signedMorseCohomologyUnit_def, signedMorseCohomologyUnit_def]
  refine h.signedMorseCohomologyCoeffMap_homologyπ φ _ _ ?_
  -- The unit cocycles are elements of the terms of the complexes only by definition, so the
  -- underlying elements of the cycles are rewritten through `congrArg` rather than `rw`.
  have hR := HomologicalComplex.iCycles_moduleCatCyclesMk
    (h.signedMorseCochainComplex 𝔬 hf R) 0 (𝔬.signedMorseCochainUnit R) 1 (by simp)
    (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬 hf R)
  have hS := HomologicalComplex.iCycles_moduleCatCyclesMk
    (h.signedMorseCochainComplex 𝔬 hf S) 0 (𝔬.signedMorseCochainUnit S) 1 (by simp)
    (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬 hf S)
  exact hS.trans ((𝔬.toIntLinearMap_comp_signedMorseCochainUnit φ).symm.trans
    (congrArg (φ.toAddMonoidHom.toIntLinearMap ∘ₗ ·) hR.symm))

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
