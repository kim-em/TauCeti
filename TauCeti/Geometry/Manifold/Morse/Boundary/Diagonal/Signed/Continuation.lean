/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the integral Morse cup product under continuation

Let $`f_0`, $`f_1` and $`f_2` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0`, $`X_1` and $`X_2` adapted to them and orientation data $`\mathfrak{o}_0`,
$`\mathfrak{o}_1` and $`\mathfrak{o}_2`, and let $`g_0`, $`g_1` and $`g_2` be a second triple, with
pseudo-gradients $`Y_0`, $`Y_1` and $`Y_2` and orientation data $`\mathfrak{o}_0'`,
$`\mathfrak{o}_1'` and $`\mathfrak{o}_2'`. Each triple has an integral Morse cup product on
cohomology with coefficients in a commutative ring $`R`
({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`), which counts Y-shaped
flow lines with signs. Diffeomorphisms $`\Psi_0`, $`\Psi_1` and $`\Psi_2` of $`M`, for instance the
transition diffeomorphisms of continuations $`f_i \rightsquigarrow g_i`, give integral continuation
maps $`\Phi_i` = {name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap` from the Morse chains
of $`f_i` to those of $`g_i`, and, when these commute with the integral Morse boundaries,
continuation maps $`\Phi_i^* : H^*(g_i, Y_i; R) \to H^*(f_i, X_i; R)` on Morse cohomology, induced
by the integral continuation cochain maps
{name}`TauCeti.IsAdaptedPseudoGradient.signedContinuationCochainMap`. This file shows that the cup
product is natural under these maps,

$`\Phi_0^*(\alpha \cup' \beta) = \Phi_1^*(\alpha) \cup \Phi_2^*(\beta)`,

as soon as it is natural on cocycles up to coboundaries.

* *From cocycles to cohomology.* Work with the $`R`-linear forms on all Morse chains with
  coefficients in $`R`, on which the cup products
  {name}`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct` act. Suppose that for all linear
  forms $`a` and $`b` on the Morse chains of $`g_1` and $`g_2` vanishing on boundaries, the
  difference $`(a \cup' b) \circ \Phi_0 - (a \circ \Phi_1) \cup (b \circ \Phi_2)` is of the form
  $`\varphi \circ \partial_0`, for the integral Morse boundary $`\partial_0` of $`f_0`. Then the cup
  product is natural on cohomology
  ({forward}`TauCeti.IsAdaptedPseudoGradient.homologyMap_signedMorseCohomologyCupProduct_of_exists`).
  The graded cup product of cochains is the restriction of the cup product of their extensions by
  zero ({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_apply`), and extension
  and restriction intertwine the continuation cochain maps with composition with the continuation
  maps
  ({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_comp_signedContinuationMapAt`,
  {name}`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainRestriction_comp_signedContinuationMapAt`).
  So on graded cocycles the two sides differ by the restriction of $`\varphi \circ \partial_0` to
  degree $`n`, the coboundary of the restriction of $`\varphi` to degree $`n - 1`, and
  {name}`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range` applies.
* *From a continuation homotopy.* The coboundaries come from a *continuation homotopy* of the cup
  product: an $`R`-bilinear map $`K` from pairs of linear forms on the Morse chains of $`g_1` and
  $`g_2` to linear forms on those of $`f_0` (for the geometric homotopy, lowering the total degree
  by one), with

  $`(a \cup' b) \circ \Phi_0 - (a \circ \Phi_1) \cup (b \circ \Phi_2) = K(a, b) \circ \partial_0 + K(a \circ \partial_1', b) + K(a \circ \sigma_1', b \circ \partial_2')`

  for all linear forms $`a` and $`b`, where $`\partial_1'` and $`\partial_2'` are the integral Morse
  boundaries of $`g_1` and $`g_2` and $`\sigma_1'` multiplies a critical point $`q` of $`g_1` by
  $`(-1)^{\operatorname{ind} q}`. These are the signs of the Koszul differential
  $`\partial_1' \otimes 1 + \sigma_1' \otimes \partial_2'` of the tensor product, for which the
  integral Morse diagonal is a chain map in the Leibniz rule
  ({name (full := TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq)}`signedMorseCupProduct_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalMap_comp_eq`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`): the formula is the dual of a chain
  homotopy $`\Delta' \circ \Phi_0 \simeq (\Phi_1 \otimes \Phi_2) \circ \Delta` between the two chain
  maps from the Morse chains of $`f_0` to the tensor product of those of $`g_1` and $`g_2`. On forms
  vanishing on boundaries it reduces to the hypothesis above with $`\varphi = K(a, b)`, so the cup
  product is natural on cohomology
  ({forward}`TauCeti.IsAdaptedPseudoGradient.homologyMap_signedMorseCohomologyCupProduct_of_homotopy`).

The geometric homotopy counts, with signs, the Y-flow lines along which the continuations slide from
the root to the leaves; its mod-two form is
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Continuation.Basic")}`TauCeti.morseCupContinuationHomotopy`,
whose homotopy formula holds when the ends of its one-dimensional moduli spaces come in pairs
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Continuation.Basic")}`TauCeti.morseCupProduct_comp_morseContinuationMap_add_eq_iff`).
Orienting these moduli spaces, and proving that their oriented ends cancel, needs their compactness
and gluing and is not done here: the homotopy formula is a hypothesis.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_signedMorseCohomologyCupProduct_of_exists)}`homologyMap_signedMorseCohomologyCupProduct_of_exists`:
  the integral Morse cup product is natural under continuation on cohomology when it is natural on
  forms vanishing on boundaries up to forms composed with the Morse boundary.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.homologyMap_signedMorseCohomologyCupProduct_of_homotopy)}`homologyMap_signedMorseCohomologyCupProduct_of_homotopy`:
  it is natural on cohomology when a continuation homotopy of the cup product exists.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology) and §4.1–4.2 (continuation maps and their
  chain homotopies).
* S. Mescher, _Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology_,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product from Y-flow lines,
  and its independence of the Morse data on cohomology).
-/

public section

universe u v

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ g₀ g₁ g₂ : M → ℝ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hY₀ : IsAdaptedPseudoGradient g₀ Y₀}
  {hY₁ : IsAdaptedPseudoGradient g₁ Y₁} {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₀' : MorseOrientation g₀ Y₀} {𝔬₁' : MorseOrientation g₁ Y₁} {𝔬₂' : MorseOrientation g₂ Y₂}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {hg₀ : IsMorse 𝓘(ℝ, E) g₀} {hg₁ : IsMorse 𝓘(ℝ, E) g₁} {hg₂ : IsMorse 𝓘(ℝ, E) g₂}
  {Ψ₀ Ψ₁ Ψ₂ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {R : Type v} [CommRing R]
  (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (hΔ' : hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R ∘ₗ
      hY₀.signedMorseBoundary 𝔬₀' hg₀ R =
    ((hY₁.signedMorseBoundary 𝔬₁' hg₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) g₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) g₁ q).toLinearMap
          (hY₂.signedMorseBoundary 𝔬₂' hg₂ R)) ∘ₗ
      hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale) (h₀' : hY₀.IsMorseSmale)
  (h₁' : hY₁.IsMorseSmale) (h₂' : hY₂.IsMorseSmale)
  (hcomm₀ : hY₀.signedMorseBoundary 𝔬₀' hg₀ ℤ ∘ₗ hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ ℤ =
    hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ)
  (hcomm₁ : hY₁.signedMorseBoundary 𝔬₁' hg₁ ℤ ∘ₗ hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ ℤ =
    hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ)
  (hcomm₂ : hY₂.signedMorseBoundary 𝔬₂' hg₂ ℤ ∘ₗ hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ ℤ =
    hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ)

/-- *The naturality defect of the cup product of cochains.* For integral cochains {lean}`a` of
{lean}`g₁` of degree {lean}`i` and {lean}`b` of {lean}`g₂` of degree {lean}`j`, with $`i + j = n`,
the continuation cochain maps satisfy
$`\Phi_0^*(a \cup' b) = \Phi_1^*(a) \cup \Phi_2^*(b) + \delta`, where the defect $`\delta` is the
restriction to degree {lean}`n` of the difference
$`(a \cup' b) \circ \Phi_0 - (a \circ \Phi_1) \cup (b \circ \Phi_2)` for the extensions of {lean}`a`
and {lean}`b` to linear forms on all Morse chains, with the integral continuation maps with
coefficients in {lean}`R`. -/
theorem signedContinuationCochainMap_f_signedMorseCochainCupProduct {i j n : ℕ}
    (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) g₁ // manifoldMorseIndex 𝓘(ℝ, E) g₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) g₂ // manifoldMorseIndex 𝓘(ℝ, E) g₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    (signedContinuationCochainMap h₀ h₀' hcomm₀ R).f n
        (hY₀.signedMorseCochainCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R i j n hn a b) =
      hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn
          ((signedContinuationCochainMap h₁ h₁' hcomm₁ R).f i a)
          ((signedContinuationCochainMap h₂ h₂' hcomm₂ R).f j b) +
        signedMorseCochainRestriction f₀ R n
          (hY₀.signedMorseCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R
              (signedMorseCochainExtension g₁ R i a) (signedMorseCochainExtension g₂ R j b) ∘ₗ
              hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ R -
            hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
              (signedMorseCochainExtension g₁ R i a ∘ₗ
                hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ R)
              (signedMorseCochainExtension g₂ R j b ∘ₗ
                hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ R)) := by
  rw [signedContinuationCochainMap_f_apply, signedContinuationCochainMap_f_apply,
    signedContinuationCochainMap_f_apply, map_sub, signedMorseCochainCupProduct_apply,
    signedMorseCochainCupProduct_apply, signedMorseCochainRestriction_comp_signedContinuationMapAt,
    signedMorseCochainExtension_comp_signedContinuationMapAt,
    signedMorseCochainExtension_comp_signedContinuationMapAt, add_sub_cancel]

/-- *The integral Morse cup product is natural under continuation when it is natural on cocycles up
to coboundaries.* Let {lean}`R` be a commutative ring, let the integral Morse diagonals of the
triples $`(X_0; X_1, X_2)` and $`(Y_0; Y_1, Y_2)` be chain maps and the six pseudo-gradients be
Morse–Smale, so that the integral Morse cup products on cohomology with coefficients in {lean}`R`
are defined, and let the integral continuation maps $`\Phi_i` along $`\Psi_i` commute with the
integral Morse boundaries, so that they induce maps $`\Phi_i^*` on Morse cohomology. Suppose that
for all {lean}`R`-linear forms $`a` and $`b` on the Morse chains of {lean}`g₁` and {lean}`g₂` with
coefficients in {lean}`R` vanishing on boundaries, the difference
$`(a \cup' b) \circ \Phi_0 - (a \circ \Phi_1) \cup (b \circ \Phi_2)` is a linear form composed with
the Morse boundary of {lean}`f₀`. Then for classes {lean}`α` and {lean}`β` of degrees {lean}`i` and
{lean}`j`, $`\Phi_0^*(\alpha \cup' \beta) = \Phi_1^*(\alpha) \cup \Phi_2^*(\beta)` in the Morse
cohomology of {lean}`f₀` with coefficients in {lean}`R`. -/
theorem homologyMap_signedMorseCohomologyCupProduct_of_exists
    (hnat : ∀ (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ R) →ₗ[R] R)
      (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ R) →ₗ[R] R),
      a ∘ₗ hY₁.signedMorseBoundary 𝔬₁' hg₁ R = 0 → b ∘ₗ hY₂.signedMorseBoundary 𝔬₂' hg₂ R = 0 →
      ∃ φ : (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R,
        hY₀.signedMorseCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R a b ∘ₗ
            hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ R -
          hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
            (a ∘ₗ hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ R)
            (b ∘ₗ hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ R) =
        φ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    {i j n : ℕ} (hn : i + j = n)
    (α : (h₁'.signedMorseCochainComplex 𝔬₁' hg₁ R).homology i)
    (β : (h₂'.signedMorseCochainComplex 𝔬₂' hg₂ R).homology j) :
    (HomologicalComplex.homologyMap (signedContinuationCochainMap h₀ h₀' hcomm₀ R) n).hom
        (signedMorseCohomologyCupProduct hY₀ hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₀ hg₁ hg₂ R hΔ' h₀' h₁'
          h₂' i j n hn α β) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ h₀ h₁ h₂ i j n
        hn ((HomologicalComplex.homologyMap (signedContinuationCochainMap h₁ h₁' hcomm₁ R)
          i).hom α)
        ((HomologicalComplex.homologyMap (signedContinuationCochainMap h₂ h₂' hcomm₂ R) j).hom
          β) := by
  rw [signedMorseCohomologyCupProduct_def, signedMorseCohomologyCupProduct_def]
  refine CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range _ _ _ _ _ _ _ (n - 1)
    hn (fun a b ha hb ↦ ?_) α β
  obtain ⟨φ, hφ⟩ := hnat _ _
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff a |>.2 <|
      (h₁'.signedMorseCochainComplex_d_apply i a).symm.trans ha)
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff b |>.2 <|
      (h₂'.signedMorseCochainComplex_d_apply j b).symm.trans hb)
  -- On graded cocycles the naturality defect is the restriction of `φ ∘ ∂₀` to degree `n`, which
  -- is a coboundary. The defect formula applies the cochain maps through the coercion
  -- `ConcreteCategory.hom` and types cochains as additive maps, while the goal uses
  -- `ModuleCat.Hom.hom` on the terms of the cochain complexes. These agree only by definition, so
  -- `rw` cannot match them and the formula is transported along `▸` instead.
  have hsub := sub_eq_iff_eq_add'.mpr
    ((signedContinuationCochainMap_f_signedMorseCochainCupProduct h₀ h₁ h₂ h₀' h₁' h₂'
      hcomm₀ hcomm₁ hcomm₂ hn a b).trans (congrArg (_ + signedMorseCochainRestriction f₀ R n ·) hφ))
  exact hsub ▸ h₀.signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range n φ

/-- *The integral Morse cup product is natural under continuation when a continuation homotopy
exists.* Under the hypotheses of {name}`homologyMap_signedMorseCohomologyCupProduct_of_exists`,
suppose that an {lean}`R`-bilinear map {lean}`K` from pairs of linear forms on the Morse chains of
{lean}`g₁` and {lean}`g₂` to linear forms on those of {lean}`f₀` satisfies the homotopy formula

$`(a \cup' b) \circ \Phi_0 - (a \circ \Phi_1) \cup (b \circ \Phi_2) = K(a, b) \circ \partial_0 + K(a \circ \partial_1', b) + K(a \circ \sigma_1', b \circ \partial_2')`

for all linear forms $`a` and $`b`, where $`\sigma_1'` multiplies a critical point $`q` of
{lean}`g₁` by $`(-1)^{\operatorname{ind} q}`. Then for classes {lean}`α` and {lean}`β` of degrees
{lean}`i` and {lean}`j`, $`\Phi_0^*(\alpha \cup' \beta) = \Phi_1^*(\alpha) \cup \Phi_2^*(\beta)` in
the Morse cohomology of {lean}`f₀` with coefficients in {lean}`R`. -/
theorem homologyMap_signedMorseCohomologyCupProduct_of_homotopy
    (K : ((criticalPoints 𝓘(ℝ, E) g₁ →₀ R) →ₗ[R] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E) g₂ →₀ R) →ₗ[R] R) →ₗ[R] (criticalPoints 𝓘(ℝ, E) f₀ →₀ R) →ₗ[R] R)
    (hK : ∀ (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ R) →ₗ[R] R)
      (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ R) →ₗ[R] R),
      hY₀.signedMorseCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R a b ∘ₗ
          hX₀.signedContinuationMap hY₀ 𝔬₀ 𝔬₀' Ψ₀ hg₀ R -
        hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (a ∘ₗ hX₁.signedContinuationMap hY₁ 𝔬₁ 𝔬₁' Ψ₁ hg₁ R)
          (b ∘ₗ hX₂.signedContinuationMap hY₂ 𝔬₂ 𝔬₂' Ψ₂ hg₂ R) =
      K a b ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R +
        K (a ∘ₗ hY₁.signedMorseBoundary 𝔬₁' hg₁ R) b +
        K (a ∘ₗ (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) g₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) g₁ q).toLinearMap)
          (b ∘ₗ hY₂.signedMorseBoundary 𝔬₂' hg₂ R))
    {i j n : ℕ} (hn : i + j = n)
    (α : (h₁'.signedMorseCochainComplex 𝔬₁' hg₁ R).homology i)
    (β : (h₂'.signedMorseCochainComplex 𝔬₂' hg₂ R).homology j) :
    (HomologicalComplex.homologyMap (signedContinuationCochainMap h₀ h₀' hcomm₀ R) n).hom
        (signedMorseCohomologyCupProduct hY₀ hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₀ hg₁ hg₂ R hΔ' h₀' h₁'
          h₂' i j n hn α β) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ h₀ h₁ h₂ i j n
        hn ((HomologicalComplex.homologyMap (signedContinuationCochainMap h₁ h₁' hcomm₁ R)
          i).hom α)
        ((HomologicalComplex.homologyMap (signedContinuationCochainMap h₂ h₂' hcomm₂ R) j).hom
          β) :=
  -- On forms vanishing on boundaries the last two terms of the homotopy formula vanish.
  homologyMap_signedMorseCohomologyCupProduct_of_exists hΔ hΔ' h₀ h₁ h₂ h₀' h₁' h₂'
    hcomm₀ hcomm₁ hcomm₂ (fun a b ha hb ↦ ⟨K a b, by simp [hK, ha, hb]⟩) hn α β

end IsAdaptedPseudoGradient

end TauCeti
