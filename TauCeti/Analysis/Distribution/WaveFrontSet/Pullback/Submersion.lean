/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Comp
public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Product
public import TauCeti.Analysis.Distribution.WaveFrontSet.Submersion
public import TauCeti.Topology.Sets.Opens.Prod
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of distributions under pullback along submersions

Let $`k` be a submersion from an open set $`\Omega_0` of a finite-dimensional real inner product
space $`E_0` into an open set $`\Omega` of $`E`: smooth, with surjective derivative at every point
of $`\Omega_0`. Every distribution $`T` on $`\Omega` has a pullback $`k^* T` to $`\Omega_0`, by
integration over the fibres of $`k` ({name}`Distribution.compCLMOfSubmersion`), which depends on a
choice of Haar measures on $`E_0` and $`E`. Rescaling one of them scales $`k^*` by a constant. With
Lebesgue measure ({name (full := MeasureTheory.MeasureSpace.volume)}`volume`) on both sides, $`k^*`
sends the distribution of a function $`g`, taken with respect to Lebesgue measure, to that of
$`g \circ k` ({name}`Distribution.compCLMOfSubmersion_ofFun`), so it should be multiplicative. This
file proves that it is, for the product of distributions under Hörmander's wave front condition
({name}`Distribution.product`):

$`k^* (S T) = (k^* S) (k^* T)`, the pullbacks being taken with Lebesgue measure on both sides

({forward}`Distribution.compCLMOfSubmersion_product`). For other Haar measures the two sides differ
by the scaling constant of $`k^*`, and the identity fails unless that constant is $`1`. The wave
front condition passes to the pullbacks
({forward}`Distribution.NoOppositeCovectorsOn.compCLMOfSubmersion`): covectors of
$`\operatorname{WF}(k^* S)` over $`x` are the images $`Dk(x)^{T} \eta` of covectors $`\eta` of
$`\operatorname{WF}(S)` over $`k(x)` ({name}`Distribution.waveFrontSet_compCLMOfSubmersion`), and
$`Dk(x)^{T}` is injective, so opposite covectors of $`\operatorname{WF}(k^* S)` and
$`\operatorname{WF}(k^* T)` come from opposite covectors of $`\operatorname{WF}(S)` and
$`\operatorname{WF}(T)`.

A smooth change of variables is a submersion, so the product of distributions does not depend on the
coordinates ({forward}`Distribution.compCLMOfOpenPartialHomeomorph_product`). This is what lets the
product of distributions be read in the charts of a manifold.

## The argument

The product is the pullback of the tensor product along the diagonal
({name}`Distribution.pullback_diagonal_transportCLM_tensorProduct_eq_product`), and pullbacks
compose with submersions on either side ({name}`Distribution.pullback_comp_of_surjective`,
{name}`Distribution.pullback_eq_pullback_compCLMOfSubmersion`). Since
$`\Delta \circ k = (k \times k) \circ \Delta_0` for the diagonals $`\Delta` and $`\Delta_0`,

$`k^* (S T) = k^* \Delta^* (S \otimes T) = \Delta_0^* (k \times k)^* (S \otimes T)`.

It remains to use that the tensor product commutes with pullback along products of submersions,
$`(k \times k)^* (S \otimes T) = k^* S \otimes k^* T`
({name}`Distribution.compCLMOfSubmersion_prodMap_tensorProduct`), after moving it from $`E \times E`
to the Euclidean product {forward_lean}`WithLp 2 (E × E)` on which the diagonal pullback lives
({name}`Distribution.compCLMOfSubmersion_transportCLM_tensorProduct`). Lebesgue measure on
{forward_lean}`WithLp 2 (E × E)` corresponds to the product of the Lebesgue measures on
$`E \times E`, which is why the product identity is stated for
{name (full := MeasureTheory.MeasureSpace.volume)}`volume`.

## Main results

* {forward}`Distribution.NoOppositeCovectorsOn.compCLMOfSubmersion`: the wave front condition for
  the product passes to pullbacks along submersions.
* {forward}`Distribution.compCLMOfSubmersion_product`: $`k^* (S T) = (k^* S) (k^* T)`, the pullbacks
  being taken with Lebesgue measure on both sides.
* {forward}`Distribution.compCLMOfOpenPartialHomeomorph_product`: the same for a smooth change of
  variables $`e`, $`e^* (S T) = (e^* S) (e^* T)`.
* {forward}`Distribution.restrictCLM_product`: the restriction of $`S T` to an open subset is the
  product of the restrictions.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorems 8.2.4 and 8.2.10.
-/

public section

noncomputable section

open Function MeasureTheory Set TopologicalSpace TestFunction WithLp TauCeti
open scoped Distributions ContDiff

namespace Distribution

/-! ### The product under submersions -/

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω₀ : Opens E₀} {Ω : Opens E} {k : E₀ → E}
  (hk : ContDiffOn ℝ ∞ k Ω₀) (hkΩ : MapsTo k Ω₀ Ω) (hks : ∀ x ∈ Ω₀, Surjective (fderiv ℝ k x))
  {S T : 𝓓'(Ω, ℂ)}

include hk hks in
/-- *The wave front condition under pullback along a submersion.* If {lean}`S` and {lean}`T` have no
opposite covectors over {lean}`k x`, then their pullbacks along the submersion {lean}`k` have none
over {lean}`x`: a covector of $`\operatorname{WF}(k^* S)` over {lean}`x` is $`Dk(x)^{T} \eta` for a
covector $`\eta` of $`\operatorname{WF}(S)` over {lean}`k x`, and $`Dk(x)^{T}` is injective. -/
theorem NoOppositeCovectorsOn.compCLMOfSubmersion {μ : Measure E₀} [μ.IsAddHaarMeasure]
    {ν : Measure E} [ν.IsAddHaarMeasure] {x : E₀} (h : NoOppositeCovectorsOn S T {k x}) :
    NoOppositeCovectorsOn (compCLMOfSubmersion μ ν k hk hkΩ hks S)
      (compCLMOfSubmersion μ ν k hk hkΩ hks T) {x} := by
  rw [noOppositeCovectorsOn_singleton_iff] at h ⊢
  intro ξ hS hT
  rw [waveFrontSet_compCLMOfSubmersion] at hS hT
  obtain ⟨hxΩ, η₁, hη₁, hξ₁⟩ := TauCeti.mem_covectorPullback.1 hS
  obtain ⟨-, η₂, hη₂, hξ₂⟩ := TauCeti.mem_covectorPullback.1 hT
  dsimp only at hxΩ hη₁ hξ₁ hη₂ hξ₂
  have hinj : Injective (fderiv ℝ k x).adjoint :=
    ContinuousLinearMap.adjoint_injective_iff_denseRange.2 (hks x hxΩ).denseRange
  have : η₂ = -η₁ := hinj (by rw [hξ₂, map_neg, hξ₁])
  exact h η₁ hη₁ (this ▸ hη₂)

/-- The product $`k \times k` of a submersion with itself, on the Euclidean products
{lean}`WithLp 2 (E₀ × E₀)` and {lean}`WithLp 2 (E × E)`. -/
private abbrev prodMapL2 (k : E₀ → E) : WithLp 2 (E₀ × E₀) → WithLp 2 (E × E) :=
  (prodContinuousLinearEquiv 2 ℝ E E).symm ∘ Prod.map k k ∘ prodContinuousLinearEquiv 2 ℝ E₀ E₀

variable {W₀ : Opens (WithLp 2 (E₀ × E₀))} {W : Opens (WithLp 2 (E × E))}
  (hW₀ : ∀ q ∈ W₀, prodContinuousLinearEquiv 2 ℝ E₀ E₀ q ∈ (Ω₀ : Set E₀) ×ˢ (Ω₀ : Set E₀))

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
include hk hW₀ in
private theorem contDiffOn_prodMapL2 : ContDiffOn ℝ ∞ (prodMapL2 k) W₀ :=
  (prodContinuousLinearEquiv 2 ℝ E E).symm.contDiff.comp_contDiffOn
    ((hk.prodMap hk).comp (prodContinuousLinearEquiv 2 ℝ E₀ E₀).contDiff.contDiffOn hW₀)

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
include hk hks hW₀ in
private theorem surjective_fderiv_prodMapL2 :
    ∀ q ∈ W₀, Surjective (fderiv ℝ (prodMapL2 k) q) := by
  intro q hq
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (ContinuousLinearEquiv.surjective _).comp
    ((surjective_fderiv_prodMap_of_differentiableOn Ω₀.isOpen Ω₀.isOpen
      (hk.differentiableOn (by simp)) (hk.differentiableOn (by simp)) hks hks _ (hW₀ q hq)).comp
        (ContinuousLinearEquiv.surjective _))

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
include hkΩ hW₀ in
private theorem mapsTo_prodMapL2
    (hW : ∀ q, prodContinuousLinearEquiv 2 ℝ E E q ∈ (Ω : Set E) ×ˢ (Ω : Set E) → q ∈ W) :
    MapsTo (prodMapL2 k) W₀ W := fun q hq ↦
  hW _ (by simpa using (hkΩ.prodMap hkΩ) (hW₀ q hq))

/-- *The product of distributions commutes with pullback along submersions*: if at every point no
covector of the wave front set of {lean}`S` is opposite to a covector of the wave front set of
{lean}`T`, then the same holds for their pullbacks along a submersion {lean}`k`
({name}`Distribution.NoOppositeCovectorsOn.compCLMOfSubmersion`), and

$`k^* (S T) = (k^* S) (k^* T)`,

the pullbacks being taken with Lebesgue measure on both sides. -/
theorem compCLMOfSubmersion_product (h : ∀ y, NoOppositeCovectorsOn S T {y}) :
    compCLMOfSubmersion volume volume k hk hkΩ hks (S.product T h) =
      (compCLMOfSubmersion volume volume k hk hkΩ hks S).product
        (compCLMOfSubmersion volume volume k hk hkΩ hks T)
        (fun x ↦ (h (k x)).compCLMOfSubmersion hk hkΩ hks) := by
  symm
  have hΔ := mapsTo_diagonal_prodL2Opens Ω
  have hΔ₀ := mapsTo_diagonal_prodL2Opens Ω₀
  -- `k^* (S T) = k^* Δ^* (S ⊗ T) = (Δ ∘ k)^* (S ⊗ T) = Δ₀^* (k × k)^* (S ⊗ T)`, since
  -- `Δ ∘ k = (k × k) ∘ Δ₀`; then `(k × k)^* (S ⊗ T) = k^* S ⊗ k^* T` and `Δ₀^*` gives the product.
  conv_rhs => rw [← pullback_diagonal_transportCLM_tensorProduct_eq_product (V := Ω ×ˢ Ω)
      (Opens.coe_prod Ω Ω) (mapsTo_prodL2Opens Ω) h hΔ,
    ← pullback_eq_compCLMOfSubmersion hk hkΩ hks,
    ← pullback_comp_of_surjective (contDiff_toLp_diag ℝ E).contDiffOn hΔ hk hkΩ hks,
    pullback_eq_pullback_compCLMOfSubmersion (contDiff_toLp_diag ℝ E₀).contDiffOn hΔ₀
      (contDiffOn_prodMapL2 hk fun _ hq ↦ hq) (mapsTo_prodMapL2 hkΩ (fun _ hq ↦ hq) fun _ hq ↦ hq)
      (surjective_fderiv_prodMapL2 hk hks fun _ hq ↦ hq) (g := (fun x : E ↦ toLp 2 (x, x)) ∘ k) _ _
      (fun _ _ ↦ by simp [prodMapL2])]
  rw [← pullback_diagonal_transportCLM_tensorProduct_eq_product (V := Ω₀ ×ˢ Ω₀)
    (Opens.coe_prod Ω₀ Ω₀) (mapsTo_prodL2Opens Ω₀) _ hΔ₀]
  congr 1
  exact (compCLMOfSubmersion_transportCLM_tensorProduct hk hkΩ hks hk hkΩ hks
    (mapsTo_prodL2Opens Ω₀) (mapsTo_prodL2Opens Ω) S T).symm

/-! ### Changes of variables -/

section ChangeOfVariables

variable {e : OpenPartialHomeomorph E E} (he : ContDiffOn ℝ ∞ e e.source)
  (he' : ContDiffOn ℝ ∞ e.symm e.target) {U : Opens E} (hU : (U : Set E) ⊆ e.source)
  (hUΩ : MapsTo e U Ω)

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] in
/-- *The wave front condition under a change of variables.* If {lean}`S` and {lean}`T` have no
opposite covectors over {lean}`e x`, then $`e^* S` and $`e^* T` have none over {lean}`x`. -/
theorem NoOppositeCovectorsOn.compCLMOfOpenPartialHomeomorph {x : E}
    (h : NoOppositeCovectorsOn S T {e x}) :
    NoOppositeCovectorsOn (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ S)
      (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T) {x} := by
  rw [← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume he he' hU hUΩ
    (hsurj := fun _ hx ↦ (e.isInvertible_fderiv_of_contDiffOn he he' (by simp) (hU hx)).surjective)]
  exact h.compCLMOfSubmersion (he.mono hU) hUΩ _

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] in
/-- *The product of distributions does not depend on the coordinates*: for a smooth change of
variables {lean}`e`, if {lean}`S` and {lean}`T` satisfy Hörmander's condition at every point, then
$`e^* (S T) = (e^* S) (e^* T)`. -/
theorem compCLMOfOpenPartialHomeomorph_product (h : ∀ y, NoOppositeCovectorsOn S T {y}) :
    compCLMOfOpenPartialHomeomorph e he he' hU hUΩ (S.product T h) =
      (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ S).product
        (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T)
        (fun x ↦ (h (e x)).compCLMOfOpenPartialHomeomorph he he' hU hUΩ) := by
  have hsurj : ∀ x ∈ U, Surjective (fderiv ℝ e x) := fun _ hx ↦
    (e.isInvertible_fderiv_of_contDiffOn he he' (by simp) (hU hx)).surjective
  simp only [← compCLMOfSubmersion_eq_compCLMOfOpenPartialHomeomorph volume he he' hU hUΩ
    (hsurj := hsurj)]
  exact compCLMOfSubmersion_product (he.mono hU) hUΩ hsurj h

end ChangeOfVariables

omit [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] in
/-- *The product is local*: on an open subset $`U \le \Omega`, the restriction of $`S T` is the
product of the restrictions of {lean}`S` and {lean}`T`. This is the change of variables by the
identity. -/
theorem restrictCLM_product {U : Opens E} (hU : U ≤ Ω) (h : ∀ y, NoOppositeCovectorsOn S T {y}) :
    (restrictCLM (S.product T h) : 𝓓'(U, ℂ)) =
      (restrictCLM S : 𝓓'(U, ℂ)).product (restrictCLM T) (fun x ↦ (h x).restrictCLM hU) := by
  have he : ContDiffOn ℝ ∞ (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E).source :=
    by simpa using contDiffOn_id
  have hr (R : 𝓓'(Ω, ℂ)) : compCLMOfOpenPartialHomeomorph (OpenPartialHomeomorph.refl E) he he
      (U := U) (subset_univ _) (fun _ hx ↦ hU hx) R = restrictCLM R :=
    DFunLike.congr_fun compCLMOfOpenPartialHomeomorph_refl R
  have h' := compCLMOfOpenPartialHomeomorph_product he he (subset_univ _) (fun _ hx ↦ hU hx) h
  simp only [hr] at h'
  exact h'

end Distribution
