/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Representative
public import TauCeti.Analysis.Sobolev.Wkp.HolderRepresentative
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz representatives of $`W^{k,\infty}` functions

Let $`\Omega` be a convex open subset of a finite-dimensional real inner product space. Applying the
Lipschitz representative $`W^{1,\infty}(\Omega) \to C^{0,1}(\operatorname{closure}(\Omega))`
({name}`TauCeti.W1p.lipschitzRepresentativeL`) to the derivatives of every order gives the endpoint
$`p = \infty` of the Sobolev embedding into Hölder spaces, $`W^{k,\infty} \subseteq C^{k-1,1}` for
$`k \ge 1`: every $`u \in W^{j+1,\infty}(\Omega)` has a representative that is $`C^j` on $`\Omega`
and whose derivatives of every order $`i \le j` are bounded by $`K \|u\|` and Lipschitz with
constant $`K \|u\|` on $`\Omega`
({forward}`TauCeti.Wkp.exists_contDiffOn_lipschitzOnWith_iteratedFDeriv_of_convex`). This is the
domain-independent induction
{name}`TauCeti.Wkp.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_forall_holderSpaceL` at Hölder
exponent $`1`. On the whole space the representative lies in the Banach space $`C_b^{j,1}(E)` of
{name}`TauCeti.CkHolderSpace`, and depends linearly and boundedly on $`u`
({forward}`TauCeti.Wkp.toCkHolderSpaceOne`, the case $`\alpha = 1`, $`p = \infty` of
{name}`TauCeti.Wkp.toCkHolderSpaceL`).

Unlike the embeddings for $`p < \infty`, there is no gain of a fractional exponent here: the
exponent $`1` is that of the Lipschitz bound itself, and it is sharp, since $`x \mapsto |x|` lies in
$`W^{1,\infty}(-1, 1)` and is not $`C^1`.

## Main declarations

* {forward}`TauCeti.Wkp.exists_contDiffOn_lipschitzOnWith_iteratedFDeriv_of_convex`:
  $`W^{j+1,\infty}(\Omega) \subseteq C^{j,1}(\Omega)` on convex $`\Omega`, with bounds linear in
  $`\|u\|`.
* {forward}`TauCeti.Wkp.toCkHolderSpaceOne`: the embedding $`W^{j+1,\infty}(E) \to C_b^{j,1}(E)` as
  a continuous linear map, characterised by {forward}`TauCeti.Wkp.toCkHolderSpaceOne_eq_iff`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Wkp

/-- On a convex domain, the Lipschitz representatives of the first-order parts give Lipschitz
representatives of every order, as required by
{name}`exists_contDiffOn_holderOnWith_iteratedFDeriv_of_forall_holderSpaceL`. -/
private theorem forall_holderSpaceL_one {Ω : Opens E} (hΩ : Convex ℝ (Ω : Set E)) (k : ℕ) :
    ∃ T : Wkp volume Ω ∞ (k + 1) →L[ℝ] HolderSpace 1 (closure (Ω : Set E)) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = value (k + 1) u x :=
  ⟨(W1p.lipschitzRepresentativeL hΩ).comp (firstOrderL k), fun u ↦ by
    have h := W1p.ae_lipschitzRepresentativeL_eq (μ := volume) hΩ (firstOrder k u)
    rw [value_firstOrder] at h
    rwa [ContinuousLinearMap.comp_apply, firstOrderL_apply]⟩

/-- *The Sobolev embedding $`W^{j+1,\infty} \subseteq C^{j,1}` on convex domains.* Let {lean}`Ω` be
a convex open set. There is a constant $`K` such that every $`u \in W^{j+1,\infty}(\Omega)` agrees
almost everywhere on {lean}`Ω` with a function $`g` that is $`C^j` on {lean}`Ω`, whose derivatives
of order $`i \le j` are bounded by $`K \|u\|` and Lipschitz with constant $`K \|u\|` on {lean}`Ω`.
-/
theorem exists_contDiffOn_lipschitzOnWith_iteratedFDeriv_of_convex {Ω : Opens E}
    (hΩ : Convex ℝ (Ω : Set E)) (j : ℕ) :
    ∃ K : ℝ≥0, ∀ u : Wkp volume Ω ∞ (j + 1), ∃ g : E → ℝ, ContDiffOn ℝ j g Ω ∧
      (value (j + 1) u : E → ℝ) =ᵐ[volume.restrict Ω] g ∧ ∀ i ≤ j,
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ i g x‖ ≤ K * ‖u‖) ∧
          LipschitzOnWith (K * ‖u‖₊) (iteratedFDeriv ℝ i g) Ω := by
  obtain ⟨K, hK⟩ := exists_contDiffOn_holderOnWith_iteratedFDeriv_of_forall_holderSpaceL
    one_pos (forall_holderSpaceL_one hΩ) j
  refine ⟨K, fun u ↦ ?_⟩
  obtain ⟨g, hg, hug, hbd⟩ := hK u
  exact ⟨g, hg, hug, fun i hi ↦ ⟨(hbd i hi).1, holderOnWith_one.1 (hbd i hi).2⟩⟩

/-- *The Sobolev embedding $`W^{j+1,\infty}(E) \to C_b^{j,1}(E)`.* On the whole space, every
$`u \in W^{j+1,\infty}(E)` has a representative that is $`C^j` with bounded derivatives through
order {lean}`j` and a Lipschitz {lean}`j`-th derivative. It depends linearly and boundedly on $`u`,
and is the only element of $`C_b^{j,1}(E)` agreeing almost everywhere with $`u`
({forward}`TauCeti.Wkp.toCkHolderSpaceOne_eq_iff`). -/
def toCkHolderSpaceOne (j : ℕ) : Wkp volume (⊤ : Opens E) ∞ (j + 1) →L[ℝ] CkHolderSpace j 1 E ℝ :=
  toCkHolderSpaceL one_pos (forall_holderSpaceL_one convex_univ) j

/-- The embedding $`W^{j+1,\infty}(E) \to C_b^{j,1}(E)` gives a representative of {lean}`u`. -/
theorem value_ae_eq_toCkHolderSpaceOne (j : ℕ) (u : Wkp volume (⊤ : Opens E) ∞ (j + 1)) :
    (value (j + 1) u : E → ℝ) =ᵐ[volume] toCkHolderSpaceOne j u :=
  value_ae_eq_toCkHolderSpaceL _ _ j u

/-- {lean}`toCkHolderSpaceOne j u` is the only element of $`C_b^{j,1}(E)` representing {lean}`u`. -/
theorem toCkHolderSpaceOne_eq_iff (j : ℕ) {u : Wkp volume (⊤ : Opens E) ∞ (j + 1)}
    {f : CkHolderSpace j 1 E ℝ} :
    toCkHolderSpaceOne j u = f ↔ (value (j + 1) u : E → ℝ) =ᵐ[volume] f :=
  toCkHolderSpaceL_eq_iff _ _ j

end Wkp

end TauCeti
