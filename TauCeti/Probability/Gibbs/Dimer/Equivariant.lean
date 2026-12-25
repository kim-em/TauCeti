/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Specification
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of the dimer specification

Let $`G` be a locally finite graph with countably many edges and $`\Gamma` a group acting on its
edges through graph automorphisms, so that $`\Gamma` acts on the subshift $`\mathfrak{X}(G)` of
dimer configurations by $`(g \cdot \omega)(e) = \omega(g^{-1} \cdot e)`. Write $`\sigma_g \omega`
for this action on all configurations.

Moving a configuration by $`g` moves its completion set: $`\sigma_g` maps $`\Omega_F(\omega)`
bijectively onto $`\Omega_{g \cdot F}(\sigma_g \omega)`
({name}`SimpleGraph.dimerCompletionSet_smul`, with the sum form
{name}`SimpleGraph.sum_dimerCompletionSet_smul`). When the weight is invariant under $`g`,
$`w (g \cdot e) = w e`, the weight of $`\sigma_g \omega` on $`g \cdot F` is the weight of $`\omega`
on $`F` ({forward}`SimpleGraph.dimerWeight_smul`), so the partition functions agree
({forward}`SimpleGraph.dimerPartitionFunction_smul`) and $`\sigma_g` carries the Boltzmann law
$`\gamma^w_F(\cdot | \omega)` to $`\gamma^w_{g \cdot F}(\cdot | \sigma_g \omega)`
({forward}`SimpleGraph.map_dimerBoltzmann_smul`). On $`\mathfrak{X}(G)` this says that the dimer
specification of a $`\Gamma`-invariant weight is equivariant
({forward}`SimpleGraph.isEquivariant_dimerSpecification`), so by
{name}`TauCeti.Specification.map_smul_mem_gibbsMeasures` the group $`\Gamma` acts on its Gibbs
probability measures.

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge University Press (2021),
  Definition 13.4.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ G.edgeSet]

/-- *Invariance of the weight.* For a weight invariant under {lean}`g`, the weight on $`g \cdot F`
of the moved configuration $`e \mapsto \omega (g^{-1} \cdot e)` is the weight of {lean}`ω` on
{lean}`F`. -/
theorem dimerWeight_smul [DecidableEq G.edgeSet] {w : G.edgeSet → ℝ} (g : Γ)
    (hw : ∀ e, w (g • e) = w e) (F : Finset G.edgeSet) (ω : G.edgeSet → Bool) :
    G.dimerWeight w (g • F) (fun e => ω (g⁻¹ • e)) = G.dimerWeight w F ω := by
  simp only [dimerWeight_def, Finset.prod_filter, Finset.smul_finset_def]
  rw [Finset.prod_image fun _ _ _ _ h => smul_left_cancel g h]
  simp only [inv_smul_smul, hw]

/-- For a weight invariant under {lean}`g`, the partition function of $`g \cdot F` at the moved
configuration is the partition function of {lean}`F`. -/
theorem dimerPartitionFunction_smul [DecidableEq G.edgeSet]
    (hΓ : ∀ g : Γ, ∃ φ : G ≃g G, ∀ e, g • e = φ.mapEdgeSet e) {w : G.edgeSet → ℝ} (g : Γ)
    (hw : ∀ e, w (g • e) = w e) (F : Finset G.edgeSet) (ω : G.edgeSet → Bool) :
    G.dimerPartitionFunction w (g • F) (fun e => ω (g⁻¹ • e)) =
      G.dimerPartitionFunction w F ω := by
  rw [dimerPartitionFunction_def, sum_dimerCompletionSet_smul hΓ]
  simp only [dimerWeight_smul g hw, dimerPartitionFunction_def]

/-- *Equivariance of the Boltzmann laws.* For a weight invariant under {lean}`g`, moving
configurations by {lean}`g` carries $`\gamma^w_F(\cdot | \omega)` to
$`\gamma^w_{g \cdot F}(\cdot | \sigma_g \omega)`, where
$`\sigma_g \omega = (e \mapsto \omega (g^{-1} \cdot e))`. -/
theorem map_dimerBoltzmann_smul [DecidableEq G.edgeSet]
    (hΓ : ∀ g : Γ, ∃ φ : G ≃g G, ∀ e, g • e = φ.mapEdgeSet e) {w : G.edgeSet → ℝ} (g : Γ)
    (hw : ∀ e, w (g • e) = w e) (F : Finset G.edgeSet) (ω : G.edgeSet → Bool) :
    (G.dimerBoltzmann w F ω).map (fun ω' e => ω' (g⁻¹ • e)) =
      G.dimerBoltzmann w (g • F) fun e => ω (g⁻¹ • e) := by
  have hm : Measurable fun (ω' : G.edgeSet → Bool) e => ω' (g⁻¹ • e) :=
    Measurable.of_eval fun e => measurable_pi_apply _
  ext s hs
  rw [Measure.map_apply hm hs, dimerBoltzmann_apply w F ω (hm hs), dimerBoltzmann_apply w _ _ hs,
    sum_dimerCompletionSet_smul hΓ, dimerPartitionFunction_smul hΓ g hw]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [dimerWeight_smul g hw]
  exact indicator_comp_right (g := fun _ => _) _

variable [G.LocallyFinite] [Countable G.edgeSet]

variable (Γ) in
/-- *The dimer specification of an invariant weight is equivariant*: moving the boundary condition
by {lean}`g` moves the resampled law,
$`\gamma^w_{g \cdot F}(g \cdot C | g \cdot \omega) = \gamma^w_F(C | \omega)`. -/
theorem isEquivariant_dimerSpecification [DecidableEq G.edgeSet]
    (hΓ : ∀ g : Γ, ∃ φ : G ≃g G, ∀ e, g • e = φ.mapEdgeSet e) {w : G.edgeSet → ℝ}
    (hw₀ : ∀ e, 0 < w e) (hw : ∀ (g : Γ) e, w (g • e) = w e) :
    (dimerSpecification Γ hΓ hw₀).IsEquivariant := by
  refine TauCeti.Specification.isEquivariant_iff.2 fun g F ω => ?_
  simp only [dimerSpecification_kernel]
  have hemb : MeasurableEmbedding (Subtype.val : G.dimerSubshift Γ hΓ → _) :=
    .subtypeVal (G.dimerSubshift Γ hΓ).measurableSet_coe
  have hcomp : Subtype.val ∘ (g • · : G.dimerSubshift Γ hΓ → G.dimerSubshift Γ hΓ) =
      (fun ω' e => ω' (g⁻¹ • e)) ∘ Subtype.val :=
    funext fun ω' => TauCeti.Subshift.coe_smul g ω'
  -- both sides are determined by their push-forwards along the inclusion of `𝔛(G)`
  have key : ((dimerKernel Γ hΓ w F ω).map (g • ·)).map Subtype.val =
      (dimerKernel Γ hΓ w (g • F) (g • ω)).map Subtype.val := by
    rw [Measure.map_map hemb.measurable (measurable_const_smul g), hcomp,
      ← Measure.map_map (Measurable.of_eval fun e => measurable_pi_apply _) hemb.measurable,
      map_val_dimerKernel, map_val_dimerKernel, map_dimerBoltzmann_smul hΓ g (hw g),
      TauCeti.Subshift.coe_smul]
  exact hemb.map_injective key

end SimpleGraph
