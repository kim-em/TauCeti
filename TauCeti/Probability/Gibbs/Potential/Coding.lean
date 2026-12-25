/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Gibbs.Potential.SingleSite
import TauCeti.Data.Finset.Update
import TauCeti.MeasureTheory.Measure.PiWithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# The coding lemma for Gibbs distributions

Let $`\Phi` be a nearest-neighbour potential ({name}`TauCeti.Potential.IsNearestNeighbour`) for a
graph $`G` on the sites, with an a priori measure $`\rho` on the spin space, and let $`\Lambda` be a
finite independent set of $`G` (a _coding set_). Given the configuration $`\omega` outside
$`\Lambda`, the spins in $`\Lambda` are independent under the Gibbs distribution
$`\gamma_{\Lambda}(\cdot | \omega)`, each with its single-site law
{name}`TauCeti.Potential.singleSiteLaw`: the Gibbs distribution in $`\Lambda` is the image of the
product of the single-site laws under $`\zeta \mapsto \zeta \omega_{\Lambda^c}`.

The reason is that a set with nonzero energy is a clique of $`G` and meets $`\Lambda` in at most one
site, so
$`H_{\Lambda}(\zeta \omega_{\Lambda^c}) = \sum_{i \in \Lambda} H_{\{i\}}(\zeta_i \omega_{-i})`
({name}`TauCeti.Potential.IsNearestNeighbour.hamiltonian_updateFinset_eq_sum`). The Boltzmann weight
factorises over the sites of $`\Lambda`, hence so does the partition function, and the density of
$`\gamma_{\Lambda}(\cdot | \omega)` with respect to $`\rho^{\Lambda}` is the product of the
single-site densities.

This is the factorisation that the coding estimator of Besag rests on: on a coding set the
conditional likelihood of the spins given the rest of the configuration is the product of the
single-site conditional likelihoods.

## Main statements

* {forward}`TauCeti.Potential.partitionFunctionWith_eq_prod_of_isIndepSet`:
  $`Z_{\Lambda}(\omega) = \prod_{i \in \Lambda} Z_{\{i\}}(\omega)`.
* {forward}`TauCeti.Potential.gibbsDistributionWith_eq_map_pi_of_isIndepSet`: the coding lemma,
  $`\gamma_{\Lambda}(\cdot | \omega)` is the image of $`\prod_{i \in \Lambda} \pi_i(\cdot | \omega)`
  under $`\zeta \mapsto \zeta \omega_{\Lambda^c}`.
* {forward}`TauCeti.Potential.map_restrict_gibbsDistributionWith_of_isIndepSet`: the joint law of
  the spins in $`\Lambda` under $`\gamma_{\Lambda}(\cdot | \omega)` is the product of the
  single-site laws.
* {forward}`TauCeti.Potential.iIndepFun_gibbsDistributionWith_of_isIndepSet` and
  {forward}`TauCeti.Potential.map_eval_gibbsDistributionWith_of_isIndepSet`: the spins in $`\Lambda`
  are independent under $`\gamma_{\Lambda}(\cdot | \omega)`, and the spin at $`i \in \Lambda` has
  the single-site law at $`i`.
* {forward}`TauCeti.Potential.gibbsKernelWith_eq_map_pi_of_isIndepSet`: the coding lemma for the
  kernels of the Gibbsian specification on the full shift.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1, p. 211.
* C. Gaetan and X. Guyon, _Spatial Statistics and Modeling_, Springer (2010), §5.4.3, p. 194.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] {Φ : Potential I E}
  {ρ : Measure E} {G : SimpleGraph I} {Λ : Finset I}

/-- On an independent set, the Boltzmann weight $`\exp (-H_{\Lambda}(\zeta \omega_{\Lambda^c}))` of
an admissible nearest-neighbour potential is the product over $`i \in \Lambda` of the single-site
weights $`\exp (-H_{\{i\}}(\zeta_i \omega_{-i}))`. -/
private theorem ofReal_exp_neg_hamiltonian_updateFinset_eq_prod (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) (ζ : Λ → E) :
    ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ))) =
      ∏ i : Λ, ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i.val} (update ω i (ζ i)))) := by
  rw [hnn.hamiltonian_updateFinset_eq_sum hΛ fun i _ ↦ hΦ.summable {i} _, ← Finset.sum_neg_distrib,
    Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]

variable [Countable I] (ρ) [SigmaFinite ρ]

/-- *The partition function of an independent set factorises.* For an admissible
nearest-neighbour potential and an independent set {lean}`Λ` of the graph,
$`Z_{\Lambda}(\omega) = \prod_{i \in \Lambda} Z_{\{i\}}(\omega)`. -/
theorem partitionFunctionWith_eq_prod_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    Φ.partitionFunctionWith ρ Λ ω = ∏ i ∈ Λ, Φ.partitionFunctionWith ρ {i} ω := by
  rw [partitionFunctionWith_def, ← Finset.prod_coe_sort Λ]
  simp_rw [ofReal_exp_neg_hamiltonian_updateFinset_eq_prod hΦ hnn hΛ ω,
    partitionFunctionWith_singleton]
  exact lintegral_fintype_prod_eq_prod _ fun i : Λ ↦
    (hΦ.measurable_ofReal_exp_neg_hamiltonian {i.val}).comp (measurable_update ω)

variable [NeZero ρ]

/-- *The coding lemma.* For an admissible nearest-neighbour potential and a finite independent set
{lean}`Λ` of the graph, the Gibbs distribution $`\gamma_{\Lambda}(\cdot | \omega)` is the image of
the product of the single-site laws $`\pi_i(\cdot | \omega)`, $`i \in \Lambda`, under
$`\zeta \mapsto \zeta \omega_{\Lambda^c}`: given the configuration off {lean}`Λ`, the spins in
{lean}`Λ` are independent with their single-site laws. -/
theorem gibbsDistributionWith_eq_map_pi_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    Φ.gibbsDistributionWith ρ Λ ω =
      (Measure.pi fun i : Λ ↦ Φ.singleSiteLaw ρ i ω).map (updateFinset ω Λ) := by
  set Z : I → ℝ≥0∞ := fun i ↦ Φ.partitionFunctionWith ρ {i} ω
  set w : I → E → ℝ≥0∞ := fun i y ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i} (update ω i y)))
  have hZ₀ (i : I) : Z i ≠ 0 := hΦ.partitionFunctionWith_ne_zero {i} ω
  have hZ (i : I) : Z i ≠ ∞ := hΦ.partitionFunctionWith_ne_top {i} ω
  -- each single-site law is `ρ` with the density `Z_{{i}}(ω)⁻¹ w_i`
  have hlaw (i : I) : Φ.singleSiteLaw ρ i ω = ρ.withDensity ((Z i)⁻¹ • w i) := by
    rw [singleSiteLaw_eq_smul, withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (hZ₀ i))]
  have : ∀ i : Λ, SigmaFinite (ρ.withDensity ((Z i)⁻¹ • w i)) := fun i ↦ by
    rw [← hlaw]
    have := Φ.isProbabilityMeasure_singleSiteLaw ρ (hZ₀ i) (hZ i)
    infer_instance
  have hw (i : I) : Measurable (w i) :=
    (hΦ.measurable_ofReal_exp_neg_hamiltonian {i}).comp (measurable_update ω)
  rw [funext fun i : Λ ↦ hlaw i,
    pi_withDensity (f := fun i : Λ ↦ (Z i)⁻¹ • w i) _ fun i ↦ (hw i).const_smul _,
    gibbsDistributionWith_def,
    ← Measure.map_smul _ (measurable_updateFinset (X := fun _ : I ↦ E)).aemeasurable,
    ← withDensity_smul' _ _
      (ENNReal.inv_ne_top.2 (hΦ.partitionFunctionWith_ne_zero Λ ω))]
  -- the two densities agree: both are the Boltzmann weight over `∏_{i ∈ Λ} Z_{{i}}(ω)`
  congr 2
  funext ζ
  rw [Pi.smul_apply, smul_eq_mul, partitionFunctionWith_eq_prod_of_isIndepSet ρ hΦ hnn hΛ,
    ← Finset.prod_coe_sort Λ,
    ENNReal.prod_inv_distrib (f := fun i : Λ ↦ Z i) fun i _ j _ _ ↦ Or.inl (hZ₀ i),
    ofReal_exp_neg_hamiltonian_updateFinset_eq_prod hΦ hnn hΛ, ← Finset.prod_mul_distrib]
  simp only [Pi.smul_apply, smul_eq_mul, w]

/-- *The joint law of the spins in a coding set.* For an admissible nearest-neighbour potential
and a finite independent set {lean}`Λ` of the graph, the spins in {lean}`Λ` have the product of the
single-site laws as their joint law under $`\gamma_{\Lambda}(\cdot | \omega)`. -/
theorem map_restrict_gibbsDistributionWith_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    (Φ.gibbsDistributionWith ρ Λ ω).map (Finset.restrict Λ) =
      Measure.pi fun i : Λ ↦ Φ.singleSiteLaw ρ i ω := by
  rw [gibbsDistributionWith_eq_map_pi_of_isIndepSet ρ hΦ hnn hΛ,
    Measure.map_map (Finset.measurable_restrict (X := fun _ : I ↦ E) Λ)
      (measurable_updateFinset (X := fun _ : I ↦ E)),
    show Λ.restrict ∘ updateFinset ω Λ = id from funext fun ζ ↦ restrict_updateFinset ω ζ,
    Measure.map_id]

/-- *The single-site marginal on a coding set.* For an admissible nearest-neighbour potential, a
finite independent set {lean}`Λ` of the graph and $`i \in \Lambda`, the spin at {lean}`i` has the
single-site law at {lean}`i` under $`\gamma_{\Lambda}(\cdot | \omega)`. -/
theorem map_eval_gibbsDistributionWith_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) {i : I}
    (hi : i ∈ Λ) :
    (Φ.gibbsDistributionWith ρ Λ ω).map (fun x ↦ x i) = Φ.singleSiteLaw ρ i ω := by
  have (j : Λ) : IsProbabilityMeasure (Φ.singleSiteLaw ρ j ω) :=
    Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero _ _)
      (hΦ.partitionFunctionWith_ne_top _ _)
  rw [gibbsDistributionWith_eq_map_pi_of_isIndepSet ρ hΦ hnn hΛ,
    Measure.map_map (measurable_pi_apply i) (measurable_updateFinset (X := fun _ : I ↦ E)),
    show (fun x : I → E ↦ x i) ∘ updateFinset ω Λ = fun ζ : Λ → E ↦ ζ ⟨i, hi⟩ from
      funext fun ζ ↦ updateFinset_apply_of_mem hi,
    (measurePreserving_eval (fun j : Λ ↦ Φ.singleSiteLaw ρ j ω) ⟨i, hi⟩).map_eq]

/-- *Conditional independence on a coding set.* For an admissible nearest-neighbour potential and a
finite independent set {lean}`Λ` of the graph, the spins at the sites of {lean}`Λ` are independent
under $`\gamma_{\Lambda}(\cdot | \omega)`. -/
theorem iIndepFun_gibbsDistributionWith_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    iIndepFun (fun (i : Λ) (x : I → E) ↦ x i) (Φ.gibbsDistributionWith ρ Λ ω) := by
  have := isProbabilityMeasure_gibbsDistributionWith ρ hΦ Λ ω
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_pi_apply _).aemeasurable]
  simp_rw [map_eval_gibbsDistributionWith_of_isIndepSet ρ hΦ hnn hΛ ω (Subtype.prop _)]
  exact map_restrict_gibbsDistributionWith_of_isIndepSet ρ hΦ hnn hΛ ω

variable (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- *The coding lemma on the full shift.* For an admissible nearest-neighbour potential and a finite
independent set {lean}`Λ` of the graph, the kernel $`\gamma_{\Lambda}(\cdot | \omega)` of the
Gibbsian specification is the image of the product of the single-site laws $`\pi_i(\cdot | \omega)`,
$`i \in \Lambda`, under $`\zeta \mapsto \zeta \omega_{\Lambda^c}`. -/
theorem gibbsKernelWith_eq_map_pi_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : (⊤ : Subshift Γ I E)) :
    gibbsKernelWith Γ hΦ Λ ω =
      (Measure.pi fun i : Λ ↦ Φ.singleSiteLaw ρ i ω.val).map
        fun ζ ↦ (⟨updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ : (⊤ : Subshift Γ I E)) := by
  have hmk : Measurable fun ζ : Λ → E ↦
      (⟨updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ : (⊤ : Subshift Γ I E)) :=
    measurable_updateFinset.subtype_mk
  ext C hC
  have hC' : MeasurableSet (Subtype.val '' C) :=
    (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).measurableSet_image.2 hC
  rw [gibbsKernelWith_apply, gibbsDistributionWith_eq_map_pi_of_isIndepSet ρ hΦ hnn hΛ,
    Measure.map_apply measurable_updateFinset hC', Measure.map_apply hmk hC]
  congr 1
  ext ζ
  simp

end TauCeti.Potential
