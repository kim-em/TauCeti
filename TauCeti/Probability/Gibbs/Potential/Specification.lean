/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Update
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.Gibbs.Existence
public import TauCeti.Probability.Gibbs.Potential
import TauCeti.Topology.Constructions.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gibbsian specification of a potential

Let $`\Phi` be a potential on the configurations $`I \to S` over a finite spin space $`S`
({name}`TauCeti.Potential`), with Hamiltonians
$`H_{\Lambda} = \sum_{B \cap \Lambda \ne \emptyset} \Phi_B`. For a finite volume $`\Lambda` and a
boundary condition $`\omega`, the _completions_ of $`\omega` in $`\Lambda` are the configurations
equal to $`\omega` off $`\Lambda`, a finite set ({name}`Finset.finite_setOf_forall_notMem_eq`). The
*finite-volume Gibbs distribution* $`\gamma_{\Lambda}(\cdot | \omega)`
({forward}`TauCeti.Potential.gibbsDistribution`) gives each completion $`x` the Boltzmann weight
$`\exp (-H_{\Lambda}(x)) / Z_{\Lambda}(\omega)`, where the partition function
$`Z_{\Lambda}(\omega) = \sum_x \exp (-H_{\Lambda}(x))`
({forward}`TauCeti.Potential.partitionFunction`) runs over the completions. It is the finite
Boltzmann measure ({name}`TauCeti.finiteBoltzmannMeasure`) of the completion set for the weight
$`\exp (-H_{\Lambda})`, and a probability measure; as a sum over the spins $`\zeta : \Lambda \to S`
placed in $`\Lambda`, it is
$`\sum_{\zeta} \exp(-H_{\Lambda}(\zeta \omega_{\Lambda^c})) / Z_{\Lambda}(\omega) \cdot \delta_{\zeta \omega_{\Lambda^c}}`,
with $`\zeta \omega_{\Lambda^c}` the configuration
$`\operatorname{updateFinset}(\omega, \Lambda, \zeta)`
({forward}`TauCeti.Potential.gibbsDistribution_apply_eq_sum_updateFinset`).

For an absolutely summable potential these laws form a quasilocal specification on the full shift
({forward}`TauCeti.Potential.gibbsSpecification`,
{forward}`TauCeti.Potential.isQuasilocal_gibbsSpecification`):

* the mass $`\gamma_{\Lambda}(A | \omega)` of a measurable set is measurable in $`\omega` for the
  exterior σ-algebra of $`\Lambda`, because the Hamiltonian is measurable and
  $`\omega \mapsto \zeta \omega_{\Lambda^c}` only reads $`\omega` off $`\Lambda`
  ({forward}`TauCeti.Potential.measurable_gibbsDistribution_apply`);
* each kernel is proper, since every completion of $`\omega` agrees with $`\omega` off $`\Lambda`;
* the family is consistent, $`\gamma_{\Lambda} \circ \gamma_{\Delta} = \gamma_{\Delta}` for
  $`\Lambda \subseteq \Delta`
  ({forward}`TauCeti.Potential.lintegral_gibbsDistribution_gibbsDistribution`): the difference
  $`H_{\Delta} - H_{\Lambda}` does not depend on the spins in $`\Lambda`
  ({name}`TauCeti.Potential.dependsOn_hamiltonian_sub_hamiltonian`), so resampling $`\Lambda` inside
  a configuration drawn from $`\gamma_{\Delta}(\cdot | \omega)` reweights by $`\exp (-H_{\Lambda})`
  only, and the weights of the completions in $`\Lambda` sum to the partition function;
* the mass of a cylinder event is continuous in $`\omega`, because the Hamiltonian is continuous
  ({name}`TauCeti.Potential.IsAbsSummable.continuous_hamiltonian`) and a cylinder event is clopen.

The Gibbs measures of {forward}`TauCeti.Potential.gibbsSpecification` are thus the measures $`\mu`
with $`\int \gamma_{\Lambda}(A | \omega) \, d\mu(\omega) = \mu(A)` for every finite $`\Lambda` and
measurable $`A` ({forward}`TauCeti.Potential.isGibbs_gibbsSpecification_iff`). By quasilocality and
compactness, a Gibbs probability measure exists
({forward}`TauCeti.Potential.exists_isGibbs_gibbsSpecification`).

## References

* S. Friedli and Y. Velenik, _Statistical Mechanics of Lattice Systems_, Cambridge University
  Press, 2017, (6.30)–(6.31), p. 278, Lemma 6.15, p. 278, and Lemma 6.28, p. 285.
* H.-O. Georgii, _Gibbs Measures and Phase Transitions_, 2nd ed., de Gruyter (2011),
  (2.9)–(2.11) and Proposition (2.20).

## Related work

M. Cipollina's GibbsMeasure ([github.com/or4nge19/GibbsMeasure][GibbsMeasure], a fork of the
GibbsMeasure project of Yaël Dillies and Matteo Cipollina,
[github.com/YaelDillies/gibbs-measure][gibbsmeasure]) builds the Gibbsian specification of an
absolutely summable potential (in
[GibbsMeasure/Potential/QuasilocalSpecification.lean](https://github.com/or4nge19/GibbsMeasure/blob/main/GibbsMeasure/Potential/QuasilocalSpecification.lean))
and proves it quasilocal. There the spin space carries an a priori probability measure and the
specification lives on the full product space. Here the spin space is finite with counting reference
measure, the finite-volume laws are Tau Ceti's finite Boltzmann measures, and the specification
lives on the full shift as a subshift. No code from that project is used.

[GibbsMeasure]: https://github.com/or4nge19/GibbsMeasure
[gibbsmeasure]: https://github.com/YaelDillies/gibbs-measure
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal

namespace TauCeti.Potential

variable {I S : Type*} (Φ : Potential I S)

/-! ### Completions, the partition function and the Gibbs distribution -/

section Finite

variable [Finite S]

/-- The partition function $`Z_{\Lambda}(\omega) = \sum \exp(-H_{\Lambda}(x))` in the finite volume
{lean}`Λ` with boundary condition {lean}`ω`: the sum runs over the configurations $`x` equal to
{lean}`ω` off {lean}`Λ`. -/
def partitionFunction (Λ : Finset I) (ω : I → S) : ℝ :=
  ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset, Real.exp (-Φ.hamiltonian Λ x)

theorem partitionFunction_def (Λ : Finset I) (ω : I → S) :
    Φ.partitionFunction Λ ω =
      ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset, Real.exp (-Φ.hamiltonian Λ x) :=
  (rfl)

/-- The partition function as a sum over the spins $`\zeta : \Lambda \to S` placed in {lean}`Λ`. -/
theorem partitionFunction_eq_sum_updateFinset [Fintype S] [DecidableEq I] (Λ : Finset I)
    (ω : I → S) :
    Φ.partitionFunction Λ ω = ∑ ζ : Λ → S, Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) :=
  Λ.sum_toFinset_setOf_forall_notMem_eq ω _

/-- The partition function in {lean}`Λ` depends on the boundary condition only off {lean}`Λ`. -/
theorem partitionFunction_congr {Λ : Finset I} {ω η : I → S} (h : ∀ i ∉ Λ, ω i = η i) :
    Φ.partitionFunction Λ ω = Φ.partitionFunction Λ η := by
  simp only [partitionFunction_def, Finset.setOf_forall_notMem_eq_congr h]

theorem partitionFunction_pos (Λ : Finset I) (ω : I → S) : 0 < Φ.partitionFunction Λ ω :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨ω, by simp⟩

variable [MeasurableSpace S]

/-- *The finite-volume Gibbs distribution* $`\gamma_{\Lambda}(\cdot | \omega)` of a potential: the
measure on the configurations $`x` equal to {lean}`ω` off {lean}`Λ` giving each of them the
Boltzmann weight $`\exp (-H_{\Lambda}(x)) / Z_{\Lambda}(\omega)`. It is the finite Boltzmann measure
of these configurations for the weight $`\exp (-H_{\Lambda})`. -/
def gibbsDistribution (Λ : Finset I) (ω : I → S) : Measure (I → S) :=
  finiteBoltzmannMeasure (Λ.finite_setOf_forall_notMem_eq ω) fun x ↦
    Real.exp (-Φ.hamiltonian Λ x)

theorem gibbsDistribution_def (Λ : Finset I) (ω : I → S) :
    Φ.gibbsDistribution Λ ω = finiteBoltzmannMeasure (Λ.finite_setOf_forall_notMem_eq ω)
      fun x ↦ Real.exp (-Φ.hamiltonian Λ x) :=
  (rfl)

/-- $`\gamma_{\Lambda}(\cdot | \omega)` is the sum, over the configurations $`x` equal to {lean}`ω`
off {lean}`Λ`, of the Dirac measures at $`x` with masses
$`\exp (-H_{\Lambda}(x)) / Z_{\Lambda}(\omega)`. -/
theorem gibbsDistribution_eq_sum (Λ : Finset I) (ω : I → S) :
    Φ.gibbsDistribution Λ ω = ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω) •
        Measure.dirac x := by
  rw [gibbsDistribution_def, finiteBoltzmannMeasure_def, partitionFunction_def]

instance isProbabilityMeasure_gibbsDistribution (Λ : Finset I) (ω : I → S) :
    IsProbabilityMeasure (Φ.gibbsDistribution Λ ω) :=
  isProbabilityMeasure_finiteBoltzmannMeasure _ (fun _ _ ↦ (Real.exp_pos _).le)
    (Φ.partitionFunction_pos Λ ω)

/-- The Gibbs distribution in {lean}`Λ` depends on the boundary condition only off {lean}`Λ`. -/
theorem gibbsDistribution_congr {Λ : Finset I} {ω η : I → S} (h : ∀ i ∉ Λ, ω i = η i) :
    Φ.gibbsDistribution Λ ω = Φ.gibbsDistribution Λ η := by
  simp only [gibbsDistribution_def, Finset.setOf_forall_notMem_eq_congr h]

/-- The mass of a measurable event under the finite-volume Gibbs distribution, as a sum
indexed by the spins placed in the volume. This formula allows arbitrary site types. -/
theorem gibbsDistribution_apply_eq_sum_updateFinset_of_measurableSet
    [Fintype S] [DecidableEq I] (Λ : Finset I) (ω : I → S) (A : Set (I → S))
    (hA : MeasurableSet A) :
    Φ.gibbsDistribution Λ ω A = ∑ ζ : Λ → S, A.indicator (fun x ↦ ENNReal.ofReal
      (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x)) (updateFinset ω Λ ζ) := by
  rw [gibbsDistribution_def, finiteBoltzmannMeasure_apply' _ _ hA, ← partitionFunction_def,
    Finset.sum_toFinset_setOf_forall_notMem_eq]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  by_cases hA : updateFinset ω Λ ζ ∈ A
  · simp only [Set.indicator_of_mem hA, Φ.partitionFunction_congr (ω := updateFinset ω Λ ζ)
      (η := ω) fun _ hi ↦ updateFinset_apply_of_notMem hi]
  · simp only [Set.indicator_of_notMem hA]

/-- *The single-site Gibbs law on the full configuration space.* The probability of a
measurable spin event {lean}`A` at {lean}`i` is its normalized Boltzmann weight. -/
theorem gibbsDistribution_singleton_apply_setOf_mem [Fintype S] [DecidableEq I]
    (i : I) (ω : I → S) (A : Finset S) (hA : MeasurableSet (A : Set S)) :
    Φ.gibbsDistribution {i} ω {x | x i ∈ A} = ENNReal.ofReal
      ((∑ s ∈ A, Real.exp (-Φ.hamiltonian {i} (update ω i s))) /
        ∑ s, Real.exp (-Φ.hamiltonian {i} (update ω i s))) := by
  classical
  let e := Equiv.funUnique ({i} : Finset I) S
  have he (ζ : ({i} : Finset I) → S) : e ζ = ζ ⟨i, Finset.mem_singleton_self i⟩ := by
    rw [Equiv.funUnique_apply]
    exact congrArg ζ (Subsingleton.elim _ _)
  have hu (ζ : ({i} : Finset I) → S) : updateFinset ω {i} ζ = update ω i (e ζ) := by
    rw [updateFinset_singleton, he]
  have hm (ζ : ({i} : Finset I) → S) : updateFinset ω {i} ζ ∈ {x | x i ∈ A} ↔ e ζ ∈ A := by
    simp [hu]
  have hZ : Φ.partitionFunction {i} ω = ∑ s, Real.exp (-Φ.hamiltonian {i} (update ω i s)) := by
    rw [partitionFunction_eq_sum_updateFinset]
    exact Fintype.sum_equiv e _ _ fun ζ ↦ by rw [hu]
  have hAm : MeasurableSet {x : I → S | x i ∈ A} :=
    hA.preimage (measurable_pi_apply i)
  rw [Φ.gibbsDistribution_apply_eq_sum_updateFinset_of_measurableSet {i} ω _ hAm,
    Finset.sum_div,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)),
    ← Finset.sum_indicator_subset _ (Finset.subset_univ A)]
  refine Fintype.sum_equiv e _ _ fun ζ ↦ ?_
  have hden := Φ.partitionFunction_congr (ω := updateFinset ω {i} ζ)
    (η := ω) fun _ hi ↦ updateFinset_apply_of_notMem hi
  by_cases hs : e ζ ∈ A
  · rw [Set.indicator_of_mem ((hm ζ).2 hs), Set.indicator_of_mem hs, hden, hZ, hu]
  · rw [Set.indicator_of_notMem (mt (hm ζ).1 hs), Set.indicator_of_notMem hs]

variable [Countable I] [MeasurableSingletonClass S]

/-- The Gibbs distribution in {lean}`Λ` with boundary condition {lean}`ω` is carried by the
configurations equal to {lean}`ω` off {lean}`Λ`. -/
theorem gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero (Λ : Finset I) (ω : I → S) :
    Φ.gibbsDistribution Λ ω {x | ∀ i ∉ Λ, x i = ω i}ᶜ = 0 :=
  finiteBoltzmannMeasure_compl_eq_zero _ _

/-- The mass of a set under $`\gamma_{\Lambda}(\cdot | \omega)` is the sum of the Boltzmann weights
of the configurations in it that are equal to {lean}`ω` off {lean}`Λ`. -/
theorem gibbsDistribution_apply (Λ : Finset I) (ω : I → S) (A : Set (I → S)) :
    Φ.gibbsDistribution Λ ω A = ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
      A.indicator (fun x ↦ ENNReal.ofReal
        (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω)) x := by
  rw [gibbsDistribution_def, finiteBoltzmannMeasure_apply, partitionFunction_def]

/-- Integrating against $`\gamma_{\Lambda}(\cdot | \omega)` is the weighted sum of the values at the
configurations equal to {lean}`ω` off {lean}`Λ`. -/
theorem lintegral_gibbsDistribution (Λ : Finset I) (ω : I → S) (f : (I → S) → ℝ≥0∞) :
    ∫⁻ x, f x ∂Φ.gibbsDistribution Λ ω =
      ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω) * f x := by
  rw [gibbsDistribution_eq_sum, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- *The Gibbs distribution as a sum over the spins in {lean}`Λ`.* The mass of a set {lean}`A` under
$`\gamma_{\Lambda}(\cdot | \omega)` is the sum over $`\zeta : \Lambda \to S` of the Boltzmann weight
of $`\zeta \omega_{\Lambda^c}` if it lies in {lean}`A`, where
$`\zeta \omega_{\Lambda^c} = \operatorname{updateFinset}(\omega, \Lambda, \zeta)`. The weight is
written with $`Z_{\Lambda}(\zeta \omega_{\Lambda^c})`, which is $`Z_{\Lambda}(\omega)`, so that it
is a function of the configuration alone. -/
theorem gibbsDistribution_apply_eq_sum_updateFinset [Fintype S] [DecidableEq I] (Λ : Finset I)
    (ω : I → S) (A : Set (I → S)) :
    Φ.gibbsDistribution Λ ω A = ∑ ζ : Λ → S, A.indicator (fun x ↦ ENNReal.ofReal
      (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x)) (updateFinset ω Λ ζ) := by
  classical
  let C := {x : I → S | ∀ i ∉ Λ, x i = ω i}
  have hC : C.Finite := Λ.finite_setOf_forall_notMem_eq ω
  rw [← measure_inter_conull (Φ.gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero Λ ω),
    Φ.gibbsDistribution_apply_eq_sum_updateFinset_of_measurableSet Λ ω (A ∩ C)
      (hC.subset Set.inter_subset_right).measurableSet]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  have hζ : updateFinset ω Λ ζ ∈ C := fun _ hi ↦ updateFinset_apply_of_notMem hi
  by_cases ha : updateFinset ω Λ ζ ∈ A <;> simp [ha, hζ]

end Finite

/-! ### Consistency -/

section Consistency

variable [Finite S] {Φ}

/-- For $`\Lambda \subseteq \Delta`, the Boltzmann weight in {lean}`Δ` of a configuration {lean}`y`
equal to {lean}`x` off {lean}`Λ` is its weight in {lean}`Λ` times a factor depending only on
{lean}`x`: $`\exp (-H_{\Delta}) = \exp (-H_{\Lambda}) \exp (-(H_{\Delta} - H_{\Lambda}))`, and
$`H_{\Delta} - H_{\Lambda}` does not depend on the spins in {lean}`Λ`. -/
private theorem exp_neg_hamiltonian_eq_mul (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    {x y : I → S} (hxy : ∀ i ∉ Λ, y i = x i) :
    Real.exp (-Φ.hamiltonian Δ y) = Real.exp (-Φ.hamiltonian Λ y) *
      Real.exp (-(Φ.hamiltonian Δ x - Φ.hamiltonian Λ x)) := by
  have hdep := Φ.dependsOn_hamiltonian_sub_hamiltonian h fun ω ↦
    (hΦ.hasSum_hamiltonian Δ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) ω).summable
  have hyx : Φ.hamiltonian Δ y - Φ.hamiltonian Λ y = Φ.hamiltonian Δ x - Φ.hamiltonian Λ x :=
    hdep fun i hi ↦ hxy i hi
  rw [← hyx, ← Real.exp_add]
  ring_nf

/-- For $`\Lambda \subseteq \Delta` and a configuration {lean}`x` equal to {lean}`ω` off {lean}`Δ`,
resampling {lean}`Λ` inside $`\gamma_{\Delta}(\cdot | \omega)` gives back the Boltzmann weight of
{lean}`x`:
$`\sum_y \gamma_{\Delta}(\{y\} | \omega) \gamma_{\Lambda}(\{x\} | y) = \gamma_{\Delta}(\{x\} | \omega)`,
the sum running over the $`y` equal to {lean}`x` off {lean}`Λ`. -/
private theorem sum_ofReal_mul_ofReal_eq (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    (ω x : I → S) :
    ∑ y ∈ (Λ.finite_setOf_forall_notMem_eq x).toFinset,
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ y) / Φ.partitionFunction Δ ω) *
          ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ y) =
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ x) / Φ.partitionFunction Δ ω) := by
  set ZΔ := Φ.partitionFunction Δ ω
  set ZΛ := Φ.partitionFunction Λ x
  set K := Real.exp (-(Φ.hamiltonian Δ x - Φ.hamiltonian Λ x))
  set a := Real.exp (-Φ.hamiltonian Λ x)
  have hZΔ : 0 < ZΔ := Φ.partitionFunction_pos Δ ω
  have hZΛ : 0 < ZΛ := Φ.partitionFunction_pos Λ x
  have hc : 0 ≤ K / ZΔ * (a / ZΛ) :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hZΔ.le) (div_nonneg (Real.exp_pos _).le hZΛ.le)
  calc ∑ y ∈ (Λ.finite_setOf_forall_notMem_eq x).toFinset,
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ y) / ZΔ) *
          ENNReal.ofReal (a / Φ.partitionFunction Λ y)
      = ∑ y ∈ (Λ.finite_setOf_forall_notMem_eq x).toFinset,
          ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ y) * (K / ZΔ * (a / ZΛ))) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hy
        rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZΔ.le),
          Φ.partitionFunction_congr hy, exp_neg_hamiltonian_eq_mul hΦ h hy]
        congr 1
        ring
    _ = ENNReal.ofReal (ZΛ * (K / ZΔ * (a / ZΛ))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Real.exp_pos _).le hc,
          ← Finset.sum_mul, ← partitionFunction_def]
    _ = ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ x) / ZΔ) := by
        rw [exp_neg_hamiltonian_eq_mul hΦ h (x := x) (y := x) fun _ _ ↦ rfl]
        congr 1
        simp only [K, a]
        field_simp

variable [MeasurableSpace S] [Countable I] [MeasurableSingletonClass S]

/-- *Consistency of the Gibbs distributions.* For an absolutely summable potential and
$`\Lambda \subseteq \Delta`, resampling {lean}`Λ` from $`\gamma_{\Lambda}` inside a configuration
drawn from $`\gamma_{\Delta}(\cdot | \omega)` gives $`\gamma_{\Delta}(\cdot | \omega)` back:
$`\int \gamma_{\Lambda}(A | y) \, d\gamma_{\Delta}(y | \omega) = \gamma_{\Delta}(A | \omega)`. -/
theorem lintegral_gibbsDistribution_gibbsDistribution (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I}
    (h : Λ ⊆ Δ) (ω : I → S) (A : Set (I → S)) :
    ∫⁻ y, Φ.gibbsDistribution Λ y A ∂Φ.gibbsDistribution Δ ω = Φ.gibbsDistribution Δ ω A := by
  rw [lintegral_gibbsDistribution, gibbsDistribution_apply]
  simp_rw [gibbsDistribution_apply Φ Λ _ A, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := (Δ.finite_setOf_forall_notMem_eq ω).toFinset)
    (s' := fun x ↦ (Λ.finite_setOf_forall_notMem_eq x).toFinset) ?_]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hA : x ∈ A
    · simp only [indicator_of_mem hA]
      exact sum_ofReal_mul_ofReal_eq hΦ h ω x
    · simp [indicator_of_notMem hA]
  · intro y x
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun ⟨hy, hx⟩ ↦ ⟨fun i hi ↦ (hx i hi).symm,
        fun i hi ↦ (hx i fun hΛ ↦ hi (h hΛ)).trans (hy i hi)⟩,
      fun ⟨hyx, hx⟩ ↦ ⟨fun i hi ↦ (hyx i fun hΛ ↦ hi (h hΛ)).trans (hx i hi),
        fun i hi ↦ (hyx i hi).symm⟩⟩

end Consistency

/-! ### Measurability and continuity in the boundary condition -/

section Regularity

variable {Φ} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]

/-- The normalised Boltzmann weight $`\exp (-H_{\Lambda}(x)) / Z_{\Lambda}(x)` of a configuration.
-/
private theorem measurable_ofReal_exp_div_partitionFunction (hΦ : Φ.IsAbsSummable)
    (Λ : Finset I) :
    Measurable fun x : I → S ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x) := by
  classical
  cases nonempty_fintype S
  have hH : Measurable fun x ↦ Real.exp (-Φ.hamiltonian Λ x) :=
    Real.measurable_exp.comp (measurable_hamiltonian Φ.measurable_apply fun ω ↦
      (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) ω).summable).neg
  have hZ : Measurable (Φ.partitionFunction Λ) := by
    simp_rw [funext (Φ.partitionFunction_eq_sum_updateFinset Λ)]
    exact Finset.measurable_sum _ fun ζ _ ↦ hH.comp measurable_updateFinset_left
  exact (hH.div hZ).ennreal_ofReal

variable {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- The mass $`\gamma_{\Lambda}(A | \omega)` of a measurable set is measurable in $`\omega` for the
exterior σ-algebra of {lean}`Λ`, on any subshift. -/
theorem measurable_gibbsDistribution_apply (hΦ : Φ.IsAbsSummable) (X : Subshift Γ I S)
    (Λ : Finset I) {A : Set (I → S)} (hA : MeasurableSet A) :
    Measurable[X.exterior Λ] fun ω : X ↦ Φ.gibbsDistribution Λ ω.val A := by
  classical
  cases nonempty_fintype S
  let : MeasurableSpace X := X.exterior Λ
  simp_rw [Φ.gibbsDistribution_apply_eq_sum_updateFinset Λ _ A]
  exact Finset.measurable_sum _ fun ζ _ ↦
    ((measurable_ofReal_exp_div_partitionFunction hΦ Λ).indicator hA).comp
      (X.measurable_updateFinset_exterior Λ ζ)

variable [DiscreteTopology S]

/-- For an absolutely summable potential, the mass $`\gamma_{\Lambda}(A | \omega)` of a clopen set
is continuous in the boundary condition $`\omega`. -/
theorem continuous_gibbsDistribution_apply (hΦ : Φ.IsAbsSummable) (Λ : Finset I)
    {A : Set (I → S)} (hA : IsClopen A) :
    Continuous fun ω ↦ Φ.gibbsDistribution Λ ω A := by
  classical
  cases nonempty_fintype S
  have hH : Continuous fun x ↦ Real.exp (-Φ.hamiltonian Λ x) :=
    Real.continuous_exp.comp (hΦ.continuous_hamiltonian Φ.bddAbove_range_abs_apply Λ).neg
  have hZ : Continuous (Φ.partitionFunction Λ) := by
    simp_rw [funext (Φ.partitionFunction_eq_sum_updateFinset Λ)]
    exact continuous_finsetSum _ fun ζ _ ↦ hH.comp continuous_updateFinset_left
  have hw : Continuous fun x : I → S ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x) :=
    ENNReal.continuous_ofReal.comp
      (hH.div hZ fun x ↦ (Φ.partitionFunction_pos Λ x).ne')
  simp_rw [Φ.gibbsDistribution_apply_eq_sum_updateFinset Λ _ A]
  exact continuous_finsetSum _ fun ζ _ ↦
    (hA.continuous_indicator hw).comp continuous_updateFinset_left

end Regularity

/-! ### The specification on the full shift -/

section Specification

variable {Φ} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- The kernel $`\gamma_{\Lambda}` of an absolutely summable potential on the full shift: the Gibbs
distribution $`\gamma_{\Lambda}(\cdot | \omega)`, measurable in $`\omega` for the exterior σ-algebra
of {lean}`Λ`. -/
def gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    Kernel[(⊤ : Subshift Γ I S).exterior Λ] (⊤ : Subshift Γ I S) (⊤ : Subshift Γ I S) :=
  (⊤ : Subshift Γ I S).comapValKernel Subshift.measurableSet_coe_top Λ (Φ.gibbsDistribution Λ)
    fun _ hA ↦ measurable_gibbsDistribution_apply hΦ ⊤ Λ hA

/-- The kernel $`\gamma_{\Lambda}` gives a set of configurations the Gibbs mass of its image. -/
@[simp]
theorem gibbsKernel_apply (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S))
    (C : Set (⊤ : Subshift Γ I S)) :
    gibbsKernel Γ hΦ Λ ω C = Φ.gibbsDistribution Λ ω.val (Subtype.val '' C) :=
  Subshift.comapValKernel_apply ω C

/-- The kernel $`\gamma_{\Lambda}` gives the trace of a set of configurations its Gibbs mass. -/
theorem gibbsKernel_apply_preimage (hΦ : Φ.IsAbsSummable) (Λ : Finset I)
    (ω : (⊤ : Subshift Γ I S)) (A : Set (I → S)) :
    gibbsKernel Γ hΦ Λ ω (Subtype.val ⁻¹' A) = Φ.gibbsDistribution Λ ω.val A := by
  rw [gibbsKernel_apply, image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  simp

/-- Pushing $`\gamma_{\Lambda}(\cdot | \omega)` forward along the inclusion of the full shift into
the configurations gives the Gibbs distribution. -/
theorem map_val_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S)) :
    (gibbsKernel Γ hΦ Λ ω).map Subtype.val = Φ.gibbsDistribution Λ ω.val :=
  Subshift.map_val_comapValKernel (ae_of_all _ Subshift.mem_top)

/-- Integrating against $`\gamma_{\Lambda}(\cdot | \omega)` on the full shift is integrating against
the Gibbs distribution. -/
theorem lintegral_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S))
    (f : (I → S) → ℝ≥0∞) :
    ∫⁻ x, f x.val ∂gibbsKernel Γ hΦ Λ ω = ∫⁻ x, f x ∂Φ.gibbsDistribution Λ ω.val :=
  Subshift.lintegral_comapValKernel (ae_of_all _ Subshift.mem_top) f

instance isMarkovKernel_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    IsMarkovKernel (gibbsKernel Γ hΦ Λ) :=
  ⟨fun ω ↦ ⟨by rw [← preimage_univ, gibbsKernel_apply_preimage, measure_univ]⟩⟩

/-- The kernel $`\gamma_{\Lambda}` is proper: every configuration charged by
$`\gamma_{\Lambda}(\cdot | \omega)` agrees with $`\omega` off {lean}`Λ`, so an event of the exterior
σ-algebra of {lean}`Λ` holds for it exactly when it holds for $`\omega`. -/
theorem isProper_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    (gibbsKernel Γ hΦ Λ).IsProper :=
  Subshift.isProper_comapValKernel fun ω ↦
    Φ.gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero Λ ω.val

/-- *Consistency of the Gibbs kernels*: $`\gamma_{\Lambda} \circ \gamma_{\Delta} = \gamma_{\Delta}`
for $`\Lambda \subseteq \Delta`. -/
theorem gibbsKernel_comp_eq (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I} (h : Λ ⊆ Δ) :
    (gibbsKernel Γ hΦ Λ).comap id
        (measurable_id'' ((⊤ : Subshift Γ I S).exterior_le Λ)) ∘ₖ gibbsKernel Γ hΦ Δ =
      gibbsKernel Γ hΦ Δ := by
  ext ω A hA
  rw [Kernel.comp_apply' _ _ _ hA]
  simp only [Kernel.comap_apply, id, gibbsKernel_apply]
  rw [lintegral_gibbsKernel Γ hΦ Δ ω fun y ↦ Φ.gibbsDistribution Λ y (Subtype.val '' A),
    lintegral_gibbsDistribution_gibbsDistribution hΦ h]

/-- *The Gibbsian specification* of an absolutely summable potential {lean}`Φ` on the full shift:
its kernel at a finite set $`\Lambda` is the finite-volume Gibbs distribution
$`\gamma_{\Lambda}(\cdot | \omega)`. -/
def gibbsSpecification (hΦ : Φ.IsAbsSummable) : Specification (⊤ : Subshift Γ I S) where
  kernel Λ := gibbsKernel Γ hΦ Λ
  isMarkovKernel Λ := isMarkovKernel_gibbsKernel Γ hΦ Λ
  isProper Λ := isProper_gibbsKernel Γ hΦ Λ
  comp_eq _ _ h := gibbsKernel_comp_eq Γ hΦ h

@[simp]
theorem gibbsSpecification_kernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    (gibbsSpecification Γ hΦ).kernel Λ = gibbsKernel Γ hΦ Λ :=
  (rfl)

/-- *The DLR equations of a potential.* A measure {lean}`μ` on the full shift is Gibbs for the
specification of {lean}`Φ` iff $`\int \gamma_{\Lambda}(A | \omega) \, d\mu(\omega) = \mu(A)` for
every finite $`\Lambda` and measurable $`A`. -/
theorem isGibbs_gibbsSpecification_iff (hΦ : Φ.IsAbsSummable) {μ : Measure (⊤ : Subshift Γ I S)} :
    (gibbsSpecification Γ hΦ).IsGibbs μ ↔ ∀ (Λ : Finset I) (A : Set (⊤ : Subshift Γ I S)),
      MeasurableSet A → ∫⁻ ω, Φ.gibbsDistribution Λ ω.val (Subtype.val '' A) ∂μ = μ A := by
  simp only [Specification.isGibbs_iff, Measure.ext_iff]
  refine forall_congr' fun Λ ↦ forall₂_congr fun A hA ↦ ?_
  rw [Measure.bind_apply hA ((gibbsSpecification Γ hΦ).measurable_kernel Λ).aemeasurable]
  simp only [gibbsSpecification_kernel, gibbsKernel_apply]

variable [DiscreteTopology S]

/-- *The specification of an absolutely summable potential is quasilocal*: the mass
$`\gamma_{\Lambda}(C | \omega)` of a cylinder event $`C` is continuous in the boundary condition
$`\omega`. -/
theorem isQuasilocal_gibbsSpecification (hΦ : Φ.IsAbsSummable) :
    (gibbsSpecification Γ hΦ).IsQuasilocal := by
  refine Specification.isQuasilocal_iff.2 fun Λ s t _ ↦ ?_
  simp only [gibbsSpecification_kernel, gibbsKernel_apply_preimage]
  exact (continuous_gibbsDistribution_apply hΦ Λ
    ((isClopen_discrete t).preimage (Finset.continuous_restrict s))).comp continuous_subtypeVal

/-- *Existence of Gibbs measures for a potential.* An absolutely summable potential over a
nonempty finite spin space has a Gibbs probability measure. -/
theorem exists_isGibbs_gibbsSpecification [Nonempty S] (hΦ : Φ.IsAbsSummable) :
    ∃ μ : Measure (⊤ : Subshift Γ I S),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ hΦ).IsGibbs μ :=
  have : Nonempty (⊤ : Subshift Γ I S) := ⟨⟨fun _ ↦ Classical.arbitrary S, Subshift.mem_top _⟩⟩
  Specification.exists_isGibbs_of_isQuasilocal (isQuasilocal_gibbsSpecification Γ hΦ)

end Specification

end TauCeti.Potential
