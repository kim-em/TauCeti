/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Analysis.Meromorphic.Conj
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.LSeries.Conjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Completed L-function data in the analytic normalization

An L-function in the analytic normalization is described by its Dirichlet coefficients
$`a : \mathbb{N} \to \mathbb{C}`, a positive integral conductor $`N`, two multisets of gamma shifts
$`\mu_j` and $`\nu_k`, a root number $`\varepsilon`, a completed function $`\Lambda`, and a finitely
supported polar divisor. The expected shape of the theory is
```
Λ(s) = N^(s/2) γ(s) L(s),   γ(s) = ∏_j Γ_ℝ(s + μ_j) ∏_k Γ_ℂ(s + ν_k),
Λ(s) = ε · conj Λ(1 - conj s),
```
with the functional equation centred at $`s = 1/2` and the conductor power included in $`\Lambda`,
so that the functional equation carries no further constant. The structure
{forward}`TauCeti.LFunctions.AnalyticLFunctionData` records these data, and three
{lean}`Prop`-valued predicates record the properties a card is expected to have:

* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasDirichletAgreement)}`HasDirichletAgreement`:
  $`a(1) = 1`, the degree is positive, and $`\Lambda(s) = N^{s/2} \gamma(s) L(a, s)` on
  $`\operatorname{Re} s > 1`;
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasMeromorphicContinuation)}`HasMeromorphicContinuation`:
  $`\Lambda` is meromorphic on $`\mathbb{C}`, has a pole of exactly the recorded order at every
  point of the polar divisor, and is analytic elsewhere;
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation)}`HasFunctionalEquation`:
  $`|\varepsilon| = 1`, the polar divisor is symmetric under $`s \mapsto 1 - \overline{s}`, and
  $`\Lambda(s) = \varepsilon \Lambda^\vee(1 - s)` wherever both sides are regular.

The dual card
{forward (full := TauCeti.LFunctions.AnalyticLFunctionData.dual)}`AnalyticLFunctionData.dual`
conjugates the coefficients, the gamma shifts and the root number, reflects the completed function
to $`s \mapsto \overline{\Lambda(\overline{s})}` and conjugates the polar divisor. It is involutive,
preserves the degree, conjugates the gamma factor, and preserves each of the three predicates. Since
Mathlib's value of a function at a pole carries no information, the functional equation is asserted
only off the polar loci;
{forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation.eventuallyEq)}`HasFunctionalEquation.eventuallyEq`
upgrades it to an equality of punctured germs at every point.

The coefficient at $`0`, which {name}`LSeries` never reads, is deliberately left free: independently
defined analytic presentations may use different values there, so no global zero convention is
imposed on the analytic record.

## Main definitions

* {forward}`TauCeti.LFunctions.AnalyticLFunctionData`: the completed-function record.
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.degree)}`AnalyticLFunctionData.degree`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.gammaFactor)}`AnalyticLFunctionData.gammaFactor`:
  the degree $`\#\mu + 2 \#\nu` and the gamma factor $`\gamma(s)`.
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.dual)}`AnalyticLFunctionData.dual`: the
  dual card.
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasDirichletAgreement)}`AnalyticLFunctionData.HasDirichletAgreement`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasMeromorphicContinuation)}`HasMeromorphicContinuation`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation)}`HasFunctionalEquation`:
  the basic properties.

## Main results

* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.dual_dual)}`AnalyticLFunctionData.dual_dual`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.degree_dual)}`degree_dual`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.gammaFactor_dual)}`gammaFactor_dual`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.exists_shift_norm_le)}`exists_shift_norm_le`.
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasDirichletAgreement.dual)}`HasDirichletAgreement.dual`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasMeromorphicContinuation.dual)}`HasMeromorphicContinuation.dual`,
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation.dual)}`HasFunctionalEquation.dual`.
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation.eventuallyEq)}`HasFunctionalEquation.eventuallyEq`:
  the functional equation as germs at every point.
* {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation.meromorphicOrderAt_completed_one_sub)}`HasFunctionalEquation.meromorphicOrderAt_completed_one_sub`:
  the functional equation reflects meromorphic orders of the completed functions across the critical
  line.

## References

* H. Iwaniec and E. Kowalski, _Analytic Number Theory_, AMS Colloquium Publications 53, 2004,
  §5.1.
-/

public section

open Complex ComplexConjugate Filter Topology

namespace TauCeti.LFunctions

/-- *Completed L-function data in the analytic normalization.* The Dirichlet coefficients
{forward (full := TauCeti.LFunctions.AnalyticLFunctionData.coeff)}`coeff`, the conductor $`N`, the
real and complex gamma shifts, the root number $`\varepsilon`, the completed function $`\Lambda`,
and the polar divisor, intended to record the order of the pole of $`\Lambda` at each point. The
intended properties of these data are the predicates
{forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasDirichletAgreement)}`HasDirichletAgreement`,
{forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasMeromorphicContinuation)}`HasMeromorphicContinuation`
and
{forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasFunctionalEquation)}`HasFunctionalEquation`;
the record itself imposes none of them.
-/
@[ext]
structure AnalyticLFunctionData where
  /-- The Dirichlet coefficients $`a(n)`; the coefficient at $`0` is never read by {name}`LSeries`.
-/
  coeff : ℕ → ℂ
  /-- The conductor $`N`. -/
  conductor : ℕ+
  /-- The real gamma shifts $`\mu_j`, each contributing a factor $`\Gamma_{\mathbb{R}}(s + \mu_j)`.
-/
  gammaR : Multiset ℂ
  /-- The complex gamma shifts $`\nu_k`, each contributing a factor
  $`\Gamma_{\mathbb{C}}(s + \nu_k)`. -/
  gammaC : Multiset ℂ
  /-- The root number $`\varepsilon`. -/
  rootNumber : ℂ
  /-- The completed function $`\Lambda`;
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasDirichletAgreement)}`HasDirichletAgreement`
  asks that it equal $`N^{s/2} \gamma(s) L(s)` on $`\operatorname{Re} s > 1`. -/
  completed : ℂ → ℂ
  /-- The intended polar divisor of $`\Lambda`;
  {forward (full := TauCeti.LFunctions.AnalyticLFunctionData.HasMeromorphicContinuation)}`HasMeromorphicContinuation`
  asks that it record the exact pole orders. -/
  polarOrder : ℂ →₀ ℕ

namespace AnalyticLFunctionData

variable (d : AnalyticLFunctionData)

/-- Every complex power of the positive conductor is nonzero. -/
theorem conductor_cpow_ne_zero (z : ℂ) : ((d.conductor : ℕ) : ℂ) ^ z ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))

/-- A complex power of the positive conductor is analytic wherever its exponent is analytic. -/
@[fun_prop]
theorem analyticAt_conductor_cpow {g : ℂ → ℂ} {s : ℂ} (hg : AnalyticAt ℂ g s) :
    AnalyticAt ℂ (fun z ↦ ((d.conductor : ℕ) : ℂ) ^ g z) s :=
  hg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))

/-- The *degree* $`\#\mu + 2 \#\nu` of a card: a real gamma shift counts once and a complex gamma
shift twice, as $`\Gamma_{\mathbb{C}}(s) = \Gamma_{\mathbb{R}}(s) \Gamma_{\mathbb{R}}(s + 1)`. -/
def degree : ℕ := d.gammaR.card + 2 * d.gammaC.card

theorem degree_def : d.degree = d.gammaR.card + 2 * d.gammaC.card := (rfl)

/-- The *gamma factor*
$`\gamma(s) = \prod_j \Gamma_{\mathbb{R}}(s + \mu_j) \prod_k \Gamma_{\mathbb{C}}(s + \nu_k)` of a
card. -/
noncomputable def gammaFactor (s : ℂ) : ℂ :=
  (d.gammaR.map fun μ ↦ Gammaℝ (s + μ)).prod * (d.gammaC.map fun ν ↦ Gammaℂ (s + ν)).prod

theorem gammaFactor_def (s : ℂ) :
    d.gammaFactor s =
      (d.gammaR.map fun μ ↦ Gammaℝ (s + μ)).prod * (d.gammaC.map fun ν ↦ Gammaℂ (s + ν)).prod :=
  (rfl)

/-- Every record {lean}`d` has a finite norm bound on its real and complex gamma shifts. -/
theorem exists_shift_norm_le :
    ∃ M ≥ 0, (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M) ∧ (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M) := by
  have hnn (m : Multiset ℂ) : ∀ x ∈ m.map norm, (0 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg z
  have hR0 : 0 ≤ (d.gammaR.map norm).sum := Multiset.sum_nonneg (hnn d.gammaR)
  have hC0 : 0 ≤ (d.gammaC.map norm).sum := Multiset.sum_nonneg (hnn d.gammaC)
  refine ⟨(d.gammaR.map norm).sum + (d.gammaC.map norm).sum, add_nonneg hR0 hC0,
    fun μ hμ ↦ ?_, fun ν hν ↦ ?_⟩
  · have h1 := Multiset.single_le_sum (hnn d.gammaR) ‖μ‖ (Multiset.mem_map_of_mem norm hμ)
    linarith
  · have h2 := Multiset.single_le_sum (hnn d.gammaC) ‖ν‖ (Multiset.mem_map_of_mem norm hν)
    linarith

/-- The *dual card*: conjugate coefficients, conjugate gamma shifts, conjugate root number, the
reflected completed function $`s \mapsto \overline{\Lambda(\overline{s})}`, and the conjugate polar
divisor. The conductor is unchanged. -/
noncomputable def dual : AnalyticLFunctionData where
  coeff n := conj (d.coeff n)
  conductor := d.conductor
  gammaR := d.gammaR.map conj
  gammaC := d.gammaC.map conj
  rootNumber := conj d.rootNumber
  completed := conj ∘ d.completed ∘ conj
  polarOrder := d.polarOrder.mapDomain conj

@[simp]
theorem dual_coeff (n : ℕ) : d.dual.coeff n = conj (d.coeff n) := (rfl)

@[simp]
theorem dual_conductor : d.dual.conductor = d.conductor := (rfl)

@[simp]
theorem dual_gammaR : d.dual.gammaR = d.gammaR.map conj := (rfl)

@[simp]
theorem dual_gammaC : d.dual.gammaC = d.gammaC.map conj := (rfl)

@[simp]
theorem dual_rootNumber : d.dual.rootNumber = conj d.rootNumber := (rfl)

@[simp]
theorem dual_completed : d.dual.completed = conj ∘ d.completed ∘ conj := (rfl)

theorem dual_completed_apply (s : ℂ) : d.dual.completed s = conj (d.completed (conj s)) := (rfl)

@[simp]
theorem dual_polarOrder_apply (s : ℂ) : d.dual.polarOrder s = d.polarOrder (conj s) := by
  conv_lhs => rw [← Complex.conj_conj s]
  exact Finsupp.mapDomain_apply_of_injective (starRingEnd ℂ).injective _ _

/-- Taking the dual card is involutive. -/
@[simp]
theorem dual_dual : d.dual.dual = d := by
  ext <;> simp [Function.comp_def]

theorem dual_involutive : Function.Involutive dual := dual_dual

@[simp]
theorem degree_dual : d.dual.degree = d.degree := by
  simp [degree_def]

/-- The gamma factor of the dual card is the reflected gamma factor. -/
theorem gammaFactor_dual (s : ℂ) : d.dual.gammaFactor s = conj (d.gammaFactor (conj s)) := by
  simp [gammaFactor_def, map_multiset_prod, Multiset.map_map,
    ← Complex.Gammaℝ_conj, ← Complex.Gammaℂ_conj]

/-- The Dirichlet series of the dual coefficients is the reflected Dirichlet series. No
convergence hypothesis is needed. -/
theorem LSeries_dual_coeff (s : ℂ) :
    LSeries d.dual.coeff s = conj (LSeries d.coeff (conj s)) := by
  have hc : d.dual.coeff = star d.coeff := funext fun n ↦ by simp
  simpa [hc, Complex.star_def] using TauCeti.LSeries.LSeries_star d.coeff (conj s)

/-- The conductor power $`N^{s / 2}` at the conjugate point is the conjugate value. -/
theorem conductor_cpow_conj_div_two (s : ℂ) :
    ((d.conductor : ℕ) : ℂ) ^ (conj s / 2) = conj (((d.conductor : ℕ) : ℂ) ^ (s / 2)) := by
  have hN := TauCeti.ofReal_cpow_conj (d.conductor : ℕ).cast_nonneg (s / 2)
  rwa [Complex.ofReal_natCast, map_div₀, map_ofNat] at hN

/-- *Agreement with a Dirichlet series.* The first coefficient is $`1`, the degree is positive, and
the completed function is $`N^{s/2} \gamma(s) L(a, s)` on the half-plane $`\operatorname{Re} s > 1`.
-/
structure HasDirichletAgreement : Prop where
  coeff_one : d.coeff 1 = 1
  degree_pos : 0 < d.degree
  completed_eq : ∀ s : ℂ, 1 < s.re →
    d.completed s = ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * LSeries d.coeff s

/-- *Meromorphic continuation with exact poles.* The completed function is meromorphic on
$`\mathbb{C}`, has a pole of exactly the recorded order at each point of the polar divisor, and is
analytic at every other point. -/
structure HasMeromorphicContinuation : Prop where
  meromorphic : Meromorphic d.completed
  meromorphicOrderAt_eq : ∀ p : ℂ, d.polarOrder p ≠ 0 →
    meromorphicOrderAt d.completed p = (-(d.polarOrder p : ℤ) : WithTop ℤ)
  analyticAt : ∀ p : ℂ, d.polarOrder p = 0 → AnalyticAt ℂ d.completed p

/-- *The functional equation.* The root number has absolute value $`1`, the polar divisor is
symmetric under the reflection $`s \mapsto 1 - \overline{s}`, and
$`\Lambda(s) = \varepsilon \Lambda^\vee(1 - s)` at every $`s` at which neither $`s` nor
{forward_lean}`1 - conj s` is a pole. Here
$`\Lambda^\vee(1 - s) = \overline{\Lambda(1 - \overline{s})}` is the completed function of the dual
card. -/
structure HasFunctionalEquation : Prop where
  norm_rootNumber : ‖d.rootNumber‖ = 1
  polarOrder_one_sub_conj : ∀ s : ℂ, d.polarOrder (1 - conj s) = d.polarOrder s
  completed_eq : ∀ s : ℂ, d.polarOrder s = 0 → d.polarOrder (1 - conj s) = 0 →
    d.completed s = d.rootNumber * d.dual.completed (1 - s)

variable {d}

/-- The root number of a card satisfying the functional equation is nonzero. -/
theorem HasFunctionalEquation.rootNumber_ne_zero (h : d.HasFunctionalEquation) :
    d.rootNumber ≠ 0 :=
  norm_ne_zero_iff.mp (by simp [h.norm_rootNumber])

/-- The dual of a card that agrees with a Dirichlet series agrees with the conjugate series. -/
theorem HasDirichletAgreement.dual (h : d.HasDirichletAgreement) :
    d.dual.HasDirichletAgreement where
  coeff_one := by simp [h.coeff_one]
  degree_pos := by simpa using h.degree_pos
  completed_eq s hs := by
    rw [dual_completed_apply, h.completed_eq _ (by simpa using hs), map_mul, map_mul,
      ← conductor_cpow_conj_div_two, Complex.conj_conj, gammaFactor_dual, dual_conductor,
      LSeries_dual_coeff]

/-- The dual of a meromorphically continued card is meromorphically continued, with the
conjugate poles. -/
theorem HasMeromorphicContinuation.dual (h : d.HasMeromorphicContinuation) :
    d.dual.HasMeromorphicContinuation where
  meromorphic := h.meromorphic.conj_conj
  meromorphicOrderAt_eq p hp := by
    rw [dual_polarOrder_apply] at hp ⊢
    rw [dual_completed, meromorphicOrderAt_conj_conj, h.meromorphicOrderAt_eq _ hp]
  analyticAt p hp := by
    rw [dual_polarOrder_apply] at hp
    rw [dual_completed, analyticAt_conj_conj_iff]
    exact h.analyticAt _ hp

/-- The dual of a card with a functional equation has a functional equation, with the conjugate
root number. -/
theorem HasFunctionalEquation.dual (h : d.HasFunctionalEquation) :
    d.dual.HasFunctionalEquation where
  norm_rootNumber := by simpa using h.norm_rootNumber
  polarOrder_one_sub_conj s := by
    simpa using h.polarOrder_one_sub_conj (conj s)
  completed_eq s hs hs' := by
    simp only [dual_polarOrder_apply, map_sub, map_one, Complex.conj_conj] at hs hs'
    have h' := h.completed_eq (conj s) hs (by simpa using hs')
    simp [dual_completed_apply, h', map_sub]

/-- A functional equation determines the root number from any regular nonzero value of the
completed function. The reflected value is then automatically nonzero too. -/
theorem HasFunctionalEquation.rootNumber_eq_div (h : d.HasFunctionalEquation) {s : ℂ}
    (hs : d.polarOrder s = 0) (hne : d.completed s ≠ 0) :
    d.rootNumber = d.completed s / conj (d.completed (1 - conj s)) := by
  have heq := h.completed_eq s hs (by rw [h.polarOrder_one_sub_conj, hs])
  rw [dual_completed_apply, map_sub, map_one] at heq
  have hden : conj (d.completed (1 - conj s)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    exact hne heq
  exact (eq_div_iff hden).mpr heq.symm

/-- A functional equation equates the polar order of {lean}`d` at $`1 - s` with that of
{lean}`d.dual` at {lean}`s`. -/
theorem HasFunctionalEquation.polarOrder_one_sub (h : d.HasFunctionalEquation) (s : ℂ) :
    d.polarOrder (1 - s) = d.dual.polarOrder s := by
  rw [dual_polarOrder_apply, ← h.polarOrder_one_sub_conj (conj s), Complex.conj_conj]

/-- The polar orders at the two points used to extract the root number agree. -/
theorem HasFunctionalEquation.polarOrder_neg_one (h : d.HasFunctionalEquation) :
    d.polarOrder (-1) = d.polarOrder 2 := by
  simpa only [map_ofNat, (by norm_num : (1 : ℂ) - 2 = -1)] using
    h.polarOrder_one_sub_conj 2

/-- Extract the root number at the regular nonzero value at $`2`. -/
theorem HasFunctionalEquation.rootNumber_eq_div_two (h : d.HasFunctionalEquation)
    (h2 : d.polarOrder 2 = 0) (hne : d.completed 2 ≠ 0) :
    d.rootNumber = d.completed 2 / conj (d.completed (-1)) := by
  simpa only [map_ofNat, (by norm_num : (1 : ℂ) - 2 = -1)] using
    h.rootNumber_eq_div h2 hne

/-- *The functional equation as germs.* If a card satisfies its functional equation off the polar
loci, then $`\Lambda(z) = \varepsilon \Lambda^\vee(1 - z)` on a punctured neighbourhood of every
point, poles included: the polar divisor is finitely supported, so both polar loci are finite. -/
theorem HasFunctionalEquation.eventuallyEq (h : d.HasFunctionalEquation) (s : ℂ) :
    d.completed =ᶠ[𝓝[≠] s] fun z ↦ d.rootNumber * d.dual.completed (1 - z) := by
  have hfin : (d.polarOrder.support : Set ℂ).Finite := d.polarOrder.support.finite_toSet
  have hfin' : ((fun z : ℂ ↦ 1 - conj z) ⁻¹' (d.polarOrder.support : Set ℂ)).Finite :=
    hfin.preimage (Function.Injective.injOn fun a b hab ↦
      (starRingEnd ℂ).injective (sub_right_injective hab))
  filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite univ_mem (hfin.union hfin').to_subtype]
    with z hz
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
    Set.mem_preimage, true_and, not_or, not_not] at hz
  exact h.completed_eq z hz.1 hz.2

/-- The functional equation carries the meromorphic order of the dual completed function at
{lean}`s` to that of the completed function at $`1 - s`, including at poles. -/
theorem HasFunctionalEquation.meromorphicOrderAt_completed_one_sub
    (h : d.HasFunctionalEquation) (s : ℂ) :
    meromorphicOrderAt d.completed (1 - s) = meromorphicOrderAt d.dual.completed s := by
  have hsmul : (fun z ↦ d.rootNumber * d.dual.completed (1 - z)) =
      d.rootNumber • (d.dual.completed ∘ fun z ↦ 1 - z) := by
    ext z
    simp [Function.comp_def, smul_eq_mul]
  rw [meromorphicOrderAt_congr (h.eventuallyEq (1 - s)), hsmul,
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt h.rootNumber_ne_zero,
    meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp), sub_sub_cancel]

end AnalyticLFunctionData

end TauCeti.LFunctions
