/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
public import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Polar parts and Cauchy's integral formula for contour cycles

The residue theorem for a contour cycle $`C` in an open $`U`, null-homologous there, whose trace
avoids the finite set $`S` off which $`f` is differentiable,

$$`\oint_C f(w)\,dw = 2\pi i \cdot \sum_{s \in S} n_s(C) \cdot \operatorname{Res}_s f`,

is {name}`TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous`, in
{module}`TauCeti.Analysis.Contour.Residue.Cycle`. This file adds two of its companions.

For $`f` meromorphic at the points of $`S`, a fixed polar-part decomposition
$`f = g + \sum_{s \in S} P_s` on $`U` splits the residue sum off the cycle integral before any
null-homology hypothesis is used: the single-curve identity

$`\oint_\gamma f = \oint_\gamma g + 2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f`

({name (full := TauCeti.Contour.PolarPartDecomposition.intervalIntegral_deriv_smul_eq_analyticRemainder_add_sum)}`PolarPartDecomposition.intervalIntegral_deriv_smul_eq_analyticRemainder_add_sum`),
summed over the generators of $`C` with their coefficients, leaves the integral of the analytic
remainder $`g` standing. Null homology is imposed on $`C` alone, and its individual generators need
not be null-homologous — the whole point of allowing formal integer combinations is that a cycle can
bound while its pieces do not.

Cauchy's integral formula for a cycle follows, as usual, by applying the residue theorem to the
Cauchy kernel $`w \mapsto f w / (w - z)^{k + 1}`, whose only singularity in $`U` is at $`z`. For a
function with values in a complex Banach space, the formula follows from the scalar one, since
continuous linear functionals commute with the cycle integral and separate points.

## Main results

* {forward}`TauCeti.Contour.Cycle.integral_eq_analyticRemainder_add_sum` — the residue sum splits
  off the cycle integral for a fixed polar-part decomposition, before any null-homology hypothesis
  is used.
* {forward}`TauCeti.Contour.Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous`,
  {forward}`TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous` and
  {forward}`TauCeti.Contour.Cycle.cauchyIntegralFormula_deriv_nullHomologous` — Cauchy's integral
  formula for a cycle, for every iterated derivative and for $`f` and $`f'` themselves.
* {forward}`TauCeti.Contour.Cycle.cauchyIntegralFormula_iteratedDeriv_smul_nullHomologous`,
  {forward}`TauCeti.Contour.Cycle.cauchyIntegralFormula_smul_nullHomologous` and
  {forward}`TauCeti.Contour.Cycle.cauchyIntegralFormula_deriv_smul_nullHomologous`: the same
  formulas for functions with values in a complex Banach space, with the Cauchy kernel acting by
  scalar multiplication.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), §3.
* S. Lang, _Complex Analysis_ (GTM 103), Ch. VI (the homology form of the residue theorem for
  cycles).
* L. Ahlfors, _Complex Analysis_, Ch. 4.

## Provenance

No formal source is vendored: the statements are assembled here from the repository's polar-part
decomposition and its homology Cauchy theorem for cycles, which are themselves migrated from the
AINTLIB LeanModularForms development.
-/

public section

open Complex MeasureTheory Set

open scoped Interval

namespace TauCeti.Contour.Cycle

variable {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}

/-- *The residue sum splits off a cycle integral.* For a fixed polar-part decomposition of {lean}`f`
on {lean}`U` at {lean}`S`, a cycle lying in {lean}`U` whose trace avoids {lean}`S` integrates to the
integral of the analytic remainder plus $`2\pi i` times the winding-weighted residue sum.

Nothing is assumed here about {lean}`f` beyond the decomposition, and — crucially for the cycle case
— nothing about null-homology: the identity is summed from its single-curve form
({name}`TauCeti.Contour.PolarPartDecomposition.intervalIntegral_deriv_smul_eq_analyticRemainder_add_sum`)
over the generators of the cycle, each of which may wind arbitrarily around the holes of {lean}`U`.
-/
theorem integral_eq_analyticRemainder_add_sum (decomp : PolarPartDecomposition f S U) {C : Cycle}
    (hCU : IsIn C U) (hoff : ∀ s ∈ S, s ∉ trace C) :
    integral f C = integral decomp.analyticRemainder C
      + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s := by
  classical
  -- The single-curve splitting, applied to each generator in the canonical support.
  have hgen : ∀ γ ∈ FreeAddCommGroup.support C,
      (∫ t in γ.a..γ.b, deriv (⇑γ) t • f (γ t))
        = (∫ t in γ.a..γ.b, deriv (⇑γ) t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I *
              ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s * residue f s := fun γ hγ ↦
    decomp.intervalIntegral_deriv_smul_eq_analyticRemainder_add_sum
      γ.absolutelyContinuousOnInterval
      (hCU.mapsTo_of_mem_support hγ) γ.source_eq_target
      (fun t ht hmem ↦ hoff _ (Finset.mem_coe.mp hmem) (mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩))
  calc
    integral f C
        = ∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C •
            ((∫ t in γ.a..γ.b, deriv (⇑γ) t • decomp.analyticRemainder (γ t))
              + 2 * (Real.pi : ℂ) * Complex.I *
                  ∑ s ∈ S, TauCeti.Contour.windingNumber (⇑γ) γ.a γ.b s * residue f s) := by
          rw [integral_eq_sum_support]
          exact Finset.sum_congr rfl fun γ hγ ↦ by rw [hgen γ hγ]
    _ = integral decomp.analyticRemainder C
          + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * residue f s :=
          sum_support_smul_eq_integral_add_windingNumber_sum _ _ _ _ _

/-- *Cauchy's integral formula for a cycle, for the {lean}`k`-th derivative.* Let {lean}`f` be
holomorphic on an open {lean}`U`, let {lean}`C` be a contour cycle in {lean}`U` that is
null-homologous there, and let {lean}`z` lie off the trace of {lean}`C`. Then for every {lean}`k`,

$$`\oint_C \frac{f(w)}{(w - z)^{k + 1}}\,dw = 2\pi i \cdot n_z(C) \cdot \frac{f^{(k)}(z)}{k!}`.

Only the residue at {lean}`z` contributes: the residue theorem for a null-homologous cycle applied
to the Cauchy kernel $`w \mapsto f w / (w - z)^{k + 1}`, whose only possible singularity in
{lean}`U` is at {lean}`z`. -/
theorem cauchyIntegralFormula_iteratedDeriv_nullHomologous {z : ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {C : Cycle} (hCU : IsIn C U) (hnull : IsNullHomologous C U)
    (hoff : z ∉ trace C) (k : ℕ) :
    integral (fun w ↦ f w / (w - z) ^ (k + 1)) C
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber z C *
          (iteratedDeriv k f z / (k.factorial : ℂ)) := by
  have hker := classicalResidueTheorem_nullHomologous (f := fun w ↦ f w / (w - z) ^ (k + 1))
    (S := {z}) hU ?_ hCU ?_ hnull
  · by_cases hz : z ∈ U
    · rw [hker, Finset.sum_singleton,
        residue_div_sub_pow_of_analyticAt (hf.analyticOnNhd hU z hz) k]
      ring
    · rw [hker, Finset.sum_singleton, isNullHomologous_iff.mp hnull z hz]
      simp
  · -- Off `z` the kernel is a quotient of holomorphic functions with non-vanishing denominator.
    rw [Finset.coe_singleton]
    exact fun w hw ↦ ((hf w hw.1).mono Set.sdiff_subset).div (by fun_prop)
      (pow_ne_zero _ (sub_ne_zero.mpr hw.2))
  · exact fun s hs ↦ (Finset.mem_singleton.mp hs) ▸ hoff

/-- *Cauchy's integral formula for a cycle.* For {lean}`f` holomorphic on an open {lean}`U`,
{lean}`C` a contour cycle in {lean}`U` that is null-homologous there, and {lean}`z` off the trace of
{lean}`C`,

$$`\oint_C \frac{f(w)}{w - z}\,dw = 2\pi i \cdot n_z(C) \cdot f(z)`,

so that $`f(z) \cdot n_z(C) = (2\pi i)^{-1} \oint_C f(w)/(w - z) \, dw`: the Cauchy-type integral
over the cycle recovers the value of {lean}`f` at {lean}`z`, counted with the multiplicity with
which {lean}`C` winds around it. The $`S = \emptyset` companion of this statement is the homology
Cauchy theorem for cycles ({name}`TauCeti.Contour.Cycle.homologyCauchyTheorem`). -/
theorem cauchyIntegralFormula_nullHomologous {z : ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {C : Cycle} (hCU : IsIn C U) (hnull : IsNullHomologous C U)
    (hoff : z ∉ trace C) :
    integral (fun w ↦ f w / (w - z)) C
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber z C * f z := by
  simpa using cauchyIntegralFormula_iteratedDeriv_nullHomologous hU hf hCU hnull hoff 0

/-- *Cauchy's integral formula for a cycle, first derivative.* The $`k = 1` case of
{name}`TauCeti.Contour.Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous`, stated with
{lean}`deriv f z`:

$$`\oint_C \frac{f(w)}{(w - z)^2}\,dw = 2\pi i \cdot n_z(C) \cdot f'(z)`. -/
theorem cauchyIntegralFormula_deriv_nullHomologous {z : ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {C : Cycle} (hCU : IsIn C U) (hnull : IsNullHomologous C U)
    (hoff : z ∉ trace C) :
    integral (fun w ↦ f w / (w - z) ^ 2) C
      = 2 * (Real.pi : ℂ) * Complex.I * windingNumber z C * deriv f z := by
  simpa [iteratedDeriv_one] using
    cauchyIntegralFormula_iteratedDeriv_nullHomologous hU hf hCU hnull hoff 1

section VectorValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- *Cauchy's integral formula for a cycle, for the {lean}`k`-th derivative of a Banach-valued
function.* Let {lean}`f` be holomorphic on an open {lean}`U` with values in a complex Banach space,
let {lean}`C` be a contour cycle in {lean}`U` that is null-homologous there, and let {lean}`z` lie
off the trace of {lean}`C`. Then for every {lean}`k`,

$$`\oint_C ((w - z)^{k + 1})^{-1} \cdot f(w)\,dw = \frac{2\pi i \cdot n_z(C)}{k!} \cdot f^{(k)}(z)`.

For $`E = \mathbb{C}` this is
{name}`TauCeti.Contour.Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous`. -/
theorem cauchyIntegralFormula_iteratedDeriv_smul_nullHomologous {f : ℂ → E} {z : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {C : Cycle} (hCU : IsIn C U)
    (hnull : IsNullHomologous C U) (hoff : z ∉ trace C) (k : ℕ) :
    integral (fun w ↦ ((w - z) ^ (k + 1))⁻¹ • f w) C
      = (2 * (Real.pi : ℂ) * Complex.I * windingNumber z C / (k.factorial : ℂ)) •
          iteratedDeriv k f z := by
  have hcont : ContinuousOn (fun w ↦ ((w - z) ^ (k + 1))⁻¹ • f w) (trace C) :=
    (((continuousOn_id.sub continuousOn_const).pow _).inv₀ fun w hw ↦
      pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; exact hoff hw))).smul
        (hf.continuousOn.mono (isIn_iff.mp hCU))
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_
  rw [← integral_comp_comm (fun _ ↦ intervalIntegrable_of_mem_support hcont), map_smul]
  by_cases hz : z ∈ U
  · rw [← ℓ.iteratedDeriv_comp_left ((hf.contDiffOn (n := k) hU).contDiffAt (hU.mem_nhds hz))
      le_rfl]
    simp only [map_smul, smul_eq_mul, ← div_eq_inv_mul, Function.comp_def]
    rw [cauchyIntegralFormula_iteratedDeriv_nullHomologous (f := fun w ↦ ℓ (f w)) hU
      (ℓ.differentiable.comp_differentiableOn hf) hCU hnull hoff k]
    ring
  · have hw := isNullHomologous_iff.mp hnull z hz
    simp only [map_smul, smul_eq_mul, ← div_eq_inv_mul]
    rw [cauchyIntegralFormula_iteratedDeriv_nullHomologous (f := fun w ↦ ℓ (f w)) hU
      (ℓ.differentiable.comp_differentiableOn hf) hCU hnull hoff k, hw]
    simp

/-- *Cauchy's integral formula for a cycle, for a Banach-valued function.* For {lean}`f` holomorphic
on an open {lean}`U` with values in a complex Banach space, {lean}`C` a contour cycle in {lean}`U`
that is null-homologous there, and {lean}`z` off the trace of {lean}`C`,

$$`\oint_C (w - z)^{-1} \cdot f(w)\,dw = (2\pi i \cdot n_z(C)) \cdot f(z)`. -/
theorem cauchyIntegralFormula_smul_nullHomologous {f : ℂ → E} {z : ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {C : Cycle} (hCU : IsIn C U) (hnull : IsNullHomologous C U)
    (hoff : z ∉ trace C) :
    integral (fun w ↦ (w - z)⁻¹ • f w) C
      = (2 * (Real.pi : ℂ) * Complex.I * windingNumber z C) • f z := by
  simpa using cauchyIntegralFormula_iteratedDeriv_smul_nullHomologous hU hf hCU hnull hoff 0

/-- *Cauchy's integral formula for a cycle, first derivative of a Banach-valued function.* The
$`k = 1` case of
{name}`TauCeti.Contour.Cycle.cauchyIntegralFormula_iteratedDeriv_smul_nullHomologous`, stated with
{lean}`deriv f z`:

$$`\oint_C ((w - z)^2)^{-1} \cdot f(w)\,dw = (2\pi i \cdot n_z(C)) \cdot f'(z)`. -/
theorem cauchyIntegralFormula_deriv_smul_nullHomologous {f : ℂ → E} {z : ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {C : Cycle} (hCU : IsIn C U) (hnull : IsNullHomologous C U)
    (hoff : z ∉ trace C) :
    integral (fun w ↦ ((w - z) ^ 2)⁻¹ • f w) C
      = (2 * (Real.pi : ℂ) * Complex.I * windingNumber z C) • deriv f z := by
  simpa [iteratedDeriv_one] using
    cauchyIntegralFormula_iteratedDeriv_smul_nullHomologous hU hf hCU hnull hoff 1

end VectorValued

end TauCeti.Contour.Cycle

end
