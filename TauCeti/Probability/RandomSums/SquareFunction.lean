/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Square functions of random sums

Let $`\xi = (\xi_i)` be finitely many random scalars on a probability space $`(\Omega, P)`, for
instance independent real signs, Haar phases or standard Gaussians, and let $`f_i : A \to E` be
functions on a measure space $`(A, \mu)` with values in a normed space $`E`. For exponents $`p` and
$`s` put $`u = \min(p, s)` and $`v = \max(p, s)`. This file proves that the scalar comparison of
random sums with the Euclidean norm of their coefficients,

$`\left(\sum_i \|c_i\|^2\right)^{1/2} \le a \left\|\sum_i \xi_i c_i\right\|_{L^u(P)}` and
$`\left\|\sum_i \xi_i c_i\right\|_{L^v(P)} \le b \left(\sum_i \|c_i\|^2\right)^{1/2}` for all
$`c : \iota \to E`,

passes to the square function in $`L^s(\mu)`:

$`\left\|\left(\sum_i \|f_i\|^2\right)^{1/2}\right\|_{L^s(\mu)} \le a \left\|\omega \mapsto \left\|\sum_i \xi_i(\omega) f_i\right\|_{L^s(\mu)}\right\|_{L^p(P)}`,
and
$`\left\|\omega \mapsto \left\|\sum_i \xi_i(\omega) f_i\right\|_{L^s(\mu)}\right\|_{L^p(P)} \le b \left\|\left(\sum_i \|f_i\|^2\right)^{1/2}\right\|_{L^s(\mu)}`.

For scalar $`E` and an orthonormal system $`\xi`, the comparisons in the hypotheses say that $`a` is
an admissible moment multiplier from $`u` to $`2` and $`b` one from $`2` to $`v`: for independent
signs, phases or Gaussians these are the Khintchine inequalities, and the conclusions are the
corresponding square function estimates in $`L^s`. The exponents are arbitrary, including $`p < 1`.
For such product laws the comparisons assumed here follow from the scalar moment comparisons
together with the second-moment identity
$`\left\|\sum_i \xi_i c_i\right\|_{L^2(P)} = \left(\sum_i \|c_i\|^2\right)^{1/2}`.

The comparisons apply pointwise in $`t \in A` to the coefficients $`f_i(t)`. The two $`L^s(\mu)` and
$`L^p(P)` norms are then exchanged by Minkowski's inequality for mixed norms
({name}`TauCeti.eLpNorm_eLpNorm_swap_le`), valid as $`u \le s \le v`, and the exponent is moved
between $`p` and $`u` or $`v` by monotonicity of moment norms on a probability space.

## Main declarations

* {forward}`TauCeti.squareFunctionNorm` μ s f: the norm
  $`\left\|\left(\sum_i \|f_i\|^2\right)^{1/2}\right\|_{L^s(\mu)}`, with
  {forward}`TauCeti.squareFunctionNorm_congr_ae`.
* {forward}`TauCeti.squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul`,
  {forward}`TauCeti.eLpNorm_eLpNorm_sum_smul_le_mul_squareFunctionNorm`: the two estimates for
  functions on an s-finite measure space, for all exponents.
* {forward}`TauCeti.squareFunctionNorm_le_mul_eLpNorm_sum_smul`,
  {forward}`TauCeti.eLpNorm_sum_smul_le_mul_squareFunctionNorm`: the two estimates for elements of
  the Bochner space $`L^s(\mu; E)`, $`1 \le s < \infty`, over an arbitrary measure space, with the
  random sum measured in $`L^p(P; L^s(\mu; E))`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces II_,
  Springer, 2017, Proposition 6.3.3, pp. 28–29.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω A ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype ι]
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} {μ : Measure A} {ξ : ι → Ω → 𝕜} {f : ι → A → E} {p s : ℝ≥0∞}

/-- The $`L^s(\mu)` norm $`\left\|\left(\sum_i \|f_i\|^2\right)^{1/2}\right\|_{L^s(\mu)}` of the
square function of a finite family of functions. -/
noncomputable def squareFunctionNorm (μ : Measure A) (s : ℝ≥0∞) (f : ι → A → E) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ √(∑ i, ‖f i t‖ ^ 2)) s μ

/-- The defining formula of {name}`TauCeti.squareFunctionNorm`. -/
theorem squareFunctionNorm_def (μ : Measure A) (s : ℝ≥0∞) (f : ι → A → E) :
    squareFunctionNorm μ s f = eLpNorm (fun t ↦ √(∑ i, ‖f i t‖ ^ 2)) s μ := (rfl)

/-- {name}`TauCeti.squareFunctionNorm` only depends on the almost everywhere classes of the
functions, so it may be computed from any representatives, for instance of elements of
$`L^s(\mu; E)`.
-/
theorem squareFunctionNorm_congr_ae {g : ι → A → E} (h : ∀ i, f i =ᵐ[μ] g i) :
    squareFunctionNorm μ s f = squareFunctionNorm μ s g := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_all_iff.2 h] with t ht
  simp only [ht]

/-- The random sum $`(\omega, t) \mapsto \sum_i \xi_i(\omega) f_i(t)` is jointly almost everywhere
strongly measurable. -/
private theorem aestronglyMeasurable_sum_smul
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun z : Ω × A ↦ ∑ i, ξ i z.1 • f i z.2) (P.prod μ) :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    ((hξ i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
      ((hf i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

/-- *Lower square function estimate.* If the random sums $`\sum_i \xi_i c_i` dominate the Euclidean
norm of their coefficients in $`L^{\min p s}(P)` with constant {lean}`a`, then the square function
of {lean}`f` in $`L^s(\mu)` is at most {lean}`a` times the $`L^p(P)` norm of
$`\omega \mapsto \left\|\sum_i \xi_i(\omega) f_i\right\|_{L^s(\mu)}`. -/
theorem squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul [IsProbabilityMeasure P] [SFinite μ]
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {a : ℝ≥0∞} (ha : ∀ c : ι → E, ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) ≤
      a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (min p s) P) :
    squareFunctionNorm μ s f ≤
      a * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P := by
  have hG := aestronglyMeasurable_sum_smul hξ hf
  calc squareFunctionNorm μ s f
      ≤ eLpNorm (fun t ↦ a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) (min p s) P) s μ := by
        refine eLpNorm_mono_eNorm (by fun_prop) fun t ↦ ?_
        rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self]
        exact ha fun i ↦ f i t
    _ = a * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) (min p s) P) s μ :=
        eLpNorm_const_mul_ennreal hG.eLpNorm_prod_left
    _ ≤ a * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) (min p s) P := by
        gcongr
        exact eLpNorm_eLpNorm_swap_le hG (min_le_right _ _)
    _ ≤ a * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P := by
        gcongr
        exact eLpNorm_le_eLpNorm_of_exponent_le (min_le_left _ _)

/-- *Upper square function estimate.* If the random sums $`\sum_i \xi_i c_i` are dominated in
$`L^{\max p s}(P)` by {lean}`b` times the Euclidean norm of their coefficients, then the $`L^p(P)`
norm of $`\omega \mapsto \left\|\sum_i \xi_i(\omega) f_i\right\|_{L^s(\mu)}` is at most {lean}`b`
times the square function of {lean}`f` in $`L^s(\mu)`. -/
theorem eLpNorm_eLpNorm_sum_smul_le_mul_squareFunctionNorm [IsProbabilityMeasure P] [SFinite μ]
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {b : ℝ≥0∞} (hb : ∀ c : ι → E, eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (max p s) P ≤
      b * ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2)) :
    eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P ≤
      b * squareFunctionNorm μ s f := by
  have hG := aestronglyMeasurable_sum_smul hξ hf
  have hG' : AEStronglyMeasurable (fun z : A × Ω ↦ ∑ i, ξ i z.2 • f i z.1) (μ.prod P) :=
    hG.prod_swap
  calc eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P
      ≤ eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) (max p s) P :=
        eLpNorm_le_eLpNorm_of_exponent_le (le_max_left _ _)
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) (max p s) P) s μ :=
        eLpNorm_eLpNorm_swap_le hG' (le_max_right _ _)
    _ ≤ eLpNorm (fun t ↦ b * ‖√(∑ i, ‖f i t‖ ^ 2)‖ₑ) s μ :=
        eLpNorm_mono_eNorm hG'.eLpNorm_prod_right fun t ↦ by
          rw [eNorm_eq_self, eNorm_eq_self, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
          exact hb fun i ↦ f i t
    _ = b * squareFunctionNorm μ s f := by
        have hsq : AEStronglyMeasurable (fun t ↦ √(∑ i, ‖f i t‖ ^ 2)) μ := by fun_prop
        rw [eLpNorm_const_mul_ennreal hsq.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hsq,
          squareFunctionNorm_def]

section Lp

/-- Both sides of the square function estimates for finitely many $`x_i \in L^s(\mu; E)`,
$`s < \infty`, are unchanged when {lean}`μ` is replaced by its restriction to a set on which it is
σ-finite and outside which all $`x_i` vanish; there the random sum is measured by the mixed norm of
its pointwise representative. -/
private theorem exists_sigmaFinite_restrict_eq [Fact (1 ≤ s)] (hs : s ≠ ∞)
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (x : ι → Lp E s μ) :
    ∃ S, SigmaFinite (μ.restrict S) ∧
      squareFunctionNorm (μ.restrict S) s (fun i ↦ x i) = squareFunctionNorm μ s (fun i ↦ x i) ∧
      eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) p P =
        eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • x i t) s (μ.restrict S)) p P := by
  -- The finite sum of the norms lies in `Lˢ(μ)`, so it vanishes outside a σ-finite set `S`.
  have hg : MemLp (fun t ↦ ∑ i, ‖x i t‖) s μ :=
    memLp_finsetSum _ fun i _ ↦ (Lp.memLp (x i)).norm
  obtain ⟨S, hS, hzero, hσ⟩ := (MemLp.aefinStronglyMeasurable hg hs).exists_set_sigmaFinite
  have hx : ∀ᵐ t ∂μ, t ∉ S → ∀ i, x i t = 0 := by
    filter_upwards [(ae_restrict_iff' hS.compl).1 hzero] with t ht htS i
    exact norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ norm_nonneg _).1 (ht htS) i
      (Finset.mem_univ i))
  refine ⟨S, hσ, ?_, ?_⟩
  · simp only [squareFunctionNorm_def]
    refine eLpNorm_restrict_eq_of_ae_compl_eq_zero ?_
    filter_upwards [hx] with t ht htS
    simp [ht htS]
  · have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, ξ i ω • x i) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hξ i).smul_const (x i)
    rw [← eLpNorm_eNorm _ hm]
    congr 1
    ext ω
    rw [Lp.eNorm_sum_smul_eq_eLpNorm, eLpNorm_restrict_eq_of_ae_compl_eq_zero]
    filter_upwards [hx] with t ht htS
    simp [ht htS]

/-- *Lower square function estimate in the Bochner space $`L^s(\mu; E)`.* For $`1 \le s < \infty`
and an arbitrary measure {lean}`μ`, if the random sums $`\sum_i \xi_i c_i` dominate the Euclidean
norm of their coefficients in $`L^{\min p s}(P)` with constant {lean}`a`, then the square function
of finitely many $`x_i \in L^s(\mu; E)` is at most {lean}`a` times the $`L^p(P; L^s(\mu; E))` norm
of $`\sum_i \xi_i x_i`. -/
theorem squareFunctionNorm_le_mul_eLpNorm_sum_smul [Fact (1 ≤ s)] [IsProbabilityMeasure P]
    (hs : s ≠ ∞) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) {a : ℝ≥0∞}
    (ha : ∀ c : ι → E, ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) ≤
      a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (min p s) P) (x : ι → Lp E s μ) :
    squareFunctionNorm μ s (fun i ↦ x i) ≤ a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) p P := by
  obtain ⟨S, hσ, hsq, hsum⟩ := exists_sigmaFinite_restrict_eq hs hξ x
  rw [hsum, ← hsq]
  exact squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul hξ
    (fun i ↦ (Lp.aestronglyMeasurable (x i)).restrict) ha

/-- *Upper square function estimate in the Bochner space $`L^s(\mu; E)`.* For $`1 \le s < \infty`
and an arbitrary measure {lean}`μ`, if the random sums $`\sum_i \xi_i c_i` are dominated in
$`L^{\max p s}(P)` by {lean}`b` times the Euclidean norm of their coefficients, then the
$`L^p(P; L^s(\mu; E))` norm of $`\sum_i \xi_i x_i` is at most {lean}`b` times the square function of
the $`x_i \in L^s(\mu; E)`. -/
theorem eLpNorm_sum_smul_le_mul_squareFunctionNorm [Fact (1 ≤ s)] [IsProbabilityMeasure P]
    (hs : s ≠ ∞) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) {b : ℝ≥0∞}
    (hb : ∀ c : ι → E, eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (max p s) P ≤
      b * ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2)) (x : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) p P ≤ b * squareFunctionNorm μ s (fun i ↦ x i) := by
  obtain ⟨S, hσ, hsq, hsum⟩ := exists_sigmaFinite_restrict_eq hs hξ x
  rw [hsum, ← hsq]
  exact eLpNorm_eLpNorm_sum_smul_le_mul_squareFunctionNorm hξ
    (fun i ↦ (Lp.aestronglyMeasurable (x i)).restrict) hb

end Lp

end TauCeti
