/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import TauCeti.Analysis.PDE.Vortex.Flux.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.PDE.SeibergWitten.ArgumentPrinciple
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.PDE.Vortex.ModulusBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The cutoff current of a plane vortex

Let $`x` be a plane vortex: in the coordinates of {name}`TauCeti.Vortex.equation`, the connection is
$`a = i b` with $`b = b_1 ds + b_2 dt` ({forward}`TauCeti.Vortex.connectionForm`) and the section is
$`\alpha = 2 (p + i q)`. Its cutoff current $`\Theta = i F_a + d(\chi(|\alpha|^2) \tau)`
({name}`TauCeti.SeibergWitten.cutoffCurrent`) is the current whose slices along the normal discs of
a pseudoholomorphic curve locate the branches of the limiting curve in Taubes's analysis of
large-parameter Seiberg–Witten solutions, where the solutions converge, after dilation, to plane
vortices. This file computes it for a plane vortex and shows that it is a nonnegative density with
compact support whose harmonic moments are those of the counting measure of the zeros.

* *On the frame $`(1, i)`.* A vortex is holomorphic, $`\bar\partial_a \alpha = 0`
  ({forward}`TauCeti.Vortex.covariantDBar_connectionForm_eq_zero`), so with $`s = |\alpha|^2`
  $`\Theta(1, i) = (1 - \chi(s)) (1 - s) / 8 + 2 \chi'(s) |\nabla_1 \alpha|^2`
  ({forward}`TauCeti.Vortex.cutoffCurrent_connectionForm_apply_one_I`). This is nonnegative for a
  nondecreasing cutoff vanishing near $`0` and equal to $`1` above a threshold, because
  $`|\alpha| \le 1` ({forward}`TauCeti.Vortex.cutoffCurrent_connectionForm_apply_one_I_nonneg`). By
  the modulus-potential decomposition $`\chi(s) \tau = d^c H(s)` with
  $`H(s) = \int_1^s \chi(t) / t \, dt`, also $`\Theta(1, i) = (1 - s) / 8 + \Delta(H \circ s) / 2`
  ({forward}`TauCeti.Vortex.cutoffCurrent_connectionForm_apply_one_I_eq_add_laplacian`).
* *Compact support.* If $`\chi = 1` on $`(c, \infty)` with $`c < 1`, then $`\Theta` vanishes where
  $`s > c` ({forward}`TauCeti.Vortex.cutoffCurrent_connectionForm_eq_zero_of_lt`), a neighbourhood
  of infinity when $`|\alpha| \to 1` there
  ({forward}`TauCeti.Vortex.hasCompactSupport_cutoffCurrent_connectionForm`); in particular
  $`\Theta(1, i)` is integrable
  ({forward}`TauCeti.Vortex.integrable_cutoffCurrent_connectionForm_apply_one_I`). For a vortex with
  the degree-$`m` end framing, the support lies within a distance depending only on $`m` and $`c` of
  the zeros ({forward}`TauCeti.Vortex.exists_mem_norm_sub_lt_of_cutoffCurrent_ne_zero`).
* *Moments.* For a smooth harmonic weight $`g`, $`\int g \Theta(1, i) = 2\pi \sum_{a \in D} g(a)`,
  where $`D` is the zero divisor
  ({forward}`TauCeti.Vortex.integral_mul_cutoffCurrent_connectionForm_eq`). This is the argument
  principle for the cutoff current of any section holomorphic for its connection and in the vacuum
  $`|\alpha|^2 > c` near infinity
  ({name}`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq`); the curvature equation
  of the vortex is not used. With $`g = 1` this is the flux $`\int \Theta(1, i) = 2\pi |D|`
  ({forward}`TauCeti.Vortex.integral_cutoffCurrent_connectionForm_apply_one_I`), and every complex
  polynomial weight follows
  ({forward}`TauCeti.Vortex.integral_cutoffCurrent_connectionForm_smul_eval_eq`).

The curvature $`i F_a` has the same holomorphic moments
({name (scope := "TauCeti.Analysis.PDE.Vortex.Flux.Moment")}`TauCeti.Vortex.integral_curvature_smul_eval_eq`),
but its density $`(1 - |\alpha|^2) / 8` is not compactly supported, and it differs from $`\Theta` by
the exact form $`d(\chi(|\alpha|^2) \tau)`, which is of size one on the cores of the vortex.

## Main definitions

* {forward_lean}`TauCeti.Vortex.connectionForm x`: the real connection form $`b_1 ds + b_2 dt` of a
  plane field.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Real Complex InnerProductSpace Laplacian
open scoped ContDiff

namespace TauCeti.Vortex

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}

/-! ### The connection form of a plane field -/

/-- The real connection form $`b = b_1 ds + b_2 dt` of a plane field $`x = (b_1, b_2, p, q)`, whose
connection is $`a = i b`. -/
def connectionForm (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (x z 0 • reCLM + x z 1 • imCLM)

@[simp]
theorem connectionForm_apply (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z v : ℂ) :
    connectionForm x z (fun _ ↦ v) = x z 0 * v.re + x z 1 * v.im := by
  simp [connectionForm]

theorem contDiff_connectionForm {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) :
    ContDiff ℝ n (connectionForm x) := by
  have hc (i : Fin 4) : ContDiff ℝ n fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp (((hc 0).smul contDiff_const).add ((hc 1).smul contDiff_const))

/-- The covariant derivative of the section for the connection form is the plane covariant
derivative {name}`TauCeti.Vortex.covariantDerivative`. -/
theorem covariantDeriv_connectionForm (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z v : ℂ) :
    SeibergWitten.covariantDeriv (connectionForm x) (sectionValue x) z v =
      covariantDerivative x z v := by
  rw [SeibergWitten.covariantDeriv_apply, covariantDerivative_apply, connectionForm_apply,
    real_smul, smul_eq_mul]
  ring

/-- The exterior derivative of the connection form on the frame $`(1, i)` is the curvature
coefficient: $`db(1, i) = \partial_1 b_2 - \partial_2 b_1`. -/
theorem extDeriv_connectionForm_apply_one_I (hx : DifferentiableAt ℝ x z) :
    extDeriv (connectionForm x) z ![1, I] = curvature x z := by
  have hc (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ x w i) z := differentiableAt_euclidean.1 hx i
  have hb : DifferentiableAt ℝ (connectionForm x) z :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).differentiableAt.comp z (((hc 0).smul_const _).add ((hc 1).smul_const _))
  rw [extDeriv_apply_pair_of_differentiableAt hb]
  simp only [connectionForm_apply, one_re, one_im, I_re, I_im, mul_one, mul_zero, add_zero,
    zero_add]
  rw [curvature_apply]

/-! ### The cutoff current of a vortex on the frame $`(1, i)` -/

/-- A vortex is holomorphic: $`\bar\partial_a \alpha = 0` for the complex structure of
$`\mathbb{C}`, where the holomorphicity rows of the vortex equation hold. -/
theorem covariantDBar_connectionForm_eq_zero (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (h₁ : equation x z 1 = 0)
    (h₂ : equation x z 2 = 0) :
    SeibergWitten.covariantDBar (AlmostComplexStructure.ofComplexModule ℂ) (connectionForm x)
      (sectionValue x) z = 0 := by
  ext v
  rw [SeibergWitten.covariantDBar_apply, AlmostComplexStructure.ofComplexModule_apply,
    smul_eq_mul, covariantDeriv_connectionForm, covariantDeriv_connectionForm,
    covariantDerivative_eq_mul_of_equation_eq_zero hp hq h₁ h₂ v,
    covariantDerivative_eq_mul_of_equation_eq_zero hp hq h₁ h₂ (I * v)]
  simp only [zero_apply]
  linear_combination (v * covariantDerivative x z 1 / 2) * I_sq

variable {χ : ℝ → ℝ}

/-- *The cutoff current of a vortex on $`(1, i)`.* With $`s = |\alpha|^2`,
$`\Theta(1, i) = (1 - \chi(s)) (1 - s) / 8 + 2 \chi'(s) |\nabla_1 \alpha|^2`. -/
theorem cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x) (hsol : equation x z = 0)
    (hχ : DifferentiableAt ℝ χ (4 * (x z 2 ^ 2 + x z 3 ^ 2))) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      (1 - χ (4 * (x z 2 ^ 2 + x z 3 ^ 2))) * ((1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8) +
        2 * deriv χ (4 * (x z 2 ^ 2 + x z 3 ^ 2)) * ‖covariantDerivative x z 1‖ ^ 2 := by
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hdx : DifferentiableAt ℝ x z := hx.differentiable (by norm_num) z
  have hpd := (hc 2).differentiable (by norm_num) z
  have hqd := (hc 3).differentiable (by norm_num) z
  have h := SeibergWitten.cutoffCurrent_apply_pair_apply (AlmostComplexStructure.ofComplexModule ℂ)
    (contDiff_sectionValue_of_contDiff hx).contDiffAt
    ((contDiff_connectionForm hx).differentiable (by norm_num) z)
    (by rwa [normSq_sectionValue]) hχ₀ 1
  rw [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul, mul_one,
    covariantDBar_connectionForm_eq_zero hpd hqd (by simp [hsol]) (by simp [hsol]),
    extDeriv_connectionForm_apply_one_I hdx, curvature_apply,
    curvature_eq_of_equation_eq_zero hsol, covariantDeriv_connectionForm,
    normSq_sectionValue] at h
  rw [h]
  simp only [zero_apply, sub_zero, norm_zero]
  ring

/-- *The cutoff current of a vortex is nonnegative on $`(1, i)`*, for a nondecreasing differentiable
cutoff vanishing near $`0` and equal to $`1` on $`(c, \infty)`: $`|\alpha| \le 1`, $`\chi \le 1` and
$`\chi' \ge 0`. -/
theorem cutoffCurrent_connectionForm_apply_one_I_nonneg (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ : Differentiable ℝ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (z : ℂ) :
    0 ≤ SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] := by
  set s := 4 * (x z 2 ^ 2 + x z 3 ^ 2)
  have hs : s ≤ 1 :=
    normSq_le_one_of_tendsto ((contDiff_piLp 2).1 hx 2) ((contDiff_piLp 2).1 hx 3) hsol hlim z
  have hχs : χ s ≤ 1 := (hχm (le_max_left s (c + 1))).trans_eq
    (hχ₁ (Set.mem_Ioi.2 (by simp)))
  rw [cutoffCurrent_connectionForm_apply_one_I hx (hsol z) (hχ _) hχ₀]
  have := hχm.deriv_nonneg (x := s)
  have : 0 ≤ (1 - χ s) * ((1 - s) / 8) := mul_nonneg (by linarith) (by linarith)
  positivity

/-- *The cutoff current of a vortex as a Laplacian.* With $`s = |\alpha|^2` and the modulus
potential $`H(s) = \int_1^s \chi(t) / t \, dt`,
$`\Theta(1, i) = (1 - s) / 8 + \Delta(H \circ s) / 2`: this is
{name}`TauCeti.SeibergWitten.cutoffCurrent_apply_one_I_eq_neg_add_laplacian` for the holomorphic
section of a vortex, whose curvature is $`\operatorname{db}(1, i) = -(1 - s) / 8`. -/
theorem cutoffCurrent_connectionForm_apply_one_I_eq_add_laplacian (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (z : ℂ) :
    SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8 +
        2⁻¹ * Δ (fun w ↦ SeibergWitten.modulusPotential χ (normSq (sectionValue x w))) z := by
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  rw [SeibergWitten.cutoffCurrent_apply_one_I_eq_neg_add_laplacian
      (contDiff_sectionValue_of_contDiff hx)
      (Eventually.of_forall fun w ↦ covariantDBar_connectionForm_eq_zero
        ((hc 2).differentiable (by norm_num) w) ((hc 3).differentiable (by norm_num) w)
        (by simp [hsol w]) (by simp [hsol w])) hχ hχ₀,
    extDeriv_connectionForm_apply_one_I (hx.differentiable (by norm_num) z), curvature_apply,
    curvature_eq_of_equation_eq_zero (hsol z)]
  ring

/-! ### Compact support and the moments of the cutoff current -/

/-- The cutoff current vanishes where $`|\alpha|^2 > c`, if $`\chi = 1` on $`(c, \infty)`: this is
{name}`TauCeti.SeibergWitten.cutoffCurrent_eq_zero_of_lt` for the section of a vortex. -/
theorem cutoffCurrent_connectionForm_eq_zero_of_lt (hx : ContDiff ℝ 2 x) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {c : ℝ} (hχ₁ : EqOn χ 1 (Ioi c)) (hz : c < 4 * (x z 2 ^ 2 + x z 3 ^ 2)) :
    SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z = 0 :=
  SeibergWitten.cutoffCurrent_eq_zero_of_lt (contDiff_sectionValue_of_contDiff hx).contDiffAt hχ₀
    hχ₁ (by rwa [normSq_sectionValue])

/-- *The support of the cutoff current lies near the zeros.* Let {lean}`x` be a smooth plane vortex
with the degree-{lean}`m` end framing and zero divisor {lean}`D`, and let {lean}`χ` vanish near $`0`
and equal $`1` on $`(c, \infty)` with $`c < 1`. A point where the cutoff current is nonzero has
$`|\alpha|^2 \le c`, so it lies within distance $`\sqrt{m (16 m + 1) / (1 - c)}` of a zero; the
bound depends only on {lean}`m` and {lean}`c`. -/
theorem exists_mem_norm_sub_lt_of_cutoffCurrent_ne_zero (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) (D.count ·))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hz : SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ≠ 0) :
    ∃ a ∈ D, ‖z - a‖ < √(m * (16 * m + 1) / (1 - c)) := by
  have hs : 4 * (x z 2 ^ 2 + x z 3 ^ 2) ≤ c := le_of_not_gt fun h ↦
    hz (cutoffCurrent_connectionForm_eq_zero_of_lt (hx.of_le (by simp)) hχ₀ hχ₁ h)
  by_contra! h
  have := one_sub_lt_normSq_of_forall_le_norm_sub hx hsol hframe hD (C := 16 * m + 1)
    (by linarith) (sub_pos.2 hc) h
  linarith

/-- Near infinity, $`|\alpha|^2 > c` for every $`c < 1`, when $`|\alpha| \to 1` at infinity. -/
private theorem eventually_lt_normSq_sectionValue
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {c : ℝ}
    (hc : c < 1) : ∀ᶠ z in cocompact ℂ, c < normSq (sectionValue x z) := by
  simpa only [normSq_sectionValue] using hlim.eventually (lt_mem_nhds hc)

/-- *The cutoff current of a vortex has compact support*, if $`\chi = 1` on $`(c, \infty)` with
$`c < 1`: it vanishes where $`|\alpha|^2 > c`, which holds near infinity. -/
theorem hasCompactSupport_cutoffCurrent_connectionForm (hx : ContDiff ℝ 2 x)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) :
    HasCompactSupport (SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x)) :=
  SeibergWitten.hasCompactSupport_cutoffCurrent (contDiff_sectionValue_of_contDiff hx) hχ₀ hχ₁
    (eventually_lt_normSq_sectionValue hlim hc)

/-- The cutoff current of a $`C^2` field on $`(1, i)` is continuous, for a $`C^1` cutoff vanishing
near $`0`. -/
theorem continuous_cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    Continuous fun z ↦
      SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] :=
  (continuous_eval_const _).comp (SeibergWitten.contDiff_cutoffCurrent (m := 0) (n := 1)
    (contDiff_sectionValue_of_contDiff hx) (contDiff_connectionForm (hx.of_le one_le_two)) hχ hχ₀
    le_rfl).continuous

/-- The cutoff current of a $`C^2` vortex field on $`(1, i)` is integrable, for a $`C^1` cutoff
vanishing near $`0` and equal to $`1` on $`(c, \infty)` with $`c < 1`, when $`|\alpha| \to 1` at
infinity. -/
theorem integrable_cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) :
    Integrable fun z ↦
      SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] :=
  (continuous_cutoffCurrent_connectionForm_apply_one_I hx hχ hχ₀).integrable_of_hasCompactSupport
    ((hasCompactSupport_cutoffCurrent_connectionForm hx hlim hχ₀ hc hχ₁).mono fun z hz h ↦
      hz (by simp [h]))

/-- The hypotheses of the moments of the cutoff current of a holomorphic section, for a $`C^2`
vortex: its connection form is $`C^2`, its section is differentiable and holomorphic. -/
private theorem holomorphicPair_of_equation (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0) :
    ContDiff ℝ 2 (connectionForm x) ∧ Differentiable ℝ (sectionValue x) ∧
      ∀ w, SeibergWitten.covariantDBar (AlmostComplexStructure.ofComplexModule ℂ)
        (connectionForm x) (sectionValue x) w = 0 := by
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  exact ⟨contDiff_connectionForm hx,
    (contDiff_sectionValue_of_contDiff hx).differentiable (by norm_num),
    fun w ↦ covariantDBar_connectionForm_eq_zero ((hc 2).differentiable (by norm_num) w)
      ((hc 3).differentiable (by norm_num) w) (by simp [hsol w]) (by simp [hsol w])⟩

/-- *The moments of the cutoff current of a vortex.* Let {lean}`x` be a $`C^2` vortex on the plane
with $`|\alpha| \to 1` at infinity and zero divisor {lean}`D`, and let {lean}`χ` be a $`C^1` cutoff
vanishing near $`0` and equal to $`1` on $`(c, \infty)` with $`c < 1`. For every smooth harmonic
weight {lean}`g`, $`\int g \Theta(1, i) = 2\pi \sum_{a \in D} g(a)`: the normalized cutoff current
$`\Theta(1, i) / 2\pi` has the same harmonic moments as the counting measure of the zeros. This is
{name}`TauCeti.SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq` for the holomorphic section
of the vortex. -/
theorem integral_mul_cutoffCurrent_connectionForm_eq (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hΔ : Δ g = 0) :
    ∫ z, g z * SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      2 * π * (D.map g).sum :=
  have h := holomorphicPair_of_equation hx hsol
  SeibergWitten.integral_mul_cutoffCurrent_apply_one_I_eq h.1 h.2.1 h.2.2 hD hχ hχ₀ hc hχ₁
    (eventually_lt_normSq_sectionValue hlim hc) hg hΔ

/-- *The flux of the cutoff current of a vortex* is $`2\pi` times the number of zeros, counted with
multiplicity: $`\int \Theta(1, i) = 2\pi |D|`. -/
theorem integral_cutoffCurrent_connectionForm_apply_one_I (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) :
    ∫ z, SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] =
      2 * π * Multiset.card D :=
  have h := holomorphicPair_of_equation hx hsol
  SeibergWitten.integral_cutoffCurrent_apply_one_I h.1 h.2.1 h.2.2 hD hχ hχ₀ hc hχ₁
    (eventually_lt_normSq_sectionValue hlim hc)

/-- *The holomorphic moments of the cutoff current of a vortex.* Under the hypotheses of
{name}`TauCeti.Vortex.integral_mul_cutoffCurrent_connectionForm_eq`, for every complex polynomial
{lean}`P`, $`\int \Theta(1, i) P = 2\pi \sum_{a \in D} P(a)`. -/
theorem integral_cutoffCurrent_connectionForm_smul_eval_eq (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) (P : ℂ[X]) :
    ∫ z, SeibergWitten.cutoffCurrent χ (connectionForm x) (sectionValue x) z ![1, I] • P.eval z =
      2 * π * (D.map fun z ↦ P.eval z).sum :=
  have h := holomorphicPair_of_equation hx hsol
  SeibergWitten.integral_cutoffCurrent_apply_one_I_smul_eval_eq h.1 h.2.1 h.2.2 hD hχ hχ₀ hc hχ₁
    (eventually_lt_normSq_sectionValue hlim hc) P

end TauCeti.Vortex
