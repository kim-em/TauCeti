/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Cauchy.Rectangle
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Topology.MetricSpace.SeparatedBalls
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue theorem on a rectangle and U-shaped contour shifts

For a closed axis-parallel rectangle {forward_lean}`R = Complex.Rectangle z w` with $`z` its lower
left corner, a finite set $`P` in its open interior
$`(\operatorname{re} z, \operatorname{re} w) \times_{\mathbb{C}} (\operatorname{im} z, \operatorname{im} w)`,
and a function $`f : \mathbb{C} \to \mathbb{C}` continuous on $`R \setminus P` and complex
differentiable on
$`(\operatorname{re} z, \operatorname{re} w) \times_{\mathbb{C}} (\operatorname{im} z, \operatorname{im} w) \setminus P`,
the contour integral of $`f` along the counterclockwise boundary
{forward_lean}`Complex.rectBoundary z w` is $`2\pi i` times the sum of the residues of $`f` at $`P`:

$`\int_0^4 \gamma'(t) \cdot f(\gamma(t))\,dt = 2\pi i \cdot \sum_{p \in P} \operatorname{Res}_p f`.

No open neighbourhood of the closed rectangle is required: the four-edge rectangle residue theorem
{forward}`TauCeti.Contour.rectangle_boundary_integral_eq_residues` reduces the four-edge boundary
integral to small circle integrals around $`P` via
{name}`TauCeti.Contour.rectangle_boundary_integral_eq_sum_circleIntegral`, and
{forward}`TauCeti.Contour.classicalResidueTheorem_rectBoundary` derives the
{name}`Complex.rectBoundary` form through {name}`Complex.integral_rectBoundary`. We also provide
finite-height and infinite-line U-shaped contour shifts.

## Main results

* {forward}`TauCeti.Contour.classicalResidueTheorem_rectBoundary`: the residue theorem along
  {forward_lean}`Complex.rectBoundary z w`, assuming only continuity on the closed rectangle off
  $`P` and complex differentiability on its interior off $`P`.
* {forward}`TauCeti.Contour.rectangle_boundary_integral_eq_residues`: the four-edge boundary
  integral of $`f` around $`[\sigma_1, \sigma_2] \times\mathbb{C} [t_1, t_2]` equals
  $`2\pi i \cdot \sum_{p \in P} \operatorname{residue}(f, p)`, under the same hypotheses.
* {forward}`TauCeti.Contour.intervalIntegral_vertical_eq_uShaped_add_two_pi_mul_sum_residue`: the
  finite-height U-shaped identity expressing the right vertical edge in terms of the left vertical
  edge, the horizontal edges, and the enclosed residues.
* {forward}`TauCeti.Contour.integral_vertical_eq_uShaped_add_two_pi_mul_sum_residue`: the
  infinite-line U-shaped contour shift for an arbitrary vertical window $`[t_1, t_2]`.
* {forward}`TauCeti.Contour.integral_vertical_eq_uShaped_symm_add_two_pi_mul_sum_residue`: the
  symmetric $`[-T, T]` form with tail integral over {forward_lean}`{y : ℝ | T < |y|}`.

## References

* L. Ahlfors, _Complex Analysis_, Ch. 4, §5 (the residue theorem and improper integrals).
* E. C. Titchmarsh, _The Theory of Functions_, §3.1 and §9.5.
* S. Lang, _Complex Analysis_ (GTM 103), Ch. VI.
* A. Kontorovich and T. Tao, _PrimeNumberTheoremAnd_ blueprint
  ({url}`https://github.com/AlexKontorovich/PrimeNumberTheoremAnd`), §4.1 (Definitions 4.1.3–4.1.5,
  Lemmas 4.1.1–4.1.4, and Theorem 4.1.2, for simple poles).
-/

public section

open Set Complex Filter MeasureTheory Metric
open scoped Real Interval Topology

namespace TauCeti.Contour

/-- *The rectangle residue theorem in four-edge form.* Let $`\sigma_1 \le \sigma_2`, $`t_1 \le t_2`,
{lean}`P` a finite subset of the open rectangle $`(\sigma_1, \sigma_2) \times\mathbb{C} (t_1, t_2)`,
and $`f : \mathbb{C} \to \mathbb{C}` continuous on the closed rectangle minus {lean}`P` and complex
differentiable on the open rectangle minus {lean}`P`. Then Mathlib's counterclockwise four-edge
boundary integral equals $`2\pi i \cdot \sum_{p \in P} \operatorname{residue}(f, p)`.

No open neighbourhood of the closed rectangle is required, and the points of {lean}`P` may be
singularities of any kind: removable, poles or essential. -/
theorem rectangle_boundary_integral_eq_residues {σ₁ σ₂ t₁ t₂ : ℝ} (hσ : σ₁ ≤ σ₂) (ht : t₁ ≤ t₂)
    {P : Finset ℂ} (hP : ∀ p ∈ P, p ∈ Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂) {f : ℂ → ℂ}
    (hc : ContinuousOn f (Icc σ₁ σ₂ ×ℂ Icc t₁ t₂ \ P))
    (hd : DifferentiableOn ℂ f (Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂ \ P)) :
    (∫ x : ℝ in σ₁..σ₂, f (x + t₁ * I)) - (∫ x : ℝ in σ₁..σ₂, f (x + t₂ * I)) +
        I * (∫ y : ℝ in t₁..t₂, f (σ₂ + y * I)) - I * (∫ y : ℝ in t₁..t₂, f (σ₁ + y * I)) =
      2 * π * I * ∑ p ∈ P, residue f p := by
  let U : Set ℂ := Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨r, hr, hP_ball, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := P) (U := fun _ ↦ U) (fun p hp ↦ hU.mem_nhds (hP p hp))
  have hdisj : (P : Set ℂ).Pairwise fun p q ↦ Disjoint (closedBall p r) (closedBall q r) :=
    fun p hp q hq hne ↦ closedBall_disjoint_closedBall (by linarith [hsep p hp q hq hne])
  have hcirc := rectangle_boundary_integral_eq_sum_circleIntegral hσ ht hr hP_ball hdisj hc hd
  simp only [smul_eq_mul] at hcirc
  rw [hcirc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  refine (circleIntegral_eq_residue (mem_ball_self hr) fun z hz hzp ↦ ?_).trans (smul_eq_mul _ _)
  have hzUP : z ∈ U \ P := ⟨hP_ball p hp hz, fun hzP ↦
    disjoint_left.1 (hdisj hp hzP hzp.symm) hz (mem_closedBall_self hr.le)⟩
  exact hd.analyticAt ((hU.sdiff P.finite_toSet.isClosed).mem_nhds hzUP)

/-- *The classical residue theorem on a rectangle.* Let {lean}`z` be the lower left corner of the
closed rectangle {lean}`Rectangle z w`, and let {lean}`P` be a finite subset of the open rectangle
$`(\operatorname{re} z, \operatorname{re} w) \times_{\mathbb{C}} (\operatorname{im} z, \operatorname{im} w)`.
If $`f : \mathbb{C} \to \mathbb{C}` is continuous on {lean}`Rectangle z w \ P` and complex
differentiable on
$`(\operatorname{re} z, \operatorname{re} w) \times_{\mathbb{C}} (\operatorname{im} z, \operatorname{im} w) \setminus P`,
then the contour integral of {lean}`f` along {lean}`rectBoundary z w` equals
$`2\pi i \cdot \sum_{p \in P} \operatorname{residue}(f, p)`.

No open neighbourhood of the closed rectangle is required, and the points of {lean}`P` may be
singularities of any kind: removable, poles or essential. -/
theorem classicalResidueTheorem_rectBoundary {f : ℂ → ℂ} {P : Finset ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hP : ∀ p ∈ P, p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hc : ContinuousOn f (Rectangle z w \ P))
    (hd : DifferentiableOn ℂ f (Ioo z.re w.re ×ℂ Ioo z.im w.im \ P)) :
    ∫ t in (0 : ℝ)..4, deriv (rectBoundary z w) t • f (rectBoundary z w t) =
      2 * π * I * ∑ p ∈ P, residue f p := by
  have hrect : Rectangle z w = Icc z.re w.re ×ℂ Icc z.im w.im := by
    rw [Rectangle, uIcc_of_le hre, uIcc_of_le him]
  have hfr : ContinuousOn f (frontier (Rectangle z w)) :=
    hc.mono (frontier_rectangle_subset_sdiff fun p hp ↦ hP p (Finset.mem_coe.1 hp))
  rw [integral_rectBoundary hfr]
  simp only [smul_eq_mul]
  exact rectangle_boundary_integral_eq_residues hre him hP (hrect ▸ hc) hd

/-- *Finite-height U-shaped contour identity.* Under the hypotheses of
{name}`rectangle_boundary_integral_eq_residues` (with no integrability hypothesis), the right
vertical edge integral equals the left vertical edge integral plus the horizontal difference
$`(\mathrm{top} - \mathrm{bottom}) / I` plus
$`2\pi \cdot \sum_{p \in P} \operatorname{residue}(f, p)`. -/
theorem intervalIntegral_vertical_eq_uShaped_add_two_pi_mul_sum_residue {σ₁ σ₂ t₁ t₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (ht : t₁ ≤ t₂)
    {P : Finset ℂ} (hP : ∀ p ∈ P, p ∈ Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂) {f : ℂ → ℂ}
    (hc : ContinuousOn f (Icc σ₁ σ₂ ×ℂ Icc t₁ t₂ \ P))
    (hd : DifferentiableOn ℂ f (Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂ \ P)) :
    (∫ y : ℝ in t₁..t₂, f (σ₂ + y * I)) =
      (∫ y : ℝ in t₁..t₂, f (σ₁ + y * I)) +
      ((∫ x : ℝ in σ₁..σ₂, f (x + t₂ * I)) - (∫ x : ℝ in σ₁..σ₂, f (x + t₁ * I))) / I +
      2 * π * ∑ p ∈ P, residue f p := by
  have hrect := rectangle_boundary_integral_eq_residues hσ ht hP hc hd
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  apply mul_left_cancel₀ hI
  rw [mul_add, mul_add, mul_div_cancel₀ _ hI]
  linear_combination hrect

/-- *The U-shaped contour shift on an infinite vertical line.* If {lean}`fun y : ℝ ↦ f (σ₂ + y * I)`
is integrable on $`\mathbb{R}` and {lean}`f` satisfies the hypotheses of
{name}`rectangle_boundary_integral_eq_residues` on
$`[\sigma_1, \sigma_2] \times\mathbb{C} [t_1, t_2]`, then {lean}`∫ y : ℝ, f (σ₂ + y * I)` splits
into the complementary tails {lean}`∫ y in (Icc t₁ t₂)ᶜ, f (σ₂ + y * I)`, the left vertical edge,
the horizontal term $`(\mathrm{top} - \mathrm{bottom}) / I`, and
$`2\pi \cdot \sum_{p \in P} \operatorname{residue}(f, p)`. -/
theorem integral_vertical_eq_uShaped_add_two_pi_mul_sum_residue {σ₁ σ₂ t₁ t₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (ht : t₁ ≤ t₂)
    {P : Finset ℂ} (hP : ∀ p ∈ P, p ∈ Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂) {f : ℂ → ℂ}
    (hc : ContinuousOn f (Icc σ₁ σ₂ ×ℂ Icc t₁ t₂ \ P))
    (hd : DifferentiableOn ℂ f (Ioo σ₁ σ₂ ×ℂ Ioo t₁ t₂ \ P))
    (hint : Integrable (fun y : ℝ ↦ f (σ₂ + y * I))) :
    ∫ y : ℝ, f (σ₂ + y * I) =
      (∫ y in (Icc t₁ t₂)ᶜ, f (σ₂ + y * I)) +
      (∫ y : ℝ in t₁..t₂, f (σ₁ + y * I)) +
      ((∫ x : ℝ in σ₁..σ₂, f (x + t₂ * I)) - (∫ x : ℝ in σ₁..σ₂, f (x + t₁ * I))) / I +
      2 * π * ∑ p ∈ P, residue f p := by
  rw [← integral_add_compl measurableSet_Icc hint, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,
    intervalIntegral_vertical_eq_uShaped_add_two_pi_mul_sum_residue hσ ht hP hc hd]
  ring

/-- *Symmetric U-shaped contour shift on an infinite vertical line.* Specialization of
{name}`integral_vertical_eq_uShaped_add_two_pi_mul_sum_residue` to the symmetric vertical window
$`[-T, T]` ($`0 \le T`), writing the tail set {lean}`(Icc (-T) T)ᶜ` as {lean}`{y : ℝ | T < |y|}` and
the bottom edge as {lean}`fun x : ℝ ↦ f (x - T * I)`. -/
theorem integral_vertical_eq_uShaped_symm_add_two_pi_mul_sum_residue {σ₁ σ₂ T : ℝ}
    (hσ : σ₁ ≤ σ₂) (hT : 0 ≤ T)
    {P : Finset ℂ} (hP : ∀ p ∈ P, p ∈ Ioo σ₁ σ₂ ×ℂ Ioo (-T) T) {f : ℂ → ℂ}
    (hc : ContinuousOn f (Icc σ₁ σ₂ ×ℂ Icc (-T) T \ P))
    (hd : DifferentiableOn ℂ f (Ioo σ₁ σ₂ ×ℂ Ioo (-T) T \ P))
    (hint : Integrable (fun y : ℝ ↦ f (σ₂ + y * I))) :
    ∫ y : ℝ, f (σ₂ + y * I) =
      (∫ y in {y : ℝ | T < |y|}, f (σ₂ + y * I)) +
      (∫ y : ℝ in (-T)..T, f (σ₁ + y * I)) +
      ((∫ x : ℝ in σ₁..σ₂, f (x + T * I)) - (∫ x : ℝ in σ₁..σ₂, f (x - T * I))) / I +
      2 * π * ∑ p ∈ P, residue f p := by
  have hset : (Icc (-T) T)ᶜ = {y : ℝ | T < |y|} := by
    ext y
    simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, ← abs_le, not_le]
  have hbot : (∫ x : ℝ in σ₁..σ₂, f (x + (-T : ℝ) * I)) =
      ∫ x : ℝ in σ₁..σ₂, f (x - T * I) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [sub_eq_add_neg]
  simpa only [hset, hbot] using
    integral_vertical_eq_uShaped_add_two_pi_mul_sum_residue hσ (by linarith) hP hc hd hint

end TauCeti.Contour
