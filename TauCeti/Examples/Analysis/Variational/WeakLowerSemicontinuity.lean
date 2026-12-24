/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.WeakSpace
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
public import TauCeti.Analysis.Variational.BoundedSublevels
public import TauCeti.Topology.Semicontinuity.Sequences
import Mathlib.Analysis.Convex.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: bounded sublevels and weak lower semicontinuity

Examples and counterexamples for bounded sublevels and (sequential) weak lower semicontinuity.

On $`\mathbb{R}`:

* $`u^2` has bounded sublevels
  ({forward (full := TauCeti.VariationalChecks.hasBoundedSublevelsOn_sq)}`hasBoundedSublevelsOn_sq`),
  while $`u^2 - u^4` does not: its sublevel $`\{u^2 - u^4 \le 0\}` contains every $`u` with
  $`|u| \ge 1`
  ({forward (full := TauCeti.VariationalChecks.not_hasBoundedSublevelsOn_sq_sub_pow_four)}`not_hasBoundedSublevelsOn_sq_sub_pow_four`);
* the sum of $`u^2` and $`-u^2` is $`0`, whose sublevels are unbounded
  ({forward (full := TauCeti.VariationalChecks.not_hasBoundedSublevelsOn_sq_add_neg_sq)}`not_hasBoundedSublevelsOn_sq_add_neg_sq`),
  and $`-u^2` is not bounded below
  ({forward (full := TauCeti.VariationalChecks.not_bddBelow_neg_sq)}`not_bddBelow_neg_sq`): the
  bounded-below hypothesis of {name}`TauCeti.HasBoundedSublevelsOn.add_right_of_bddBelow` cannot be
  dropped.

On $`\mathcal{l}^2`, with the unit vectors $`e_n \rightharpoonup 0`
({forward (full := TauCeti.VariationalChecks.tendsto_toWeakSpace_e)}`tendsto_toWeakSpace_e`):

* $`-\|u\|` is norm continuous
  ({forward (full := TauCeti.VariationalChecks.continuous_neg_norm)}`continuous_neg_norm`) but not
  sequentially weakly lower semicontinuous
  ({forward (full := TauCeti.VariationalChecks.not_seqLowerSemicontinuous_neg_norm_comp_toWeakSpace_symm)}`not_seqLowerSemicontinuous_neg_norm_comp_toWeakSpace_symm`),
  since $`-\|e_n\| = -1 < 0`; the norm itself is weakly lower semicontinuous
  ({forward (full := TauCeti.VariationalChecks.lowerSemicontinuous_norm_comp_toWeakSpace_symm)}`lowerSemicontinuous_norm_comp_toWeakSpace_symm`);
* $`\|u\|^2` is weakly lower semicontinuous
  ({forward (full := TauCeti.VariationalChecks.lowerSemicontinuous_norm_sq_comp_toWeakSpace_symm)}`lowerSemicontinuous_norm_sq_comp_toWeakSpace_symm`),
  while the concave $`-\|u\|^2` is not, even sequentially
  ({forward (full := TauCeti.VariationalChecks.not_seqLowerSemicontinuous_neg_norm_sq_comp_toWeakSpace_symm)}`not_seqLowerSemicontinuous_neg_norm_sq_comp_toWeakSpace_symm`).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.VariationalChecks

/-! ## Bounded sublevels on $`\mathbb{R}` -/

/-- $`u^2` has bounded sublevels on $`\mathbb{R}`. -/
theorem hasBoundedSublevelsOn_sq : HasBoundedSublevelsOn (fun u : ℝ ↦ u ^ 2) univ := by
  refine hasBoundedSublevelsOn_iff.2 fun b ↦ ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := √|b|)).subset ?_
  rintro u ⟨-, hu⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (Real.abs_le_sqrt hu).trans (Real.sqrt_le_sqrt (le_abs_self b))

/-- $`u^2 - u^4` does not have bounded sublevels on $`\mathbb{R}`: $`\{u^2 - u^4 \le 0\}` contains
$`|u| \ge 1`. -/
theorem not_hasBoundedSublevelsOn_sq_sub_pow_four :
    ¬ HasBoundedSublevelsOn (fun u : ℝ ↦ u ^ 2 - u ^ 4) univ := by
  intro h
  obtain ⟨R, hR⟩ := (hasBoundedSublevelsOn_iff.1 h 0).subset_closedBall (0 : ℝ)
  have hu : |R| + 1 ∈ {u ∈ (univ : Set ℝ) | u ^ 2 - u ^ 4 ≤ 0} := by
    refine ⟨mem_univ _, ?_⟩
    have h1 : 1 ≤ |R| + 1 := by linarith [abs_nonneg R]
    nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith)]
  have := hR hu
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_abs_self R, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R| + 1)]

/-- The sum of $`u^2` and $`-u^2` does not have bounded sublevels on $`\mathbb{R}`. -/
theorem not_hasBoundedSublevelsOn_sq_add_neg_sq :
    ¬ HasBoundedSublevelsOn (fun u : ℝ ↦ u ^ 2 + -u ^ 2) univ := by
  intro h
  have h0 := hasBoundedSublevelsOn_iff.1 h 0
  have hU : {u ∈ (univ : Set ℝ) | u ^ 2 + -u ^ 2 ≤ 0} = univ := by ext; simp
  rw [hU] at h0
  exact NormedSpace.unbounded_univ ℝ ℝ h0

/-- $`-u^2` is not bounded below on $`\mathbb{R}`. -/
theorem not_bddBelow_neg_sq : ¬ BddBelow (range fun u : ℝ ↦ -u ^ 2) := by
  rintro ⟨m, hm⟩
  have := hm ⟨|m| + 1, rfl⟩
  nlinarith [le_abs_self m, neg_abs_le m, abs_nonneg m]

/-! ### Weak lower semicontinuity on $`\mathcal{l}^2` -/

/-- The unit vectors of $`\mathcal{l}^2`, as a Hilbert basis. -/
noncomputable def e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

/-- The {lean}`n`-th vector of {name}`e` is the {lean}`n`-th unit vector of $`\mathcal{l}^2`. -/
theorem e_apply (n : ℕ) : e n = lp.single 2 n (1 : ℝ) := by
  classical
  rw [← e.repr_symm_single n]
  simp [e, LinearIsometryEquiv.symm_apply_eq]

/-- The unit vectors of $`\mathcal{l}^2` have norm $`1`. -/
@[simp]
theorem norm_e (n : ℕ) : ‖e n‖ = 1 :=
  e.orthonormal.1 n

/-- The unit vectors of $`\mathcal{l}^2` converge weakly to $`0`. -/
theorem tendsto_toWeakSpace_e :
    Tendsto (fun n ↦ toWeakSpace ℝ _ (e n)) atTop (𝓝 (toWeakSpace ℝ _ 0)) :=
  e.orthonormal.tendsto_toWeakSpace_atTop

/-- A function on $`\mathcal{l}^2` that vanishes at $`0` and is at most some $`c < 0` on every
$`e_n` is not sequentially weakly lower semicontinuous. -/
theorem not_seqLowerSemicontinuous_comp_toWeakSpace_symm_of_forall_le_neg
    {f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ} {c : ℝ} (hc : c < 0) (hf0 : f 0 = 0) (hfe : ∀ n, f (e n) ≤ c) :
    ¬ SeqLowerSemicontinuous fun w : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
      f ((toWeakSpace ℝ _).symm w) := by
  intro h
  have hev := seqLowerSemicontinuousAt_iff.1 (seqLowerSemicontinuous_iff.1 h (toWeakSpace ℝ _ 0))
    tendsto_toWeakSpace_e (c / 2) (by simp [hf0]; linarith)
  obtain ⟨n, hn⟩ := hev.exists
  simp only [LinearEquiv.symm_apply_apply] at hn
  linarith [hfe n]

/-- $`-\|u\|` is continuous for the norm topology of $`\mathcal{l}^2`. -/
theorem continuous_neg_norm : Continuous fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -‖u‖ :=
  continuous_norm.neg

/-- $`-\|u\|` is not sequentially weakly lower semicontinuous on $`\mathcal{l}^2`:
$`e_n \rightharpoonup 0` while $`-\|e_n\| = -1 < 0`. -/
theorem not_seqLowerSemicontinuous_neg_norm_comp_toWeakSpace_symm :
    ¬ SeqLowerSemicontinuous fun w : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
      -‖(toWeakSpace ℝ _).symm w‖ :=
  not_seqLowerSemicontinuous_comp_toWeakSpace_symm_of_forall_le_neg (f := fun u ↦ -‖u‖)
    (c := -1) (by norm_num) (by simp) fun n ↦ by simp

/-- The norm of $`\mathcal{l}^2` is weakly lower semicontinuous. -/
theorem lowerSemicontinuous_norm_comp_toWeakSpace_symm :
    LowerSemicontinuous fun w : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
      ‖(toWeakSpace ℝ _).symm w‖ :=
  QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm (convexOn_univ_norm.quasiconvexOn)
    continuous_norm.lowerSemicontinuous

/-- $`\|u\|^2` is weakly lower semicontinuous on $`\mathcal{l}^2`. -/
theorem lowerSemicontinuous_norm_sq_comp_toWeakSpace_symm :
    LowerSemicontinuous fun w : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
      ‖(toWeakSpace ℝ _).symm w‖ ^ 2 :=
  QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
    (ConvexOn.pow convexOn_univ_norm (fun _ _ ↦ norm_nonneg _) 2).quasiconvexOn
    (continuous_norm.pow 2).lowerSemicontinuous

/-- The concave $`-\|u\|^2` is not sequentially weakly lower semicontinuous on $`\mathcal{l}^2`. -/
theorem not_seqLowerSemicontinuous_neg_norm_sq_comp_toWeakSpace_symm :
    ¬ SeqLowerSemicontinuous fun w : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
      -‖(toWeakSpace ℝ _).symm w‖ ^ 2 :=
  not_seqLowerSemicontinuous_comp_toWeakSpace_symm_of_forall_le_neg (f := fun u ↦ -‖u‖ ^ 2)
    (c := -1) (by norm_num) (by simp) fun n ↦ by simp

end TauCeti.VariationalChecks
