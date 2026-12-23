/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeadingEigenvector.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Corollaries
public import TauCeti.Analysis.InnerProductSpace.UnitVector
import scripts.DocRoles

set_option doc.verso true

/-!
# Davis–Kahan for the leading eigenvector

Let $`\Sigma` and $`P` be self-adjoint operators on a finite-dimensional real inner product space,
and let $`\theta` be a unit eigenvector of $`\Sigma`, $`\Sigma \theta = \gamma \theta`, with
$`\langle u, \Sigma u \rangle \le (\gamma - \nu) \|u\|^2` for every $`u \perp \theta`, so that
$`\gamma` is the largest eigenvalue of $`\Sigma` and the gap to the rest of the spectrum is at least
$`\nu > 0`. If $`\|P\| < \nu / 2`, the largest eigenvalue of $`\Sigma + P` is simple: $`\Sigma + P`
has a leading unit eigenvector $`\hat{\theta}`, unique up to sign, and with the sign chosen so that
$`\langle \hat{\theta}, \theta \rangle \ge 0`,

  $`\|\hat{\theta} - \theta\| \le \sqrt{2} \, \|P \theta - \langle \theta, P \theta \rangle \theta\| / (\nu - 2 \|P\|)`.

The quadratic form of $`\Sigma + P` is at most $`(\gamma - \nu + \|P\|) \|u\|^2` on $`\theta^\perp`,
while the largest eigenvalue of $`\Sigma + P` is at least
$`\langle \theta, (\Sigma + P) \theta \rangle \ge \gamma - \|P\|`. So every eigenvalue of
$`\Sigma + P` carried by $`\hat{\theta}^\perp` is at most $`\gamma - \nu + \|P\|`, which gives
simplicity, and the residual Davis–Kahan $`\sin \Theta` theorem for the trial vector $`\theta` with
$`m = \langle \theta, (\Sigma + P) \theta \rangle` and $`\delta = \nu - 2 \|P\|` bounds the sine of
the angle between $`\hat{\theta}` and $`\theta` by the residual
$`(\Sigma + P) \theta - m \theta = P \theta - \langle \theta, P \theta \rangle \theta`. For unit
vectors with nonnegative inner product the chord is at most $`\sqrt{2}` times the sine.

## Main results

* {forward}`IsSelfAdjoint.leading_eigenvector_perturbation`: Davis–Kahan for the leading
  eigenvector.

## References

* M. J. Wainwright, _High-Dimensional Statistics: A Non-Asymptotic Viewpoint_, Cambridge
  University Press, 2019, Theorem 8.5, whose bound has $`2` in place of $`\sqrt{2}`.
* C. Davis, W. M. Kahan, _The rotation of eigenvectors by a perturbation. III_,
  SIAM J. Numer. Anal. *7* (1970), 1–46.
* The main theorem is adapted from lean-CKSD ({url}`https://github.com/bjbraams/lean-CKSD`),
  from its file on high-dimensional eigenvector perturbation,
  the source's main lemma (with constant $`2`).
-/

public section

open scoped RealInnerProductSpace

namespace IsSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *Davis–Kahan for the leading eigenvector* (Wainwright, Thm 8.5, with the sharper constant
$`\sqrt{2}`). If {lean}`θ` is a unit eigenvector of the self-adjoint $`\Sigma` for {lean}`γ`, the
quadratic form of $`\Sigma` on $`\theta^\perp` is at most $`\gamma - \nu`, and the self-adjoint
perturbation {lean}`P` has $`\|P\| < \nu / 2`, then $`\Sigma + P` has a leading unit eigenvector
$`\hat{\theta}` with $`\langle \hat{\theta}, \theta \rangle \ge 0`, unique up to sign, and
$`\|\hat{\theta} - \theta\| \le \sqrt{2} \, \|P \theta - \langle \theta, P \theta \rangle \theta\| / (\nu - 2 \|P\|)`.
No separate hypothesis $`0 < \nu` is needed: it follows from $`\|P\| < \nu / 2`. -/
theorem leading_eigenvector_perturbation {Sig P : E →L[ℝ] E} (hSig : IsSelfAdjoint Sig)
    (hP : IsSelfAdjoint P) {θ : E} (hθ : ‖θ‖ = 1) {γ ν : ℝ} (hγ : Sig θ = γ • θ)
    (hgap : ∀ u, ⟪u, θ⟫ = 0 → ⟪u, Sig u⟫ ≤ (γ - ν) * ‖u‖ ^ 2) (hPν : ‖P‖ < ν / 2) :
    ∃ θh, ((Sig + P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsLeadingUnitEigenvector θh ∧ 0 ≤ ⟪θh, θ⟫ ∧
      (∀ u, ((Sig + P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsLeadingUnitEigenvector u →
        u = θh ∨ u = -θh) ∧
      ‖θh - θ‖ ≤ √2 * ‖P θ - ⟪θ, P θ⟫ • θ‖ / (ν - 2 * ‖P‖) := by
  set A : E →L[ℝ] E := Sig + P
  have hA : (A : E →ₗ[ℝ] E).IsSymmetric := (hSig.add hP).isSymmetric
  have hPq (u : E) : |⟪u, P u⟫| ≤ ‖P‖ * ‖u‖ ^ 2 := by
    calc |⟪u, P u⟫| ≤ ‖u‖ * ‖P u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖P‖ * ‖u‖) := by gcongr; exact P.le_opNorm u
      _ = ‖P‖ * ‖u‖ ^ 2 := by ring
  have hAq (u : E) : ⟪u, A u⟫ = ⟪u, Sig u⟫ + ⟪u, P u⟫ := by
    simp [A, inner_add_right]
  have hperp (u : E) (hu : ⟪u, θ⟫ = 0) : ⟪u, (A : E →ₗ[ℝ] E) u⟫ ≤ (γ - ν + ‖P‖) * ‖u‖ ^ 2 := by
    have := (abs_le.mp (hPq u)).2
    have := hgap u hu
    simp only [ContinuousLinearMap.coe_coe, hAq]
    linarith
  have hm : ⟪θ, A θ⟫ = γ + ⟪θ, P θ⟫ := by
    rw [hAq, hγ, inner_smul_right, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
  have hmlow : γ - ‖P‖ ≤ ⟪θ, A θ⟫ := by
    have := (abs_le.mp (hPq θ)).1
    rw [hθ, one_pow, mul_one] at this
    linarith
  have : Nontrivial E := ⟨⟨θ, 0, by rintro rfl; simp at hθ⟩⟩
  -- a leading unit eigenvector, with the sign chosen so that `⟪θh, θ⟫ ≥ 0`
  obtain ⟨θh, hθh, hsign⟩ : ∃ θh, (A : E →ₗ[ℝ] E).IsLeadingUnitEigenvector θh ∧ 0 ≤ ⟪θh, θ⟫ := by
    obtain ⟨w, hw⟩ := (A : E →ₗ[ℝ] E).exists_isLeadingUnitEigenvector
    rcases le_total 0 ⟪w, θ⟫ with h | h
    · exact ⟨w, hw, h⟩
    · exact ⟨-w, hw.neg, by rw [inner_neg_left]; linarith⟩
  have hb : γ - ‖P‖ ≤ ⟪θh, A θh⟫ :=
    hmlow.trans (by simpa [hθ] using hθh.inner_self_apply_le θ)
  -- every eigenvalue of `A` carried by `θh^⟂` is at most `γ - ν + ‖P‖`
  have hev := fun {y : E} ↦ hθh.le_of_apply_eq_smul hperp (y := y)
  refine ⟨θh, hθh, hsign, fun u hu ↦ hθh.eq_or_eq_neg hA (fun y hy hAy ↦ ?_) hu, ?_⟩
  · by_contra hy0
    have := hev hy0 hy hAy
    simp only [ContinuousLinearMap.coe_coe] at this
    linarith
  -- the residual `sin Θ` bound for the trial vector `θ`
  have hsin := hA.mul_norm_sub_inner_smul_le_norm_apply_sub_smul hθh.norm_eq_one
    (hθh.apply_eq_smul hA) (m := ⟪θ, A θ⟫) (δ := ν - 2 * ‖P‖)
    (fun hy0 hy μ hAy ↦ by
      rw [RCLike.ofReal_real_eq_id, id] at hAy
      linarith [hev hy0 hy hAy]) θ
  simp only [RCLike.ofReal_real_eq_id, id] at hsin
  have hres : A θ - ⟪θ, A θ⟫ • θ = P θ - ⟪θ, P θ⟫ • θ := by
    rw [hm, add_apply, hγ, add_smul]
    abel
  rw [hres] at hsin
  rw [norm_sub_rev, mul_div_assoc]
  refine (TauCeti.norm_sub_le_sqrt_two_mul_norm_sub_inner_smul hθh.norm_eq_one hθ hsign).trans ?_
  gcongr
  rw [le_div_iff₀ (by linarith)]
  linarith

end IsSelfAdjoint
