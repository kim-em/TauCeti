/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation
public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Similarity.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar similarity principle as a similarity factorization

The scalar similarity principle ({module}`TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic`)
makes a real-differentiable solution $`f : \mathbb{C} \to \mathbb{C}` of $`\bar\partial f = a f`,
with $`a` of class $`C^k` for some $`k \ge 1`, holomorphic near each point $`z` after multiplication
by $`\exp (-g)` for a $`C^k` integrating factor $`g`. This file compares it with the vector
similarity principle in the case $`n = 1`: the identity $`f = \exp g \cdot (\exp (-g) \cdot f)` is a
local similarity factorization in the sense of {name}`TauCeti.HasSimilarityFactorizationAt`, with
$`\Phi = \exp g \cdot id` continuous and invertible and $`\sigma = \exp (-g) \cdot f` holomorphic.
No zero of $`f` at $`z` is needed.

The consequences of a factorization from
{module}`TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation` then apply to scalar solutions:

* on an open preconnected domain, a solution vanishing to infinite order at one point vanishes on
  the domain ({forward}`TauCeti.eqOn_zero_of_conjWirtingerDeriv_apply_one_eq_mul_of_forall_isBigO`);
* at each zero $`z_0` of a solution not vanishing near $`z_0`, the exponent $`m` of the scalar power
  factorization
  {forward_lean (ns := TauCeti)}`∀ (f v : ℂ → ℂ) (z₀ w : ℂ) (m : ℕ), f w = (w - z₀) ^ m * v w`
  ({name}`TauCeti.exists_contDiffAt_pow_mul_of_conjWirtingerDeriv_apply_one_eq_mul`) is positive
  ({name}`TauCeti.pos_of_eventually_eq_pow_mul`), $`\|f w\|` is comparable to $`\|w - z_0\|^m`
  ({name}`TauCeti.isTheta_pow_of_eventually_eq_pow_mul`), and $`m` is the analytic order of the
  holomorphic factor $`\sigma` of every similarity factorization $`f = \Phi \sigma` at $`z_0`
  ({name}`TauCeti.analyticOrderAt_eq_of_eventually_eq_pow_mul`).

The comparison of exponents needs no hypothesis on the equation, so it lives with the other
consequences of a factorization in
{module}`TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation`: a power factorization
{forward_lean (ns := TauCeti)}`∀ (f v : ℂ → ℂ) (z₀ w : ℂ) (m : ℕ), f w = (w - z₀) ^ m * v w` at a
zero $`z_0`, with $`v` continuous and nonzero at $`z_0`, is itself a similarity factorization with
$`\Phi = v \cdot id` and $`\sigma = (\cdot - z_0)^m`, and the analytic order of the holomorphic
factor does not depend on the factorization
({name}`TauCeti.analyticOrderAt_eq_of_eventually_eq_clm_apply`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.3.
* I. N. Vekua, _Generalized Analytic Functions_, Chapter I.
-/

public noncomputable section

open Asymptotics Complex Filter Set Topology

namespace TauCeti

variable {k : ℕ∞} {U : Set ℂ} {a f : ℂ → ℂ} {z₀ : ℂ}

/-- *The scalar similarity principle as a similarity factorization.* A real-differentiable solution
of $`\bar\partial f = a f` on an open {lean}`U`, with {lean}`a` of class $`C^k` on {lean}`U` for
some $`k \ge 1`, factors at every point $`z \in U` as $`f = \Phi \sigma`, with
$`\Phi = \exp g \cdot id` for the integrating factor $`g` of
{name}`TauCeti.exists_contDiff_analyticAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul` and
$`\sigma = \exp (-g) \cdot f` holomorphic at {lean}`z`. -/
theorem hasSimilarityFactorizationAt_of_conjWirtingerDeriv_apply_one_eq_mul (hk : 1 ≤ k)
    (hU : IsOpen U) (ha : ContDiffOn ℝ k a U) (hf : DifferentiableOn ℝ f U)
    (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w) {z : ℂ} (hz : z ∈ U) :
    HasSimilarityFactorizationAt f z := by
  obtain ⟨r, hr, -, g, -, -, hΦ, -, hu, hσ, hEq⟩ :=
    exists_scalar_exp_similarity_of_conjWirtingerDeriv_apply_one_eq_mul (p := 1)
      (Ω := ⟨U, hU⟩) hk ha hf heq hz
  exact .of_eqOn_ball hr hΦ (hu z (Metric.mem_ball_self hr)).1 hσ hEq

/-- *Unique continuation from a zero of infinite order* for the scalar equation. On an open
preconnected {lean}`U`, a real-differentiable solution of $`\bar\partial f = a f`, with {lean}`a` of
class $`C^k` on {lean}`U` for some $`k \ge 1`, satisfying $`f = O(\|w - z_0\|^n)` near one point
$`z_0 \in U` for every $`n` vanishes on {lean}`U`. -/
theorem eqOn_zero_of_conjWirtingerDeriv_apply_one_eq_mul_of_forall_isBigO (hk : 1 ≤ k)
    (hU : IsOpen U) (hUc : IsPreconnected U) (ha : ContDiffOn ℝ k a U)
    (hf : DifferentiableOn ℝ f U) (heq : ∀ w ∈ U, conjWirtingerDeriv f w 1 = a w * f w)
    (hz₀ : z₀ ∈ U) (h₀ : ∀ n : ℕ, f =O[𝓝 z₀] fun w ↦ (w - z₀) ^ n) : EqOn f 0 U :=
  eqOn_zero_of_hasSimilarityFactorizationAt_of_forall_isBigO hU hUc hf.continuousOn
    (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_conjWirtingerDeriv_apply_one_eq_mul hk hU ha
      hf heq hz) hz₀ h₀

end TauCeti
