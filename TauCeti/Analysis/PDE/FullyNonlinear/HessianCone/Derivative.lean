/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv
import Mathlib.Topology.Algebra.Order.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of the partial derivatives of $`\sigma_k` on $`\Gamma_k`

For $`\lambda` in the Hessian cone $`\Gamma_{k+1} \subseteq \mathbb{R}^n`, every
$`\sigma_{k;i}(\lambda)`, the $`k`-th elementary symmetric function of the entries of $`\lambda`
other than $`\lambda_i`, is positive
({forward}`TauCeti.eval_update_zero_esymm_pos_of_mem_hessianCone`). Equivalently, the partial
derivatives $`\partial_i \sigma_{k+1} = \sigma_{k;i}` are positive on $`\Gamma_{k+1}`
({forward}`TauCeti.eval_pderiv_esymm_pos_of_mem_hessianCone`). Consequently zeroing a coordinate
sends $`\Gamma_{k+1}` into $`\Gamma_k` ({forward}`TauCeti.update_zero_mem_hessianCone`).

The proof restricts $`\sigma_{k+1}` to the line $`\lambda + t e_i`, on which it is affine,
$`\sigma_{k+1}(\lambda + t e_i) = (\lambda_i + t) \sigma_{k;i}(\lambda) + \sigma_{k+1;i}(\lambda)`.
The coordinate vector $`e_i` lies in the closure of the open convex cone $`\Gamma_{k+1}`, so the
half-line $`t \ge 0` stays in $`\Gamma_{k+1}` ({name}`TauCeti.add_mem_hessianCone_of_nonneg`), where
$`\sigma_{k+1} > 0`; hence the slope $`\sigma_{k;i}(\lambda)` is nonnegative. If it were zero,
$`\sigma_{k+1}` would be the positive constant $`\sigma_{k+1}(\lambda)` on the whole line, and the
line would lie in $`\Gamma_{k+1}`: the set of its points in $`\Gamma_{k+1}` is open, and closed
because a point of the closure of a Gårding cone where the polynomial does not vanish lies in the
cone. But $`\sigma_1(\lambda + t e_i) = \sigma_1(\lambda) + t` is negative for
$`t < -\sigma_1(\lambda)`, while $`\Gamma_{k+1} \subseteq \Gamma_1`.

## References

* J. Spruck, _Geometric aspects of the theory of fully nonlinear elliptic equations_, in
  _Global theory of minimal surfaces_, Clay Math. Proc. 2 (2005), §2.
-/

public section

open Finset MvPolynomial Function

namespace TauCeti

variable {n k : ℕ}

/-- *$`\sigma_{k;i} > 0` on $`\Gamma_{k+1}`.* For $`\lambda` in the Hessian cone $`\Gamma_{k+1}`,
the {lean}`k`-th elementary symmetric function of the entries of $`\lambda` other than $`\lambda_i`
is positive. -/
theorem eval_update_zero_esymm_pos_of_mem_hessianCone {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n (k + 1)) (i : Fin n) :
    0 < eval (update μ i 0) (esymm (Fin n) ℝ k) := by
  set c := eval (update μ i 0) (esymm (Fin n) ℝ k)
  set d := eval (update μ i 0) (esymm (Fin n) ℝ (k + 1))
  have hline (t : ℝ) : eval (μ + t • Pi.single i 1) (esymm (Fin n) ℝ (k + 1)) = (μ i + t) * c + d :=
    eval_add_smul_single_esymm_succ μ i k t
  have hsingle : ∀ t : ℝ, 0 ≤ t → ∀ j, 0 ≤ (t • (Pi.single i 1 : Fin n → ℝ)) j := fun t ht j ↦ by
    by_cases hj : j = i <;> simp [hj, ht]
  -- On the half-line `t ≥ 0` the value `(μᵢ + t) c + d` of `σ_{k+1}` is positive.
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < (μ i + t) * c + d := by
    rw [← hline]
    exact mem_hessianCone.1 (add_mem_hessianCone_of_nonneg hμ (hsingle t ht)) (k + 1)
      (mem_Icc.2 ⟨by omega, le_rfl⟩)
  -- So the slope `c` is nonnegative: for `c < 0` the value would tend to `-∞`.
  have hc : 0 ≤ c := by
    by_contra! hc
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (μ i + t) * c + d) Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_add_const_right _ d
        ((Filter.tendsto_atTop_add_const_left _ (μ i) Filter.tendsto_id).atTop_mul_const_of_neg hc)
    obtain ⟨t, ht, hneg⟩ :=
      ((Filter.eventually_ge_atTop 0).and (hlim.eventually_lt_atBot 0)).exists
    exact (hpos t ht).not_gt hneg
  refine hc.lt_of_ne fun hc0 ↦ ?_
  -- If `c = 0`, the whole line lies in `Γ_{k+1}`, since `σ_{k+1}` is a positive constant on it.
  have hkn : k + 1 ≤ n := le_of_mem_hessianCone hμ
  have hd : 0 < d := by simpa [← hc0] using hpos 0 le_rfl
  have hf : Continuous fun t : ℝ ↦ μ + t • (Pi.single i 1 : Fin n → ℝ) := by fun_prop
  set S := {t : ℝ | μ + t • (Pi.single i 1 : Fin n → ℝ) ∈ hessianCone n (k + 1)}
  have hS : IsClopen S := by
    refine ⟨isClosed_of_closure_subset fun t ht ↦ ?_, (isOpen_hessianCone n (k + 1)).preimage hf⟩
    have hcl := map_mem_closure hf ht fun _ h ↦ h
    rw [Set.mem_ofPred_eq, ← gardingCone_esymm_eq_hessianCone]
    rw [← gardingCone_esymm_eq_hessianCone] at hcl
    refine (isHyperbolic_esymm (σ := Fin n) (by simpa using hkn)).mem_gardingCone_of_mem_closure
      hcl ?_
    rw [hline, ← hc0, mul_zero, zero_add]
    exact hd.ne'
  have hall := hS.eq_univ ⟨0, by simpa [S] using hμ⟩
  -- But `σ_1` is negative far along the line in the direction `-eᵢ`.
  have hmem : μ + (-(∑ j, μ j) - 1) • (Pi.single i 1 : Fin n → ℝ) ∈ hessianCone n (k + 1) := by
    simpa [S] using (hall ▸ Set.mem_univ _ : -(∑ j, μ j) - 1 ∈ S)
  have := sum_pos_of_mem_hessianCone (by omega) hmem
  simp [Finset.sum_add_distrib, Pi.single_apply] at this
  linarith

/-- *$`\partial_i \sigma_{k+1} > 0` on $`\Gamma_{k+1}`.* The partial derivatives of the elementary
symmetric polynomial $`\sigma_{k+1}` are positive on the Hessian cone $`\Gamma_{k+1}`. -/
theorem eval_pderiv_esymm_pos_of_mem_hessianCone {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n (k + 1)) (i : Fin n) :
    0 < eval μ (pderiv i (esymm (Fin n) ℝ (k + 1))) := by
  rw [eval_pderiv_esymm_succ]
  exact eval_update_zero_esymm_pos_of_mem_hessianCone hμ i

/-- Zeroing a coordinate sends $`\Gamma_{k+1}` into $`\Gamma_k`. -/
theorem update_zero_mem_hessianCone {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n (k + 1)) (i : Fin n) :
    update μ i 0 ∈ hessianCone n k :=
  mem_hessianCone.mpr fun _ hj ↦ eval_update_zero_esymm_pos_of_mem_hessianCone
    (hessianCone_subset_hessianCone (Nat.succ_le_succ (mem_Icc.mp hj).2) hμ) i

end TauCeti
