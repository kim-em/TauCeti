/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Normed.Ring.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Projection methods for second-kind equations

Let $`K` be a bounded operator on a normed space $`X`, let $`\lambda \cdot 1 - K` be invertible, and
let $`P` be a bounded projection. The projection method replaces the second-kind equation
$`(\lambda \cdot 1 - K) x = y` by $`(\lambda \cdot 1 - P K) x_n = P y`. When
$`\lambda \cdot 1 - P K` is invertible, the projection solution $`x_n` lies in the range of $`P`,
the error satisfies $`x - x_n = \lambda (\lambda \cdot 1 - P K)^{-1} (x - P x)`, and hence

$`\|\lambda\| / \|\lambda \cdot 1 - P K\| \cdot \|x - P x\| \le \|x - x_n\| \le \|\lambda\| \cdot \|(\lambda \cdot 1 - P K)^{-1}\| \cdot \|x - P x\|`,

so that the projection solution converges exactly as fast as the projection $`P x` of the true
solution. On a Banach space, for projections $`P_n` with $`\|K - P_n K\| \to 0`, the operators
$`\lambda \cdot 1 - P_n K` are eventually invertible with uniformly bounded inverses, so these
bounds hold for all large $`n`. Compactness of $`K` is not needed, only the norm convergence.

## Main results

* {forward}`TauCeti.projection_apply_inverse_eq`: for a bounded projection $`P`, the operator
  {name}`Ring.inverse` of $`\lambda \cdot 1 - P K` maps the range of $`P` into itself.
* {forward}`TauCeti.projection_secondKind_bounds_of_isUnit`: for one projection with
  $`\lambda \cdot 1 - P K` invertible, the range property, the error identity and the two-sided
  bound.
* {forward}`TauCeti.exists_projection_secondKind_bounds`: for projections $`P_n` with
  $`\|K - P_n K\| \to 0` on a Banach space, eventual invertibility with a uniform bound on the
  inverses, and the conclusions above.

## References

* K. E. Atkinson, _The Numerical Solution of Integral Equations of the Second Kind_, Cambridge
  University Press, 1997, Theorem 3.1.1, p. 55.
* K. Atkinson and W. Han, _Theoretical Numerical Analysis_, 3rd ed., Springer, 2009,
  Theorem 12.1.2, p. 479.
* Adapted from
  {forward (full := TauCeti.exists_projection_secondKind_bounds)}`exists_projection_secondKind_bounds`
  and the source's auxiliary lemma on projection-fixed solutions in the file
  NASC/IntegralEquations/Fredholm.lean of https://github.com/bjbraams/lean-NASC.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 X : Type*}

section Seminormed

variable [SeminormedAddCommGroup X]

section NormedField

variable [NormedField 𝕜] [NormedSpace 𝕜 X]

/-- If {lean}`P` is a bounded projection, then {lean}`Ring.inverse (lam • 1 - P * K)` maps the
range of {lean}`P` into itself. When $`\lambda \cdot 1 - P K` is invertible and $`\lambda = 0`, the
invertibility of $`-P K` forces $`P = 1`; when it is not invertible, {name}`Ring.inverse` is $`0`.
-/
theorem projection_apply_inverse_eq {K P : X →L[𝕜] X} (hP : P ∘L P = P) (lam : 𝕜) {z : X}
    (hz : P z = z) :
    P (Ring.inverse (lam • 1 - P ∘L K) z) = Ring.inverse (lam • 1 - P ∘L K) z := by
  set D := lam • 1 - P ∘L K with hD
  by_cases hu : IsUnit D
  swap
  · simp [Ring.inverse_non_unit D hu]
  have hPP (v : X) : P (P v) = P v := congrArg (fun T : X →L[𝕜] X ↦ T v) hP
  by_cases hlam : lam = 0
  · -- for `λ = 0`, `(1 - P) D = 0` with `D` invertible, so `P = 1`
    have h1 : (1 - P) * D = 0 := by
      ext v
      simp [hD, hlam, hPP]
    have h2 : 1 - P = 0 := by
      simpa [mul_assoc, Ring.mul_inverse_cancel D hu] using congrArg (· * Ring.inverse D) h1
    rw [sub_eq_zero] at h2
    simp [← h2]
  · set w := Ring.inverse D z
    have hw : lam • w - P (K w) = z := by
      have h := congrArg (fun T : X →L[𝕜] X ↦ T z) (Ring.mul_inverse_cancel D hu)
      simpa [hD, w] using h
    have hPw : lam • P w - P (K w) = z := by
      have h := congrArg P hw
      rwa [map_sub, map_smul, hPP, hz] at h
    exact smul_right_injective X hlam (sub_left_injective (hPw.trans hw.symm))

end NormedField

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]

/-- *Projection method, one projection.* Let {lean}`P` be a bounded projection and let
$`\lambda \cdot 1 - P K` be invertible. If $`(\lambda \cdot 1 - K) x = y`, the projection solution
$`x_n = (\lambda \cdot 1 - P K)^{-1} (P y)` lies in the range of {lean}`P`, satisfies
$`x - x_n = \lambda (\lambda \cdot 1 - P K)^{-1} (x - P x)`, and
$`\|\lambda\| / \|\lambda \cdot 1 - P K\| \cdot \|x - P x\| \le \|x - x_n\| \le \|\lambda\| \cdot \|(\lambda \cdot 1 - P K)^{-1}\| \cdot \|x - P x\|`.
-/
theorem projection_secondKind_bounds_of_isUnit {K P : X →L[𝕜] X} (hP : P ∘L P = P) {lam : 𝕜}
    (hu : IsUnit (lam • 1 - P ∘L K)) {x y : X} (hxy : (lam • 1 - K) x = y) :
    P (Ring.inverse (lam • 1 - P ∘L K) (P y)) = Ring.inverse (lam • 1 - P ∘L K) (P y) ∧
      x - Ring.inverse (lam • 1 - P ∘L K) (P y) =
        lam • Ring.inverse (lam • 1 - P ∘L K) (x - P x) ∧
      ‖lam‖ / ‖lam • 1 - P ∘L K‖ * ‖x - P x‖ ≤
        ‖x - Ring.inverse (lam • 1 - P ∘L K) (P y)‖ ∧
      ‖x - Ring.inverse (lam • 1 - P ∘L K) (P y)‖ ≤
        ‖lam‖ * ‖Ring.inverse (lam • 1 - P ∘L K)‖ * ‖x - P x‖ := by
  set D := lam • 1 - P ∘L K with hD
  set xn := Ring.inverse D (P y)
  have hPP (z : X) : P (P z) = P z := congrArg (fun T : X →L[𝕜] X ↦ T z) hP
  have hDinv (z : X) : D (Ring.inverse D z) = z := by
    simp [← mul_apply_eq_comp, Ring.mul_inverse_cancel D hu]
  have hinvD (z : X) : Ring.inverse D (D z) = z := by
    simp [← mul_apply_eq_comp, Ring.inverse_mul_cancel D hu]
  -- the error equation `D (x - xₙ) = λ (x - P x)`
  have herr : D (x - xn) = lam • (x - P x) := by
    rw [map_sub, hDinv, ← hxy]
    simp only [hD, sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      map_sub, map_smul, smul_sub]
    abel
  have hid : x - xn = lam • Ring.inverse D (x - P x) := by
    rw [← map_smul, ← herr, hinvD]
  refine ⟨?_, hid, ?_, ?_⟩
  · exact projection_apply_inverse_eq hP lam (hPP y)
  · have h := D.le_opNorm (x - xn)
    rw [herr, norm_smul] at h
    rcases (norm_nonneg D).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0, mul_comm _ ‖D‖]
      exact h
  · rw [hid, norm_smul, mul_assoc]
    gcongr
    exact (Ring.inverse D).le_opNorm _

end Seminormed

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- *Projection methods for second-kind equations.* On a Banach space, let $`P_n` be bounded
projections with $`\|K - P_n K\| \to 0` along a filter, and let $`\lambda \cdot 1 - K` be
invertible. Then eventually $`\lambda \cdot 1 - P_n K` is invertible with uniformly bounded
inverses, and for every solution of $`(\lambda \cdot 1 - K) x = y` the projection solution
$`x_n = (\lambda \cdot 1 - P_n K)^{-1} (P_n y)` lies in the range of $`P_n`, satisfies
$`x - x_n = \lambda (\lambda \cdot 1 - P_n K)^{-1} (x - P_n x)`, and
$`\|\lambda\| / \|\lambda \cdot 1 - P_n K\| \cdot \|x - P_n x\| \le \|x - x_n\| \le \|\lambda\| \cdot \|(\lambda \cdot 1 - P_n K)^{-1}\| \cdot \|x - P_n x\|`.
-/
theorem exists_projection_secondKind_bounds [CompleteSpace X] {ι : Type*} {l : Filter ι}
    {K : X →L[𝕜] X} {P : ι → X →L[𝕜] X} (hproj : ∀ n, P n ∘L P n = P n)
    (hconv : Tendsto (fun n ↦ ‖K - P n ∘L K‖) l (𝓝 0)) {lam : 𝕜}
    (hunit : IsUnit (lam • 1 - K)) :
    ∃ C : ℝ, ∀ᶠ n in l, IsUnit (lam • 1 - P n ∘L K) ∧
      ‖Ring.inverse (lam • 1 - P n ∘L K)‖ ≤ C ∧
      ∀ x y : X, (lam • 1 - K) x = y →
        P n (Ring.inverse (lam • 1 - P n ∘L K) (P n y)) =
            Ring.inverse (lam • 1 - P n ∘L K) (P n y) ∧
          x - Ring.inverse (lam • 1 - P n ∘L K) (P n y) =
            lam • Ring.inverse (lam • 1 - P n ∘L K) (x - P n x) ∧
          ‖lam‖ / ‖lam • 1 - P n ∘L K‖ * ‖x - P n x‖ ≤
            ‖x - Ring.inverse (lam • 1 - P n ∘L K) (P n y)‖ ∧
          ‖x - Ring.inverse (lam • 1 - P n ∘L K) (P n y)‖ ≤
            ‖lam‖ * ‖Ring.inverse (lam • 1 - P n ∘L K)‖ * ‖x - P n x‖ := by
  obtain ⟨u, hu⟩ := hunit
  set M := ‖(↑u⁻¹ : X →L[𝕜] X)‖
  -- `λ • 1 - Pₙ K = u + (K - Pₙ K)`
  have hsplit (n : ι) : lam • 1 - P n ∘L K = ↑u + (K - P n ∘L K) := by
    rw [hu]
    abel
  have hlim : Tendsto (fun n ↦ lam • 1 - P n ∘L K) l (𝓝 (↑u : X →L[𝕜] X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [hsplit] using hconv
  have hsmall : ∀ᶠ n in l, M * ‖K - P n ∘L K‖ < 2⁻¹ := by
    have h := hconv.const_mul M
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  refine ⟨2 * M, ?_⟩
  filter_upwards [hlim (Units.nhds u), hsmall] with n hn hMn
  refine ⟨hn, ?_, fun x y hxy ↦ projection_secondKind_bounds_of_isUnit (hproj n) hn hxy⟩
  rw [hsplit]
  refine (NormedRing.norm_inverse_add_le u (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (↑u⁻¹ : X →L[𝕜] X)]

end TauCeti
