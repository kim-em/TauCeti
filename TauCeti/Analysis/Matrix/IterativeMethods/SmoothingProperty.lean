/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
public import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid
import scripts.DocRoles

set_option doc.verso true

/-!
# The smoothing and approximation properties and two-grid convergence

Hackbusch's convergence proof for the two-grid method separates two estimates. The *smoothing
property* of a level hierarchy says that $`\nu` smoothing steps make the residual small relative to
the scale of the system:
$`\|A_{\mathcal{l}} S_{\mathcal{l}}^{\nu}\| \le \eta(\nu) \|A_{\mathcal{l}}\|` at every fine level,
for a nonnegative function $`\eta` tending to $`0`. The _approximation property_ says that the
coarse-grid inverse approximates the fine-grid inverse to the inverse scale of the system:
$`\|A_{\mathcal{l}}\| \|A_{\mathcal{l}}^{-1} - p_{\mathcal{l}-1} A_{\mathcal{l}-1}^{-1} r_{\mathcal{l}-1}\| \le C_A`
at every fine level. Neither estimate involves the other's operator, and the factorization
$`M^{TG}(\nu, 0) = (A^{-1} - p A_c^{-1} r) (A S^{\nu})` of the two-grid matrix combines them into
the level-independent bound $`\|M^{TG}(\nu, 0)\| \le C_A \eta(\nu)`. In particular, enough smoothing
steps make the two-grid method contract by any prescribed factor, uniformly in the level.

The smoothing property holds for Richardson's iteration with damping $`\|A_{\mathcal{l}}\|^{-1}` on
a hierarchy of positive semidefinite matrices, with Hackbusch's smoothing function $`\eta_0`.

All norms are the $`\mathcal{l}^2` operator norms of the scoped instances enabled by
{syntax command}`open scoped Matrix.Norms.L2Operator`.

## Main definitions

* {forward}`TauCeti.LevelHierarchy.HasSmoothingProperty` of $`H` and $`\eta`: $`\eta \ge 0`,
  $`\eta(\nu) \to 0`, and
  $`\|A_{\mathcal{l}+1} S_{\mathcal{l}+1}^{\nu}\| \le \eta(\nu) \|A_{\mathcal{l}+1}\|` at every fine
  level $`\mathcal{l} + 1`.
* {forward}`TauCeti.LevelHierarchy.HasApproximationProperty` of $`H` and $`C_A`:
  $`\|A_{\mathcal{l}+1}\| \|A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}\| \le C_A`
  at every fine level $`\mathcal{l} + 1`.

## Main results

* {forward}`TauCeti.LevelHierarchy.norm_twoGridMatrix_zero_le`: at one level, the smoothing and
  approximation estimates give $`\|M^{TG}(\nu, 0)\| \le C_A \eta(\nu)`.
* {forward}`TauCeti.LevelHierarchy.norm_twoGridMatrix_le`: *two-grid convergence*. Under the
  smoothing and approximation properties, $`\|M^{TG}(\nu, 0)\| \le C_A \eta(\nu)` at every level,
  and for every $`\zeta > 0` there is $`\nu_0` with $`\|M^{TG}(\nu, 0)\| \le \zeta` for all
  $`\nu \ge \nu_0` and all levels.
* {forward}`TauCeti.LevelHierarchy.hasSmoothingProperty_richardson`: Richardson's iteration with
  damping $`\|A_{\mathcal{l}}\|^{-1}` on positive semidefinite level matrices has the smoothing
  property with $`\eta_0`.

## References

* Wolfgang Hackbusch, _Iterative Solution of Large Sparse Systems of Equations_, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: Definition 11.25 with (11.58a–c), p. 294, for
  the smoothing property; (11.55a,b), p. 293, and Theorem 11.27, p. 294, for Richardson's
  iteration; (11.63), p. 298, for the approximation property; and Theorem 11.35, p. 301, for
  two-grid convergence.
* The two-grid bound $`\|(1 - B A) S^{\nu}\| \le C_A \eta(\nu)` for a unit $`A` of a normed ring is
  the theorem stating it in Bastiaan J. Braams's lean-NASC, [NASC/Multilevel.lean][Multilevel] at
  commit 609a366 (https://github.com/bjbraams/lean-NASC).

[Multilevel]: https://github.com/bjbraams/lean-NASC/blob/609a3666274affdcb167952718103215fe94431e/NASC/Multilevel.lean
-/

public section

open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TauCeti

namespace LevelHierarchy

variable {𝕜 : Type*} [RCLike 𝕜] (H : LevelHierarchy 𝕜)

/-- The *smoothing property* of a level hierarchy (Hackbusch, Definition 11.25, with no upper bound
on the number of smoothing steps): the smoothing function {lean}`η` is nonnegative and tends to
$`0`, and $`\nu` smoothing steps satisfy
$`\|A_{\mathcal{l}+1} S_{\mathcal{l}+1}^{\nu}\| \le \eta(\nu) \|A_{\mathcal{l}+1}\|` at every fine
level $`\mathcal{l} + 1`. -/
structure HasSmoothingProperty (η : ℕ → ℝ) : Prop where
  /-- The smoothing function is nonnegative. -/
  nonneg : ∀ ν, 0 ≤ η ν
  /-- The smoothing function tends to $`0`. -/
  tendsto : Tendsto η atTop (𝓝 0)
  /-- The smoothing estimate
  $`\|A_{\mathcal{l}+1} S_{\mathcal{l}+1}^{\nu}\| \le \eta(\nu) \|A_{\mathcal{l}+1}\|` at every fine
  level. -/
  norm_mul_smoother_pow_le :
    ∀ ν ℓ, ‖H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν‖ ≤ η ν * ‖H.A (ℓ + 1)‖

/-- The *approximation property* of a level hierarchy (Hackbusch, (11.63)), written without
division:
$`\|A_{\mathcal{l}+1}\| \|A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}\| \le C_A`
at every fine level $`\mathcal{l} + 1`. -/
structure HasApproximationProperty (C_A : ℝ) : Prop where
  /-- The approximation estimate at every fine level. -/
  norm_mul_norm_le :
    ∀ ℓ, ‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A

variable {H}

/-- A larger constant keeps the approximation property. -/
theorem HasApproximationProperty.mono {C C' : ℝ} (h : H.HasApproximationProperty C)
    (hC : C ≤ C') : H.HasApproximationProperty C' :=
  ⟨fun ℓ ↦ (h.norm_mul_norm_le ℓ).trans hC⟩

/-- *The one-level two-grid bound* (Hackbusch, proof of Theorem 11.35). If the fine matrix
$`A_{\mathcal{l}+1}` is invertible,
$`\|A_{\mathcal{l}+1} S_{\mathcal{l}+1}^{\nu}\| \le \eta \|A_{\mathcal{l}+1}\|` with $`\eta \ge 0`
and
$`\|A_{\mathcal{l}+1}\| \|A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}\| \le C_A`,
then $`\|M^{TG}(\nu, 0)\| \le C_A \eta`. -/
theorem norm_twoGridMatrix_zero_le {ν ℓ : ℕ} {η C_A : ℝ} (hunit : IsUnit (H.A (ℓ + 1)))
    (hη : 0 ≤ η)
    (hS : ‖H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν‖ ≤ η * ‖H.A (ℓ + 1)‖)
    (hA : ‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A) :
    ‖H.twoGridMatrix ν 0 ℓ‖ ≤ C_A * η := by
  rw [H.twoGridMatrix_zero_eq ν ℓ hunit]
  calc _ ≤ ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ *
        ‖H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν‖ := norm_mul_le _ _
    _ ≤ ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ * (η * ‖H.A (ℓ + 1)‖) := by
        gcongr
    _ = (‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖) * η := by ring
    _ ≤ C_A * η := by gcongr

/-- *Two-grid convergence* (Hackbusch, Theorem 11.35). If every fine level matrix is invertible,
then under the smoothing and approximation properties, $`\|M^{TG}(\nu, 0)\| \le C_A \eta(\nu)` at
every level, and for every $`\zeta > 0` there is $`\nu_0` with $`\|M^{TG}(\nu, 0)\| \le \zeta` for
all $`\nu \ge \nu_0` and all levels. -/
theorem norm_twoGridMatrix_le {η : ℕ → ℝ} {C_A : ℝ} (hunit : ∀ ℓ, IsUnit (H.A (ℓ + 1)))
    (hS : H.HasSmoothingProperty η) (hA : H.HasApproximationProperty C_A) :
    (∀ ν ℓ, ‖H.twoGridMatrix ν 0 ℓ‖ ≤ C_A * η ν) ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ ν₀, ∀ ν ≥ ν₀, ∀ ℓ, ‖H.twoGridMatrix ν 0 ℓ‖ ≤ ζ := by
  have hbound : ∀ ν ℓ, ‖H.twoGridMatrix ν 0 ℓ‖ ≤ C_A * η ν := fun ν ℓ ↦
    norm_twoGridMatrix_zero_le (hunit ℓ) (hS.nonneg ν) (hS.norm_mul_smoother_pow_le ν ℓ)
      (hA.norm_mul_norm_le ℓ)
  refine ⟨hbound, fun ζ hζ ↦ ?_⟩
  have hlim : Tendsto (fun ν ↦ C_A * η ν) atTop (𝓝 0) := by
    simpa using hS.tendsto.const_mul C_A
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hζ))
  exact ⟨ν₀, fun ν hν ℓ ↦ (hbound ν ℓ).trans (hν₀ ν hν)⟩

/-- *Richardson smoothing* (Hackbusch, Theorem 11.27). If every fine level matrix is positive
semidefinite and the smoother there is Richardson's iteration with damping
$`\|A_{\mathcal{l}+1}\|^{-1}`, the smoothing property holds with Hackbusch's smoothing function
$`\eta_0`. -/
theorem hasSmoothingProperty_richardson (hA : ∀ ℓ, (H.A (ℓ + 1)).PosSemidef)
    (hN : ∀ ℓ, H.N (ℓ + 1) = (‖H.A (ℓ + 1)‖⁻¹ : ℝ) • 1) :
    H.HasSmoothingProperty richardsonEta where
  nonneg ν := (richardsonEta_pos ν).le
  tendsto := tendsto_richardsonEta
  norm_mul_smoother_pow_le ν ℓ := by
    rw [smoother_def, hN, Matrix.smul_mul, Matrix.one_mul]
    exact (hA ℓ).norm_mul_one_sub_inv_norm_smul_pow_le ν

end LevelHierarchy

end TauCeti
