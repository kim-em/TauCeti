/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import TauCeti.Analysis.Normed.Group.Cover
import scripts.DocRoles

set_option doc.verso true

/-!
# Operator norms and sphere nets

Finite nets on the unit spheres of real normed spaces reduce an operator norm into a real inner
product space to finitely many bilinear evaluations. For two nets of radius $`\eta < 1 / 2`, the
loss is the factor $`(1 - 2\eta)^{-1}`, which is $`2` when $`\eta = 1 / 4`.

## Main results

* {forward}`ContinuousLinearMap.abs_real_inner_sub_le`: perturbation estimate for the bilinear form
  $`(v, x) \mapsto \langle v, T(x) \rangle` on pairs of nearby points.
* {forward}`ContinuousLinearMap.opNorm_le_of_isCover_sphere`: the bilinear $`\eta`-net bound for the
  operator norm.
* {forward}`ContinuousLinearMap.one_sub_two_mul_opNorm_le_sup'_of_isCover_sphere`: the same bound by
  the maximum of $`\langle v, T(u) \rangle` without absolute values, for a net of the codomain
  sphere closed under negation.
-/

public section

open Metric

namespace ContinuousLinearMap

/-- Perturbation estimate for the bilinear form $`(v, x) \mapsto \langle v, T(x) \rangle`: if
$`\|x\| \le 1`, $`\|v\| \le 1`, $`\|x - u\| \le \eta` and $`\|y - v\| \le \eta`, then
$`\langle y, T(x) \rangle` and $`\langle v, T(u) \rangle` differ by at most $`2 \eta \|T\|`. -/
theorem abs_real_inner_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) {η : ℝ} {x u : E}
    {y v : F} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hxu : ‖x - u‖ ≤ η) (hyv : ‖y - v‖ ≤ η) :
    |Inner.inner ℝ y (T x) - Inner.inner ℝ v (T u)| ≤ 2 * η * ‖T‖ := by
  have hdecomp :
      Inner.inner ℝ y (T x) - Inner.inner ℝ v (T u) =
        Inner.inner ℝ (y - v) (T x) + Inner.inner ℝ v (T (x - u)) := by
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  have hTxle : ‖T x‖ ≤ ‖T‖ :=
    (T.le_opNorm x).trans (mul_le_of_le_one_right T.opNorm_nonneg hx)
  have hTdiff : ‖T (x - u)‖ ≤ ‖T‖ * η :=
    (T.le_opNorm (x - u)).trans (mul_le_mul_of_nonneg_left hxu T.opNorm_nonneg)
  rw [hdecomp]
  calc
    |Inner.inner ℝ (y - v) (T x) + Inner.inner ℝ v (T (x - u))|
        ≤ |Inner.inner ℝ (y - v) (T x)| + |Inner.inner ℝ v (T (x - u))| := abs_add_le _ _
    _ ≤ ‖y - v‖ * ‖T x‖ + ‖v‖ * ‖T (x - u)‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ η * ‖T‖ + 1 * (‖T‖ * η) :=
      add_le_add (mul_le_mul hyv hTxle (norm_nonneg _) (hxu.trans' (norm_nonneg _)))
        (mul_le_mul hv hTdiff (norm_nonneg _) zero_le_one)
    _ = 2 * η * ‖T‖ := by ring

/-- A bilinear {lean}`η`-net bound for the operator norm. If {lean}`Nₙ` and {lean}`Nₚ` cover the
unit spheres in the domain and codomain with radius $`\eta < 1 / 2`, the points of {lean}`Nₚ` lie in
the closed unit ball, and $`M \ge 0` bounds $`|\langle v, T(u) \rangle|` over $`u \in N_n` and
$`v \in N_p`, then $`\|T\| \le (1 - 2\eta)^{-1} \cdot M`. In particular, $`\eta = 1 / 4` gives the
factor $`2`. -/
theorem opNorm_le_of_isCover_sphere {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F)
    {η : NNReal} (hη : η < (1 / 2 : NNReal)) {Nₙ : Set E} {Nₚ : Set F} {M : ℝ} (hM0 : 0 ≤ M)
    (hNₚ : Nₚ ⊆ closedBall (0 : F) 1)
    (hM : ∀ u ∈ Nₙ, ∀ v ∈ Nₚ, |Inner.inner ℝ v (T u)| ≤ M)
    (hcoverₙ : IsCover η (sphere (0 : E) 1) Nₙ) (hcoverₚ : IsCover η (sphere (0 : F) 1) Nₚ) :
    ‖T‖ ≤ (1 - 2 * (η : ℝ))⁻¹ * M := by
  have hηreal : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
  have hden : 0 < 1 - 2 * (η : ℝ) := by nlinarith
  have hunit : ∀ x : E, ‖x‖ = 1 → ‖T x‖ ≤ M + 2 * (η : ℝ) * ‖T‖ := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hcoverₙ.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hx)
    by_cases hTx : T x = 0
    · rw [hTx]
      have : 0 ≤ M + 2 * (η : ℝ) * ‖T‖ := by positivity
      simpa using this
    · let y : F := ‖T x‖⁻¹ • T x
      have hynorm : ‖y‖ = 1 := by
        simpa only [y, RCLike.ofReal_real_eq_id, id_eq] using
          norm_smul_inv_norm (𝕜 := ℝ) hTx
      have hinner : Inner.inner ℝ y (T x) = ‖T x‖ := by
        dsimp only [y]
        rw [real_inner_smul_self_left]
        field_simp [norm_ne_zero_iff.mpr hTx]
      obtain ⟨v, hv, hyv⟩ := hcoverₚ.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hynorm)
      have herror := T.abs_real_inner_sub_le hx.le (mem_closedBall_zero_iff.mp (hNₚ hv)) hxu hyv
      have htri := abs_sub_abs_le_abs_sub (Inner.inner ℝ y (T x)) (Inner.inner ℝ v (T u))
      have hsample := hM u hu v hv
      have habs : |Inner.inner ℝ y (T x)| = ‖T x‖ := by
        rw [hinner, abs_of_nonneg (norm_nonneg _)]
      linarith
  have hnorm : ‖T‖ ≤ M + 2 * (η : ℝ) * ‖T‖ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hunit
  have hsolve : (1 - 2 * (η : ℝ)) * ‖T‖ ≤ M := by
    nlinarith [hnorm]
  calc
    ‖T‖ = (1 - 2 * (η : ℝ))⁻¹ * ((1 - 2 * (η : ℝ)) * ‖T‖) := by
      field_simp
    _ ≤ (1 - 2 * (η : ℝ))⁻¹ * M :=
      mul_le_mul_of_nonneg_left hsolve (inv_nonneg.mpr hden.le)

/-- A bilinear {lean}`η`-net bound for the operator norm by a maximum. If {lean}`N` and {lean}`P`
cover the unit spheres in the domain and codomain with radius $`\eta < 1 / 2`, and {lean}`P` lies in
the closed unit ball and is closed under negation, then $`(1 - 2\eta) \|T\|` is at most the maximum
of $`\langle v, T(u) \rangle` over $`u \in N` and $`v \in P`. -/
theorem one_sub_two_mul_opNorm_le_sup'_of_isCover_sphere {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F)
    {η : NNReal} (hη : η < (1 / 2 : NNReal)) {N : Finset E} {P : Finset F}
    (hNP : (N ×ˢ P).Nonempty) (hP : (P : Set F) ⊆ closedBall (0 : F) 1)
    (hPneg : ∀ v ∈ P, -v ∈ P) (hcoverₙ : IsCover η (sphere (0 : E) 1) N)
    (hcoverₚ : IsCover η (sphere (0 : F) 1) P) :
    (1 - 2 * (η : ℝ)) * ‖T‖ ≤ (N ×ˢ P).sup' hNP fun p ↦ Inner.inner ℝ p.2 (T p.1) := by
  set M := (N ×ˢ P).sup' hNP fun p ↦ Inner.inner ℝ p.2 (T p.1)
  have hle (u : E) (hu : u ∈ N) (v : F) (hv : v ∈ P) : Inner.inner ℝ v (T u) ≤ M := by
    have h := Finset.le_sup' (fun p : E × F ↦ Inner.inner ℝ p.2 (T p.1)) (b := (u, v))
      (Finset.mem_product.2 ⟨hu, hv⟩)
    simpa only using h
  -- Since `P` is symmetric, the maximum also bounds the absolute values.
  have habs (u : E) (hu : u ∈ N) (v : F) (hv : v ∈ P) : |Inner.inner ℝ v (T u)| ≤ M := by
    have h := hle u hu (-v) (hPneg v hv)
    rw [inner_neg_left] at h
    exact abs_le.2 ⟨by linarith, hle u hu v hv⟩
  obtain ⟨⟨u, v⟩, huv⟩ := id hNP
  obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
  have hT := T.opNorm_le_of_isCover_sphere hη ((abs_nonneg _).trans (habs u hu v hv)) hP habs
    hcoverₙ hcoverₚ
  have hden : 0 < 1 - 2 * (η : ℝ) := by
    have : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
    linarith
  calc (1 - 2 * (η : ℝ)) * ‖T‖ ≤ (1 - 2 * (η : ℝ)) * ((1 - 2 * (η : ℝ))⁻¹ * M) :=
        mul_le_mul_of_nonneg_left hT hden.le
    _ = M := by field_simp

end ContinuousLinearMap
