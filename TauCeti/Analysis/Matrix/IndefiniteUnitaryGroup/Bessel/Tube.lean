/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousBallVolume
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Haar
import scripts.DocRoles

set_option doc.verso true

/-!
# Tubes along the group $`U^0` of the real group $`G_1`

Let $`G_1` be the unitary group of the split form of $`\operatorname{diag}(1_{\kappa}, -1)` over
$`\mathbb{C}`, with basis of size $`r` =
{forward_lean (ns := TauCeti)}`Fintype.card (BesselIndex ϱ κ)`, let $`U^0` =
{forward_lean (ns := TauCeti)}`besselU0 ϱ (middleGram (κ := κ) 1)` be its subgroup of elements that
are block unitriangular for the levels and fix the frame, with the Haar measure $`\mu^0` =
{forward_lean (ns := TauCeti)}`besselU0Volume ϱ κ 1`, and let $`B(\rho)` =
{forward_lean (ns := TauCeti)}`homogeneousBall ϱ κ 1 ρ` be the homogeneous balls of $`U^0`. Norms
are $`\mathcal{l}^2` operator norms of matrices.

For $`T \ge 2r` this file builds a *tube* of size $`T` ({forward}`TauCeti.IsBesselTube`): a compact
$`B \subseteq G_1` and a measurable $`\Omega \subseteq U^0` with $`0 < \mu^0(\Omega) < \infty`,
$`\|y\| \le T^{10}` on $`B`, $`uy \in B` for $`u \in \Omega` and $`\|y\| \le T`, and
$`\mu^0\{u : uy \in B\} \le 3\,\mu^0(\Omega)` for every $`y \in G_1`.

The base is $`\Omega = B(\rho)` for $`\rho = r^2 T^2`, and $`B = B(\rho) \cdot \{\|y\| \le T\}`. If
$`uy = sz` and $`vy = s'z'` with $`s, s' \in B(\rho)` and $`\|z\|, \|z'\| \le T`, then
$`v (s^{-1}u)^{-1} = s' (z' z^{-1})`, where $`z' z^{-1} \in U^0` has norm at most $`T^2` and so lies
in $`B(T^2)`. Hence a right translate of the slice $`\{u : uy \in B\}` lies in $`B(\rho + T^2)`, and
right invariance and {name}`TauCeti.besselU0Volume_homogeneousBall_add_le` give
$`\mu^0\{u : uy \in B\} \le \mu^0(B(\rho + T^2)) \le 3\,\mu^0(\Omega)`.

## Main results

* {forward}`TauCeti.besselU0Volume_setOf_mul_mem_le`:
  $`\mu^0\{u : uy \in B(\rho) \cdot \{\|g\| \le T\}\} \le \mu^0(B(\rho + T^2))`.
* {forward}`TauCeti.exists_isBesselTube`: tubes of size $`T` exist for $`T \ge 2r`.

## References

* The statements and proofs are adapted from the Lean project grh-lean
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [grh/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean][UnipotentHaarMeasure],
  declarations the source's lemma on membership in homogeneous balls of products, the source's tube
  structure and the source's tube existence theorem. There the norm bound on $`B(\rho)` is
  $`(1 + \rho)^2` and tubes are built for $`T \ge 8r`; here
  {name}`TauCeti.norm_le_of_mem_homogeneousBall` gives $`r (1 + \rho)^2`, which is enough for
  $`T^{10}` when $`T \ge 2r`.
* H. Xue, _Bessel models for real unitary groups: the tempered case_, Duke Math. J. 172 (2023).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[UnipotentHaarMeasure]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean
-/

public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Pointwise

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "G₁" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "U⁰" => besselU0 ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "⌜" g "⌝" =>
  ((g : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

variable [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]

variable (ϱ κ) in
/-- $`B \subseteq G_1` is a *tube of size {lean}`T`* along $`U^0` with base $`\Omega \subseteq U^0`:
{lean}`B` is compact, {lean}`Ω` is measurable of positive finite measure $`\mu^0(\Omega)`, the
elements of {lean}`B` have operator norm at most $`T^{10}`, {lean}`B` contains $`uy` for
$`u \in \Omega` and $`\|y\| \le T`, and $`\mu^0\{u : uy \in B\} \le 3\,\mu^0(\Omega)` for every
$`y \in G_1`. -/
structure IsBesselTube (T : ℝ) (B : Set G₁) (Ω : Set U⁰) : Prop where
  /-- The tube is compact. -/
  isCompact : IsCompact B
  /-- The base is measurable. -/
  measurableSet : MeasurableSet Ω
  /-- The base has positive measure. -/
  measure_pos : 0 < besselU0Volume ϱ κ 1 Ω
  /-- The base has finite measure. -/
  measure_lt_top : besselU0Volume ϱ κ 1 Ω < ⊤
  /-- The elements of the tube have norm at most $`T^{10}`. -/
  norm_le : ∀ y ∈ B, ‖⌜y⌝‖ ≤ T ^ 10
  /-- The tube contains $`u \cdot y` for {lean}`u` in the base and $`\|y\| \le T`. -/
  mul_mem : ∀ u ∈ Ω, ∀ y : G₁, ‖⌜y⌝‖ ≤ T → (u : G₁) * y ∈ B
  /-- The $`u \in U^0` with $`u \cdot y \in B` have measure at most three times that of the base. -/
  measure_slice_le : ∀ y : G₁,
    besselU0Volume ϱ κ 1 {u : U⁰ | (u : G₁) * y ∈ B} ≤ 3 * besselU0Volume ϱ κ 1 Ω

/-- *Slices of $`B(\rho) \cdot \{\|g\| \le T\}`.* For every $`y \in G_1`, the $`u \in U^0` with
$`uy \in B(\rho) \cdot \{\|g\| \le T\}` have measure at most $`\mu^0(B(\rho + T^2))`. -/
theorem besselU0Volume_setOf_mul_mem_le [BorelSpace U⁰] (ρ T : ℝ) (y : G₁) :
    besselU0Volume ϱ κ 1
        {u : U⁰ | (u : G₁) * y ∈ homogeneousBall ϱ κ 1 ρ * {g : G₁ | ‖⌜g⌝‖ ≤ T}} ≤
      besselU0Volume ϱ κ 1 (Subtype.val ⁻¹' homogeneousBall ϱ κ 1 (ρ + T ^ 2)) := by
  rcases (Set.eq_empty_or_nonempty {u : U⁰ | (u : G₁) * y ∈
    homogeneousBall ϱ κ 1 ρ * {g : G₁ | ‖⌜g⌝‖ ≤ T}}) with hS | ⟨u, s, hs, z, hz, huy⟩
  · simp [hS]
  simp only at huy
  -- if `uy = sz`, right translation by `(s⁻¹u)⁻¹` carries the set into `B(ρ + T²)`
  have hmat (a b : G₁) : ⌜a * b⌝ = ⌜a⌝ * ⌜b⌝ := by simp
  let g : U⁰ := ⟨s⁻¹ * u, mul_mem (inv_mem (mem_homogeneousBall.mp hs).1) u.property⟩
  have h1 : (u : G₁)⁻¹ * s = y * z⁻¹ :=
    eq_mul_inv_of_mul_eq (by rw [mul_assoc, huy, inv_mul_cancel_left])
  have hsub : {u : U⁰ | (u : G₁) * y ∈ homogeneousBall ϱ κ 1 ρ * {g : G₁ | ‖⌜g⌝‖ ≤ T}} ⊆
      (fun v ↦ v * g⁻¹) ⁻¹' (Subtype.val ⁻¹' homogeneousBall ϱ κ 1 (ρ + T ^ 2)) := by
    rintro v ⟨s', hs', z', hz', hvy⟩
    simp only at hvy
    have heq : ((v * g⁻¹ : U⁰) : G₁) = s' * (z' * z⁻¹) :=
      calc ((v * g⁻¹ : U⁰) : G₁) = v * ((u : G₁)⁻¹ * s) := by simp [g, _root_.mul_inv_rev]
        _ = s' * (z' * z⁻¹) := by rw [h1, ← mul_assoc, ← hvy, mul_assoc]
    have hw : z' * z⁻¹ ∈ U⁰ := by
      rw [show z' * z⁻¹ = s'⁻¹ * ((v * g⁻¹ : U⁰) : G₁) by rw [heq, inv_mul_cancel_left]]
      exact mul_mem (inv_mem (mem_homogeneousBall.mp hs').1) (v * g⁻¹).property
    have hn : ‖⌜z' * z⁻¹⌝‖ ≤ T ^ 2 := by
      rw [hmat, sq]
      refine (l2_opNorm_mul _ _).trans
        (mul_le_mul hz' ?_ (norm_nonneg _) ((norm_nonneg _).trans hz'))
      rwa [InvMemClass.coe_inv, norm_val_inv_of_mem_unitaryGroupOf
        splitGram_middleGram_one_mem_unitary z.property]
    simp only [Set.mem_preimage]
    rw [heq]
    exact homogeneousBall_mul_subset ρ (T ^ 2)
      (Set.mul_mem_mul hs' (mem_homogeneousBall_of_norm_le hw hn))
  calc _ ≤ besselU0Volume ϱ κ 1 ((fun v ↦ v * g⁻¹) ⁻¹'
        (Subtype.val ⁻¹' homogeneousBall ϱ κ 1 (ρ + T ^ 2))) := measure_mono hsub
    _ = _ := measure_preimage_mul_right _ _ _

/-- *Tubes exist.* For $`T \ge 2r`, where $`r` is the size of the basis, there are a compact
$`B \subseteq G_1` and a measurable $`\Omega \subseteq U^0` forming a tube of size {lean}`T`
({name}`TauCeti.IsBesselTube`). One can take $`\Omega = B(r^2 T^2)` and
$`B = \Omega \cdot \{\|y\| \le T\}`. -/
theorem exists_isBesselTube [BorelSpace U⁰] {T : ℝ}
    (hT : 2 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ T) :
    ∃ (B : Set G₁) (Ω : Set U⁰), IsBesselTube ϱ κ T B Ω := by
  set r : ℝ := (Fintype.card (BesselIndex ϱ κ) : ℝ) with hr_def
  have hr : 1 ≤ r := by
    rw [hr_def, Nat.one_le_cast]
    exact Fintype.card_pos_iff.2 ⟨BesselIndex.z ϱ κ⟩
  have hT2 : 2 ≤ T := by linarith
  have hJ := isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (isUnit_one (M := ℂ)))
  set ρ : ℝ := r ^ 2 * T ^ 2 with hρ_def
  have hρ : 0 < ρ := by positivity
  refine ⟨homogeneousBall ϱ κ 1 ρ * {y : G₁ | ‖⌜y⌝‖ ≤ T},
    Subtype.val ⁻¹' homogeneousBall ϱ κ 1 ρ,
    { isCompact := (isCompact_homogeneousBall ρ).mul (unitaryGroupOf.isCompact_setOf_norm_le hJ T)
      measurableSet :=
        ((isCompact_homogeneousBall ρ).isClosed.preimage continuous_subtypeVal).measurableSet
      measure_pos := besselU0Volume_homogeneousBall_pos one_ne_zero hρ
      measure_lt_top := besselU0Volume_homogeneousBall_lt_top one_ne_zero ρ
      norm_le := ?_
      mul_mem := fun u hu y hy ↦ Set.mul_mem_mul hu hy
      measure_slice_le := fun y ↦ ?_ }⟩
  · rintro _ ⟨u, hu, z, hz, rfl⟩
    have hrT : r ≤ T := by linarith
    have hρT : 1 + ρ ≤ T ^ 4 := by
      have h4 : r ^ 2 ≤ T ^ 2 / 4 := by nlinarith
      have : ρ ≤ T ^ 4 / 4 := by rw [hρ_def]; nlinarith [sq_nonneg T]
      nlinarith [pow_le_pow_left₀ (by norm_num) hT2 4]
    rw [Subgroup.coe_mul, Units.val_mul]
    calc ‖⌜u⌝ * ⌜z⌝‖ ≤ ‖⌜u⌝‖ * ‖⌜z⌝‖ := l2_opNorm_mul _ _
      _ ≤ r * (1 + ρ) ^ 2 * T :=
        mul_le_mul (norm_le_of_mem_homogeneousBall hu) hz (norm_nonneg _) (by positivity)
      _ ≤ T * (T ^ 4) ^ 2 * T := by gcongr
      _ = T ^ 10 := by ring
  · exact (besselU0Volume_setOf_mul_mem_le ρ T y).trans
      (besselU0Volume_homogeneousBall_add_le one_ne_zero _)

end TauCeti
