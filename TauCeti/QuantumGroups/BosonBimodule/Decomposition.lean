/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Lattice

/-!
# Decomposing the kernel of the left removal operator into strings

For a two-sided boson action, let `κ_s` be the vectors `TauCeti.BosonBimodule.adString c s` built
from a primitive vector `c`. If `r - l S` is locally nilpotent on the kernel of the left removal
operator `L`, then every weight vector of this kernel that is killed by a power of `R` is a sum of
vectors `κ_s (c s)`. In the half algebra the nilpotence comes from the quantum Serre relations.

## Main results

* `TauCeti.BosonBimodule.IsAdNilpotent.exists_eq_sum_adString`: the decomposition.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonBimodule

open Finset IsLocalRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K} (M : BosonBimodule p V)

/-- The operator `r̂ = r - l S`. -/
@[expose] def ad : Module.End K V := M.mulRight - M.mulLeft * M.scale

theorem ad_apply (x : V) : M.ad x = M.mulRight x - M.mulLeft (M.scale x) := rfl

/-- `r - l S` is locally nilpotent on the kernel of the left removal operator. -/
@[expose] def IsAdNilpotent : Prop := ∀ x, M.removeLeft x = 0 → ∃ n, (M.ad ^ n) x = 0

variable {M}

theorem ad_adString (hp : IsGenericQuantumParameter p) (c : V) (s : ℕ) :
    M.ad (M.adString c s) = quantumInteger p ((s : ℤ) + 1) • M.adString c (s + 1) := by
  rw [adString_succ, smul_inv_smul₀ (quantumInteger_ne_zero hp (r := (s : ℤ) + 1) (by omega)),
    ad_apply]

theorem removeLeft_ad {x : V} (hx : M.removeLeft x = 0) : M.removeLeft (M.ad x) = 0 := by
  rw [ad_apply, map_sub, M.removeLeft_mulRight, M.removeLeft_mulLeft, M.removeLeft_scale, hx]
  simp

theorem scale_ad (x : V) : M.scale (M.ad x) = p ^ (-2 : ℤ) • M.ad (M.scale x) := by
  rw [ad_apply, ad_apply, map_sub, M.scale_mulRight, M.scale_mulLeft, smul_sub]

theorem removeRight_ad (x : V) : M.removeRight (M.ad x) =
    x - M.scale (M.scale x) + p ^ (-2 : ℤ) • M.ad (M.removeRight x) := by
  rw [ad_apply, ad_apply, map_sub, M.removeRight_mulRight, M.removeRight_mulLeft,
    M.removeRight_scale, map_smul, smul_sub]
  abel

theorem scale_ad_pow (hp : IsGenericQuantumParameter p) {x : V} {w : ℤ}
    (hx : M.scale x = p ^ w • x) (k : ℕ) :
    M.scale ((M.ad ^ k) x) = p ^ (w - 2 * k) • (M.ad ^ k) x := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, scale_ad, ih, map_smul, smul_smul,
      ← zpow_add₀ hp.ne_zero]
    congr 2; push_cast; ring

/-- For `x` of weight `w` with `r̂ (R x) = 0`, `R r̂^(k+1) x = [k+1] p⁻ᵏ (1 - p^(2(w-k))) r̂ᵏ x`. -/
theorem removeRight_ad_pow_succ (hp : IsGenericQuantumParameter p) {x : V} {w : ℤ}
    (hx : M.scale x = p ^ w • x) (hR : M.ad (M.removeRight x) = 0) (k : ℕ) :
    M.removeRight ((M.ad ^ (k + 1)) x) = (quantumInteger p ((k : ℤ) + 1) * p ^ (-k : ℤ) *
      (1 - p ^ (2 * (w - k)))) • (M.ad ^ k) x := by
  have h0 := hp.ne_zero
  have h1 := hp.sub_inv_ne_zero
  have h2 : p ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos)
  induction k with
  | zero =>
    rw [zero_add, pow_one, removeRight_ad, hR, hx, map_smul, hx, smul_smul, ← zpow_add₀ h0]
    simp [quantumInteger_one h1, sub_smul, two_mul]
  | succ k ih =>
    rw [pow_succ' M.ad (k + 1), mul_apply_eq_comp, removeRight_ad, ih, map_smul,
      ← mul_apply_eq_comp M.ad, ← pow_succ', scale_ad_pow hp hx, map_smul, scale_ad_pow hp hx,
      smul_smul, smul_smul, ← zpow_add₀ h0]
    nth_rw 1 [← one_smul K ((M.ad ^ (k + 1)) x)]
    rw [← sub_smul, ← add_smul]
    congr 1
    rw [← sub_eq_zero]
    push_cast
    simp only [quantumInteger_def]
    field_simp
    simp only [zpow_add₀ h0, zpow_neg, zpow_sub₀ h0, zpow_mul, zpow_natCast, zpow_ofNat,
      mul_comm (2 : ℤ)]
    field_simp
    ring

/-- `p^n ≠ 1` for `n ≠ 0`. -/
theorem one_sub_zpow_ne_zero (hp : IsGenericQuantumParameter p) {n : ℤ} (hn : n ≠ 0) :
    1 - p ^ n ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rcases lt_or_gt_of_ne hn with h' | h'
  · refine hp.pow_ne_one (n := (-n).toNat) (by omega) ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, ← h, inv_one]
  · refine hp.pow_ne_one (n := n.toNat) (by omega) ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← h]

/-- A vector of negative weight in the kernel of `L`, whose image under `R` is killed by `r̂`,
vanishes. -/
theorem IsAdNilpotent.eq_zero_of_neg (h : M.IsAdNilpotent) (hp : IsGenericQuantumParameter p)
    {x : V} {w : ℤ} (hw : w < 0) (hL : M.removeLeft x = 0) (hx : M.scale x = p ^ w • x)
    (hR : M.ad (M.removeRight x) = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := h x hL
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    refine ih ?_
    have h1 := removeRight_ad_pow_succ hp hx hR n
    rw [hn, map_zero, eq_comm, smul_eq_zero] at h1
    refine h1.resolve_left (mul_ne_zero (mul_ne_zero
      (quantumInteger_ne_zero hp (r := (n : ℤ) + 1) (by omega))
      (zpow_ne_zero _ hp.ne_zero)) (one_sub_zpow_ne_zero hp (by omega)))

/-- Primitive vectors of negative weight vanish. -/
theorem IsAdNilpotent.eq_zero_of_isPrimitive (h : M.IsAdNilpotent)
    (hp : IsGenericQuantumParameter p) {c : V} {w : ℤ} (hw : w < 0) (hc : M.IsPrimitive w c) :
    c = 0 :=
  h.eq_zero_of_neg hp hw hc.removeLeft_eq_zero hc.scale_eq
    (by rw [hc.removeRight_eq_zero, map_zero])

/-- For a primitive vector of weight `m`, the vector `κ_(m+1)` vanishes. -/
theorem IsAdNilpotent.adString_eq_zero (h : M.IsAdNilpotent) (hp : IsGenericQuantumParameter p)
    {c : V} {m : ℕ} (hc : M.IsPrimitive m c) : M.adString c (m + 1) = 0 := by
  refine h.eq_zero_of_neg hp (w := (m : ℤ) - 2 * (m + 1 : ℕ)) (by omega)
    (removeLeft_adString hc.removeLeft_eq_zero _) (scale_adString hp hc.scale_eq _) ?_
  rw [removeRight_adString_succ hc hp]
  simp

/-- If `x` has weight `w`, then `R x` has weight `w + 2`. -/
private theorem scale_removeRight (h0 : p ≠ 0) {x : V} {w : ℤ} (hx : M.scale x = p ^ w • x) :
    M.scale (M.removeRight x) = p ^ (w + 2) • M.removeRight x := by
  have h1 := M.removeRight_scale x
  rw [hx, map_smul] at h1
  rw [← one_smul K (M.scale _), ← zpow_zero p, show (0 : ℤ) = 2 + -2 by ring, zpow_add₀ h0,
    mul_smul, ← h1, smul_smul, ← zpow_add₀ h0, add_comm]

/-- The factor in `R κ_(s+1) = u κ_s` for a primitive vector of weight `w + 2(s + 1)`. -/
private def removalFactor (p : K) (w : ℤ) (s : ℕ) : K :=
  p ^ (-s : ℤ) * (1 - p ^ (2 * (w + 2 + 2 * s - s)))

private theorem eq_of_removalFactor_eq_zero (hp : IsGenericQuantumParameter p) {w : ℤ} {s : ℕ}
    (hs : removalFactor p w s = 0) : w + 2 + 2 * s = s := by
  by_contra hne
  exact mul_ne_zero (zpow_ne_zero _ hp.ne_zero) (one_sub_zpow_ne_zero hp (by omega)) hs

open Classical in
/-- Let `R x = ∑ κ_s (d s)` with `d s` primitive. The vector `x - ∑ κ_(s+1) (u_s⁻¹ d s)` is in the
kernel of `L`, has the weight of `x`, and `R` maps it to the sum of the `κ_s (d s)` with
`u_s = 0`. -/
private theorem sub_sum_adString (hp : IsGenericQuantumParameter p) {j : ℕ} {x : V} {w : ℤ}
    (hL : M.removeLeft x = 0) (hx : M.scale x = p ^ w • x) {d : ℕ → V}
    (hprim : ∀ s : ℕ,
      M.IsPrimitive (w + 2 * (s + 1 : ℕ)) ((removalFactor p w s)⁻¹ • d s))
    (hsum : M.removeRight x = ∑ s ∈ range j, M.adString (d s) s) {y : V}
    (hy : y = x - ∑ s ∈ range j, M.adString ((removalFactor p w s)⁻¹ • d s) (s + 1)) :
    M.removeLeft y = 0 ∧ M.scale y = p ^ w • y ∧ M.removeRight y =
      ∑ s ∈ range j, if removalFactor p w s = 0 then M.adString (d s) s else 0 := by
  subst hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_sub, map_sum, hL, zero_sub, neg_eq_zero]
    exact sum_eq_zero fun s _ => removeLeft_adString (hprim s).removeLeft_eq_zero _
  · simp only [map_sub, map_sum, hx, smul_sub, smul_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [scale_adString hp (hprim s).scale_eq]
    congr 2; push_cast; ring
  · simp only [map_sub, map_sum]
    rw [hsum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    have e : p ^ (-s : ℤ) * (1 - p ^ (2 * (w + 2 * ((s + 1 : ℕ) : ℤ) - s))) =
        removalFactor p w s := by
      simp only [removalFactor]; congr 4; push_cast; ring
    rw [removeRight_adString_succ (hprim s) hp, e, adString_smul, smul_smul]
    split_ifs with hs
    · simp [hs]
    · rw [mul_inv_cancel₀ hs, one_smul, sub_self]

/-- **The kernel of `L` is the sum of the strings `κ_s`.** A vector of weight `w` in the kernel of
`L`, killed by `Rʲ`, is `∑ κ_s (c s)` with `c s` primitive of weight `w + 2s`, and zero if
`w + 2s < s`. -/
theorem IsAdNilpotent.exists_eq_sum_adString (h : M.IsAdNilpotent)
    (hp : IsGenericQuantumParameter p) (j : ℕ) {x : V} {w : ℤ} (hL : M.removeLeft x = 0)
    (hx : M.scale x = p ^ w • x) (hR : (M.removeRight ^ j) x = 0) :
    ∃ c : ℕ → V, (∀ s : ℕ, M.IsPrimitive (w + 2 * s) (c s)) ∧ (∀ s : ℕ, w + 2 * s < s → c s = 0) ∧
      x = ∑ s ∈ range j, M.adString (c s) s := by
  classical
  induction j generalizing x w with
  | zero =>
    exact ⟨fun _ => 0, fun s => ⟨map_zero _, map_zero _, by simp⟩, fun _ _ => rfl,
      by simpa using hR⟩
  | succ j ih =>
    obtain ⟨d, hd, hd0, hsum⟩ := ih (x := M.removeRight x) (w := w + 2)
      (by rw [M.removeLeft_removeRight, hL, map_zero]) (scale_removeRight hp.ne_zero hx)
      (by rwa [pow_succ, mul_apply_eq_comp] at hR)
    have hprim : ∀ s : ℕ,
        M.IsPrimitive (w + 2 * (s + 1 : ℕ)) ((removalFactor p w s)⁻¹ • d s) := by
      intro s
      rw [show w + 2 * ((s + 1 : ℕ) : ℤ) = w + 2 + 2 * s by push_cast; ring]
      exact ⟨by rw [map_smul, (hd s).removeLeft_eq_zero, smul_zero],
        by rw [map_smul, (hd s).removeRight_eq_zero, smul_zero],
        by rw [map_smul, (hd s).scale_eq, smul_comm]⟩
    obtain ⟨y, hy⟩ : ∃ y, y = x - ∑ s ∈ range j,
      M.adString ((removalFactor p w s)⁻¹ • d s) (s + 1) := ⟨_, rfl⟩
    obtain ⟨hyL, hyS, hyR⟩ := sub_sum_adString hp hL hx hprim hsum hy
    have hyA : M.ad (M.removeRight y) = 0 := by
      rw [hyR, map_sum]
      refine sum_eq_zero fun s _ => ?_
      split_ifs with hs
      · have hm := hd s
        rw [eq_of_removalFactor_eq_zero hp hs] at hm
        rw [ad_adString hp, h.adString_eq_zero hp hm, smul_zero]
      · rw [map_zero]
    have hyw : w < 0 → y = 0 := fun hw => h.eq_zero_of_neg hp hw hyL hyS hyA
    have hyR0 : M.removeRight y = 0 := by
      rcases lt_or_ge w 0 with hw | hw
      · rw [hyw hw, map_zero]
      · rw [hyR]
        refine sum_eq_zero fun s _ => ite_eq_right fun hs => ?_
        have := eq_of_removalFactor_eq_zero hp hs
        omega
    refine ⟨fun s => Nat.casesOn s y fun s => (removalFactor p w s)⁻¹ • d s, ?_, ?_, ?_⟩
    · rintro (_ | s)
      exacts [⟨hyL, hyR0, by simpa using hyS⟩, hprim s]
    · rintro (_ | s) hs
      · exact hyw (by simpa using hs)
      · change (removalFactor p w s)⁻¹ • d s = 0
        by_cases hs0 : removalFactor p w s = 0
        · rw [hs0, inv_zero, zero_smul]
        · have : w + 2 + 2 * s ≠ s := fun e => hs0 (by simp [removalFactor, e])
          rw [hd0 s (by push_cast at hs; omega), smul_zero]
    · rw [sum_range_succ']
      simp [hy]

end BosonBimodule

end TauCeti
