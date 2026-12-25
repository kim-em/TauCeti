/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Multiplicity
import TauCeti.RingTheory.Localization.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility in $`\mathbb{Z}[1/\Delta]` is detected in $`\mathbb{Z}_p` for the primes
$`p \nmid \Delta`

Let $`S` be a localization of $`\mathbb{Z}` away from an integer $`\Delta`, such as
$`\mathbb{Z}[1/\Delta]`. For a prime $`p` not dividing $`\Delta`, the image of $`\Delta` in
$`\mathbb{Z}_p` is a unit, so the inclusion $`\mathbb{Z} \to \mathbb{Z}_p` extends to a ring
homomorphism $`S \to \mathbb{Z}_p` ({forward}`IsLocalization.Away.toPadicInt`); followed by
$`\mathbb{Z}_p \to \mathbb{Q}_p` it sends the fraction $`b / s` to $`b / s`. These maps detect
divisibility in $`S`: $`a` divides $`b` in $`S` exactly when the image of $`a` divides the image of
$`b` in $`\mathbb{Z}_p` for every prime $`p \nmid \Delta`
({forward}`IsLocalization.Away.dvd_iff_forall_toPadicInt_dvd`). For an integer $`d`, this says that
$`b \in S` lies in $`dS` exactly when its image lies in $`d\mathbb{Z}_p` for every prime
$`p \nmid \Delta`.

For integers $`d` and $`b`, the element $`b` lies in $`dS` exactly when $`d \mid \Delta^k \cdot b`
in $`\mathbb{Z}` for some $`k` ({name}`IsLocalization.Away.algebraMap_dvd_algebraMap_iff`). This
holds exactly when $`d` divides $`b` in $`\mathbb{Z}_p` for every prime $`p \nmid \Delta`
({forward}`Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt`), that is, for nonzero $`d` and $`b`,
when $`v_p(d) \le v_p(b)` for every prime $`p \nmid \Delta`
({forward}`Int.exists_dvd_pow_mul_iff_forall_padicValInt_le`). The primes dividing $`\Delta` impose
no condition, and for $`\Delta = \pm1` every prime is tested. Nothing excludes $`\Delta = 0`, for
which $`S` is the zero ring and no prime is tested.

## Main definitions

* {forward}`IsLocalization.Away.toPadicInt`: the ring homomorphism
  $`\mathbb{Z}[1/\Delta] \to \mathbb{Z}_p` for a prime $`p \nmid \Delta`.

## Main results

* {forward}`Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt`: $`d \mid \Delta^k \cdot b` for some
  $`k` exactly when $`d` divides $`b` in $`\mathbb{Z}_p` for every prime $`p \nmid \Delta`.
* {forward}`Int.exists_dvd_pow_mul_iff_forall_padicValInt_le`: for nonzero $`d` and $`b`, the same
  condition holds exactly when $`v_p(d) \le v_p(b)` for every prime $`p \nmid \Delta`.
* {forward}`IsLocalization.Away.coe_toPadicInt_mk'`:
  $`\mathbb{Z}[1/\Delta] \to \mathbb{Z}_p \to \mathbb{Q}_p` sends $`b / s` to $`b / s`.
* {forward}`IsLocalization.Away.dvd_iff_forall_toPadicInt_dvd`: divisibility in
  $`\mathbb{Z}[1/\Delta]` is detected in $`\mathbb{Z}_p` for the primes $`p \nmid \Delta`.
-/

public section

namespace Int

/-- *Local detection of divisibility after inverting {lean}`Δ`*: an integer {lean}`d` divides
$`\Delta^k \cdot b` for some $`k` exactly when {lean}`d` divides {lean}`b` in $`\mathbb{Z}_p` for
every prime $`p` not dividing {lean}`Δ`. -/
theorem exists_dvd_pow_mul_iff_forall_dvd_padicInt {Δ d b : ℤ} :
    (∃ k : ℕ, d ∣ Δ ^ k * b) ↔
      ∀ (p : ℕ) [Fact p.Prime], ¬(p : ℤ) ∣ Δ → (d : ℤ_[p]) ∣ (b : ℤ_[p]) := by
  refine ⟨fun ⟨k, hk⟩ p _ hp ↦ ?_, fun h ↦ ?_⟩
  · have := Int.cast_dvd_cast (α := ℤ_[p]) _ _ hk
    push_cast at this
    exact ((PadicInt.isUnit_intCast_iff.2 hp).pow k).dvd_mul_left.1 this
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · exact ⟨1, by simp⟩
  rcases eq_or_ne d 0 with rfl | hd
  · -- Then `b = 0`, as a prime `p > |Δ|` does not divide `Δ`.
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (Δ.natAbs + 1)
    have := Fact.mk hp
    have hpΔ : ¬(p : ℤ) ∣ Δ := fun hdvd ↦ by
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hΔ) (Int.natCast_dvd.1 hdvd)
      omega
    exact ⟨0, by simpa using h p hpΔ⟩
  -- Otherwise `d ∣ Δ ^ |d| * b`, tested on the prime powers dividing `d`.
  refine ⟨d.natAbs, ?_⟩
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hj
  have hjd : j ≤ d.natAbs :=
    (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd (Int.natAbs_pos.2 hd) hj)
  rw [← Int.natCast_dvd, Nat.cast_pow] at hj ⊢
  by_cases hpΔ : (p : ℤ) ∣ Δ
  · exact ((pow_dvd_pow_of_dvd hpΔ j).trans (pow_dvd_pow Δ hjd)).mul_right b
  · have := Fact.mk hp
    rw [← PadicInt.pow_p_dvd_int_iff] at hj ⊢
    push_cast
    exact (hj.trans (h p hpΔ)).mul_left _

/-- For nonzero {lean}`d` and {lean}`b`, $`d \mid \Delta^k \cdot b` for some $`k` exactly when
$`v_p(d) \le v_p(b)` for every prime $`p` not dividing {lean}`Δ`. -/
theorem exists_dvd_pow_mul_iff_forall_padicValInt_le {Δ d b : ℤ} (hd : d ≠ 0) (hb : b ≠ 0) :
    (∃ k : ℕ, d ∣ Δ ^ k * b) ↔
      ∀ p : ℕ, p.Prime → ¬(p : ℤ) ∣ Δ → padicValInt p d ≤ padicValInt p b := by
  rw [exists_dvd_pow_mul_iff_forall_dvd_padicInt]
  refine forall_congr' fun p ↦ ⟨fun h hp hpΔ ↦ ?_, fun h _ hpΔ ↦ ?_⟩
  · have := Fact.mk hp
    exact (PadicInt.intCast_dvd_intCast_iff_padicValInt_le hd hb).1 (h hpΔ)
  · exact (PadicInt.intCast_dvd_intCast_iff_padicValInt_le hd hb).2 (h Fact.out hpΔ)

end Int

namespace IsLocalization.Away

variable {S : Type*} [CommRing S] [Algebra ℤ S] {Δ : ℤ} [IsLocalization.Away Δ S] {p : ℕ}
  [Fact p.Prime]

variable (p) in
/-- The ring homomorphism $`\mathbb{Z}[1/\Delta] \to \mathbb{Z}_p` for a prime {lean}`p` not
dividing {lean}`Δ`: it extends the inclusion $`\mathbb{Z} \to \mathbb{Z}_p`, which sends {lean}`Δ`
to a unit. -/
noncomputable def toPadicInt (hp : ¬(p : ℤ) ∣ Δ) : S →+* ℤ_[p] :=
  lift Δ (g := Int.castRingHom ℤ_[p]) (PadicInt.isUnit_intCast_iff.2 hp)

/-- $`\mathbb{Z}[1/\Delta] \to \mathbb{Z}_p \to \mathbb{Q}_p` sends the fraction $`b / s` to
$`b / s`. -/
@[simp]
theorem coe_toPadicInt_mk' (hp : ¬(p : ℤ) ∣ Δ) (b : ℤ) (s : Submonoid.powers Δ) :
    (toPadicInt p hp (mk' S b s) : ℚ_[p]) = b / (s : ℤ) := by
  have hs : ((s : ℤ) : ℚ_[p]) ≠ 0 := by
    obtain ⟨n, hn⟩ := s.property
    rw [← hn, Int.cast_pow]
    exact pow_ne_zero n (Int.cast_ne_zero.2 fun h ↦ hp (h ▸ dvd_zero _))
  rw [eq_div_iff hs]
  simpa using congrArg (fun z ↦ (toPadicInt p hp z : ℚ_[p])) (mk'_spec S b s)

variable (Δ) in
/-- *Local detection of divisibility in $`\mathbb{Z}[1/\Delta]`*: in a localization {lean}`S` of
$`\mathbb{Z}` away from {lean}`Δ`, {lean}`a` divides {lean}`b` exactly when the image of {lean}`a`
divides the image of {lean}`b` in $`\mathbb{Z}_p` for every prime $`p` not dividing {lean}`Δ`. For
{lean}`a` an integer $`d`, this says that {lean}`b` lies in $`dS` exactly when its image lies in
$`d\mathbb{Z}_p` for every such $`p`. -/
theorem dvd_iff_forall_toPadicInt_dvd {a b : S} :
    a ∣ b ↔ ∀ (p : ℕ) [Fact p.Prime] (hp : ¬(p : ℤ) ∣ Δ),
      toPadicInt p hp a ∣ toPadicInt p hp b := by
  -- Clear denominators: `a * Δ ^ m` and `b * Δ ^ n` are integers.
  obtain ⟨m, a', ha⟩ := surj Δ a
  obtain ⟨n, b', hb⟩ := surj Δ b
  have hu := algebraMap_isUnit (S := S) Δ
  rw [← (hu.pow m).mul_right_dvd, ← (hu.pow n).dvd_mul_right, ha, hb,
    algebraMap_dvd_algebraMap_iff Δ, Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt]
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ forall_congr' fun hp ↦ ?_
  have hΔ := PadicInt.isUnit_intCast_iff.2 hp
  have ha' : toPadicInt p hp a * (Δ : ℤ_[p]) ^ m = a' := by
    simpa using congrArg (toPadicInt p hp) ha
  have hb' : toPadicInt p hp b * (Δ : ℤ_[p]) ^ n = b' := by
    simpa using congrArg (toPadicInt p hp) hb
  rw [← ha', ← hb', (hΔ.pow m).mul_right_dvd, (hΔ.pow n).dvd_mul_right]

end IsLocalization.Away
