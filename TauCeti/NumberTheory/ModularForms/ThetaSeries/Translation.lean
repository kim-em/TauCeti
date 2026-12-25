/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.Algebra.Module.ZLattice.Level
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The translation law of theta series

Let $`L` be a lattice in a real inner product space $`E`, with dual lattice $`L^\vee`. The term of
index $`v \in L` of the coset theta series
$`\theta_{\gamma+L}(\tau) = \sum_{v \in L} \exp(\pi i \|\gamma + v\|^2 \tau)` is multiplied by
$`\exp(\pi i \|\gamma + v\|^2 t)` when $`\tau` is translated by a real number $`t`. This file shows
that this factor is independent of $`v` in the two arithmetic situations of interest, and deduces
the behaviour of theta series under the translations $`T^n : \tau \mapsto \tau + n` of the modular
group.

* If $`L` is *even* and $`\gamma \in L^\vee`, then $`\|\gamma + v\|^2 \equiv \|\gamma\|^2 \pmod{2}`,
  so for every integer $`n`
  $`\theta_{\gamma+L}(\tau + n) = \exp(\pi i n \|\gamma\|^2) \theta_{\gamma+L}(\tau)`. In the
  notation $`e(x) = \exp(2 \pi i x)` and $`q_L(\gamma) = \|\gamma\|^2 / 2 \bmod \mathbb{Z}`, this is
  $`\theta_{\gamma+L}(\tau + 1) = e(q_L(\gamma)) \theta_{\gamma+L}(\tau)`. In particular
  $`\Theta_L(\tau + 1) = \Theta_L(\tau)`, that is $`\Theta_L \mid[k] T = \Theta_L` in every weight
  $`k`, and $`\theta_{\gamma+L}` is invariant under $`T^N` as soon as
  $`N \|\gamma\|^2 / 2 \in \mathbb{Z}`; when some $`N > 0` works for every $`\gamma \in L^\vee` (for
  instance when $`L` is a full lattice in a finite-dimensional space), the least one is the level of
  $`L` ({forward}`ZLattice.IsEven.thetaCoset_slash_T_pow_level`).
* If $`L` is only *integral* and $`\gamma \in L^\vee`, then
  $`\|\gamma + v\|^2 \equiv \|\gamma\|^2 \pmod{1}`, which gives the same statements for even
  translations: $`\theta_{\gamma+L}(\tau + 2) = \exp(2 \pi i \|\gamma\|^2) \theta_{\gamma+L}(\tau)`
  and $`\Theta_L \mid[k] T^2 = \Theta_L`. Integrality does not give period $`1`: the theta series of
  $`\mathbb{Z} \subseteq \mathbb{R}` is the Jacobi theta function, of period $`2` only
  ({name (scope := "Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable")}`jacobiTheta_T_sq_smul`).

The rank of $`L` is arbitrary, and no discreteness or finite dimensionality is needed: the
identities hold termwise.

## Main statements

* {forward}`ZLattice.thetaCoset_vadd_eq_mul`: if
  $`(\|\gamma + v\|^2 - \|\gamma\|^2) t \in 2\mathbb{Z}` for every $`v \in L`, then
  $`\theta_{\gamma+L}(\tau + t) = \exp(\pi i \|\gamma\|^2 t) \theta_{\gamma+L}(\tau)`.
* {forward}`ZLattice.thetaCoset_vadd_eq_self`: if $`h \|\gamma + v\|^2 \in 2\mathbb{Z}` for every
  $`v \in L`, then $`\theta_{\gamma+L}` has period $`h`.
* {forward}`ZLattice.IsEven.cexp_pi_mul_I_mul_norm_add_sq`: for even $`L`, the factor
  $`e(q_L(\gamma))` depends only on the coset $`\gamma + L`.
* {forward}`ZLattice.IsEven.thetaCoset_slash_T_zpow`,
  {forward}`ZLattice.IsEven.thetaSeries_slash_T`: the translation law for even lattices.
* {forward}`ZLattice.IsEven.thetaCoset_slash_T_zpow_eq_self`,
  {forward}`ZLattice.IsEven.thetaCoset_slash_T_pow_level`: invariance of $`\theta_{\gamma+L}` under
  $`T^N` when $`N \|\gamma\|^2 / 2 \in \mathbb{Z}`, and in particular under
  $`T^{\operatorname{level}(L)}`.
* {forward}`ZLattice.IsIntegral.thetaCoset_slash_T_zpow_two_mul`,
  {forward}`ZLattice.IsIntegral.thetaSeries_slash_T_sq`: the translation law for integral lattices.

## References

* J.-P. Serre, _A Course in Arithmetic_, Ch. VII §6.
* W. Ebeling, _Lattices and Codes_, §3.2.
-/

public section

open Complex
open UpperHalfPlane (coe_vadd)
open scoped Real ModularForm UpperHalfPlane

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E]

/-- If $`(\|\gamma + v\|^2 - \|\gamma\|^2) t` is an even integer for every $`v \in L`, then
translating {lean}`τ` by {lean}`t` multiplies the theta series of $`\gamma + L` by
$`\exp(\pi i \|\gamma\|^2 t)`. -/
theorem thetaCoset_vadd_eq_mul (L : Submodule ℤ E) (γ : E) {t : ℝ}
    (h : ∀ v ∈ L, ∃ m : ℤ, (‖γ + v‖ ^ 2 - ‖γ‖ ^ 2) * t = 2 * m) (τ : ℍ) :
    thetaCoset L γ (t +ᵥ τ) = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) * thetaCoset L γ τ := by
  rw [thetaCoset_apply, thetaCoset_apply, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  obtain ⟨m, hm⟩ := h v v.property
  have ht : cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * t) = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) := by
    simpa only [mul_assoc] using exp_pi_mul_I_mul_eq_of_sub_eq
      (a := ((‖γ + (v : E)‖ ^ 2 : ℝ) : ℂ) * t) (b := ((‖γ‖ ^ 2 : ℝ) : ℂ) * t)
      (by rw [← sub_mul]; exact_mod_cast hm)
  rw [coe_vadd, mul_add, exp_add, ht]

/-- If $`h \|\gamma + v\|^2` is an even integer for every $`v \in L`, then the theta series of
$`\gamma + L` has period {lean}`h`. -/
theorem thetaCoset_vadd_eq_self (L : Submodule ℤ E) (γ : E) {h : ℝ}
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) (τ : ℍ) :
    thetaCoset L γ (h +ᵥ τ) = thetaCoset L γ τ := by
  obtain ⟨n, hn⟩ := hnorm 0 (zero_mem L)
  rw [add_zero] at hn
  rw [thetaCoset_vadd_eq_mul L γ (fun v hv ↦ ?_) τ]
  · have h1 : cexp (π * I * (‖γ‖ ^ 2 : ℝ) * h) = 1 := by
      simpa only [mul_zero, exp_zero, mul_assoc] using exp_pi_mul_I_mul_eq_of_sub_eq
        (a := ((‖γ‖ ^ 2 : ℝ) : ℂ) * h) (b := 0) (by rw [sub_zero, mul_comm]; exact_mod_cast hn)
    rw [h1, one_mul]
  · obtain ⟨m, hm⟩ := hnorm v hv
    exact ⟨m - n, by push_cast; linarith⟩

variable {L : Submodule ℤ E}

/-! ### Even lattices -/

namespace IsEven

/-- The theta series of an even lattice has period $`1`. -/
@[simp]
theorem thetaSeries_intCast_vadd (hL : IsEven L) (n : ℤ) (τ : ℍ) :
    thetaSeries L ((n : ℝ) +ᵥ τ) = thetaSeries L τ := by
  rw [← thetaCoset_zero, thetaCoset_vadd_eq_mul L 0 (fun v hv ↦ ?_) τ]
  · simp
  · obtain ⟨m, hm⟩ := isEven_iff.mp hL v hv
    exact ⟨m * n, by rw [zero_add, hm, norm_zero]; push_cast; ring⟩

/-- The theta series of an even lattice has period $`1`: $`\Theta_L(\tau + 1) = \Theta_L(\tau)`. -/
@[simp]
theorem thetaSeries_one_vadd (hL : IsEven L) (τ : ℍ) :
    thetaSeries L ((1 : ℝ) +ᵥ τ) = thetaSeries L τ := by
  simpa using hL.thetaSeries_intCast_vadd 1 τ

/-- The theta series of an even lattice is invariant under every power of $`T`, in every
weight. -/
@[simp]
theorem thetaSeries_slash_T_zpow (hL : IsEven L) (k n : ℤ) :
    thetaSeries L ∣[k] (ModularGroup.T ^ n) = thetaSeries L := by
  ext τ
  rw [TauCeti.ModularForm.slash_T_zpow_apply, hL.thetaSeries_intCast_vadd]

/-- The theta series of an even lattice is invariant under $`T`, in every weight:
$`\Theta_L \mid[k] T = \Theta_L`. -/
@[simp]
theorem thetaSeries_slash_T (hL : IsEven L) (k : ℤ) :
    thetaSeries L ∣[k] ModularGroup.T = thetaSeries L := by
  simpa using hL.thetaSeries_slash_T_zpow k 1

end IsEven

variable [InnerProductSpace ℝ E] {γ : E}

namespace IsEven

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, the factor
$`e(q_L(\gamma)) = \exp(\pi i \|\gamma\|^2)` of the translation law depends only on the coset
$`\gamma + L`. -/
theorem cexp_pi_mul_I_mul_norm_add_sq (hL : IsEven L) (hγ : γ ∈ dual L) {v : E} (hv : v ∈ L) :
    cexp (π * I * (‖γ + v‖ ^ 2 : ℝ)) = cexp (π * I * (‖γ‖ ^ 2 : ℝ)) := by
  obtain ⟨m, hm⟩ := hL.exists_norm_add_sq_sub_norm_sq_eq hγ hv
  exact exp_pi_mul_I_mul_eq_of_sub_eq (by exact_mod_cast hm)

/-- The translation law of the theta series of a coset of an even lattice: for {lean}`γ ∈ L^∨` and
an integer {lean}`n`,
$`\theta_{\gamma+L}(\tau + n) = \exp(\pi i n \|\gamma\|^2) \theta_{\gamma+L}(\tau)`. -/
theorem thetaCoset_intCast_vadd (hL : IsEven L) (hγ : γ ∈ dual L) (n : ℤ) (τ : ℍ) :
    thetaCoset L γ ((n : ℝ) +ᵥ τ) = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * n) * thetaCoset L γ τ := by
  refine mod_cast thetaCoset_vadd_eq_mul L γ (fun v hv ↦ ?_) τ
  obtain ⟨m, hm⟩ := hL.exists_norm_add_sq_sub_norm_sq_eq hγ hv
  exact ⟨m * n, by rw [hm]; push_cast; ring⟩

/-- The translation law of the theta series of a coset of an even lattice: for {lean}`γ ∈ L^∨`,
$`\theta_{\gamma+L}(\tau + 1) = e(q_L(\gamma)) \theta_{\gamma+L}(\tau)` with
$`e(q_L(\gamma)) = \exp(\pi i \|\gamma\|^2)`. -/
theorem thetaCoset_one_vadd (hL : IsEven L) (hγ : γ ∈ dual L) (τ : ℍ) :
    thetaCoset L γ ((1 : ℝ) +ᵥ τ) = cexp (π * I * (‖γ‖ ^ 2 : ℝ)) * thetaCoset L γ τ := by
  simpa using hL.thetaCoset_intCast_vadd hγ 1 τ

/-- The translation law of the theta series of a coset of an even lattice, in slash form: for
{lean}`γ ∈ L^∨`, every weight {lean}`k` and every integer {lean}`n`,
$`\theta_{\gamma+L} \mid[k] T^n = \exp(\pi i n \|\gamma\|^2) \theta_{\gamma+L}`. -/
theorem thetaCoset_slash_T_zpow (hL : IsEven L) (hγ : γ ∈ dual L) (k n : ℤ) :
    thetaCoset L γ ∣[k] (ModularGroup.T ^ n) =
      cexp (π * I * (‖γ‖ ^ 2 : ℝ) * n) • thetaCoset L γ := by
  ext τ
  rw [TauCeti.ModularForm.slash_T_zpow_apply, hL.thetaCoset_intCast_vadd hγ, Pi.smul_apply,
    smul_eq_mul]

/-- The translation law of the theta series of a coset of an even lattice, in slash form: for
{lean}`γ ∈ L^∨` and every weight {lean}`k`,
$`\theta_{\gamma+L} \mid[k] T = e(q_L(\gamma)) \theta_{\gamma+L}`. -/
theorem thetaCoset_slash_T (hL : IsEven L) (hγ : γ ∈ dual L) (k : ℤ) :
    thetaCoset L γ ∣[k] ModularGroup.T = cexp (π * I * (‖γ‖ ^ 2 : ℝ)) • thetaCoset L γ := by
  simpa using hL.thetaCoset_slash_T_zpow hγ k 1

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, the theta series of $`\gamma + L` is
invariant under $`T^N` as soon as $`N \|\gamma\|^2 / 2` is an integer. When {lean}`L` is even of
level {lean}`N`, this holds for every {lean}`γ ∈ L^∨`. -/
theorem thetaCoset_slash_T_zpow_eq_self (hL : IsEven L) (hγ : γ ∈ dual L) (k : ℤ) {N : ℤ}
    (hN : ∃ m : ℤ, N * ‖γ‖ ^ 2 = 2 * m) :
    thetaCoset L γ ∣[k] (ModularGroup.T ^ N) = thetaCoset L γ := by
  obtain ⟨m, hm⟩ := hN
  have h1 : cexp (π * I * (‖γ‖ ^ 2 : ℝ) * N) = 1 := by
    simpa only [mul_zero, exp_zero, mul_assoc] using exp_pi_mul_I_mul_eq_of_sub_eq
      (a := ((‖γ‖ ^ 2 : ℝ) : ℂ) * N) (b := 0) (by rw [sub_zero, mul_comm]; exact_mod_cast hm)
  rw [hL.thetaCoset_slash_T_zpow hγ, h1, one_smul]

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, every integer multiple of {lean}`level L` is
a period of $`\theta_{\gamma+L}`. -/
theorem thetaCoset_intCast_vadd_of_level_dvd (hL : IsEven L) (hγ : γ ∈ dual L) {N : ℤ}
    (hN : (level L : ℤ) ∣ N) (τ : ℍ) :
    thetaCoset L γ ((N : ℝ) +ᵥ τ) = thetaCoset L γ τ := by
  obtain ⟨d, rfl⟩ := hN
  refine thetaCoset_vadd_eq_self L γ (fun v hv ↦ ?_) τ
  obtain ⟨m, hm⟩ := hL.exists_natCast_mul_norm_add_sq_eq hγ (exists_level_mul_norm_sq_eq hγ) hv
  exact ⟨m * d, by push_cast; linear_combination (d : ℝ) * hm⟩

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, $`\theta_{\gamma+L}` has period
{lean}`level L`. -/
@[simp]
theorem thetaCoset_level_vadd (hL : IsEven L) (hγ : γ ∈ dual L) (τ : ℍ) :
    thetaCoset L γ ((level L : ℝ) +ᵥ τ) = thetaCoset L γ τ := by
  simpa using hL.thetaCoset_intCast_vadd_of_level_dvd hγ dvd_rfl τ

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, $`\theta_{\gamma+L}` is invariant under
$`T^N` in every weight whenever {lean}`(level L : ℤ) ∣ N`. -/
theorem thetaCoset_slash_T_zpow_of_level_dvd (hL : IsEven L) (hγ : γ ∈ dual L) (k : ℤ)
    {N : ℤ} (hN : (level L : ℤ) ∣ N) :
    thetaCoset L γ ∣[k] (ModularGroup.T ^ N) = thetaCoset L γ := by
  obtain ⟨d, rfl⟩ := hN
  obtain ⟨m, hm⟩ := exists_level_mul_norm_sq_eq hγ
  exact hL.thetaCoset_slash_T_zpow_eq_self hγ k
    ⟨m * d, by push_cast; linear_combination (d : ℝ) * hm⟩

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, $`\theta_{\gamma+L}` is invariant under
$`T^{\operatorname{level}(L) : \mathbb{Z}}` in every weight. -/
theorem thetaCoset_slash_T_zpow_level (hL : IsEven L) (hγ : γ ∈ dual L) (k : ℤ) :
    thetaCoset L γ ∣[k] (ModularGroup.T ^ (level L : ℤ)) = thetaCoset L γ :=
  hL.thetaCoset_slash_T_zpow_of_level_dvd hγ k dvd_rfl

/-- For an even lattice {lean}`L` and {lean}`γ ∈ L^∨`, $`\theta_{\gamma+L}` is invariant under
$`T^{\operatorname{level}(L)}` in every weight. -/
@[simp]
theorem thetaCoset_slash_T_pow_level (hL : IsEven L) (hγ : γ ∈ dual L) (k : ℤ) :
    thetaCoset L γ ∣[k] (ModularGroup.T ^ level L) = thetaCoset L γ := by
  rw [← zpow_natCast, hL.thetaCoset_slash_T_zpow_level hγ k]

end IsEven

/-! ### Integral lattices -/

namespace IsIntegral

/-- The translation law of the theta series of a coset of an integral lattice: for {lean}`γ ∈ L^∨`
and an integer {lean}`n`,
$`\theta_{\gamma+L}(\tau + 2n) = \exp(2 \pi i n \|\gamma\|^2) \theta_{\gamma+L}(\tau)`. -/
theorem thetaCoset_two_mul_intCast_vadd (hL : IsIntegral L) (hγ : γ ∈ dual L) (n : ℤ)
    (τ : ℍ) :
    thetaCoset L γ ((2 * n : ℝ) +ᵥ τ) =
      cexp (2 * π * I * (‖γ‖ ^ 2 : ℝ) * n) * thetaCoset L γ τ := by
  rw [thetaCoset_vadd_eq_mul L γ (fun v hv ↦ ?_) τ]
  · push_cast
    ring_nf
  · obtain ⟨m, hm⟩ := hL.exists_norm_add_sq_sub_norm_sq_eq hγ hv
    exact ⟨m * n, by rw [hm]; push_cast; ring⟩

/-- The translation law of the theta series of a coset of an integral lattice: for {lean}`γ ∈ L^∨`,
$`\theta_{\gamma+L}(\tau + 2) = \exp(2 \pi i \|\gamma\|^2) \theta_{\gamma+L}(\tau)`. -/
theorem thetaCoset_two_vadd (hL : IsIntegral L) (hγ : γ ∈ dual L) (τ : ℍ) :
    thetaCoset L γ ((2 : ℝ) +ᵥ τ) = cexp (2 * π * I * (‖γ‖ ^ 2 : ℝ)) * thetaCoset L γ τ := by
  simpa using hL.thetaCoset_two_mul_intCast_vadd hγ 1 τ

/-- The theta series of an integral lattice has period $`2`. -/
@[simp]
theorem thetaSeries_two_mul_intCast_vadd (hL : IsIntegral L) (n : ℤ) (τ : ℍ) :
    thetaSeries L ((2 * n : ℝ) +ᵥ τ) = thetaSeries L τ := by
  simpa using hL.thetaCoset_two_mul_intCast_vadd (zero_mem (dual L)) n τ

/-- The theta series of an integral lattice has period $`2`: $`\Theta_L(\tau + 2) = \Theta_L(\tau)`.
-/
@[simp]
theorem thetaSeries_two_vadd (hL : IsIntegral L) (τ : ℍ) :
    thetaSeries L ((2 : ℝ) +ᵥ τ) = thetaSeries L τ := by
  simpa using hL.thetaSeries_two_mul_intCast_vadd 1 τ

/-- The translation law of the theta series of a coset of an integral lattice, in slash form: for
{lean}`γ ∈ L^∨`, every weight {lean}`k` and every integer {lean}`n`,
$`\theta_{\gamma+L} \mid[k] T^{2n} = \exp(2 \pi i n \|\gamma\|^2) \theta_{\gamma+L}`. -/
theorem thetaCoset_slash_T_zpow_two_mul (hL : IsIntegral L) (hγ : γ ∈ dual L) (k n : ℤ) :
    thetaCoset L γ ∣[k] (ModularGroup.T ^ (2 * n)) =
      cexp (2 * π * I * (‖γ‖ ^ 2 : ℝ) * n) • thetaCoset L γ := by
  ext τ
  rw [TauCeti.ModularForm.slash_T_zpow_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_ofNat, hL.thetaCoset_two_mul_intCast_vadd hγ]

/-- The theta series of an integral lattice is invariant under $`T^2`, in every weight:
$`\Theta_L \mid[k] T^2 = \Theta_L`. -/
@[simp]
theorem thetaSeries_slash_T_sq (hL : IsIntegral L) (k : ℤ) :
    thetaSeries L ∣[k] (ModularGroup.T ^ 2) = thetaSeries L := by
  ext τ
  rw [← zpow_natCast, TauCeti.ModularForm.slash_T_zpow_apply]
  simpa using hL.thetaSeries_two_mul_intCast_vadd 1 τ

end IsIntegral

end ZLattice
