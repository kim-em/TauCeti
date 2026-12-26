/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence parts of power series

For natural numbers $`m` and $`r`, the _congruence part_ $`f_r` of a power series $`f` is the series
made of the terms of $`f` in the degrees $`n \equiv r(\operatorname{mod}(m))`
({forward}`PowerSeries.congruencePart`). For $`m \ne 0` a power series is the sum of its $`m`
congruence parts.

Congruence parts commute with rescaling the variable, and with substitution of a series $`T` without
constant term all of whose terms have degree $`\equiv 1 (\operatorname{mod}(m))`: the powers $`T^k`
then only have terms in the degrees $`\equiv k(\operatorname{mod}(m))`, so $`(F(T))_r = F_r(T)`.
Over a field containing a primitive $`m`-th root of unity $`\zeta`, the congruence part is the
average of the rescaled series twisted by powers of the roots of unity,
$`f_r = m^{-1} \sum_{a < m} \zeta^{-a r} f(\zeta^a z)`, by the orthogonality of the characters of
$`\mathbb{Z} / m` ({name}`IsPrimitiveRoot.sum_zpow_pow_eq`).

For the coordinate $`y` of an elliptic curve with complex multiplication at a prime $`p`, the part
$`y_1` modulo $`q - 1`, with $`q` the norm of a prime above $`p`, is a Lubin–Tate parameter of the
formal group: the multiplications by roots of unity in $`\mathbb{Z}_p` act on $`y` by integral
series, so the average expresses $`y_1` integrally in $`y`, and the compatibility with substitution
makes it a parameter in which multiplication by a uniformiser has only terms in degrees
$`\equiv 1 (\operatorname{mod}(q) - 1)`.

## Main definitions

* {forward}`PowerSeries.congruencePart` $`m` $`r`: the linear map $`f \mapsto f_r` keeping the terms
  of $`f` in the degrees $`\equiv r(\operatorname{mod}(m))`.

## Main results

* {forward}`PowerSeries.congruencePart_eq_self_iff`: $`f_r = f` exactly when every nonzero
  coefficient of $`f` is in a degree $`\equiv r(\operatorname{mod}(m))`.
* {forward}`PowerSeries.sum_congruencePart`: for $`m \ne 0`, $`f` is the sum of its congruence parts
  $`f_r`, $`r < m`.
* {forward}`PowerSeries.congruencePart_mul_of_eq`, {forward}`PowerSeries.congruencePart_pow_of_eq`:
  products and powers of series concentrated in single classes are concentrated in the sum of the
  classes.
* {forward}`PowerSeries.congruencePart_rescale`: $`(f(a z))_r = f_r(a z)`.
* {forward}`PowerSeries.congruencePart_subst`: $`(F(T))_r = F_r(T)` when $`T` has no constant term
  and $`T_1 = T`.
* {forward}`PowerSeries.natCast_smul_congruencePart_eq_sum` and
  {forward}`PowerSeries.congruencePart_eq_sum`: the average over the $`m`-th roots of unity.

## References

* J. Lubin and J. Tate, _Formal complex multiplication in local fields_, Ann. of Math. 81
  (1965), 380–387, for the parameters in which multiplication by a uniformiser is a series in
  degrees $`\equiv 1 (\operatorname{mod}(q) - 1)`.
* The formal proof of the generalized Riemann hypothesis at
  {url}`https://github.com/lsernau/grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [grh/src/Lib/CM/FormalGroup/IntegralParameter.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean)
  (the source's definition of the congruence part, the source's averaging formula over the roots of
  unity, the source's rescaling lemma, the source's substitution lemma), for these statements; no
  code was copied.
-/

public section

open Finset

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R] {m r s : ℕ} {f g : R⟦X⟧}

/-- The _congruence part_ of a power series $`f` for the class of {lean}`r` modulo {lean}`m`: the
power series whose coefficient in degree $`n` is that of $`f` when {forward_lean}`n ≡ r [MOD m]`,
and $`0` otherwise. -/
noncomputable def congruencePart (m r : ℕ) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := mk fun n ↦ if n ≡ r [MOD m] then coeff n f else 0
  map_add' f g := by
    ext n
    simp only [coeff_mk, map_add]
    split_ifs <;> simp
  map_smul' c f := by
    ext n
    simp only [coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp]
theorem coeff_congruencePart (m r n : ℕ) (f : R⟦X⟧) :
    coeff n (congruencePart m r f) = if n ≡ r [MOD m] then coeff n f else 0 := by
  simp [congruencePart]

/-- The constant term is kept exactly in the congruence class of zero. -/
@[simp] theorem constantCoeff_congruencePart (m r : ℕ) (f : R⟦X⟧) :
    constantCoeff (congruencePart m r f) = if 0 ≡ r [MOD m] then constantCoeff f else 0 := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_congruencePart]

theorem coeff_congruencePart_of_modEq {n : ℕ} (h : n ≡ r [MOD m]) (f : R⟦X⟧) :
    coeff n (congruencePart m r f) = coeff n f := by
  simp [h]

theorem coeff_congruencePart_of_not_modEq {n : ℕ} (h : ¬n ≡ r [MOD m]) (f : R⟦X⟧) :
    coeff n (congruencePart m r f) = 0 := by
  simp [h]

/-- The congruence part depends only on the class of {lean}`r` modulo {lean}`m`. -/
theorem congruencePart_of_modEq (h : r ≡ s [MOD m]) :
    congruencePart (R := R) m r = congruencePart m s := by
  ext f n
  simp only [coeff_congruencePart]
  have : n ≡ r [MOD m] ↔ n ≡ s [MOD m] := ⟨fun hn ↦ hn.trans h, fun hn ↦ hn.trans h.symm⟩
  simp only [this]

/-- The congruence part for the class of {lean}`r` of the congruence part for the class of {lean}`s`
is that for the class of {lean}`r` if the two classes agree, and $`0` otherwise. -/
theorem congruencePart_congruencePart (f : R⟦X⟧) :
    congruencePart m r (congruencePart m s f) =
      if r ≡ s [MOD m] then congruencePart m r f else 0 := by
  ext n
  split_ifs with h
  · simp only [coeff_congruencePart]
    by_cases hn : n ≡ r [MOD m]
    · simp [hn, hn.trans h]
    · simp [hn]
  · simp only [coeff_congruencePart, map_zero]
    split_ifs with hn hs
    · exact absurd (hn.symm.trans hs) h
    · rfl
    · rfl

@[simp]
theorem congruencePart_congruencePart_self (f : R⟦X⟧) :
    congruencePart m r (congruencePart m r f) = congruencePart m r f := by
  simp [congruencePart_congruencePart, (Nat.ModEq.refl r : r ≡ r [MOD m])]

/-- A series equals its congruence part for the class of {lean}`r` exactly when all its nonzero
coefficients are in degrees $`\equiv r \pmod{m}`. -/
theorem congruencePart_eq_self_iff :
    congruencePart m r f = f ↔ ∀ n, coeff n f ≠ 0 → n ≡ r [MOD m] := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · by_contra hr
    exact hn (by rw [← h, coeff_congruencePart_of_not_modEq hr])
  · ext n
    by_cases hn : n ≡ r [MOD m]
    · exact coeff_congruencePart_of_modEq hn f
    · rw [coeff_congruencePart_of_not_modEq hn]
      by_contra h0
      exact hn (h n (Ne.symm h0))

/-- For $`m \ne 0`, a power series is the sum of its congruence parts for the classes $`r < m`. -/
theorem sum_congruencePart (hm : m ≠ 0) (f : R⟦X⟧) :
    ∑ r ∈ range m, congruencePart m r f = f := by
  ext n
  rw [map_sum, sum_eq_single (n % m)]
  · exact coeff_congruencePart_of_modEq (Nat.mod_modEq n m).symm f
  · intro r hr hne
    refine coeff_congruencePart_of_not_modEq (fun h ↦ hne ?_) f
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hr)] at h
    exact h.symm
  · exact fun h ↦ absurd (mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hm))) h

/-- The constant $`1` is concentrated in the class of $`0`. -/
theorem congruencePart_zero_one : congruencePart m 0 (1 : R⟦X⟧) = 1 := by
  refine congruencePart_eq_self_iff.mpr fun n hn ↦ ?_
  rw [coeff_one] at hn
  split_ifs at hn with h
  · exact h ▸ rfl
  · exact absurd rfl hn

/-- A product of series concentrated in the classes of {lean}`r` and {lean}`s` is concentrated in
the class of $`r + s`. -/
theorem congruencePart_mul_of_eq (hf : congruencePart m r f = f) (hg : congruencePart m s g = g) :
    congruencePart m (r + s) (f * g) = f * g := by
  rw [congruencePart_eq_self_iff] at hf hg ⊢
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨i, j⟩, hij, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [mem_antidiagonal] at hij
  rw [← hij]
  exact (hf i (left_ne_zero_of_mul hne)).add (hg j (right_ne_zero_of_mul hne))

/-- The {lean}`k`-th power of a series concentrated in the class of {lean}`r` is concentrated in the
class of $`k \cdot r`. -/
theorem congruencePart_pow_of_eq (hf : congruencePart m r f = f) (k : ℕ) :
    congruencePart m (k * r) (f ^ k) = f ^ k := by
  induction k with
  | zero => simpa using congruencePart_zero_one
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact congruencePart_mul_of_eq ih hf

/-- A nonzero coefficient of the {lean}`k`-th power of a series concentrated in the class of $`1` is
in a degree $`\equiv k \pmod{m}`. -/
theorem modEq_of_coeff_pow_ne_zero (hf : congruencePart m 1 f = f) {k n : ℕ}
    (hn : coeff n (f ^ k) ≠ 0) : n ≡ k [MOD m] := by
  have := congruencePart_eq_self_iff.mp (congruencePart_pow_of_eq hf k) n hn
  rwa [mul_one] at this

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {m r : ℕ}

/-- Congruence parts commute with rescaling the variable: $`(f(a z))_r = f_r(a z)`. -/
theorem congruencePart_rescale (a : R) (f : R⟦X⟧) :
    congruencePart m r (rescale a f) = rescale a (congruencePart m r f) := by
  ext n
  simp only [coeff_congruencePart, coeff_rescale]
  split_ifs <;> simp

end CommSemiring

section Subst

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {m r : ℕ}

/-- If {lean}`T` has no constant term and only terms in degrees $`\equiv 1 \pmod{m}`, then taking
congruence parts commutes with substituting {lean}`T`: $`(F(T))_r = F_r(T)`. -/
theorem congruencePart_subst {T : S⟦X⟧} (hT : HasSubst T) (hT₁ : congruencePart m 1 T = T)
    (F : R⟦X⟧) : congruencePart m r (F.subst T) = (congruencePart m r F).subst T := by
  ext n
  rw [coeff_subst' hT, coeff_congruencePart, coeff_subst' hT]
  simp only [coeff_congruencePart, ite_smul, zero_smul]
  split_ifs with hn
  · refine finsum_congr fun d ↦ ?_
    split_ifs with hd
    · rfl
    · by_contra hne
      exact hd ((modEq_of_coeff_pow_ne_zero hT₁ (right_ne_zero_of_smul hne)).symm.trans hn)
  · symm
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    split_ifs with hd
    · by_contra hne
      exact hn ((modEq_of_coeff_pow_ne_zero hT₁ (right_ne_zero_of_smul hne)).trans hd)
    · rfl

end Subst

section RootsOfUnity

variable {K : Type*} [Field K] {m : ℕ} {ζ : K}

/-- *Congruence parts as averages over roots of unity.* For a primitive {lean}`m`-th root of unity
{lean}`ζ`, the sum of the series $`\zeta^{-a r} f(\zeta^a z)` over $`a < m` is {lean}`m` times the
congruence part $`f_r` modulo {lean}`m`. -/
theorem natCast_smul_congruencePart_eq_sum (hζ : IsPrimitiveRoot ζ m) (r : ℕ) (f : K⟦X⟧) :
    (m : K) • congruencePart m r f = ∑ a ∈ range m, ((ζ ^ a)⁻¹) ^ r • rescale (ζ ^ a) f := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hζ₀ : ζ ≠ 0 := hζ.ne_zero hm.ne'
  ext n
  simp only [map_smul, coeff_congruencePart, smul_eq_mul, map_sum, coeff_rescale]
  have hterm (a : ℕ) : ((ζ ^ a)⁻¹) ^ r * ((ζ ^ a) ^ n * coeff n f) =
      (ζ ^ ((n : ℤ) - r)) ^ a * coeff n f := by
    rw [zpow_sub₀ hζ₀, zpow_natCast, zpow_natCast]
    field_simp
    ring
  simp only [hterm, ← sum_mul, ← Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ ((n : ℤ) - r)) ^ a),
    hζ.sum_zpow_pow_eq]
  have hdvd : (m : ℤ) ∣ (n : ℤ) - r ↔ n ≡ r [MOD m] := by
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd]
  simp only [hdvd]
  split_ifs <;> simp

/-- *Congruence parts as averages over roots of unity.* For a primitive {lean}`m`-th root of unity
{lean}`ζ` with $`m \ne 0`, $`f_r = m^{-1} \sum_{a < m} \zeta^{-a r} f(\zeta^a z)`. -/
theorem congruencePart_eq_sum [NeZero m] (hζ : IsPrimitiveRoot ζ m) (r : ℕ) (f : K⟦X⟧) :
    congruencePart m r f = (m : K)⁻¹ • ∑ a ∈ range m, ((ζ ^ a)⁻¹) ^ r • rescale (ζ ^ a) f := by
  have : NeZero (m : K) := hζ.neZero'
  rw [← natCast_smul_congruencePart_eq_sum hζ, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

end RootsOfUnity

end PowerSeries
