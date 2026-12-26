/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# Laurent series with coefficients in a subfield or a subring

For a subfield $`K` of a field $`L`, the Laurent series over $`L` all of whose coefficients lie in
$`K` form a subfield of $`L(\!(X)\!)`: it is the image of $`K(\!(X)\!)` under the coefficientwise
inclusion. This is how one says that a $`q`-expansion has, for instance, cyclotomic or rational
coefficients, and shows that this property is preserved by the field operations. In the same way the
Laurent series over a ring $`R` with coefficients in a subring $`S` form a subring of $`R(\!(X)\!)`;
this expresses, for instance, that a $`q`-expansion has algebraic integer coefficients.

## Main declarations

* {forward}`TauCeti.LaurentSeries.coeffSubring` of $`S`: the Laurent series over a ring $`R` with
  coefficients in the subring $`S`.
* {forward}`TauCeti.LaurentSeries.mem_coeffSubring`: membership is a condition on every coefficient.
* {forward}`TauCeti.LaurentSeries.coe_mem_coeffSubring`,
  {forward}`TauCeti.LaurentSeries.single_mem_coeffSubring`,
  {forward}`TauCeti.LaurentSeries.C_mem_coeffSubring`: power series, monomials and constants with
  coefficients in $`S`.
* {forward}`TauCeti.LaurentSeries.expand_mem_coeffSubring_iff`: the substitution $`X \mapsto X^d`
  neither creates nor removes coefficients outside $`S`.
* {forward}`TauCeti.LaurentSeries.rescale_mem_coeffSubring_iff`: neither does the rescaling
  $`X \mapsto u X` by a unit $`u` with $`u` and $`u^{-1}` in $`S`.
* {forward}`TauCeti.LaurentSeries.coeffSubfield` of $`K`: the Laurent series over a field $`L` with
  coefficients in the subfield $`K`; as a subring it is
  {forward}`TauCeti.LaurentSeries.coeffSubring` of $`K` viewed as a subring
  ({name}`Subfield.toSubring`) ({forward}`TauCeti.LaurentSeries.coeffSubfield_toSubring`), so the
  lemmas above specialize to it.
-/

public noncomputable section

namespace TauCeti.LaurentSeries

/-! ### Laurent series with coefficients in a subring -/

section Subring

variable {R : Type*} [Ring R] {S : Subring R}

variable (S) in
/-- The Laurent series over {lean}`R` whose coefficients all lie in the subring {lean}`S`, as the
image of $`S(\!(X)\!)` under the coefficientwise inclusion
({forward}`TauCeti.LaurentSeries.mem_coeffSubring`). -/
def coeffSubring : Subring (LaurentSeries R) :=
  (HahnSeries.mapRingHom S.subtype : LaurentSeries S →+* LaurentSeries R).range

/-- A Laurent series lies in {lean}`coeffSubring S` exactly when all its coefficients lie in
{lean}`S`. -/
@[simp]
theorem mem_coeffSubring {F : LaurentSeries R} : F ∈ coeffSubring S ↔ ∀ n, F.coeff n ∈ S := by
  rw [coeffSubring, RingHom.mem_range, ← RingHom.mem_rangeS, HahnSeries.mem_map_rangeS]
  simp

/-- A power series lies in {lean}`coeffSubring S`, as a Laurent series, exactly when all its
coefficients lie in {lean}`S`. It takes priority over
{name}`TauCeti.LaurentSeries.mem_coeffSubring`, so {tactic}`simp` states the condition on the
coefficients of the power series. -/
@[simp high]
theorem coe_mem_coeffSubring {p : PowerSeries R} :
    (p : LaurentSeries R) ∈ coeffSubring S ↔ ∀ n, p.coeff n ∈ S := by
  rw [mem_coeffSubring]
  refine ⟨fun h n ↦ by simpa using h n, fun h n ↦ ?_⟩
  rw [PowerSeries.coeff_coe]
  split_ifs
  · exact S.zero_mem
  · exact h _

/-- A monomial Laurent series lies in {lean}`coeffSubring S` exactly when its coefficient lies in
{lean}`S`. It takes priority over {name}`TauCeti.LaurentSeries.mem_coeffSubring`, and since
{tactic}`simp` writes the constant {lean}`(HahnSeries.C c : HahnSeries ℤ _)` as
{lean}`HahnSeries.single 0 c`, it also decides constants. -/
@[simp high]
theorem single_mem_coeffSubring {n : ℤ} {c : R} :
    HahnSeries.single n c ∈ coeffSubring S ↔ c ∈ S := by
  rw [mem_coeffSubring]
  refine ⟨fun h ↦ by simpa using h n, fun hc m ↦ ?_⟩
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact hc
  · exact S.zero_mem

/-- A constant Laurent series lies in {lean}`coeffSubring S` exactly when its value lies in
{lean}`S`. -/
theorem C_mem_coeffSubring {c : R} : HahnSeries.C c ∈ coeffSubring S ↔ c ∈ S := by
  rw [HahnSeries.C_apply, single_mem_coeffSubring]

end Subring

/-- The substitution $`X \mapsto X^d` keeps a Laurent series in {lean}`coeffSubring S`, and a
Laurent series whose substitution lies in {lean}`coeffSubring S` already lies there: the
coefficients of {lean}`LaurentSeries.expand R d F` are those of {lean}`F` and zeros. It takes
priority over {name}`TauCeti.LaurentSeries.mem_coeffSubring`, so {tactic}`simp` reduces the
condition to {lean}`F`. -/
@[simp high]
theorem expand_mem_coeffSubring_iff {R : Type*} [CommRing R] {S : Subring R} (d : ℕ+)
    {F : LaurentSeries R} : LaurentSeries.expand R d F ∈ coeffSubring S ↔ F ∈ coeffSubring S := by
  simp only [mem_coeffSubring]
  refine ⟨fun h k ↦ by simpa using h ((d : ℤ) * k), fun h k ↦ ?_⟩
  by_cases hk : (d : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [LaurentSeries.coeff_expand_mul]
    exact h m
  · rw [LaurentSeries.coeff_expand_of_not_dvd _ _ hk]
    exact S.zero_mem

/-- Rescaling $`X \mapsto u X` by a unit {lean}`u` such that {lean}`u` and $`u^{-1}` lie in
{lean}`S` keeps a Laurent series in {lean}`coeffSubring S`, and a Laurent series whose rescaling
lies in {lean}`coeffSubring S` already lies there: the coefficient of $`X^n` is multiplied by
$`u^n`, an element of {lean}`S` with inverse in {lean}`S`. -/
theorem rescale_mem_coeffSubring_iff {R : Type*} [CommRing R] {S : Subring R} {u : Rˣ}
    (hu : (u : R) ∈ S) (hu' : (↑u⁻¹ : R) ∈ S) {F : LaurentSeries R} :
    rescale u F ∈ coeffSubring S ↔ F ∈ coeffSubring S := by
  have hpow (n : ℤ) : ((u ^ n : Rˣ) : R) ∈ S := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem hu m
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem hu' m
  simp only [mem_coeffSubring, coeff_rescale]
  refine ⟨fun h n ↦ ?_, fun h n ↦ mul_mem (hpow n) (h n)⟩
  rw [← one_mul (F.coeff n), ← Units.val_one, ← zpow_zero u, ← neg_add_cancel n, zpow_add,
    Units.val_mul, mul_assoc]
  exact mul_mem (hpow (-n)) (h n)

/-! ### Laurent series with coefficients in a subfield -/

variable {L : Type*} [Field L]

/-- The Laurent series over {lean}`L` whose coefficients all lie in the subfield {lean}`K`, as the
image of $`K(\!(X)\!)` under the coefficientwise inclusion
({forward}`TauCeti.LaurentSeries.mem_coeffSubfield`). As a subring it is
{lean}`TauCeti.LaurentSeries.coeffSubring K.toSubring`
({forward}`TauCeti.LaurentSeries.coeffSubfield_toSubring`). -/
def coeffSubfield (K : Subfield L) : Subfield (LaurentSeries L) :=
  (HahnSeries.mapRingHom K.subtype : LaurentSeries K →+* LaurentSeries L).fieldRange

variable {K : Subfield L}

/-- The Laurent series with coefficients in a subfield {lean}`K` are, as a subring, the Laurent
series with coefficients in the subring {lean}`K.toSubring`. -/
theorem coeffSubfield_toSubring : (coeffSubfield K).toSubring = coeffSubring K.toSubring := by
  ext F
  rw [Subfield.mem_toSubring, coeffSubfield, RingHom.mem_fieldRange, ← RingHom.mem_rangeS,
    HahnSeries.mem_map_rangeS, mem_coeffSubring]
  simp

/-- A Laurent series lies in {lean}`coeffSubfield K` exactly when it lies in
{lean}`coeffSubring K.toSubring`. -/
theorem mem_coeffSubfield_iff_mem_coeffSubring {F : LaurentSeries L} :
    F ∈ coeffSubfield K ↔ F ∈ coeffSubring K.toSubring := by
  rw [← coeffSubfield_toSubring, Subfield.mem_toSubring]

/-- A Laurent series lies in {lean}`coeffSubfield K` exactly when all its coefficients lie in
{lean}`K`. -/
@[simp]
theorem mem_coeffSubfield {F : LaurentSeries L} : F ∈ coeffSubfield K ↔ ∀ n, F.coeff n ∈ K := by
  simp only [mem_coeffSubfield_iff_mem_coeffSubring, mem_coeffSubring, Subfield.mem_toSubring]

/-- A power series lies in {lean}`coeffSubfield K`, as a Laurent series, exactly when all its
coefficients lie in {lean}`K`. It takes priority over
{name}`TauCeti.LaurentSeries.mem_coeffSubfield`, so {tactic}`simp` states the condition on the
coefficients of the power series. -/
@[simp high]
theorem coe_mem_coeffSubfield {p : PowerSeries L} :
    (p : LaurentSeries L) ∈ coeffSubfield K ↔ ∀ n, p.coeff n ∈ K := by
  simp only [mem_coeffSubfield_iff_mem_coeffSubring, coe_mem_coeffSubring, Subfield.mem_toSubring]

/-- A monomial Laurent series lies in {lean}`coeffSubfield K` exactly when its coefficient lies in
{lean}`K`. It takes priority over {name}`TauCeti.LaurentSeries.mem_coeffSubfield`, and since
{tactic}`simp` writes the constant {lean}`(HahnSeries.C c : HahnSeries ℤ _)` as
{lean}`HahnSeries.single 0 c`, it also decides constants. -/
@[simp high]
theorem single_mem_coeffSubfield {n : ℤ} {c : L} :
    HahnSeries.single n c ∈ coeffSubfield K ↔ c ∈ K := by
  rw [mem_coeffSubfield_iff_mem_coeffSubring, single_mem_coeffSubring, Subfield.mem_toSubring]

/-- A constant Laurent series lies in {lean}`coeffSubfield K` exactly when its value lies in
{lean}`K`. -/
theorem C_mem_coeffSubfield {c : L} : HahnSeries.C c ∈ coeffSubfield K ↔ c ∈ K := by
  rw [mem_coeffSubfield_iff_mem_coeffSubring, C_mem_coeffSubring, Subfield.mem_toSubring]

end TauCeti.LaurentSeries
