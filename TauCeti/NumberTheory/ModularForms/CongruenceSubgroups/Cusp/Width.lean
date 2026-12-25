/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.Norm.Cusps
public import TauCeti.NumberTheory.Modular.ConjugateTranslation
import Mathlib.Algebra.GCDMonoid.Nat
import TauCeti.Data.Nat.GCD
import scripts.DocRoles

set_option doc.verso true

/-!
# Cusp widths of $`\Gamma_0(N)`

At the cusp $`\gamma \infty = a / c` represented by
$`\gamma = [a,b;c,d] \in \operatorname{SL}_2(\mathbb{Z})`, the width of $`\Gamma_0(N)` is
$`\operatorname{cuspWidthGamma0}(N, \gamma) = N / \gcd(N, c^2)`. The formula holds at every positive
level and every integral representative, including infinity and negative denominators. Since
$`-I \in \Gamma_0(N)`, the full-coset translation width is also the classical projective cusp width.

The translation-membership criterion is stated for integer exponents, and the width formula uses the
existing {forward_lean (ns := TauCeti.ModularForm)}`CuspTranslationOrbit` carrier. This supplies the
arithmetic width in the cusp q-parameter and in the ramification of the finite map from level $`N`
to level one.

The conjugate $`\gamma T^w \gamma^{-1} = [1 - wac, wa^2; -wc^2, 1 + wac]` by
{forward_lean (ns := TauCeti.ModularForm)}`w = cuspWidthGamma0 N γ` is the element
{forward_lean}`TauCeti.cuspGeneratorGamma0 N γ` of $`\Gamma_0(N)`. It fixes $`\gamma \infty`, and it
acts in the coordinate $`\gamma^{-1} z` as the translation by $`w`. The width and the lower-right
entry of the generator modulo $`N` depend only on the $`\Gamma_0(N)`-orbit of the cusp (see also
{name (scope := "TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian")}`TauCeti.cuspWidthGamma0_eq_of_cuspOrbitOfSL2Z_eq`).

## Main declarations

* {forward}`TauCeti.cuspWidthGamma0`: the width $`N / \gcd(N,c^2)` of the cusp $`\gamma \infty`.
* {forward}`TauCeti.cuspWidthGamma0_eq_div_mul_gcd`: the width is $`N / (g \cdot \gcd(g, N/g))` for
  $`g = \gcd(c, N)`, the divisor in the label of the cusp.
* {forward}`TauCeti.conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd`: the translations in
  $`\Gamma_0(N)` fixing $`\gamma \infty` are the powers of $`T` with exponent divisible by the
  width.
* {forward}`TauCeti.conj_T_zpow_mem_Gamma1_iff`: the translations in $`\Gamma_1(N)` fixing
  $`\gamma \infty`; at $`\gamma = S` the cusp $`0` of $`\Gamma_1(N)` has width $`N`.
* {forward}`TauCeti.cuspGeneratorGamma0`: the element $`\gamma T^w \gamma^{-1}` of $`\Gamma_0(N)`.
* {forward}`TauCeti.cuspWidthGamma0_mul_mul` and
  {forward}`TauCeti.Gamma0Map_cuspGeneratorGamma0_mul_mul`: the width and the lower-right entry of
  the generator modulo $`N` are unchanged when $`\gamma` is multiplied on the left by an element of
  $`\Gamma_0(N)` and on the right by an element fixing $`\infty`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, §2.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

/-- A translation fixing $`\gamma \infty` lies in $`\Gamma_0(N)` exactly when its exponent times the
square of the cusp denominator is divisible by the level. -/
theorem conj_T_zpow_mem_Gamma0_iff (N : ℕ) (γ : SL(2, ℤ)) (j : ℤ) :
    γ * ModularGroup.T ^ j * γ⁻¹ ∈ Gamma0 N ↔ (N : ℤ) ∣ j * γ 1 0 ^ 2 := by
  rw [mem_Gamma0_iff_dvd]
  rw [γ.coe_conj_T_zpow j]
  simp [neg_mul]

/-- A translation fixing $`\gamma \infty` lies in $`\Gamma_1(N)` exactly when the level divides its
exponent times $`a c` and times $`c^2`, for $`\gamma = [a,b;c,d]`. At $`\gamma = S`, where $`a = 0`
and $`c = 1`, this says that the cusp $`S \infty = 0` of $`\Gamma_1(N)` has width {lean}`N`. -/
theorem conj_T_zpow_mem_Gamma1_iff (N : ℕ) (γ : SL(2, ℤ)) (j : ℤ) :
    γ * ModularGroup.T ^ j * γ⁻¹ ∈ Gamma1 N ↔
      (N : ℤ) ∣ j * γ 0 0 * γ 1 0 ∧ (N : ℤ) ∣ j * γ 1 0 ^ 2 := by
  rw [Gamma1_mem, γ.coe_conj_T_zpow j]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Int.cast_sub, Int.cast_add, Int.cast_one, sub_eq_self, add_eq_left, neg_mul, Int.cast_neg,
    neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd _ N, and_self_left]

/-- *The width of the cusp $`\gamma \infty` of $`\Gamma_0(N)`*: $`N / \gcd(N,c^2)` for
$`c = \gamma_{10}` the lower-left entry of {lean}`γ`, so that $`\gamma \infty = a / c`. At positive
level, the translations in $`\Gamma_0(N)` fixing $`\gamma \infty` are the conjugates
$`\gamma T^j \gamma^{-1}` with $`j` a multiple of the width
({forward}`conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd`). At level $`0` the width is $`0`
({forward}`cuspWidthGamma0_zero`). -/
def cuspWidthGamma0 (N : ℕ) (γ : SL(2, ℤ)) : ℕ :=
  N / Nat.gcd N ((γ 1 0).natAbs ^ 2)

theorem cuspWidthGamma0_def (N : ℕ) (γ : SL(2, ℤ)) :
    cuspWidthGamma0 N γ = N / Nat.gcd N ((γ 1 0).natAbs ^ 2) := (rfl)

/-- The width of the cusp $`\gamma \infty = a / c` of $`\Gamma_0(N)` is
$`N / (g \cdot \gcd(g, N/g))` for $`g = \gcd(c, N)`, since $`\gcd(N, c^2) = g \cdot \gcd(g, N/g)`.
It depends on the cusp only through $`g`. -/
theorem cuspWidthGamma0_eq_div_mul_gcd (N : ℕ) (γ : SL(2, ℤ)) :
    cuspWidthGamma0 N γ =
      N / (Int.gcd (γ 1 0) N * Nat.gcd (Int.gcd (γ 1 0) N) (N / Int.gcd (γ 1 0) N)) := by
  rw [cuspWidthGamma0_def, Nat.gcd_sq_eq_gcd_mul_gcd_div, Int.gcd_eq_natAbs_gcd_natAbs,
    Int.natAbs_natCast]

/-- The width of a cusp divides the level. -/
theorem cuspWidthGamma0_dvd (N : ℕ) (γ : SL(2, ℤ)) : cuspWidthGamma0 N γ ∣ N :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- The width of a cusp is positive at positive level. -/
theorem cuspWidthGamma0_pos (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) : 0 < cuspWidthGamma0 N γ :=
  Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))

/-- The width times the square of the cusp denominator is a multiple of the level. -/
theorem natCast_dvd_cuspWidthGamma0_mul_sq (N : ℕ) (γ : SL(2, ℤ)) :
    (N : ℤ) ∣ cuspWidthGamma0 N γ * γ 1 0 ^ 2 := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, cuspWidthGamma0]
  have h := mul_dvd_mul_left (N / Nat.gcd N ((γ 1 0).natAbs ^ 2))
    (Nat.gcd_dvd_right N ((γ 1 0).natAbs ^ 2))
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at h

/-- For a divisor {lean}`δ` of the level, the width $`w` of the cusp $`\gamma \infty = a / c` of
$`\Gamma_0(N)` times $`\gcd(\delta, c)^2` is a multiple of {lean}`δ`. So
$`w \gcd(\delta, c)^2 / \delta` is an integer, and $`e(\gcd(\delta, c)^2 \tau / \delta)` is an
integral power of the local parameter $`e(\tau / w)` of the cusp. -/
theorem dvd_cuspWidthGamma0_mul_gcd_sq {N δ : ℕ} (hδ : δ ∣ N) (γ : SL(2, ℤ)) :
    δ ∣ cuspWidthGamma0 N γ * Nat.gcd δ (γ 1 0).natAbs ^ 2 := by
  have h₁ : δ ∣ cuspWidthGamma0 N γ * (γ 1 0).natAbs ^ 2 :=
    hδ.trans (by simpa [Int.natAbs_mul, Int.natAbs_pow] using
      Int.natAbs_dvd_natAbs.mpr (natCast_dvd_cuspWidthGamma0_mul_sq N γ))
  have h₂ : δ ∣ cuspWidthGamma0 N γ * δ ^ 2 := (dvd_pow_self δ two_ne_zero).mul_left _
  simpa [Nat.gcd_mul_left, Nat.pow_gcd_pow, Nat.gcd_comm] using Nat.dvd_gcd h₁ h₂

/-- At level $`0` every cusp has width $`0`. -/
@[simp]
theorem cuspWidthGamma0_zero (γ : SL(2, ℤ)) : cuspWidthGamma0 0 γ = 0 := by
  simp [cuspWidthGamma0]

/-- The cusp $`\infty = 1 \infty` has width $`1`. -/
@[simp]
theorem cuspWidthGamma0_one (N : ℕ) [NeZero N] : cuspWidthGamma0 N 1 = 1 := by
  simp [cuspWidthGamma0, Nat.div_self (NeZero.pos N)]

/-- At level $`1` every cusp has width $`1`. -/
@[simp]
theorem cuspWidthGamma0_level_one (γ : SL(2, ℤ)) : cuspWidthGamma0 1 γ = 1 := by
  simp [cuspWidthGamma0]

/-- The cusps $`\gamma \infty` and $`\gamma^{-1} \infty` have the same width: their denominators
agree up to sign. -/
@[simp]
theorem cuspWidthGamma0_inv (N : ℕ) (γ : SL(2, ℤ)) :
    cuspWidthGamma0 N γ⁻¹ = cuspWidthGamma0 N γ := by
  simp [cuspWidthGamma0]

/-- The exponents of the translations in $`\Gamma_0(N)` fixing $`\gamma \infty` are precisely the
multiples of the width $`N / \gcd(N,c^2)`, where $`c = \gamma_{10}`. -/
theorem conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd (N : ℕ) [NeZero N]
    (γ : SL(2, ℤ)) (j : ℤ) :
    γ * ModularGroup.T ^ j * γ⁻¹ ∈ Gamma0 N ↔ (cuspWidthGamma0 N γ : ℤ) ∣ j := by
  rw [conj_T_zpow_mem_Gamma0_iff, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow,
    Int.natCast_dvd, cuspWidthGamma0]
  have hg : 0 < Nat.gcd N ((γ 1 0).natAbs ^ 2) := Nat.gcd_pos_of_pos_left _ (NeZero.pos N)
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) hg]
  simpa only [gcd_eq_nat_gcd, mul_comm j.natAbs] using
    (dvd_gcd_mul_iff_dvd_mul (k := N) (m := (γ 1 0).natAbs ^ 2) (n := j.natAbs)).symm

/-- The width is unchanged when {lean}`γ` is multiplied on the left by an element of $`\Gamma_0(N)`
and on the right by an element fixing $`\infty`: the translations of $`\Gamma_0(N)` fixing the two
cusps are conjugate by an element of $`\Gamma_0(N)`. -/
theorem cuspWidthGamma0_mul_mul (N : ℕ) {h : SL(2, ℤ)} (hh : h ∈ Gamma0 N)
    (γ : SL(2, ℤ)) {M : SL(2, ℤ)} (hM : M 1 0 = 0) :
    cuspWidthGamma0 N (h * γ * M) = cuspWidthGamma0 N γ := by
  rcases eq_zero_or_neZero N with rfl | _
  · simp
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [← Int.natCast_dvd_natCast]
  · rw [← conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd,
      ModularGroup.mul_mul_T_zpow_mul_inv_of_c_eq_zero h γ hM]
    exact mul_mem
      (mul_mem hh ((conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd N γ _).mpr dvd_rfl))
      (inv_mem hh)
  · rw [← conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd]
    have hmem := (conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd N (h * γ * M) _).mpr dvd_rfl
    rw [ModularGroup.mul_mul_T_zpow_mul_inv_of_c_eq_zero h γ hM] at hmem
    exact (Subgroup.mul_mem_cancel_left _ hh).mp
      ((Subgroup.mul_mem_cancel_right _ (inv_mem hh)).mp hmem)

/-- *The generator of the stabilizer of the cusp $`\gamma \infty` in $`\Gamma_0(N)`* at positive
level, up to sign: the conjugate $`\gamma T^w \gamma^{-1} = [1 - wac, wa^2; -wc^2, 1 + wac]` of the
translation by the width {forward_lean}`w = cuspWidthGamma0 N γ`. In the coordinate $`\gamma^{-1} z`
it acts as $`z \mapsto z + w` ({forward}`cuspGeneratorGamma0_smul_smul`). At level $`0` the width is
$`0`, so this element is the identity. -/
def cuspGeneratorGamma0 (N : ℕ) (γ : SL(2, ℤ)) : Gamma0 N :=
  ⟨γ * ModularGroup.T ^ (cuspWidthGamma0 N γ : ℤ) * γ⁻¹,
    (conj_T_zpow_mem_Gamma0_iff N γ _).mpr (natCast_dvd_cuspWidthGamma0_mul_sq N γ)⟩

@[simp]
theorem coe_cuspGeneratorGamma0 (N : ℕ) (γ : SL(2, ℤ)) :
    (cuspGeneratorGamma0 N γ : SL(2, ℤ)) =
      γ * ModularGroup.T ^ (cuspWidthGamma0 N γ : ℤ) * γ⁻¹ := (rfl)

/-- The entries of the generator: $`[1 - wac, wa^2; -wc^2, 1 + wac]` for $`\gamma = [a,b;c,d]` and
{forward_lean}`w = cuspWidthGamma0 N γ`. -/
theorem coe_cuspGeneratorGamma0_matrix (N : ℕ) (γ : SL(2, ℤ)) :
    ((cuspGeneratorGamma0 N γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - cuspWidthGamma0 N γ * γ 0 0 * γ 1 0, cuspWidthGamma0 N γ * γ 0 0 ^ 2;
        -cuspWidthGamma0 N γ * γ 1 0 ^ 2, 1 + cuspWidthGamma0 N γ * γ 0 0 * γ 1 0] :=
  γ.coe_conj_T_zpow _

/-- The lower-right entry of the generator modulo {lean}`N` is $`1 + wac`. -/
theorem Gamma0Map_cuspGeneratorGamma0 (N : ℕ) (γ : SL(2, ℤ)) :
    Gamma0Map N (cuspGeneratorGamma0 N γ) =
      ((1 + cuspWidthGamma0 N γ * γ 0 0 * γ 1 0 : ℤ) : ZMod N) := by
  rw [Gamma0Map_apply, coe_cuspGeneratorGamma0_matrix]
  simp

/-- The generator of the cusp $`\infty` is $`T^w`, whose lower-right entry is $`1`. -/
@[simp]
theorem Gamma0Map_cuspGeneratorGamma0_one (N : ℕ) :
    Gamma0Map N (cuspGeneratorGamma0 N 1) = 1 := by
  simp [Gamma0Map_cuspGeneratorGamma0]

/-- In the coordinate $`\gamma^{-1} z` the generator acts as the translation by the width:
$`\gamma T^w \gamma^{-1} \cdot \gamma \cdot z = \gamma \cdot (z + w)`. -/
theorem cuspGeneratorGamma0_smul_smul (N : ℕ) (γ : SL(2, ℤ)) (z : UpperHalfPlane) :
    (cuspGeneratorGamma0 N γ : SL(2, ℤ)) • γ • z =
      γ • ((cuspWidthGamma0 N γ : ℝ) +ᵥ z) := by
  rw [coe_cuspGeneratorGamma0, mul_smul, mul_smul, inv_smul_smul,
    UpperHalfPlane.modular_T_zpow_smul, Int.cast_natCast]

/-- The generator of $`h \gamma M`, for $`h \in \Gamma_0(N)` and {lean}`M` fixing $`\infty`, is the
conjugate of the generator of {lean}`γ` by {lean}`h`. -/
theorem coe_cuspGeneratorGamma0_mul_mul (N : ℕ) {h : SL(2, ℤ)} (hh : h ∈ Gamma0 N)
    (γ : SL(2, ℤ)) {M : SL(2, ℤ)} (hM : M 1 0 = 0) :
    (cuspGeneratorGamma0 N (h * γ * M) : SL(2, ℤ)) = h * cuspGeneratorGamma0 N γ * h⁻¹ := by
  rw [coe_cuspGeneratorGamma0, cuspWidthGamma0_mul_mul N hh γ hM,
    ModularGroup.mul_mul_T_zpow_mul_inv_of_c_eq_zero h γ hM, coe_cuspGeneratorGamma0]

/-- The lower-right entry modulo {lean}`N` of the generator of $`h \gamma M`, for
$`h \in \Gamma_0(N)` and {lean}`M` fixing $`\infty`, is that of the generator of {lean}`γ`. -/
theorem Gamma0Map_cuspGeneratorGamma0_mul_mul (N : ℕ) {h : SL(2, ℤ)} (hh : h ∈ Gamma0 N)
    (γ : SL(2, ℤ)) {M : SL(2, ℤ)} (hM : M 1 0 = 0) :
    Gamma0Map N (cuspGeneratorGamma0 N (h * γ * M)) = Gamma0Map N (cuspGeneratorGamma0 N γ) := by
  have : cuspGeneratorGamma0 N (h * γ * M) =
      ⟨h, hh⟩ * cuspGeneratorGamma0 N γ * (⟨h, hh⟩)⁻¹ :=
    Subtype.ext (coe_cuspGeneratorGamma0_mul_mul N hh γ hM)
  -- `Gamma0Map` is a monoid hom into `ZMod N`, so `map_inv` needs its corestriction to units
  rw [this, ← MonoidHom.coe_toHomUnits, map_mul, map_mul, map_inv, mul_inv_cancel_comm,
    MonoidHom.coe_toHomUnits]

namespace ModularForm

/-- *The width of a $`\Gamma_0(N)` cusp translation orbit.* The coset of {lean}`γ` represents
$`\gamma^{-1} \infty` in the full-coset convention. Its denominator is $`-\gamma_{10}`, so its width
is $`N / \gcd(N,\gamma_{10}^2)`. This is also the projective width because $`\Gamma_0(N)` contains
$`-I`. -/
@[simp↓ high]
theorem cuspTranslationOrbitWidth_Gamma0 (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) =
      cuspWidthGamma0 N γ := by
  refine Nat.dvd_right_iff_eq.mp fun m ↦ ?_
  rw [cuspTranslationOrbitWidth_mk_dvd_iff, ← zpow_natCast]
  simpa only [inv_inv, cuspWidthGamma0_inv, Int.natCast_dvd_natCast] using
    conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd N γ⁻¹ (m : ℤ)

end ModularForm

end TauCeti
