/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt's theorem over the integral finite adeles of a CM field

Let $`E` be a CM field containing a primitive fourth and a primitive seventh root of unity (for
instance a primitive $`5040`-th root of unity), and let {forward_lean}`Ô` be its integral finite
adeles, with the conjugation inherited from the finite adeles. This file proves Witt's extension
theorem for the standard hermitian form over {forward_lean}`Ô`: two $`n \times k` matrices $`X`,
$`Y` over {forward_lean}`Ô` that have left inverses over {forward_lean}`Ô` and the same Gram matrix
$`X^{H} \cdot X = Y^{H} \cdot Y` satisfy $`g \cdot X = Y` for a unitary matrix $`g` over
{forward_lean}`Ô`, that is for an element $`g` of the integral subgroup $`K_0` of the finite adelic
unitary group. The Gram matrix may be degenerate.

## Main results

* {forward}`NumberField.IsCMField.exists_isUnit_mul_eq_and_conjTranspose_mul_eq`: an invertible $`a`
  over {forward_lean}`Ô` with $`a \cdot X = Y` and $`a^{H} \cdot Y = X`.
* {forward}`NumberField.IsCMField.exists_mem_unitaryGroup_mul_eq`: Witt's theorem over
  {forward_lean}`Ô`.
* {forward}`TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq`: the same, with $`g \in K_0`
  acting on the finite adelic matrices.
* {forward}`TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq_of_conjTranspose_mul_self_eq_one`:
  the case of orthonormal frames.
* {forward}`TauCeti.exists_mem_integralAdelicUnitaryGroup_mul_eq_of_forall_mem`: the same for
  matrices over the finite adeles with entries in {forward_lean}`Ô`.
* {forward}`TauCeti.exists_mem_integralAdelicUnitaryGroup_smul_single_eq`: $`K_0` moves a standard
  basis vector to every integral vector of norm one.

## Method

Some $`a_0` over {forward_lean}`Ô` has $`a_0 \cdot X = Y` and $`a_0^{H} \cdot Y = X`. Adding to it a
term $`(1 - a_0 \cdot x) \cdot c \cdot (1 - y \cdot a_0)` that kills $`X` and whose adjoint kills
$`Y` makes it invertible ({name}`IsDedekindDomain.FiniteAdeleRing.exists_isUnit_add_mul_mul`). Then
$`a^{H} \cdot a` is an invertible hermitian matrix fixing $`X`, its orthonormal frame
$`T = 1 + W \cdot (a^{H} \cdot a - 1)`
({name}`Matrix.IsHermitian.exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one`) also fixes
$`X`, and $`a \cdot T` is unitary and sends $`X` to $`Y`.

## References

* U. A. First, _Witt's extension theorem for quadratic spaces over semiperfect rings_, J. Pure
  Appl. Algebra 219 (2015), Corollary 4.9.
* Ported from
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at commit bc0e48a9c6 (Apache 2.0; it descends from
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean)), file
  [src/Lib/Adelic/Witt/WittTheorem.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Adelic/Witt/WittTheorem.lean)
  (the source's lemma on primitive matrices,
  [New.exists\_isUnit\_mul\_eq\_and\_conjTranspose\_mul\_eq][WittTheorem-351],
  [New.witt\_Ô][WittTheorem-373], [New.witt\_Ô\_of\_orthonormal][WittTheorem-400]). The ported
  auxiliary results live in
  {module}`TauCeti.Algebra.Ring.Idempotent.Units`,
  {module}`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Matrix`,
  {module}`TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm` and
  {module}`TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian`.

[WittTheorem-351]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Witt/WittTheorem.lean#L351
[WittTheorem-373]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Witt/WittTheorem.lean#L373
[WittTheorem-400]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Witt/WittTheorem.lean#L400
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

/-! ### Witt's theorem over {forward_lean}`Ô` -/

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Finite κ] [DecidableEq κ]

/-- Let {lean}`X`, {lean}`Y` be matrices over the integral finite adeles {forward_lean}`Ô` with left
inverses over {forward_lean}`Ô` and {lean}`Xᴴ * X = Yᴴ * Y`. Then some invertible matrix $`a` over
{forward_lean}`Ô` sends {lean}`X` to {lean}`Y`, and its conjugate transpose sends {lean}`Y` to
{lean}`X`. -/
theorem exists_isUnit_mul_eq_and_conjTranspose_mul_eq {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)}
    {L M : Matrix κ ι (integralAdeles (𝓞 E) E)} (hL : L * X = 1) (hM : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ a : Matrix ι ι (integralAdeles (𝓞 E) E), IsUnit a ∧ a * X = Y ∧ aᴴ * Y = X := by
  have := Fintype.ofFinite κ
  -- `a₀` has both properties; it is corrected to a unit by a term that kills `X` and whose
  -- adjoint kills `Y`
  set a₀ : Matrix ι ι (integralAdeles (𝓞 E) E) := Y * L + Mᴴ * Xᴴ * (1 - X * L)
  have ha₀_X : a₀ * X = Y := by
    simp [a₀, hL, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  have ha₀_Y : a₀ᴴ * Y = X := by
    simp [a₀, hM, h_gram, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub]
  obtain ⟨c, hc⟩ := exists_isUnit_add_mul_mul a₀ (Lᴴ * Yᴴ) (X * M)
  refine ⟨a₀ + (1 - a₀ * (Lᴴ * Yᴴ)) * c * (1 - X * M * a₀), hc, ?_, ?_⟩
  · simp [ha₀_X, hM, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  · simp [ha₀_Y, hL, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]

/-- *Witt's theorem over the integral finite adeles.* Let the CM field {lean}`E` contain a primitive
fourth and a primitive seventh root of unity. If {lean}`X`, {lean}`Y` are matrices over the integral
finite adeles {forward_lean}`Ô` with left inverses over {forward_lean}`Ô` and the same Gram matrix
{lean}`Xᴴ * X = Yᴴ * Y`, then $`g \cdot X = Y` for a unitary matrix $`g` over {forward_lean}`Ô`. -/
theorem exists_mem_unitaryGroup_mul_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)}
    {L M : Matrix κ ι (integralAdeles (𝓞 E) E)} (hL : L * X = 1) (hM : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ Matrix.unitaryGroup ι (integralAdeles (𝓞 E) E), g * X = Y := by
  -- `aᴴ * a` fixes `X`, so does its orthonormal frame `T`, and `a * T` is unitary
  obtain ⟨a, ha, ha_X, ha_Y⟩ := exists_isUnit_mul_eq_and_conjTranspose_mul_eq hL hM h_gram
  have hdet : IsUnit (aᴴ * a).det := by
    have h := (isUnit_iff_isUnit_det a).1 ha
    rw [det_mul, det_conjTranspose]
    exact h.star.mul h
  obtain ⟨T, W, hT, hframe⟩ := (isHermitian_conjTranspose_mul_self a)
    |>.exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one h₄ h₇ hdet
  have hT_X : T * X = X := by
    simp [hT, ha_X, ha_Y, Matrix.mul_assoc, Matrix.sub_mul, Matrix.add_mul]
  refine ⟨a * T, ?_, by rw [Matrix.mul_assoc, hT_X, ha_X]⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using hframe

end NumberField.IsCMField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Finite κ] [DecidableEq κ]

/-- *Witt's theorem over the integral finite adeles, in $`K_0`.* Let the CM field {lean}`E` contain
a primitive fourth and a primitive seventh root of unity. If {lean}`X`, {lean}`Y` are matrices over
the integral finite adeles {forward_lean}`Ô` with left inverses over {forward_lean}`Ô` and the same
Gram matrix {lean}`Xᴴ * X = Yᴴ * Y`, then some $`g` in the integral subgroup $`K_0` of the finite
adelic unitary group sends {lean}`X` to {lean}`Y`, as matrices over the finite adeles. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)}
    {L M : Matrix κ ι (integralAdeles (𝓞 E) E)} (hL : L * X = 1) (hM : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ integralAdelicUnitaryGroup E ι,
      (((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
        X.map Subtype.val = Y.map Subtype.val := by
  obtain ⟨g, hg, hgX⟩ := exists_mem_unitaryGroup_mul_eq h₄ h₇ hL hM h_gram
  refine ⟨integralAdelicUnitaryGroupEquiv E ι (unitarySubgroupUnitsEquiv.symm ⟨g, hg⟩),
    SetLike.coe_mem _, ?_⟩
  rw [coe_integralAdelicUnitaryGroupEquiv, TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply, ← hgX]
  ext i j
  simp [Matrix.mul_apply, FiniteAdeleRing.integralGL_apply]

/-- *Witt's theorem over the integral finite adeles, for finite adelic matrices.* Let the CM field
{lean}`E` contain a primitive fourth and a primitive seventh root of unity. If {lean}`X`, {lean}`Y`
are matrices over the finite adeles with entries in {forward_lean}`Ô`, with left inverses with
entries in {forward_lean}`Ô`, and with the same Gram matrix {lean}`Xᴴ * X = Yᴴ * Y`, then some $`g`
in the integral subgroup $`K_0` of the finite adelic unitary group sends {lean}`X` to {lean}`Y`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq_of_forall_mem {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {X Y : Matrix ι κ 𝔸ᶠ[E]}
    {L M : Matrix κ ι 𝔸ᶠ[E]} (hX : ∀ i j, X i j ∈ integralAdeles (𝓞 E) E)
    (hY : ∀ i j, Y i j ∈ integralAdeles (𝓞 E) E) (hL : ∀ j i, L j i ∈ integralAdeles (𝓞 E) E)
    (hM : ∀ j i, M j i ∈ integralAdeles (𝓞 E) E) (hLX : L * X = 1) (hMY : M * Y = 1)
    (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ integralAdelicUnitaryGroup E ι,
      (((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * X = Y := by
  -- Read the four matrices over `Ô`; the three identities hold there entrywise.
  refine exists_mem_integralAdelicUnitaryGroup_mul_eq h₄ h₇
    (X := of fun i j ↦ ⟨X i j, hX i j⟩) (Y := of fun i j ↦ ⟨Y i j, hY i j⟩)
    (L := of fun j i ↦ ⟨L j i, hL j i⟩) (M := of fun j i ↦ ⟨M j i, hM j i⟩) ?_ ?_ ?_
  all_goals refine Matrix.ext fun j j' ↦ Subtype.ext ?_
  · simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrArg (· j j') hLX
  · simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrArg (· j j') hMY
  · simpa [Matrix.mul_apply] using congrArg (· j j') h_gram

/-- *Witt's theorem for orthonormal frames over the integral finite adeles.* Let the CM field
{lean}`E` contain a primitive fourth and a primitive seventh root of unity. If {lean}`X`, {lean}`Y`
are matrices over the integral finite adeles {forward_lean}`Ô` with {lean}`Xᴴ * X = 1` and
{lean}`Yᴴ * Y = 1`, then some $`g` in the integral subgroup $`K_0` of the finite adelic unitary
group sends {lean}`X` to {lean}`Y`. -/
theorem exists_mem_integralAdelicUnitaryGroup_mul_eq_of_conjTranspose_mul_self_eq_one
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {X Y : Matrix ι κ (integralAdeles (𝓞 E) E)} (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    ∃ g ∈ integralAdelicUnitaryGroup E ι,
      (((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
        X.map Subtype.val = Y.map Subtype.val :=
  exists_mem_integralAdelicUnitaryGroup_mul_eq h₄ h₇ hX hY (hX.trans hY.symm)

/-- *Witt's theorem over the integral finite adeles for one vector.* Let the CM field {lean}`E`
contain a primitive fourth and a primitive seventh root of unity. Every vector {lean}`z` of norm one
with integral entries is $`k \cdot e` for a standard basis vector $`e` and some $`k \in K_0`. -/
theorem exists_mem_integralAdelicUnitaryGroup_smul_single_eq {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (i₀ : ι) {z : ι → 𝔸ᶠ[E]}
    (hz : ∀ i, z i ∈ integralAdeles (𝓞 E) E) (hzz : star z ⬝ᵥ z = 1) :
    ∃ k : integralAdelicUnitaryGroup E ι, k • (Pi.single i₀ 1 : ι → 𝔸ᶠ[E]) = z := by
  let X : Matrix ι Unit (integralAdeles (𝓞 E) E) := Matrix.of fun i _ ↦
    (Pi.single i₀ 1 : ι → integralAdeles (𝓞 E) E) i
  let Y : Matrix ι Unit (integralAdeles (𝓞 E) E) := Matrix.of fun i _ ↦ ⟨z i, hz i⟩
  have hX : Xᴴ * X = 1 := by
    refine Matrix.ext fun a b ↦ Subtype.ext ?_
    simp [X, Matrix.mul_apply, Pi.single_apply, apply_ite]
  have hY : Yᴴ * Y = 1 := by
    refine Matrix.ext fun a b ↦ Subtype.ext ?_
    have hYY : ((Yᴴ * Y) a b : 𝔸ᶠ[E]) = star z ⬝ᵥ z := by simp [Y, Matrix.mul_apply, dotProduct]
    rw [hYY, hzz]
    simp
  obtain ⟨k, hk, hkXY⟩ :=
    exists_mem_integralAdelicUnitaryGroup_mul_eq_of_conjTranspose_mul_self_eq_one h₄ h₇ hX hY
  have hXe : X.map Subtype.val = Matrix.of fun i _ ↦ (Pi.single i₀ 1 : ι → 𝔸ᶠ[E]) i := by
    ext i _
    by_cases hi : i = i₀ <;> simp [X, hi]
  rw [hXe] at hkXY
  exact ⟨⟨k, hk⟩, funext fun i ↦ congrFun (congrFun hkXY i) ()⟩

end TauCeti
