/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import TauCeti.Data.Int.DivMod
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex embeddings of imaginary quadratic orders

For $`D \le 0` with $`D \equiv 0, 1 \pmod 4`, {name}`QuadraticAlgebra.complexEmbedding` maps the
half-integral generator $`(D + \omega) / 2` of $`\mathbb{Q}(\sqrt{D})` to
$`\operatorname{complexGenerator}(D) = (D + \sqrt{-D} \cdot i) / 2` and sends
{forward_lean}`TauCeti.QuadraticOrder.toSubalgebra D` to the $`\mathbb{Z}`-subalgebra
$`\operatorname{complexOrder}(D) = \mathbb{Z}[\operatorname{complexGenerator}(D)] \subseteq \mathbb{C}`
(degenerating to $`\mathbb{Z}` at $`D = 0`). Because conjugation fixes
{forward_lean (ns := TauCeti.QuadraticOrder)}`complexOrder D` setwise, every ring homomorphism from
$`\mathbb{Q}(\sqrt{D})` to $`\mathbb{C}` maps
{forward_lean (ns := TauCeti.QuadraticOrder)}`toSubalgebra D` onto
{forward_lean (ns := TauCeti.QuadraticOrder)}`complexOrder D`
({forward (full := TauCeti.QuadraticOrder.map_toSubalgebra_eq_complexOrder)}`map_toSubalgebra_eq_complexOrder`).
When $`D < 0` with $`D \equiv 0, 1 \pmod 4`,
{forward_lean (ns := TauCeti.QuadraticOrder)}`complexOrder D` is the imaginary quadratic order of
discriminant $`D` in $`\mathbb{C}` with integral basis $`1, (D + \sqrt{-D} \cdot i) / 2`
({forward (full := TauCeti.QuadraticOrder.equivComplexOrder)}`equivComplexOrder`), and for all
$`D_1, D_2 \le 0` with $`D_1, D_2 \equiv 0, 1 \pmod 4` the subalgebra
$`\operatorname{complexOrder}(D) \subseteq \mathbb{C}` uniquely determines $`D`
({forward (full := TauCeti.QuadraticOrder.complexOrder_eq_iff)}`complexOrder_eq_iff`). For
$`f : \mathbb{N}`, $`\operatorname{complexOrder}(f^2 D)` is
$`\mathbb{Z} + \mathbb{Z} \cdot (f \cdot \operatorname{complexGenerator}(D))` (of index $`f` in
{forward_lean (ns := TauCeti.QuadraticOrder)}`complexOrder D` when $`D < 0` and $`f > 0`, and the
image of $`\mathbb{Z} + f \mathcal{O} K` under any complex embedding of an imaginary quadratic field
$`K` of discriminant $`D` when $`f > 0`; see
{forward (full := TauCeti.QuadraticOrder.map_toSubalgebra_intAddMulOrder_eq_complexOrder)}`map_toSubalgebra_intAddMulOrder_eq_complexOrder`).

## Main definitions

* {forward}`TauCeti.QuadraticOrder.complexGenerator`: $`(D + \sqrt{-D} \cdot i) / 2 \in \mathbb{C}`,
  totalized for all $`D : \mathbb{Z}`.
* {forward}`TauCeti.QuadraticOrder.complexOrder`: the $`\mathbb{Z}`-subalgebra
  $`\mathbb{Z}[\operatorname{complexGenerator}(D)] \subseteq \mathbb{C}` for $`D \le 0` with
  $`D \equiv 0, 1 \pmod 4`.
* {forward}`TauCeti.QuadraticOrder.equivComplexOrder`: an isomorphism of $`\mathbb{Z}`-algebras
  $`\operatorname{toSubalgebra}(D) \simeq_{\mathbb{Z}\text{-alg}} \operatorname{complexOrder}(D)`
  for $`D < 0`.

## Main results

* {forward}`TauCeti.QuadraticOrder.complexOrder_eq_bot_iff`,
  {forward}`TauCeti.QuadraticOrder.complexOrder_ne_bot`,
  {forward}`TauCeti.QuadraticOrder.complexOrder_eq_iff`: non-triviality and discriminant uniqueness
  of {forward_lean (ns := TauCeti.QuadraticOrder)}`complexOrder D`.
* {forward}`TauCeti.QuadraticOrder.map_toSubalgebra_eq_complexOrder`,
  {forward}`TauCeti.QuadraticOrder.mem_complexOrder_sq_mul_iff`,
  {forward}`TauCeti.QuadraticOrder.complexOrder_sq_mul_eq_adjoin`,
  {forward}`TauCeti.QuadraticOrder.map_toSubalgebra_intAddMulOrder_eq_complexOrder`: span
  presentation $`\mathbb{Z} + \mathbb{Z} \cdot (f \cdot \operatorname{complexGenerator}(D))` of
  $`\operatorname{complexOrder}(f^2 D)` and comparison with $`\mathbb{Z} + f \mathcal{O} K` for any
  imaginary quadratic field $`K` and complex embedding of $`K` into $`\mathbb{C}`.
* {forward}`RingHom.norm_le_one_of_mem_complexOrder`: a ring homomorphism from $`\mathbb{C}` to an
  ultrametric seminormed ring with power-multiplicative norm maps
  {forward_lean (ns := TauCeti.QuadraticOrder)}`complexOrder D` into the closed unit ball. Adapted
  from Tau Ceti PR #53827 by ajirving, following
  [New.mem\_normPairClosure\_of\_pow\_eq][grhlean-PLV-174] in the source's module on p-adic limits
  and valuations of https://github.com/lsernau/grh-lean (commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC).

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §7 and §10.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[grhlean-PLV-174]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/PadicLimitsValuation.lean#L174
-/

public noncomputable section

open Complex QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- The complex expression $`(D + \sqrt{-D} \cdot i) / 2 \in \mathbb{C}`, totalized for all
$`D : \mathbb{Z}`. When $`D < 0` with $`D \equiv 0, 1 \pmod 4`, it is the half-integral generator of
the embedded imaginary quadratic order of discriminant {lean}`D`. -/
def complexGenerator (D : ℤ) : ℂ := ((D : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2

/-- Definitional expansion of {name}`complexGenerator`. -/
theorem complexGenerator_def (D : ℤ) :
    complexGenerator D = ((D : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2 := (rfl)

/-- Real part of {lean}`complexGenerator D`. -/
@[simp] theorem re_complexGenerator (D : ℤ) : (complexGenerator D).re = (D : ℝ) / 2 := by
  simp [complexGenerator]

/-- Imaginary part of {lean}`complexGenerator D`. -/
@[simp] theorem im_complexGenerator (D : ℤ) : (complexGenerator D).im = √(-(D : ℝ)) / 2 := by
  simp [complexGenerator]

/-- For $`D < 0`, {lean}`complexGenerator D` lies strictly in the upper half-plane. -/
theorem im_complexGenerator_pos {D : ℤ} (hD0 : D < 0) : 0 < (complexGenerator D).im :=
  im_complexGenerator D ▸ half_pos (Real.sqrt_pos.mpr (neg_pos.mpr (Int.cast_lt_zero.mpr hD0)))

/-- {name}`complexEmbedding` sends $`\operatorname{generator}(D) = (D + \omega) / 2` to
{lean}`complexGenerator D`. -/
@[simp] theorem complexEmbedding_generator {D : ℤ} (ha : (D : ℚ) ≤ 0) :
    complexEmbedding ha (generator D) = complexGenerator D := by
  rw [complexEmbedding_apply, generator_re, generator_im, complexGenerator_def]; push_cast; ring

/-- For $`D \le 0` with $`D \equiv 0, 1 \pmod 4`,
$`\operatorname{complexGenerator}(D)^2 = (D - D^2) / 4 + D \cdot \operatorname{complexGenerator}(D)`.
-/
theorem complexGenerator_mul_complexGenerator {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexGenerator D * complexGenerator D =
      (((D - D ^ 2) / 4 : ℤ) : ℂ) + D * complexGenerator D := by
  simpa only [map_mul, map_add, map_zsmul, map_one, map_intCast, complexEmbedding_generator,
    zsmul_eq_mul, mul_one] using congrArg
      (complexEmbedding (a := (D : ℚ)) (Int.cast_nonpos.mpr hD0)) (generator_mul_generator D hD)

/-- *The embedded quadratic $`\mathbb{Z}`-subalgebra
$`\mathbb{Z}[\operatorname{complexGenerator}(D)] \subseteq \mathbb{C}`* for $`D \le 0` with
$`D \equiv 0, 1 \pmod 4`: the image of {lean}`toSubalgebra D hD` under
{name}`QuadraticAlgebra.complexEmbedding`. When $`D < 0`, this is the imaginary quadratic order of
discriminant {lean}`D` in $`\mathbb{C}`; at $`D = 0` it is $`\mathbb{Z}`
({lean}`(⊥ : Subalgebra ℤ ℂ)`). -/
def complexOrder (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) : Subalgebra ℤ ℂ :=
  (toSubalgebra D hD).map ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ)

/-- Definitional expansion of {name}`complexOrder`. -/
theorem complexOrder_def (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexOrder D hD0 hD =
      (toSubalgebra D hD).map ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ) :=
  (rfl)

/-- {lean}`complexOrder D` is finitely generated over $`\mathbb{Z}`. -/
instance instFiniteComplexOrder (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Module.Finite ℤ (complexOrder D hD0 hD) := by
  let f := (complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ
  exact Module.Finite.of_surjective (f.subalgebraMap (toSubalgebra D hD)).toLinearMap
    (f.subalgebraMap_surjective _)

/-- Elements of {lean}`complexOrder D` are precisely
$`m + k \cdot \operatorname{complexGenerator}(D)` for $`m, k : \mathbb{Z}`. -/
theorem mem_complexOrder_iff (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) {z : ℂ} :
    z ∈ complexOrder D hD0 hD ↔ ∃ m k : ℤ, z = m + k * complexGenerator D := by
  rw [complexOrder_def, Subalgebra.mem_map]
  refine ⟨?_, fun ⟨m, k, h⟩ ↦ ⟨m • 1 + k • generator D,
    (mem_toSubalgebra_iff D hD _).mpr ⟨m, k, rfl⟩, by simp [h, zsmul_eq_mul]⟩⟩
  rintro ⟨w, hw, rfl⟩
  obtain ⟨m, k, rfl⟩ := (mem_toSubalgebra_iff D hD w).mp hw
  exact ⟨m, k, by simp [zsmul_eq_mul]⟩

/-- The generator {lean}`complexGenerator D` belongs to {lean}`complexOrder D`. -/
@[simp] theorem complexGenerator_mem_complexOrder (D : ℤ) (hD0 : D ≤ 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) : complexGenerator D ∈ complexOrder D hD0 hD :=
  (mem_complexOrder_iff D hD0 hD).mpr ⟨0, 1, by simp⟩

/-- {lean}`complexOrder D` is generated over $`\mathbb{Z}` by {lean}`complexGenerator D`. -/
theorem complexOrder_eq_adjoin (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexOrder D hD0 hD = Algebra.adjoin ℤ {complexGenerator D} := by
  rw [complexOrder_def, toSubalgebra_eq_adjoin, AlgHom.map_adjoin, Set.image_singleton,
    AlgHom.restrictScalars_apply, complexEmbedding_generator]

/-- Every ring homomorphism {lean}`QuadraticAlgebra ℚ (D : ℚ) 0 →+* ℂ` maps
{lean}`toSubalgebra D hD` onto {lean}`complexOrder D hD0 hD` (since conjugation fixes
{lean}`complexOrder D hD0 hD` setwise). -/
theorem map_toSubalgebra_eq_complexOrder {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (φ : QuadraticAlgebra ℚ (D : ℚ) 0 →+* ℂ) :
    (toSubalgebra D hD).map φ.toIntAlgHom = complexOrder D hD0 hD := by
  rw [toSubalgebra_eq_adjoin, AlgHom.map_adjoin, Set.image_singleton, complexOrder_eq_adjoin]
  rcases φ.toRatAlgHom.eq_or_eq_comp_starAlgEquiv
      (complexEmbedding (Int.cast_nonpos.mpr hD0)) with h | h
  · have hφ : φ (generator D) = complexGenerator D := by
      simpa using AlgHom.congr_fun h (generator D)
    rw [RingHom.toIntAlgHom_apply, hφ]
  · have hφ : φ (generator D) = (D : ℂ) - complexGenerator D := by
      have := AlgHom.congr_fun h (generator D)
      simp only [RingHom.toRatAlgHom_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        starAlgEquiv_apply, complexEmbedding_star, complexEmbedding_generator] at this
      rw [this, complexGenerator_def]; simp [Complex.conj_ofReal, map_ofNat]; ring
    rw [RingHom.toIntAlgHom_apply, hφ]
    refine le_antisymm ?_ ?_ <;> rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    · exact sub_mem (Subalgebra.intCast_mem _ D) (Algebra.self_mem_adjoin_singleton ℤ _)
    · have hmem : (D : ℂ) - ((D : ℂ) - complexGenerator D) ∈
          Algebra.adjoin ℤ {(D : ℂ) - complexGenerator D} :=
        sub_mem (Subalgebra.intCast_mem _ D) (Algebra.self_mem_adjoin_singleton ℤ _)
      simpa using hmem

/-- As a $`\mathbb{Z}`-submodule of $`\mathbb{C}`, {lean}`complexOrder D` is spanned by $`1` and
{lean}`complexGenerator D`. -/
theorem complexOrder_toSubmodule (D : ℤ) (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Subalgebra.toSubmodule (complexOrder D hD0 hD) =
      Submodule.span ℤ ({1, complexGenerator D} : Set ℂ) := by
  ext z
  rw [Subalgebra.mem_toSubmodule, mem_complexOrder_iff, Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m, k, h.symm⟩, fun ⟨m, k, h⟩ ↦ ⟨m, k, h.symm⟩⟩

/-- For $`D < 0`, {lean}`complexOrder D` is strictly larger than $`\mathbb{Z}`
({lean}`(⊥ : Subalgebra ℤ ℂ)`). -/
theorem complexOrder_ne_bot {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    complexOrder D hD0.le hD ≠ ⊥ := fun hbot ↦ by
  obtain ⟨m, hm⟩ := Algebra.mem_bot.mp (hbot ▸ complexGenerator_mem_complexOrder D hD0.le hD)
  have him := congrArg Complex.im hm
  simp only [Algebra.algebraMap_eq_smul_one, zsmul_one, intCast_im] at him
  exact (im_complexGenerator_pos hD0).ne him

/-- {lean}`complexOrder D` equals $`\mathbb{Z}` ({lean}`(⊥ : Subalgebra ℤ ℂ)`) if and only if
$`D = 0`. -/
@[simp] theorem complexOrder_eq_bot_iff {D : ℤ} {hD0 : D ≤ 0} {hD : D % 4 = 0 ∨ D % 4 = 1} :
    complexOrder D hD0 hD = ⊥ ↔ D = 0 := by
  rcases hD0.lt_or_eq with hlt | rfl
  · exact ⟨fun h ↦ absurd h (complexOrder_ne_bot hlt hD), fun h ↦ absurd h hlt.ne⟩
  · simp [complexOrder_eq_adjoin, complexGenerator]

/-- For $`D < 0`, an element of $`\mathbb{Q}(\sqrt{D})` maps into {lean}`complexOrder D` under
{name}`QuadraticAlgebra.complexEmbedding` if and only if it belongs to {lean}`toSubalgebra D hD`. -/
@[simp] theorem complexEmbedding_mem_complexOrder_iff {D : ℤ} {ha : (D : ℚ) ≤ 0} {hD_le : D ≤ 0}
    {hD : D % 4 = 0 ∨ D % 4 = 1} (hD0 : D < 0) {z : QuadraticAlgebra ℚ (D : ℚ) 0} :
    complexEmbedding ha z ∈ complexOrder D hD_le hD ↔ z ∈ toSubalgebra D hD := by
  rw [complexOrder_def, Subalgebra.mem_map]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ complexEmbedding_injective (by exact_mod_cast hD0) hwz ▸ hw,
    fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- For $`D < 0`, the distinguished complex embedding restricts to a $`\mathbb{Z}`-algebra
isomorphism {lean}`toSubalgebra D hD ≃ₐ[ℤ] complexOrder D hD0.le hD`. -/
def equivComplexOrder (D : ℤ) (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    toSubalgebra D hD ≃ₐ[ℤ] complexOrder D hD0.le hD :=
  (toSubalgebra D hD).equivMapOfInjective
    ((complexEmbedding (by exact_mod_cast hD0.le)).restrictScalars ℤ)
    (complexEmbedding_injective (by exact_mod_cast hD0))

/-- Evaluation of {name}`equivComplexOrder` agrees with {name}`QuadraticAlgebra.complexEmbedding`.
-/
@[simp] theorem coe_equivComplexOrder_apply (D : ℤ) (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (z : toSubalgebra D hD) :
    (equivComplexOrder D hD0 hD z : ℂ) =
      complexEmbedding (by exact_mod_cast hD0.le) (z : QuadraticAlgebra ℚ (D : ℚ) 0) :=
  Subalgebra.coe_equivMapOfInjective_apply _ _ _ _

/-- Applying {name}`QuadraticAlgebra.complexEmbedding` after
{lean}`(equivComplexOrder D hD0 hD).symm` recovers the complex element. -/
@[simp] theorem complexEmbedding_equivComplexOrder_symm (D : ℤ) (hD0 : D < 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (z : complexOrder D hD0.le hD) :
    complexEmbedding (by exact_mod_cast hD0.le)
        ((equivComplexOrder D hD0 hD).symm z : QuadraticAlgebra ℚ (D : ℚ) 0) = z := by
  rw [← coe_equivComplexOrder_apply D hD0 hD, AlgEquiv.apply_symm_apply]

/-- *Discriminant uniqueness for embedded imaginary quadratic orders*: for $`D_1, D_2 \le 0` with
$`D_1, D_2 \equiv 0, 1 \pmod 4`, {lean}`complexOrder D₁ hD₁0 hD₁ = complexOrder D₂ hD₂0 hD₂` in
$`\mathbb{C}` if and only if $`D_1 = D_2`. -/
@[simp] theorem complexOrder_eq_iff {D₁ D₂ : ℤ} {hD₁0 : D₁ ≤ 0} {hD₁ : D₁ % 4 = 0 ∨ D₁ % 4 = 1}
    {hD₂0 : D₂ ≤ 0} {hD₂ : D₂ % 4 = 0 ∨ D₂ % 4 = 1} :
    complexOrder D₁ hD₁0 hD₁ = complexOrder D₂ hD₂0 hD₂ ↔ D₁ = D₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases hD₁0.lt_or_eq with h₁ | rfl
  · rcases hD₂0.lt_or_eq with h₂ | rfl
    · let e : toSubalgebra D₁ hD₁ ≃ₐ[ℤ] toSubalgebra D₂ hD₂ :=
        (equivComplexOrder D₁ h₁ hD₁).trans
          ((Subalgebra.equivOfEq _ _ heq).trans (equivComplexOrder D₂ h₂ hD₂).symm)
      calc D₁ = Algebra.discr ℤ (basis D₁ hD₁) := (discr_basis D₁ hD₁).symm
        _ = Algebra.discr ℤ ((basis D₁ hD₁).map e.toLinearEquiv) := by
          simpa only [Module.Basis.coe_map, AlgEquiv.coe_toLinearEquiv] using
            Algebra.discr_eq_discr_of_algEquiv (basis D₁ hD₁) e
        _ = Algebra.discr ℤ (basis D₂ hD₂) :=
          Algebra.discr_eq_discr (toSubalgebra D₂ hD₂) _ (basis D₂ hD₂)
        _ = D₂ := discr_basis D₂ hD₂
    · exact absurd (heq.trans (complexOrder_eq_bot_iff.mpr rfl)) (complexOrder_ne_bot h₁ hD₁)
  · exact (complexOrder_eq_bot_iff.mp (heq.symm.trans (complexOrder_eq_bot_iff.mpr rfl))).symm

/-- $`\operatorname{complexGenerator}(f^2 D)` differs from
$`f \cdot \operatorname{complexGenerator}(D)` by $`((f^2 - f) D) / 2`. -/
theorem complexGenerator_sq_mul (D : ℤ) (f : ℕ) :
    complexGenerator ((f : ℤ) ^ 2 * D) =
      (((((f : ℤ) ^ 2 - f) * D) / 2 : ℤ) : ℂ) + (f : ℂ) * complexGenerator D := by
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ((f : ℤ) ^ 2 - f) * D := by
    have hfac : (f : ℤ) ^ 2 - f = f * (f - 1) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (Int.even_mul_pred_self f)) D
  have hsqrt : √(-((((f : ℤ) ^ 2 * D : ℤ) : ℝ))) = (f : ℝ) * √(-(D : ℝ)) := by
    have harg : -((((f : ℤ) ^ 2 * D : ℤ) : ℝ)) = (f : ℝ) ^ 2 * -(D : ℝ) := by push_cast; ring
    rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg f)]
  rw [hq, Int.mul_ediv_cancel_left _ two_ne_zero, complexGenerator_def, complexGenerator_def, hsqrt]
  have hqC : (((f : ℤ) ^ 2 - f) * D : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
  push_cast at hqC ⊢; linear_combination hqC / 2

/-- *Span presentation of $`\operatorname{complexOrder}(f^2 D)`*: for $`D \le 0` with
$`D \equiv 0, 1 \pmod 4` and any $`f : \mathbb{N}`, the elements of
$`\operatorname{complexOrder}(f^2 D)` are precisely
$`m + k \cdot (f \cdot \operatorname{complexGenerator}(D))` for $`m, k \in \mathbb{Z}` (the suborder
of index {lean}`f` in {lean}`complexOrder D` when $`D < 0` and $`f > 0`, and the complex image of
the order $`\mathbb{Z} + f \mathcal{O} K` of conductor {lean}`f` when {lean}`D` is a negative
fundamental discriminant and $`f > 0`). -/
theorem mem_complexOrder_sq_mul_iff {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ)
    {z : ℂ} :
    z ∈ complexOrder ((f : ℤ) ^ 2 * D) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0)
        (Int.sq_mul_emod_four_eq_zero_or_one hD f) ↔
      ∃ m k : ℤ, z = m + k * ((f : ℂ) * complexGenerator D) := by
  rw [mem_complexOrder_iff, complexGenerator_sq_mul D f]
  set q : ℤ := (((f : ℤ) ^ 2 - f) * D) / 2
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m + k * q, k, by rw [h]; push_cast; ring⟩,
    fun ⟨m, k, h⟩ ↦ ⟨m - k * q, k, by rw [h]; push_cast; ring⟩⟩

/-- For $`D \le 0` with $`D \equiv 0, 1 \pmod 4` and any $`f : \mathbb{N}`,
$`\operatorname{complexOrder}(f^2 D)` is generated as a $`\mathbb{Z}`-algebra by
$`f \cdot \operatorname{complexGenerator}(D)`. -/
theorem complexOrder_sq_mul_eq_adjoin {D : ℤ} (hD0 : D ≤ 0) (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ) :
    complexOrder ((f : ℤ) ^ 2 * D) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0)
        (Int.sq_mul_emod_four_eq_zero_or_one hD f) =
      Algebra.adjoin ℤ {(f : ℂ) * complexGenerator D} := by
  refine le_antisymm ?_ ?_
  · rw [complexOrder_eq_adjoin, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
      complexGenerator_sq_mul D f]
    exact add_mem (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin rfl)
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_complexOrder_sq_mul_iff hD0 hD f]
    exact ⟨0, 1, by simp⟩

/-- *Inclusion of embedded quadratic orders*:
{lean}`complexOrder D₁ hD₁0 hD₁ ≤ complexOrder D₂ hD₂0 hD₂` exactly when $`D_1 = f^2 D_2` for some
$`f : \mathbb{N}`. -/
theorem complexOrder_le_iff {D₁ D₂ : ℤ} {hD₁0 : D₁ ≤ 0} {hD₁ : D₁ % 4 = 0 ∨ D₁ % 4 = 1}
    {hD₂0 : D₂ ≤ 0} {hD₂ : D₂ % 4 = 0 ∨ D₂ % 4 = 1} :
    complexOrder D₁ hD₁0 hD₁ ≤ complexOrder D₂ hD₂0 hD₂ ↔ ∃ f : ℕ, D₁ = (f : ℤ) ^ 2 * D₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  -- Comparing imaginary parts in `complexGenerator D₁ = m + k · complexGenerator D₂` gives
  -- `√(-D₁) = k √(-D₂)`.
  · obtain ⟨m, k, hmk⟩ := (mem_complexOrder_iff D₂ hD₂0 hD₂).mp
      (h (complexGenerator_mem_complexOrder D₁ hD₁0 hD₁))
    have him := congrArg Complex.im hmk
    simp only [im_complexGenerator, add_im, intCast_im, mul_im, intCast_re, zero_mul,
      add_zero, zero_add] at him
    have hsq := congrArg (· ^ 2) him
    simp only [div_pow, mul_pow, Real.sq_sqrt (neg_nonneg.mpr (Int.cast_nonpos.mpr hD₁0)),
      Real.sq_sqrt (neg_nonneg.mpr (Int.cast_nonpos.mpr hD₂0))] at hsq
    refine ⟨k.natAbs, ?_⟩
    rw [Int.natCast_natAbs, sq_abs]
    exact_mod_cast (by linarith : (D₁ : ℝ) = (k : ℝ) ^ 2 * D₂)
  -- Conversely, `complexOrder (f² D₂)` is generated by `f · complexGenerator D₂`.
  · rintro ⟨f, rfl⟩
    rw [complexOrder_sq_mul_eq_adjoin hD₂0 hD₂ f]
    exact Algebra.adjoin_singleton_le
      (mul_mem (Subalgebra.natCast_mem _ f) (complexGenerator_mem_complexOrder D₂ hD₂0 hD₂))

/-- *The order $`\mathbb{Z} + f \mathcal{O} K` embeds onto
$`\operatorname{complexOrder}(f^2 \cdot \operatorname{discr}(K))`*: for any imaginary quadratic
number field {lean}`K` ($`\operatorname{finrank}(\mathbb{Q}, K) = 2`,
$`\operatorname{discr}(K) \le 0`), any positive conductor {lean}`f`, and any complex embedding
{lean}`φ : K →+* ℂ`, the image of $`\operatorname{intAddMulOrder}(K, f)` under {lean}`φ` is
$`\operatorname{complexOrder}(f^2 \cdot \operatorname{discr}(K))`. -/
theorem map_toSubalgebra_intAddMulOrder_eq_complexOrder {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD0 : NumberField.discr K ≤ 0) (f : ℕ) [NeZero f]
    (φ : K →+* ℂ) :
    ((GlobalNumberFields.intAddMulOrder K f).toSubalgebra).map φ.toIntAlgHom =
      complexOrder ((f : ℤ) ^ 2 * NumberField.discr K)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0)
        (Int.sq_mul_emod_four_eq_zero_or_one
          (NumberField.discr_emod_four_eq_zero_or_one K) f) := by
  set D := (f : ℤ) ^ 2 * NumberField.discr K
  have hDlt : D < 0 := mul_neg_of_pos_of_neg
    (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos f)))
    (lt_of_le_of_ne hD0 (NumberField.discr_ne_zero K))
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  have hD4 := Int.sq_mul_emod_four_eq_zero_or_one
    (NumberField.discr_emod_four_eq_zero_or_one K) f
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨δ, hδ⟩ := NumberField.QuadraticField.exists_sq_eq_discr K
  have hfδ : ((f : K) * δ) ^ 2 = (D : K) := by rw [mul_pow, hδ]; push_cast [D]; ring
  rw [← numberFieldOrderOfSqrt_eq_intAddMulOrder hK hD4 rfl ((f : K) * δ) hfδ,
    numberFieldOrderOfSqrt_toSubalgebra, Subalgebra.map_map]
  have hcomp :
      φ.toIntAlgHom.comp ((algEquivOfSqrt D ((f : K) * δ) hfδ hK).toAlgHom.restrictScalars ℤ) =
        (φ.comp (algEquivOfSqrt D ((f : K) * δ) hfδ hK).toRingHom).toIntAlgHom := by
    ext x; rfl
  rw [hcomp]
  exact map_toSubalgebra_eq_complexOrder _ hD4 _

/-- *The ring of integers embeds into $`\operatorname{complexOrder}(\operatorname{discr}(K))`*: for
an imaginary quadratic number field {lean}`K` and any complex embedding {lean}`φ : K →+* ℂ`, the
image of an algebraic integer $`x : \mathcal{O} K` lies in the embedded maximal order
$`\operatorname{complexOrder}(\operatorname{discr}(K))`. -/
theorem apply_coe_mem_complexOrder {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hD0 : NumberField.discr K ≤ 0) (φ : K →+* ℂ)
    (x : NumberField.RingOfIntegers K) :
    φ x ∈ complexOrder (NumberField.discr K) hD0
      (NumberField.discr_emod_four_eq_zero_or_one K) := by
  have hx : φ x ∈ ((GlobalNumberFields.intAddMulOrder K 1).toSubalgebra).map φ.toIntAlgHom :=
    ⟨x, by
      simp only [GlobalNumberFields.NumberFieldOrder.intAddMulOrder_one,
        GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra, Subalgebra.coe_toSubsemiring,
        SetLike.mem_coe]
      exact x.isIntegral_coe, rfl⟩
  rw [map_toSubalgebra_intAddMulOrder_eq_complexOrder hK hD0] at hx
  convert hx using 2
  simp

/-- *Integrality bound for {lean}`complexOrder D`.* A ring homomorphism from $`\mathbb{C}` to an
ultrametric seminormed ring with power-multiplicative norm maps every element of
{lean}`complexOrder D` into the closed unit ball, since it is integral over $`\mathbb{Z}`. -/
theorem _root_.RingHom.norm_le_one_of_mem_complexOrder {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] {D : ℤ} {hD0 : D ≤ 0} {hD : D % 4 = 0 ∨ D % 4 = 1} (ι : ℂ →+* R)
    (hR : IsPowMul (‖·‖ : R → ℝ)) {α : ℂ} (hα : α ∈ complexOrder D hD0 hD) : ‖ι α‖ ≤ 1 :=
  IsUltrametricDist.norm_le_one_of_isIntegral hR
    (((Algebra.IsIntegral.isIntegral (⟨α, hα⟩ : complexOrder D hD0 hD)).map
      (complexOrder D hD0 hD).val).map ι.toIntAlgHom)

end TauCeti.QuadraticOrder
