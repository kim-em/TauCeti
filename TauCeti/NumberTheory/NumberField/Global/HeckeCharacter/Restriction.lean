/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealCharacter
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.Ideles.WeakApproximation
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite restriction of a Hecke character

A continuous idele-class character is determined by its values on the finite ideles, by weak
approximation at infinity. In particular a character with a nonzero complex angular frequency
has infinite order even after restriction to the finite ideles. This detects nontriviality of
powers of the character in finite Euler products. At the finite idele concentrated at a finite
place $`v`, the finite restriction of $`\chi` is its component $`\chi_v` at $`v`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_unitsOfAdicCompletion`).

On finite ideles the norm character is read through the generalised index $`[x] = |x|^{-1}`
({name}`NumberField.FiniteAdeleRing.genIndex`): at the idele with finite part $`x` and infinite part
$`1`, $`|x|^s = [x]^{-s}`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_normPow_apply`),
$`|\chi(x)| = [x]^{-\sigma}` for a Hecke character $`\chi` of shift $`\sigma`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.norm_finitePart_apply`),
$`\chi |\cdot|^s = \chi` on $`\hat{O}^\times`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_mul_normPow_of_mem_integralUnits`),
and $`(\chi |\cdot|^{-1/2})(x) = \chi(x) [x]^{1/2}`
({forward}`TauCeti.GlobalNumberFields.HeckeCharacter.finitePart_mul_normPow_neg_half_apply`).

The angular nontriviality application is that of
[New.IsHeckeOfType.ne\_one][ContinuationAtOne-226] and the source's lemma on powers of such
characters in [Lib/ClassField/HeckeL/ContinuationAtOne.lean][ContinuationAtOne] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision [72fead1][grhlean-72fead1]); here
it follows from density and the infinity-type classification for idele-class characters.

[ContinuationAtOne]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean
[ContinuationAtOne-226]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeL/ContinuationAtOne.lean#L226
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- Restrict a Hecke character to the finite ideles, adjoining infinite component $`1` before
passing to the idele class. -/
def finitePart : HeckeCharacter K →* ((FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* ℂˣ) where
  toFun χ := χ.comp (IdeleClassGroup.ofFiniteIdele (𝓞 K) K)
  map_one' := ContinuousMonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ rfl

/-- The finite restriction evaluates at the idele with trivial infinite component. -/
@[simp] theorem finitePart_apply (χ : HeckeCharacter K) (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    χ.finitePart a = χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K a)) := by
  simp [finitePart]

/-- At the finite idele concentrated at a finite place {lean}`v`, the finite restriction of
{lean}`χ` is the component $`\chi_v` of {lean}`χ` at {lean}`v`. -/
theorem finitePart_unitsOfAdicCompletion (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    χ.finitePart (FiniteAdeleRing.unitsOfAdicCompletion K v u) = χ.finiteComponent v u := by
  rw [finitePart_apply, ← v.ofAdicCompletion_eq_ofFiniteIdele, finiteComponent_apply,
    IdeleClassGroup.ofAdicCompletion_apply]

/-- The Euler coefficients of the finite restriction of a Hecke character {lean}`χ` are the values
of its finite components at the chosen uniformizers. -/
theorem heckeCoeff_finitePart (χ : HeckeCharacter K)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    (χ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).heckeCoeff ϖ v =
      (χ.finiteComponent v (ϖ v) : ℂ) := by
  rw [MonoidHom.heckeCoeff_def]
  exact congrArg Units.val (finitePart_unitsOfAdicCompletion χ v (ϖ v))

/-- A Hecke character is determined by its finite restriction. -/
theorem finitePart_injective : Function.Injective (finitePart (K := K)) := by
  intro χ ψ h
  apply ContinuousMonoidHom.ext
  have he := (IdeleClassGroup.denseRange_ofFiniteIdele K).equalizer χ.continuous ψ.continuous
    (funext fun a ↦ DFunLike.congr_fun h a)
  exact congrFun he

/-- Two Hecke characters agree on the finite ideles exactly when they are equal. -/
@[simp] theorem finitePart_inj {χ ψ : HeckeCharacter K} : χ.finitePart = ψ.finitePart ↔ χ = ψ :=
  finitePart_injective.eq_iff

/-- A Hecke character is trivial if and only if its finite restriction is trivial. -/
@[simp] theorem finitePart_eq_one_iff {χ : HeckeCharacter K} : χ.finitePart = 1 ↔ χ = 1 := by
  simpa only [map_one] using (finitePart_inj (χ := χ) (ψ := 1))

/-- A Hecke character with a nonzero complex angular frequency has infinite order even after
restriction to the finite ideles. -/
theorem not_isOfFinOrder_finitePart_of_complexAngularFrequency_ne_zero (χ : HeckeCharacter K)
    {w : {v : InfinitePlace K // v.IsComplex}} (hw : χ.infinityType.complexAngularFrequency w ≠ 0) :
    ¬ IsOfFinOrder χ.finitePart := by
  intro h
  have hχ : χ.IsFiniteOrder := (finitePart_injective.isOfFinOrder_iff).mp h
  exact hw (by
    rw [infinityType_eq_toContinuous_realParity hχ,
      FiniteOrderInfinityType.toContinuous_complexAngularFrequency])

/-- Every positive power of the finite restriction is nontrivial if the Hecke character has a
nonzero complex angular frequency. -/
theorem finitePart_pow_ne_one_of_complexAngularFrequency_ne_zero (χ : HeckeCharacter K)
    {w : {v : InfinitePlace K // v.IsComplex}} (hw : χ.infinityType.complexAngularFrequency w ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : χ.finitePart ^ n ≠ 1 := fun h ↦
  χ.not_isOfFinOrder_finitePart_of_complexAngularFrequency_ne_zero hw
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, h⟩)

/-! ## The norm twists $`\chi |\cdot|^s` on finite ideles -/

section NormPow

open NumberField.FiniteAdeleRing

/-- *$`|\cdot|^s` on finite ideles.* At the idele with finite part {lean}`x` and infinite part $`1`,
$`|x|^s = [x]^{-s}`, where $`[x] = |x|^{-1}` is the generalised index of {lean}`x`. -/
theorem finitePart_normPow_apply (s : ℂ) (x : 𝔸ᶠ[K]ˣ) :
    ((normPow K s).finitePart x : ℂ) = ((genIndex K (x : 𝔸ᶠ[K]) : ℝ) : ℂ) ^ (-s) := by
  have h_arg : ((genIndex K (x : 𝔸ᶠ[K]) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by exact_mod_cast genIndex_nonneg _)]
    exact Real.pi_pos.ne
  rw [finitePart_apply, normPow_apply, coe_ideleClassNorm_ofFiniteIdele, Complex.ofReal_inv,
    Complex.inv_cpow _ _ h_arg, Complex.cpow_neg]

/-- *The modulus of a Hecke character on finite ideles.* At the idele with finite part {lean}`x` and
infinite part $`1`, $`|\chi(x)| = [x]^{-\sigma}`, where $`\sigma` is the shift of {lean}`χ` and
$`[x] = |x|^{-1}` is the generalised index of {lean}`x`. -/
theorem norm_finitePart_apply (χ : HeckeCharacter K) (x : 𝔸ᶠ[K]ˣ) :
    ‖(χ.finitePart x : ℂ)‖ = (genIndex K (x : 𝔸ᶠ[K]) : ℝ) ^ (-χ.shift) := by
  have h_nonneg : (0 : ℝ) ≤ genIndex K (x : 𝔸ᶠ[K]) := by exact_mod_cast genIndex_nonneg _
  rw [finitePart_apply, norm_apply_eq_rpow_shift, coe_ideleClassNorm_ofFiniteIdele,
    Real.inv_rpow h_nonneg, Real.rpow_neg h_nonneg]

/-- *A norm twist on integral units.* For every Hecke character {lean}`χ` and every {lean}`s`,
$`\chi |\cdot|^s` agrees with {lean}`χ` at the ideles with finite part a unit of {forward_lean}`Ô`
and infinite part $`1`. -/
theorem finitePart_mul_normPow_of_mem_integralUnits (χ : HeckeCharacter K) (s : ℂ)
    {u : 𝔸ᶠ[K]ˣ} (hu : u ∈ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    (χ * normPow K s).finitePart u = χ.finitePart u := by
  ext
  simp [finitePart_apply, ideleClassNorm_mk, ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hu]

/-- *$`\upsilon |\cdot|^{-1/2}` on finite ideles.* At the idele with finite part {lean}`x` and
infinite part $`1`, $`(\upsilon |\cdot|^{-1/2})(x) = \upsilon(x) [x]^{1/2}`, where $`[x] = |x|^{-1}`
is the generalised index of {lean}`x`. -/
theorem finitePart_mul_normPow_neg_half_apply (υ : HeckeCharacter K) (x : 𝔸ᶠ[K]ˣ) :
    ((υ * normPow K (-(2⁻¹ : ℂ))).finitePart x : ℂ) =
      υ.finitePart x * ((genIndex K (x : 𝔸ᶠ[K]) : ℝ) ^ (2⁻¹ : ℝ) : ℝ) := by
  rw [map_mul, mul_apply, Units.val_mul, finitePart_normPow_apply, neg_neg,
    Complex.ofReal_cpow (by exact_mod_cast genIndex_nonneg _)]
  norm_num

end NormPow

end TauCeti.GlobalNumberFields.HeckeCharacter
