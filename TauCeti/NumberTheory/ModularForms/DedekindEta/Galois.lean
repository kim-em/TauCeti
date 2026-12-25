/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.Modular.Abelianization
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois conjugation of the character of $`\eta^2`

Squaring the eta multiplier $`\varepsilon(\gamma)` removes the choice of square root in the
transformation law of $`\eta`:
$`\eta(\gamma \tau)^2 = \varepsilon(\gamma)^2 (c \tau + d) \eta(\tau)^2`. Since $`c \tau + d` is a
cocycle, $`\gamma \mapsto \varepsilon(\gamma)^2` is a character of
$`\operatorname{SL}(2, \mathbb{Z})` ({name}`TauCeti.ModularForm.etaMultiplierSqHom`, in
{module}`TauCeti.NumberTheory.ModularForms.DedekindEta.Power`), with values in the twelfth roots of
unity and trivial on $`\Gamma(12)`.

This file computes how a ring endomorphism $`\sigma` of $`\mathbb{C}` acts on this character. For a
level $`M` divisible by $`12`, let $`\sigma (\zeta_M) = \zeta_M^d` with $`\zeta_M = e^{2\pi i/M}`
and $`d` a unit modulo $`M`, and let $`D = \operatorname{diag}(1, d)`. If $`\gamma D = D \gamma'`
modulo $`M`, then $`\varepsilon(\gamma')^2 = \sigma(\varepsilon(\gamma)^2)`
({forward}`TauCeti.ModularForm.etaMultiplier_sq_eq_of_mul_diagonal_eq`). Both sides are characters
of $`\gamma`: the left one because $`\varepsilon^2` factors through
$`\operatorname{SL}(2, \mathbb{Z}/M\mathbb{Z})` and $`\gamma \mapsto D^{-1} \gamma D` is a
homomorphism there ({name}`Matrix.SpecialLinearGroup.conjDiagonal` at $`d^{-1}`). A character of
$`\operatorname{SL}(2, \mathbb{Z})` with values in a commutative group is determined by its value at
$`T`, whose class generates the abelianization, and at $`T` both sides are $`e^{2\pi i d/12}`, since
$`D^{-1} T D = T^d` and $`\varepsilon(T)^2 = e^{2\pi i/12} = \zeta_M^{M/12}`.

This is the transformation rule that makes the Fourier-coefficient action of $`\sigma` on modular
functions compatible with division by powers of $`\eta^2`: the quotient $`f / \eta^{2k}` of a
modular form of weight $`k` and level $`N` is a modular function of level $`12 N`, and $`\sigma`
twists its transformation under $`\operatorname{SL}(2, \mathbb{Z})` exactly by this rule.

## Main results

* {forward}`TauCeti.ModularForm.etaMultiplier_sq_eq_of_mul_diagonal_eq`:
  $`\varepsilon(\gamma')^2 = \sigma(\varepsilon(\gamma)^2)` when
  $`\gamma \operatorname{diag}(1, d) = \operatorname{diag}(1, d) \gamma'` modulo $`M` and
  $`\sigma(\zeta_M) = \zeta_M^d`.

## References

* Goro Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton
  University Press, 1971, §6.1, for the twisted action of $`\sigma` through
  $`\operatorname{diag}(1, d)`.

This file and its proof are taken from David Roe's (roed-math) Tau Ceti contribution
[#46675](https://github.com/TauCetiProject/TauCeti/pull/46675).
-/

public section

open Complex Matrix ModularGroup
open scoped Real ModularForm MatrixGroups UpperHalfPlane

namespace TauCeti.ModularForm

/-- *Galois conjugation of the character of $`\eta^2`.* Let $`12 \mid M`, let {lean}`σ` be a ring
endomorphism of $`\mathbb{C}` with $`\sigma (\zeta_M) = \zeta_M^d` for $`\zeta_M = e^{2\pi i/M}` and
a unit {lean}`d` modulo {lean}`M`, and let $`\gamma, \gamma' \in \operatorname{SL}(2, \mathbb{Z})`
satisfy $`\gamma \operatorname{diag}(1, d) = \operatorname{diag}(1, d) \gamma'` modulo {lean}`M`.
Then $`\varepsilon(\gamma')^2 = \sigma(\varepsilon(\gamma)^2)`. -/
theorem etaMultiplier_sq_eq_of_mul_diagonal_eq {M : ℕ} [NeZero M] (hM : 12 ∣ M)
    {σ : ℂ →+* ℂ} {d : (ZMod M)ˣ}
    (hσ : σ (ZMod.stdAddChar (1 : ZMod M)) = ZMod.stdAddChar (d : ZMod M)) {γ γ' : SL(2, ℤ)}
    (h : ((SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ : SL(2, ZMod M)) :
        Matrix (Fin 2) (Fin 2) (ZMod M)) * diagonal ![1, (d : ZMod M)] =
      diagonal ![1, (d : ZMod M)] * (SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ')) :
    etaMultiplier γ' ^ 2 = σ (etaMultiplier γ ^ 2) := by
  set red : SL(2, ℤ) →* SL(2, ZMod M) := SpecialLinearGroup.map (Int.castRingHom (ZMod M))
  have hsurj : Function.Surjective red := SpecialLinearGroup.map_intCast_zmod_surjective
  -- `ε²` is trivial on `Γ(M) = ker red`, so it factors through `SL(2, ℤ/Mℤ)`
  have hker : red.ker ≤ etaMultiplierSqHom.ker := fun γ hγ ↦ by
    refine MonoidHom.mem_ker.2 (Units.ext ?_)
    rw [coe_etaMultiplierSqHom, Units.val_one, ← zpow_natCast]
    exact etaMultiplier_zpow_eq_one_of_mem_Gamma even_two
      (by omega)
      (CongruenceSubgroup.Gamma_mem'.2 hγ)
  let χ := red.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
    ⟨etaMultiplierSqHom, hker⟩
  have hχ (γ : SL(2, ℤ)) : χ (red γ) = etaMultiplierSqHom γ :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ γ
  -- the two characters `γ ↦ ε²(D⁻¹ γ D)` and `σ ∘ ε²` agree at `T`, hence everywhere
  have hT : SpecialLinearGroup.conjDiagonal d⁻¹ (red T) = red (T ^ ((d : ZMod M).val : ℤ)) := by
    ext i j
    rw [SpecialLinearGroup.coe_conjDiagonal, inv_inv]
    fin_cases i <;> fin_cases j <;>
      simp [red, -map_zpow, SpecialLinearGroup.map_apply_coe, coe_T, coe_T_zpow, Matrix.mul_apply,
        diagonal, ZMod.natCast_val]
  have hζ : ∀ n : ℕ, cexp (π * I * n / 12) ^ 2 =
      ZMod.stdAddChar (n : ZMod M) ^ (M / 12) := by
    intro n
    have h12 : ((M / 12 : ℕ) : ℂ) * 12 = M := by exact_mod_cast Nat.div_mul_cancel hM
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    rw [← Int.cast_natCast (R := ZMod M) n, ZMod.stdAddChar_coe,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    field_simp
    rw [← h12]
    push_cast
    ring
  have key : χ.comp ((SpecialLinearGroup.conjDiagonal d⁻¹).comp red) =
      (Units.map σ.toMonoidHom).comp etaMultiplierSqHom := by
    refine TauCeti.ModularGroup.hom_ext_T (Units.ext ?_)
    simp only [MonoidHom.comp_apply, hT, hχ, coe_etaMultiplierSqHom, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, etaMultiplier_T_zpow, etaMultiplier_T]
    have hζ₁ := hζ 1
    rw [Nat.cast_one, Nat.cast_one, mul_one] at hζ₁
    rw [Int.cast_natCast, hζ, hζ₁, map_pow, hσ, ZMod.natCast_zmod_val]
  have hγ' : SpecialLinearGroup.conjDiagonal d⁻¹ (red γ) = red γ' := by
    rw [← (SpecialLinearGroup.conjDiagonal_eq_iff d).2 h,
      SpecialLinearGroup.conjDiagonal_inv_conjDiagonal]
  have := congrArg Units.val (DFunLike.congr_fun key γ)
  simpa [hγ', hχ, coe_etaMultiplierSqHom] using this

end TauCeti.ModularForm
