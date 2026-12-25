/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Twist.Basic

import TauCeti.NumberTheory.DirichletCharacter.Conductor
import scripts.DocRoles

set_option doc.verso true

/-!
# Twists at the level of Atkin–Li

Let $`f \in M_k(\Gamma_1(N), \chi)` and let $`\psi` be a Dirichlet character modulo $`M`. The twist
$`f \otimes \psi = \sum \psi(n) a_n(f) q^n` of {name}`ModularForm.twist` is built at a level $`L`
with $`N M \mid L` and $`M^2 \mid L`, which is what a form for $`\Gamma_1(N)` without a nebentypus
needs. For a form with nebentypus $`\chi` a smaller level suffices:
$`f \otimes \psi \in M_k(\Gamma_1(L), \chi\psi^2)` as soon as

$`N \mid L`, $`M \cdot \operatorname{cond}(\chi\psi) \mid L` and $`M^2 \mid L`,

where $`\operatorname{cond}(\chi\psi)` is the conductor of the product of $`\chi` and $`\psi` at the
common modulus $`\operatorname{lcm}(N, M)` ({name}`DirichletCharacter.mul`). For primitive $`\psi`
of conductor $`r = M` the least such level is
$`\operatorname{lcm}(N, r \cdot \operatorname{cond}(\chi\psi), r^2)`, the level of Atkin–Li. For
imprimitive $`\psi` the modulus $`M` enters, not the conductor of $`\psi`: twisting by the trivial
character modulo $`2` deletes the even coefficients of $`\Delta`, so the result is not of level
$`1`.

Moving the translation by $`a / M` past $`\gamma \in \Gamma_0(L)` gives a matrix of $`\Gamma_0(N)`
whose lower-right entry agrees with that of $`\gamma` modulo the conductor of $`\chi` once
$`M \cdot \operatorname{cond}(\chi) \mid L` ({name}`ModularForm.coe_twist_mem_functionCharSpace`).
At a level divisible by $`M^2` this is equivalent to
$`M \cdot \operatorname{cond}(\chi\psi) \mid L`, because $`\chi` and $`\chi\psi` differ by $`\psi`,
whose conductor divides $`M`
({name}`DirichletCharacter.mul_conductor_dvd_iff_mul_conductor_mul_dvd`). So the twisted function is
invariant under $`\Gamma_1(L)`, and since congruence subgroups all have the cusps of
$`\operatorname{SL}(2, \mathbb{Z})`, the twist built at the auxiliary level $`L M` is a form for
$`\Gamma_1(L)` ({name}`ModularForm.ofSlashInvariant`).

## Main definitions

* {forward}`ModularForm.twistCharSpace`, {forward}`CuspForm.twistCharSpace`: twisting by $`\psi` as
  a $`\mathbb{C}`-linear map $`M_k(\Gamma_1(N), \chi) \to M_k(\Gamma_1(L), \chi\psi^2)`,
  respectively $`S_k(\Gamma_1(N), \chi) \to S_k(\Gamma_1(L), \chi\psi^2)`, at every level $`L`
  divisible by $`N`, $`M \cdot \operatorname{cond}(\chi\psi)` and $`M^2`.

## Main results

* {forward}`ModularForm.twistCharSpace_apply`, {forward}`ModularForm.coe_twistCharSpace`,
  {forward}`ModularForm.qExpansion_twistCharSpace_coeff`, and their {name}`CuspForm` versions: the
  image of $`f` is the twist $`f \otimes \psi`, with $`a_n(f \otimes \psi) = \psi(n) a_n(f)`.
* {forward}`CuspForm.cuspToModFormCharSpace_twistCharSpace`: the two twists commute with the
  inclusion of cusp forms into modular forms.

## References

* A. O. L. Atkin, W.-C. W. Li, _Twists of newforms and pseudo-eigenvalues of $`W`-operators_,
  Invent. Math. 48 (1978), Theorem 3.1.
* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Proposition 3.64,
  for the level $`N M^2`.
-/

public noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ZMod TauCeti

open scoped MatrixGroups ModularForm

variable {M N L : ℕ} {k : ℤ}

namespace ModularForm

/-- The twist of a form with nebentypus {lean}`χ`, built at the auxiliary level $`L M`, transforms
by $`\chi\psi^2` under $`\Gamma_0(L)` at every level {lean}`L` of Atkin–Li. -/
private lemma coe_twist_mem_functionCharSpace_of_dvd [NeZero M] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    ⇑(twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f) ∈
      functionCharSpace k
        (χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) :=
  coe_twist_mem_functionCharSpace ψ _ _ hNL hML
    ((DirichletCharacter.mul_conductor_dvd_iff_mul_conductor_mul_dvd _ ψ hML).mpr hcL) hf

-- The character is written with `MulChar.equivToUnitHom ψ`, the simp-normal form of
-- `ψ.toUnitHom` (`MulChar.toUnitHom_eq`), so that the lemmas below can be `@[simp]`.
/-- *Twisting at the level of Atkin–Li.* For a Dirichlet character {lean}`ψ` modulo {lean}`M` and a
level {lean}`L` divisible by {lean}`N`, $`M \cdot \operatorname{cond}(\chi\psi)` and $`M^2`,
twisting by {lean}`ψ` is a $`\mathbb{C}`-linear map
$`M_k(\Gamma_1(N), \chi) \to M_k(\Gamma_1(L), \chi\psi^2)`, both characters read at level {lean}`L`,
where $`\operatorname{cond}(\chi\psi)` is the conductor of the product of {lean}`χ` and {lean}`ψ` at
the common modulus. The image of $`f` is the twist $`f \otimes \psi = \sum \psi(n) a_n(f) q^n`
({forward}`coe_twistCharSpace`, {forward}`qExpansion_twistCharSpace_coeff`). For primitive {lean}`ψ`
of conductor $`r = M`, the least such level is
$`\operatorname{lcm}(N, r \cdot \operatorname{cond}(\chi\psi), r^2)`. -/
def twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M) {χ : (ZMod N)ˣ →* ℂˣ}
    (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L) :
    modFormCharSpace k χ →ₗ[ℂ] modFormCharSpace k (χ.comp (unitsMap hNL) *
      ((MulChar.equivToUnitHom ψ).comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) where
  toFun f := ⟨ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
      (twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f)
      (slash_eq_self_of_mem_functionCharSpace
        (coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property)), by
      rw [← coe_mem_functionCharSpace_iff, coe_ofSlashInvariant]
      exact coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property⟩
  map_add' _ _ := Subtype.ext <| ModularForm.ext fun _ ↦ by
    simp only [Submodule.coe_add, _root_.add_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      map_add]
  map_smul' _ _ := Subtype.ext <| ModularForm.ext fun _ ↦ by
    simp only [Submodule.coe_smul, _root_.smul_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      _root_.map_smul, RingHom.id_apply]

/-- The defining formula of the twist at the level of Atkin–Li:
$`(f \otimes \psi)(\tau) = M^{-1} \sum_a \mathcal{F}\psi(a) f(\tau + a / M)`, as for
{name}`ModularForm.twist`. -/
@[simp]
lemma twistCharSpace_apply [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : modFormCharSpace k χ) (τ : ℍ) :
    (twistCharSpace ψ hNL hML hcL f : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M,
        𝓕 ψ a * (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (((a.val : ℝ) / M) +ᵥ τ) := by
  simp only [twistCharSpace, LinearMap.coe_mk, AddHom.coe_mk, coe_ofSlashInvariant, twist_apply]

/-- The twist at the level of Atkin–Li is the twist $`f \otimes \psi` of {name}`ModularForm.twist`,
built at any level {lean}`L'` with $`N M \mid L'` and $`M^2 \mid L'`. -/
lemma coe_twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : modFormCharSpace k χ) {L' : ℕ} (hNL' : N * M ∣ L') (hML' : M * M ∣ L') :
    ⇑(twistCharSpace ψ hNL hML hcL f : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) =
      ⇑(twist ψ hNL' hML' (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  ext τ
  rw [twistCharSpace_apply, twist_apply]

/-- *The coefficients of the twist at the level of Atkin–Li*:
$`a_n(f \otimes \psi) = \psi(n) a_n(f)`. -/
@[simp]
lemma qExpansion_twistCharSpace_coeff [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : modFormCharSpace k χ) (n : ℕ) :
    (qExpansion 1 (twistCharSpace ψ hNL hML hcL f : ModularForm ((Gamma1 L).map (mapGL ℝ)) k)).coeff
      n = ψ n * (qExpansion 1 (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff n := by
  rw [coe_twistCharSpace ψ hNL hML hcL f (mul_dvd_mul_right hNL M)
    (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M), qExpansion_twist_coeff]

end ModularForm

namespace CuspForm

/-- The cusp-form twist of a form with nebentypus {lean}`χ`, built at the auxiliary level $`L M`,
transforms by $`\chi\psi^2` under $`\Gamma_0(L)` at every level {lean}`L` of Atkin–Li. -/
private lemma coe_twist_mem_functionCharSpace_of_dvd [NeZero M] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    ⇑(twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f) ∈
      functionCharSpace k
        (χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) := by
  rw [coe_twist]
  exact ModularForm.coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL
    ((coe_mem_modFormCharSpace_iff k χ f).mpr hf)

/-- *Twisting cusp forms at the level of Atkin–Li.* For a Dirichlet character {lean}`ψ` modulo
{lean}`M` and a level {lean}`L` divisible by {lean}`N`, $`M \cdot \operatorname{cond}(\chi\psi)` and
$`M^2`, twisting by {lean}`ψ` is a $`\mathbb{C}`-linear map
$`S_k(\Gamma_1(N), \chi) \to S_k(\Gamma_1(L), \chi\psi^2)`; see {name}`ModularForm.twistCharSpace`.
-/
def twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M) {χ : (ZMod N)ˣ →* ℂˣ}
    (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L) :
    cuspFormCharSpace k χ →ₗ[ℂ] cuspFormCharSpace k (χ.comp (unitsMap hNL) *
      ((MulChar.equivToUnitHom ψ).comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) where
  toFun f := ⟨ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
      (twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f)
      (slash_eq_self_of_mem_functionCharSpace
        (coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property)), by
      rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, coe_ofSlashInvariant]
      exact coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property⟩
  map_add' _ _ := Subtype.ext <| CuspForm.ext fun _ ↦ by
    simp only [Submodule.coe_add, _root_.add_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      map_add]
  map_smul' _ _ := Subtype.ext <| CuspForm.ext fun _ ↦ by
    simp only [Submodule.coe_smul, _root_.smul_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      _root_.map_smul, RingHom.id_apply]

/-- The defining formula of the cusp-form twist at the level of Atkin–Li:
$`(f \otimes \psi)(\tau) = M^{-1} \sum_a \mathcal{F}\psi(a) f(\tau + a / M)`. -/
@[simp]
lemma twistCharSpace_apply [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) (τ : ℍ) :
    (twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M,
        𝓕 ψ a * (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (((a.val : ℝ) / M) +ᵥ τ) := by
  simp only [twistCharSpace, LinearMap.coe_mk, AddHom.coe_mk, coe_ofSlashInvariant, twist_apply]

/-- The cusp-form twist at the level of Atkin–Li is the twist $`f \otimes \psi` of
{name}`CuspForm.twist`, built at any level {lean}`L'` with $`N M \mid L'` and $`M^2 \mid L'`. -/
lemma coe_twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) {L' : ℕ} (hNL' : N * M ∣ L') (hML' : M * M ∣ L') :
    ⇑(twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) =
      ⇑(twist ψ hNL' hML' (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  ext τ
  rw [twistCharSpace_apply, twist_apply]

/-- *The coefficients of the cusp-form twist at the level of Atkin–Li*:
$`a_n(f \otimes \psi) = \psi(n) a_n(f)`. -/
@[simp]
lemma qExpansion_twistCharSpace_coeff [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) (n : ℕ) :
    (qExpansion 1 (twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k)).coeff
      n = ψ n * (qExpansion 1 (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff n := by
  rw [coe_twistCharSpace ψ hNL hML hcL f (mul_dvd_mul_right hNL M)
    (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M), qExpansion_twist_coeff]

/-- Twisting at the level of Atkin–Li commutes with the inclusion {name}`cuspToModFormCharSpace` of
cusp forms into modular forms. -/
@[simp]
lemma cuspToModFormCharSpace_twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) :
    cuspToModFormCharSpace k _ (twistCharSpace ψ hNL hML hcL f) =
      ModularForm.twistCharSpace ψ hNL hML hcL (cuspToModFormCharSpace k χ f) :=
  Subtype.ext <| ModularForm.ext fun τ ↦ by simp

end CuspForm
