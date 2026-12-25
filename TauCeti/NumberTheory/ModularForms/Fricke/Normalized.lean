/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Separation
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
public import TauCeti.NumberTheory.ModularForms.Fricke.CharacterSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized Fricke operator $`\mathcal{W}_N`

The raw Fricke slash $`f \mapsto f \mid[k] W`, {forward_lean}`W = !![0, -1; N, 0]`, is not an
involution: it squares to the scalar
{forward_lean (ns := TauCeti)}`frickeScalar N k = (-1) ^ k * N ^ (k - 2)`
({name}`TauCeti.frickeOperator_frickeOperator`). Dividing it by $`(\sqrt{N})^{k - 2}` removes the
$`N`-power and leaves only the sign. This file applies that arithmetic normalization,

$`\mathcal{W}_N f = (\sqrt{N})^{2 - k} \cdot (f \mid[k] W)`,

proves $`\mathcal{W}_N \circ \mathcal{W}_N = (-1)^k \cdot id`, and reads off the two consequences
the theory rests on: in *even* weight $`\mathcal{W}_N` is an involution, and its $`\pm1` eigenspaces
are complementary in $`M_k(\Gamma_1(N))` and in $`S_k(\Gamma_1(N))`.

## Why the normalization is fixed once

Every later Atkin–Lehner statement —
$`\mathcal{W}_Q \mathcal{W}_R = \mathcal{W}_{QR / \gcd(Q, R)^2}` for exact divisors, the signs
$`\mathcal{W}_Q f = \varepsilon_Q f` on a newform, and the sign $`i^k \cdot \varepsilon_N` of the
functional equation of $`L(s, f)` — is a statement about the _normalized_ operator; with the raw
slash they all acquire a stray power of $`N`. So the constant is fixed once, in
{module}`TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer`, and the operator built from it
is what the rest of the theory quantifies over.

## The two constants

Two scalars attached to $`W` have names, and they are not the same one:

* {forward_lean}`TauCeti.frickeScalar N k = (-1) ^ k * N ^ (k - 2)` is what the *raw* operator
  squares to;
* {forward_lean}`TauCeti.atkinLehnerNormalizer N k = (√N) ^ (2 - k)` is the factor the raw operator
  is *multiplied by*. It is not special to the Fricke matrix — it is the normalizer of the whole
  Atkin–Lehner family, at the divisor $`Q = N` — and so lives in
  {module}`TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer`.

They are related by {forward}`TauCeti.atkinLehnerNormalizer_sq_mul_frickeScalar`: the square of the
normalizer cancels the $`N`-power of the scalar, leaving $`(-1)^k`. That single identity is the
whole arithmetic content of the file; everything else is bookkeeping around it.

## Main definitions

* {forward}`TauCeti.normalizedFrickeOperator`, {forward}`TauCeti.normalizedFrickeOperatorCusp`:
  $`\mathcal{W}_N` on $`M_k(\Gamma_1(N))` and on $`S_k(\Gamma_1(N))`.
* {forward}`TauCeti.normalizedFrickeOperatorEquiv`,
  {forward}`TauCeti.normalizedFrickeOperatorCuspEquiv`: $`\mathcal{W}_N` bundled as a linear
  automorphism, with inverse $`(-1)^k \cdot \mathcal{W}_N`.
* {forward}`TauCeti.normalizedFrickeCharRestrict`,
  {forward}`TauCeti.normalizedFrickeCharCuspRestrict`: $`\mathcal{W}_N` restricted from the $`\chi`-
  to the $`\chi^{-1}`-nebentypus space.
* {forward}`TauCeti.normalizedFrickeCharEquiv`, {forward}`TauCeti.normalizedFrickeCharCuspEquiv`:
  those restrictions bundled as linear equivalences.

## Main results

* {forward}`TauCeti.normalizedFrickeOperator_normalizedFrickeOperator_apply` and its cusp-form
  counterpart: $`\mathcal{W}_N (\mathcal{W}_N f) = (-1)^k \cdot f`.
* {forward}`TauCeti.normalizedFrickeOperator_involutive`,
  {forward}`TauCeti.normalizedFrickeOperatorCusp_involutive`: *in even weight $`\mathcal{W}_N` is an
  involution*.
* {forward}`TauCeti.normalizedFrickeOperator_level_one`,
  {forward}`TauCeti.normalizedFrickeOperatorCusp_level_one`: at level one $`\mathcal{W}_1` is the
  identity, as the Fricke matrix is then $`S` ({name}`TauCeti.frickeGL_one`).
* {forward}`TauCeti.isCompl_eigenspace_normalizedFrickeOperator`,
  {forward}`TauCeti.isCompl_eigenspace_normalizedFrickeOperatorCusp`: in even weight the $`+1` and
  $`-1` eigenspaces of $`\mathcal{W}_N` are complementary — the splitting the sign of the functional
  equation is read off.
* {forward}`TauCeti.normalizedFrickeOperator_mem_modFormCharSpace` and its cusp-form counterpart:
  like the raw operator, $`\mathcal{W}_N` carries the nebentypus $`\chi` to $`\chi^{-1}`.

## Why {name}`Even` $`k` is a hypothesis, and not a defect

$`\mathcal{W}_N \circ \mathcal{W}_N = (-1)^k \cdot id` is sharp: at odd $`k` the normalized operator
squares to $`-1`. A further factor of $`i` would repair that, but it is not what the arithmetic
normalization means — $`(\sqrt{N})^{2 - k}` is the constant the functional equation and the
Petersson pairing are stated with, and a weight-dependent extra root of unity would desynchronise
those statements from this one. Nothing is lost where the sign theory is stated: for *trivial
nebentypus* and odd $`k` the space is already zero, since $`\chi(-1) = 1 \ne -1 = (-1)^k` and
{name (scope := "TauCeti.NumberTheory.ModularForms.Parity")}`TauCeti.modFormCharSpace_eq_bot_of_char_neg_one_ne`
applies. So the square law is kept at every weight — it is what the bundled automorphism below needs
— and only the involution and the eigenspace splitting ask for {name}`Even` $`k`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.10.
* Miyake, _Modular forms_, Section 4.6.
* A. O. L. Atkin and J. Lehner, _Hecke operators on $`\Gamma_0(m)`_, Math. Ann. 185 (1970).
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-! ### The normalizing constant -/

/-- *The normalization cancels the {lean}`N`-power of {name}`frickeScalar`*, leaving the sign
$`(-1)^k`. The constant itself is {lean}`TauCeti.atkinLehnerNormalizer N k`, the normalizer of the
whole Atkin–Lehner family at the divisor $`Q = N`; only its interaction with {name}`frickeScalar` is
special to the Fricke matrix. -/
public theorem atkinLehnerNormalizer_sq_mul_frickeScalar (k : ℤ) :
    atkinLehnerNormalizer N k ^ 2 * frickeScalar N k = (-1) ^ k := by
  rw [frickeScalar_eq, ← mul_assoc, mul_comm (atkinLehnerNormalizer N k ^ 2) ((-1 : ℂ) ^ k),
    mul_assoc, atkinLehnerNormalizer_sq_mul (NeZero.ne N), mul_one]

/-! ### The operator -/

/-- *The normalized Fricke operator $`\mathcal{W}_N` on $`M_k(\Gamma_1(N))`*: the raw slash by $`W`
scaled by {lean}`atkinLehnerNormalizer N k`. Unlike {name}`frickeOperator` it squares to a sign, and
in even weight it is an involution. -/
public noncomputable def normalizedFrickeOperator (k : ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  atkinLehnerNormalizer N k • frickeOperator k

/-- Defining equation for {name}`normalizedFrickeOperator`, for clients that cannot unfold it. -/
public theorem normalizedFrickeOperator_def (k : ℤ) :
    normalizedFrickeOperator (N := N) k = atkinLehnerNormalizer N k • frickeOperator k := (rfl)

/-- On underlying functions the normalized Fricke operator is
$`(\sqrt{N})^{2 - k} \cdot (f \mid_k W)`. -/
@[simp]
public theorem coe_normalizedFrickeOperator (k : ℤ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(normalizedFrickeOperator (N := N) k f) : ℍ → ℂ) =
      atkinLehnerNormalizer N k • (⇑f ∣[k] frickeGL ℝ N) := by
  rw [normalizedFrickeOperator_def]
  ext z
  simp

/-- *The normalized Fricke operator on cusp forms* $`S_k(\Gamma_1(N))`. -/
public noncomputable def normalizedFrickeOperatorCusp (k : ℤ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  atkinLehnerNormalizer N k • frickeOperatorCusp k

/-- Defining equation for {name}`normalizedFrickeOperatorCusp`. -/
public theorem normalizedFrickeOperatorCusp_def (k : ℤ) :
    normalizedFrickeOperatorCusp (N := N) k =
      atkinLehnerNormalizer N k • frickeOperatorCusp k := (rfl)

/-- On underlying functions the normalized Fricke operator on cusp forms is
$`(\sqrt{N})^{2 - k} \cdot (f \mid_k W)`. -/
@[simp]
public theorem coe_normalizedFrickeOperatorCusp (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(normalizedFrickeOperatorCusp (N := N) k f) : ℍ → ℂ) =
      atkinLehnerNormalizer N k • (⇑f ∣[k] frickeGL ℝ N) := by
  rw [normalizedFrickeOperatorCusp_def]
  ext z
  simp

/-- *The two normalized Fricke operators agree under the coercion*
$`S_k(\Gamma_1(N)) \to M_k(\Gamma_1(N))`, since the raw ones do and the scalar is the same. -/
@[simp]
public theorem normalizedFrickeOperator_coe_cuspForm (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    normalizedFrickeOperator k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (normalizedFrickeOperatorCusp k f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  rw [normalizedFrickeOperator_def, normalizedFrickeOperatorCusp_def, LinearMap.smul_apply,
    LinearMap.smul_apply, frickeOperator_coe_cuspForm]
  ext z
  simp

/-! ### The square law -/

/-- *$`\mathcal{W}_N \circ \mathcal{W}_N = (-1)^k \cdot id` on $`M_k(\Gamma_1(N))`.* -/
public theorem normalizedFrickeOperator_normalizedFrickeOperator (k : ℤ) :
    (normalizedFrickeOperator (N := N) k).comp (normalizedFrickeOperator (N := N) k) =
      ((-1 : ℂ) ^ k) • LinearMap.id := by
  rw [normalizedFrickeOperator_def, LinearMap.smul_comp, LinearMap.comp_smul,
    frickeOperator_frickeOperator, smul_smul, smul_smul, ← pow_two,
    atkinLehnerNormalizer_sq_mul_frickeScalar]

/-- *$`\mathcal{W}_N (\mathcal{W}_N f) = (-1)^k \cdot f`* for a modular form {lean}`f`, the
pointwise form of {name}`normalizedFrickeOperator_normalizedFrickeOperator`. As for the raw operator
this, not the composition equality, is the {tactic}`simp`-normal form. -/
@[simp]
public theorem normalizedFrickeOperator_normalizedFrickeOperator_apply (k : ℤ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    normalizedFrickeOperator k (normalizedFrickeOperator k f) = ((-1 : ℂ) ^ k) • f :=
  LinearMap.congr_fun (normalizedFrickeOperator_normalizedFrickeOperator (N := N) k) f

/-- *$`\mathcal{W}_N \circ \mathcal{W}_N = (-1)^k \cdot id` on $`S_k(\Gamma_1(N))`.* -/
public theorem normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp (k : ℤ) :
    (normalizedFrickeOperatorCusp (N := N) k).comp (normalizedFrickeOperatorCusp (N := N) k) =
      ((-1 : ℂ) ^ k) • LinearMap.id := by
  rw [normalizedFrickeOperatorCusp_def, LinearMap.smul_comp, LinearMap.comp_smul,
    frickeOperatorCusp_frickeOperatorCusp, smul_smul, smul_smul, ← pow_two,
    atkinLehnerNormalizer_sq_mul_frickeScalar]

/-- *$`\mathcal{W}_N (\mathcal{W}_N f) = (-1)^k \cdot f`* for a cusp form {lean}`f`. -/
@[simp]
public theorem normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp_apply (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    normalizedFrickeOperatorCusp k (normalizedFrickeOperatorCusp k f) = ((-1 : ℂ) ^ k) • f :=
  LinearMap.congr_fun (normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp (N := N) k) f

/-! ### Even weight: an involution -/

/-- *In even weight $`\mathcal{W}_N` is an involution of $`M_k(\Gamma_1(N))`* — the property the raw
Fricke slash lacks and the whole normalization exists to supply. -/
public theorem normalizedFrickeOperator_involutive {k : ℤ} (hk : Even k) :
    Function.Involutive (normalizedFrickeOperator (N := N) k) := fun f ↦ by
  rw [normalizedFrickeOperator_normalizedFrickeOperator_apply, hk.neg_one_zpow, one_smul]

/-- *In even weight $`\mathcal{W}_N` is an involution of $`S_k(\Gamma_1(N))`.* -/
public theorem normalizedFrickeOperatorCusp_involutive {k : ℤ} (hk : Even k) :
    Function.Involutive (normalizedFrickeOperatorCusp (N := N) k) := fun f ↦ by
  rw [normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp_apply, hk.neg_one_zpow, one_smul]

/-! ### Level one -/

/-- *At level one $`\mathcal{W}_1` is the identity* on modular forms: the Fricke matrix is $`S`,
which lies in $`\Gamma_1(1)`, and the scalar is $`1`. -/
@[simp]
public theorem normalizedFrickeOperator_level_one {k : ℤ}
    (f : ModularForm ((Gamma1 1).map (mapGL ℝ)) k) :
    normalizedFrickeOperator (N := 1) k f = f := by
  apply DFunLike.coe_injective
  rw [coe_normalizedFrickeOperator, atkinLehnerNormalizer_one, one_smul,
    SlashInvariantFormClass.slash_action_eq _ _ frickeGL_one_mem]

/-- *At level one $`\mathcal{W}_1` is the identity* on cusp forms, as on modular forms
({name}`normalizedFrickeOperator_level_one`). -/
@[simp]
public theorem normalizedFrickeOperatorCusp_level_one {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    normalizedFrickeOperatorCusp (N := 1) k f = f := by
  apply DFunLike.coe_injective
  rw [coe_normalizedFrickeOperatorCusp, atkinLehnerNormalizer_one, one_smul,
    SlashInvariantFormClass.slash_action_eq _ _ frickeGL_one_mem]

/-! ### The bundled automorphism -/

/-- *$`\mathcal{W}_N` as a linear automorphism of $`M_k(\Gamma_1(N))`*, with inverse
$`(-1)^k \cdot \mathcal{W}_N`. In even weight the inverse is the operator itself. -/
public noncomputable def normalizedFrickeOperatorEquiv (k : ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k ≃ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  (frickeOperatorEquiv (N := N) k).trans <|
    LinearEquiv.smulOfUnit
      (Units.mk0 (atkinLehnerNormalizer N k) (atkinLehnerNormalizer_ne_zero (NeZero.ne N) k))

/-- The bundled normalized Fricke automorphism acts as {name}`normalizedFrickeOperator`. -/
@[simp]
public theorem normalizedFrickeOperatorEquiv_apply (k : ℤ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    normalizedFrickeOperatorEquiv (N := N) k f = normalizedFrickeOperator k f := by
  simp only [normalizedFrickeOperatorEquiv, LinearEquiv.trans_apply,
    LinearEquiv.smulOfUnit_apply, Units.val_mk0, frickeOperatorEquiv_apply,
    normalizedFrickeOperator_def, LinearMap.smul_apply]

/-- The inverse of the bundled normalized Fricke automorphism is $`(-1)^k \cdot \mathcal{W}_N`. -/
@[simp]
public theorem normalizedFrickeOperatorEquiv_symm_apply (k : ℤ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (normalizedFrickeOperatorEquiv (N := N) k).symm f =
      ((-1 : ℂ) ^ k) • normalizedFrickeOperator k f := by
  apply (normalizedFrickeOperatorEquiv (N := N) k).injective
  rw [LinearEquiv.apply_symm_apply, normalizedFrickeOperatorEquiv_apply, map_smul,
    normalizedFrickeOperator_normalizedFrickeOperator_apply, smul_smul,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
  norm_num

/-- *$`\mathcal{W}_N` as a linear automorphism of $`S_k(\Gamma_1(N))`*, with inverse
$`(-1)^k \cdot \mathcal{W}_N`. -/
public noncomputable def normalizedFrickeOperatorCuspEquiv (k : ℤ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k ≃ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  (frickeOperatorCuspEquiv (N := N) k).trans <|
    LinearEquiv.smulOfUnit
      (Units.mk0 (atkinLehnerNormalizer N k) (atkinLehnerNormalizer_ne_zero (NeZero.ne N) k))

/-- The bundled normalized Fricke automorphism on cusp forms acts as
{name}`normalizedFrickeOperatorCusp`. -/
@[simp]
public theorem normalizedFrickeOperatorCuspEquiv_apply (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    normalizedFrickeOperatorCuspEquiv (N := N) k f = normalizedFrickeOperatorCusp k f := by
  simp only [normalizedFrickeOperatorCuspEquiv, LinearEquiv.trans_apply,
    LinearEquiv.smulOfUnit_apply, Units.val_mk0, frickeOperatorCuspEquiv_apply,
    normalizedFrickeOperatorCusp_def, LinearMap.smul_apply]

/-- The inverse of the bundled normalized Fricke automorphism on cusp forms. -/
@[simp]
public theorem normalizedFrickeOperatorCuspEquiv_symm_apply (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (normalizedFrickeOperatorCuspEquiv (N := N) k).symm f =
      ((-1 : ℂ) ^ k) • normalizedFrickeOperatorCusp k f := by
  apply (normalizedFrickeOperatorCuspEquiv (N := N) k).injective
  rw [LinearEquiv.apply_symm_apply, normalizedFrickeOperatorCuspEquiv_apply, map_smul,
    normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp_apply, smul_smul,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
  norm_num

/-! ### The nebentypus -/

/-- *The normalized Fricke operator shifts the nebentypus to its inverse*: it carries
$`M_k(\Gamma_1(N), \chi)` into $`M_k(\Gamma_1(N), \chi^{-1})`. Scaling by a constant does not move a
subspace, so this is the raw statement {name}`frickeOperator_mem_modFormCharSpace` read through the
normalization. -/
public theorem normalizedFrickeOperator_mem_modFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    normalizedFrickeOperator k f ∈ modFormCharSpace k χ⁻¹ := by
  rw [normalizedFrickeOperator_def, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (frickeOperator_mem_modFormCharSpace k χ hf)

/-- *The normalized Fricke operator shifts the nebentypus to its inverse, on cusp forms.* -/
public theorem normalizedFrickeOperatorCusp_mem_cuspFormCharSpace (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    normalizedFrickeOperatorCusp k f ∈ cuspFormCharSpace k χ⁻¹ := by
  rw [normalizedFrickeOperatorCusp_def, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (frickeOperatorCusp_mem_cuspFormCharSpace k χ hf)

/-- *The normalized Fricke operator restricted to a nebentypus space*, as a linear map from
$`M_k(\Gamma_1(N), \chi)` to $`M_k(\Gamma_1(N), \chi^{-1})`. -/
public noncomputable def normalizedFrickeCharRestrict (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    modFormCharSpace k χ →ₗ[ℂ] modFormCharSpace k χ⁻¹ :=
  atkinLehnerNormalizer N k • frickeCharRestrict k χ

/-- On underlying modular forms, {name}`normalizedFrickeCharRestrict` is
{name}`normalizedFrickeOperator`. -/
@[simp]
public theorem coe_normalizedFrickeCharRestrict_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : modFormCharSpace k χ) :
    ((normalizedFrickeCharRestrict k χ f : modFormCharSpace k χ⁻¹) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      normalizedFrickeOperator k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp [normalizedFrickeCharRestrict, normalizedFrickeOperator_def]

/-- *The normalized Fricke operator restricted to a cusp-form nebentypus space*, as a linear
map from $`S_k(\Gamma_1(N), \chi)` to $`S_k(\Gamma_1(N), \chi^{-1})`. -/
public noncomputable def normalizedFrickeCharCuspRestrict (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace k χ →ₗ[ℂ] cuspFormCharSpace k χ⁻¹ :=
  atkinLehnerNormalizer N k • frickeCharCuspRestrict k χ

/-- On underlying cusp forms, {name}`normalizedFrickeCharCuspRestrict` is
{name}`normalizedFrickeOperatorCusp`. -/
@[simp]
public theorem coe_normalizedFrickeCharCuspRestrict_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : cuspFormCharSpace k χ) :
    ((normalizedFrickeCharCuspRestrict k χ f : cuspFormCharSpace k χ⁻¹) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      normalizedFrickeOperatorCusp k (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp [normalizedFrickeCharCuspRestrict, normalizedFrickeOperatorCusp_def]

/-- *The normalized Fricke automorphism carries the {lean}`χ`-space onto the $`\chi^{-1}`-space.* -/
@[simp]
public theorem map_normalizedFrickeOperatorEquiv_modFormCharSpace (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    (modFormCharSpace k χ).map (normalizedFrickeOperatorEquiv (N := N) k : _ →ₗ[ℂ] _) =
      modFormCharSpace k χ⁻¹ := by
  have heq : (normalizedFrickeOperatorEquiv (N := N) k).toLinearMap =
      atkinLehnerNormalizer N k • (frickeOperatorEquiv (N := N) k).toLinearMap := by
    ext f
    simp [normalizedFrickeOperatorEquiv_apply, normalizedFrickeOperator_def]
  rw [heq, Submodule.map_smul _ _ _ (atkinLehnerNormalizer_ne_zero (NeZero.ne N) k),
    map_frickeOperatorEquiv_modFormCharSpace]

/-- *The normalized Fricke isomorphism between nebentypus spaces*
$`M_k(\Gamma_1(N), \chi) \simeq_{\mathbb{C}} M_k(\Gamma_1(N), \chi^{-1})`. -/
public noncomputable def normalizedFrickeCharEquiv (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    modFormCharSpace k χ ≃ₗ[ℂ] modFormCharSpace k χ⁻¹ :=
  (frickeCharEquiv k χ).trans <|
    LinearEquiv.smulOfUnit
      (Units.mk0 (atkinLehnerNormalizer N k) (atkinLehnerNormalizer_ne_zero (NeZero.ne N) k))

/-- On underlying modular forms, {name}`normalizedFrickeCharEquiv` is
{name}`normalizedFrickeOperator`. -/
@[simp]
public theorem coe_normalizedFrickeCharEquiv_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : modFormCharSpace k χ) :
    ((normalizedFrickeCharEquiv k χ f : modFormCharSpace k χ⁻¹) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      normalizedFrickeOperator k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp only [normalizedFrickeCharEquiv, LinearEquiv.trans_apply,
    LinearEquiv.smulOfUnit_apply, Units.val_mk0, Submodule.coe_smul,
    coe_frickeCharEquiv_apply, normalizedFrickeOperator_def, LinearMap.smul_apply]

/-- On underlying modular forms, the inverse of {name}`normalizedFrickeCharEquiv` is
{lean}`(-1 : ℂ) ^ k • normalizedFrickeOperator (N := N) k`. -/
@[simp]
public theorem coe_normalizedFrickeCharEquiv_symm_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (g : modFormCharSpace k χ⁻¹) :
    (((normalizedFrickeCharEquiv k χ).symm g : modFormCharSpace k χ) :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      ((-1 : ℂ) ^ k) •
        normalizedFrickeOperator k (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  have hg : (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      normalizedFrickeOperator k
        (((normalizedFrickeCharEquiv k χ).symm g : modFormCharSpace k χ) :
          ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
    rw [← coe_normalizedFrickeCharEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [hg, normalizedFrickeOperator_normalizedFrickeOperator_apply, smul_smul,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
  norm_num

/-- *The normalized Fricke automorphism carries the {lean}`χ`-space of cusp forms onto the
$`\chi^{-1}`-space.* -/
@[simp]
public theorem map_normalizedFrickeOperatorCuspEquiv_cuspFormCharSpace (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    (cuspFormCharSpace k χ).map (normalizedFrickeOperatorCuspEquiv (N := N) k : _ →ₗ[ℂ] _) =
      cuspFormCharSpace k χ⁻¹ := by
  have heq : (normalizedFrickeOperatorCuspEquiv (N := N) k).toLinearMap =
      atkinLehnerNormalizer N k • (frickeOperatorCuspEquiv (N := N) k).toLinearMap := by
    ext f
    simp [normalizedFrickeOperatorCuspEquiv_apply, normalizedFrickeOperatorCusp_def]
  rw [heq, Submodule.map_smul _ _ _ (atkinLehnerNormalizer_ne_zero (NeZero.ne N) k),
    map_frickeOperatorCuspEquiv_cuspFormCharSpace]

/-- *The normalized Fricke isomorphism between cusp-form nebentypus spaces*
$`S_k(\Gamma_1(N), \chi) \simeq_{\mathbb{C}} S_k(\Gamma_1(N), \chi^{-1})`. -/
public noncomputable def normalizedFrickeCharCuspEquiv (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace k χ ≃ₗ[ℂ] cuspFormCharSpace k χ⁻¹ :=
  (frickeCharCuspEquiv k χ).trans <|
    LinearEquiv.smulOfUnit
      (Units.mk0 (atkinLehnerNormalizer N k) (atkinLehnerNormalizer_ne_zero (NeZero.ne N) k))

/-- On underlying cusp forms, {name}`normalizedFrickeCharCuspEquiv` is
{name}`normalizedFrickeOperatorCusp`. -/
@[simp]
public theorem coe_normalizedFrickeCharCuspEquiv_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (f : cuspFormCharSpace k χ) :
    ((normalizedFrickeCharCuspEquiv k χ f : cuspFormCharSpace k χ⁻¹) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      normalizedFrickeOperatorCusp k (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  simp only [normalizedFrickeCharCuspEquiv, LinearEquiv.trans_apply,
    LinearEquiv.smulOfUnit_apply, Units.val_mk0, Submodule.coe_smul,
    coe_frickeCharCuspEquiv_apply, normalizedFrickeOperatorCusp_def, LinearMap.smul_apply]

/-- On underlying cusp forms, the inverse of {name}`normalizedFrickeCharCuspEquiv` is
{lean}`(-1 : ℂ) ^ k • normalizedFrickeOperatorCusp (N := N) k`. -/
@[simp]
public theorem coe_normalizedFrickeCharCuspEquiv_symm_apply (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (g : cuspFormCharSpace k χ⁻¹) :
    (((normalizedFrickeCharCuspEquiv k χ).symm g : cuspFormCharSpace k χ) :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      ((-1 : ℂ) ^ k) •
        normalizedFrickeOperatorCusp k (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  have hg : (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      normalizedFrickeOperatorCusp k
        (((normalizedFrickeCharCuspEquiv k χ).symm g : cuspFormCharSpace k χ) :
          CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
    rw [← coe_normalizedFrickeCharCuspEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [hg, normalizedFrickeOperatorCusp_normalizedFrickeOperatorCusp_apply, smul_smul,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
  norm_num

/-! ### The eigenspace splitting in even weight -/

/-- *In even weight the $`\pm1` eigenspaces of $`\mathcal{W}_N` are complementary in
$`M_k(\Gamma_1(N))`.*

This is the splitting from which the sign of the functional equation of $`L(s, f)` is read off: on
the $`+1` eigenspace $`\mathcal{W}_N f = f`, on the $`-1` eigenspace $`\mathcal{W}_N f = -f`, and
every modular form is uniquely a sum of one of each. -/
public theorem isCompl_eigenspace_normalizedFrickeOperator {k : ℤ} (hk : Even k) :
    IsCompl (Module.End.eigenspace (normalizedFrickeOperator (N := N) k) 1)
      (Module.End.eigenspace (normalizedFrickeOperator (N := N) k) (-1)) :=
  isCompl_eigenspace_one_neg_one (isUnit_iff_ne_zero.mpr two_ne_zero)
    (normalizedFrickeOperator_involutive hk)

/-- *In even weight the $`\pm1` eigenspaces of $`\mathcal{W}_N` are complementary in
$`S_k(\Gamma_1(N))`.* -/
public theorem isCompl_eigenspace_normalizedFrickeOperatorCusp {k : ℤ} (hk : Even k) :
    IsCompl (Module.End.eigenspace (normalizedFrickeOperatorCusp (N := N) k) 1)
      (Module.End.eigenspace (normalizedFrickeOperatorCusp (N := N) k) (-1)) :=
  isCompl_eigenspace_one_neg_one (isUnit_iff_ne_zero.mpr two_ne_zero)
    (normalizedFrickeOperatorCusp_involutive hk)

end TauCeti
