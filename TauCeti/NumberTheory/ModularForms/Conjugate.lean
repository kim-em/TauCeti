/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.MulChar.Lemmas
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugate form $`f_{\rho}(\tau) = \operatorname{conj}(f(-\operatorname{conj}(\tau)))`

The conjugate of a modular form $`f` is
$`f_{\rho}(\tau) = \operatorname{conj}(f(-\operatorname{conj}(\tau)))`. It is holomorphic, and if
$`f = \sum a_n q^n` then $`f_{\rho} = \sum \operatorname{conj}(a_n) q^n`. Mathlib's slash action of
$`\operatorname{GL}(2, \mathbb{R})` builds complex conjugation into the action of a matrix of
negative determinant, so $`f_{\rho} = f \mid[k] J` for the reflection
{forward_lean}`J = !![-1, 0; 0, 1]` ({name}`UpperHalfPlane.J`), and Mathlib's
{name}`ModularForm.translate` makes $`f_{\rho}` a modular form for $`J^{-1} \mathcal{G} J`.
Conjugation by $`J` changes the signs of the off-diagonal entries, so it preserves $`\Gamma_0(N)`
and $`\Gamma_1(N)`.

On $`\Gamma_1(N)` the conjugate form carries the nebentypus $`\chi` to its complex conjugate
$`\chi^{-1}`, since the diamond eigenvalues are roots of unity, and it intertwines the Hecke
operators $`T_n`: their coefficient formula has real coefficients apart from the values of $`\chi`.
So the conjugate of a Hecke eigenform of nebentypus $`\chi` is a Hecke eigenform of nebentypus
$`\chi^{-1}` with the complex-conjugate eigenvalues. This is the form that the Fricke involution
relates a newform to: for a newform $`f` of level $`N`, $`f \mid W_N` is a multiple of $`f_{\rho}`
(Miyake, Theorem 4.6.15), the multiple being the Atkin–Li pseudo-eigenvalue.

## Main definitions

* {forward}`ModularForm.conj`, {forward}`CuspForm.conj`: the conjugate form $`f_{\rho}`, with the
  antilinear maps {forward}`ModularForm.conjₗ` and {forward}`CuspForm.conjₗ`.
* {forward}`CuspForm.conjCharSpace`: the conjugate form as an antilinear equivalence
  $`S_k(N, \chi) \simeq S_k(N, \chi^{-1})`.

## Main results

* {forward}`TauCeti.qExpansion_slash_J`: slashing a modular form by $`J` conjugates its
  $`q`-expansion coefficients; {forward}`ModularForm.qExpansion_conj` and
  {forward}`CuspForm.qExpansion_conj` are its forms for $`f_{\rho}`.
* {forward}`ModularForm.conj_conj`: $`f \mapsto f_{\rho}` is an involution.
* {forward}`CuspForm.conj_levelRaise`: $`f \mapsto f_{\rho}` commutes with the level-raising
  operators $`V_d`.
* {forward}`TauCeti.Gamma0_map_le_conjAct_inv_J`, {forward}`TauCeti.Gamma1_map_le_conjAct_inv_J`:
  conjugation by $`J` preserves $`\Gamma_0(N)` and $`\Gamma_1(N)`.
* {forward}`ModularForm.conj_mem_modFormCharSpace`, {forward}`CuspForm.conj_mem_cuspFormCharSpace`:
  $`f \in M_k(N, \chi)` gives $`f_{\rho} \in M_k(N, \chi^{-1})`, and likewise for cusp forms.
* {forward}`CuspForm.heckeRingHomCuspCharSpace_conjCharSpace`: $`T_n (f_{\rho}) = (T_n f)_{\rho}` on
  $`S_k(N, \chi)`, and {forward}`CuspForm.heckeRingHomCuspCharSpace_conjCharSpace_eq_smul`: the
  conjugate of a $`T_n`-eigenform is a $`T_n`-eigenform with the conjugate eigenvalue.

## References

* {cite "miyake1989"}[T. Miyake, _Modular forms_], §4.6, where the conjugate form is written
  $`f_{\rho}`.
* A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of
  $`W`-operators*, Invent. Math. *48* (1978), 221–243.
-/

public noncomputable section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup

open scoped ModularForm MatrixGroups Pointwise

variable {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

namespace TauCeti

namespace UpperHalfPlane

/-- The matrix {lean}`((J : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1]` is its own
inverse. -/
@[simp]
lemma J_inv : (J : GL (Fin 2) ℝ)⁻¹ = J :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, J_sq])

/-- The $`q`-parameter at the reflected point $`J \cdot \tau = -\operatorname{conj}(\tau)` is the
conjugate of the $`q`-parameter at {lean}`τ`. -/
lemma conj_qParam_J_smul (h : ℝ) (τ : ℍ) :
    starRingEnd ℂ (Function.Periodic.qParam h (J • τ : ℍ)) = Function.Periodic.qParam h τ := by
  simp only [Function.Periodic.qParam, coe_J_smul, ← Complex.exp_conj, map_div₀, map_mul,
    map_neg, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring_nf

end UpperHalfPlane

open UpperHalfPlane

/-- Membership in $`J^{-1} \mathcal{G} J`, spelled out as a conjugation condition. -/
lemma mem_conjAct_inv_J_iff {g : GL (Fin 2) ℝ} :
    g ∈ ConjAct.toConjAct J⁻¹ • 𝒢 ↔ J * g * J ∈ 𝒢 := by
  rw [map_inv, 𝒢.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul, J_inv]

/-- A subgroup contained in its conjugate $`J^{-1} \mathcal{G} J` by the involution {name}`J` is
equal to it. -/
lemma conjAct_inv_J_smul_eq_of_le (hJ : 𝒢 ≤ ConjAct.toConjAct J⁻¹ • 𝒢) :
    ConjAct.toConjAct J⁻¹ • 𝒢 = 𝒢 := by
  refine le_antisymm (fun g hg ↦ ?_) hJ
  have h := hJ (mem_conjAct_inv_J_iff.mp hg)
  rw [mem_conjAct_inv_J_iff] at h
  have hJJ : (J : GL (Fin 2) ℝ) * J = 1 := by rw [← sq, J_sq]
  have hg : J * (J * g * J) * J = (J * J) * g * (J * J) := by group
  rwa [hg, hJJ, one_mul, mul_one] at h

/-- A strict period of {lean}`𝒢` is a strict period of $`J^{-1} \mathcal{G} J`: conjugating
{lean}`!![1, h; 0, 1]` by {name}`J` gives its inverse {lean}`!![1, -h; 0, 1]`. -/
lemma mem_strictPeriods_conjAct_inv_J {h : ℝ} (hΓ : h ∈ 𝒢.strictPeriods) :
    h ∈ (ConjAct.toConjAct J⁻¹ • 𝒢).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, mem_conjAct_inv_J_iff]
  convert 𝒢.inv_mem (Subgroup.mem_strictPeriods_iff.mp hΓ) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

/-- *Slashing by {name}`J` conjugates the $`q`-expansion coefficients.* For a modular form {lean}`f`
of weight {lean}`k` on {lean}`𝒢` and a strict period {lean}`h` of {lean}`𝒢`, the $`q`-expansion of
$`f \mid[k] J = \operatorname{conj} \circ f \circ (\tau \mapsto -\operatorname{conj}(\tau))` is that
of {lean}`f` with every coefficient conjugated. -/
theorem qExpansion_slash_J {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒢 k] (f : F)
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ 𝒢.strictPeriods) :
    qExpansion h (⇑f ∣[k] J) = PowerSeries.map (starRingEnd ℂ) (qExpansion h f) := by
  have : Fact (IsCusp OnePoint.infty 𝒢) := ⟨𝒢.isCusp_of_mem_strictPeriods hh hΓ⟩
  ext m
  rw [PowerSeries.coeff_map, ← _root_.ModularForm.coe_translate f J]
  refine (ModularFormClass.qExpansion_coeff_unique hh (mem_strictPeriods_conjAct_inv_J hΓ)
    (c := fun m ↦ starRingEnd ℂ ((qExpansion h f).coeff m)) (fun τ ↦ ?_) m).symm
  rw [_root_.ModularForm.coe_translate, slash_J_apply]
  simpa [conj_qParam_J_smul] using
    (Complex.hasSum_conj'.mpr (_root_.ModularForm.hasSum_qExpansion (f := f) hh hΓ (J • τ)))

/-! ### The congruence subgroups -/

section Congruence

/-- {name}`conjJ` leaves the lower-right entry, hence the diamond label, alone. -/
lemma Gamma0Map_conjJ {N : ℕ} (γ : ↥(Gamma0 N)) :
    (Gamma0Map N).toHomUnits ⟨conjJ γ, conjJ_mem_Gamma0 γ.property⟩ = (Gamma0Map N).toHomUnits γ
        := by
  ext
  simp [Gamma0Map_apply]

/-- Conjugation by {name}`J` preserves $`\Gamma_0(N)`, so the conjugate of a form on $`\Gamma_0(N)`
is again a form on $`\Gamma_0(N)`. -/
theorem Gamma0_map_le_conjAct_inv_J (N : ℕ) :
    ((Gamma0 N).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct J⁻¹ • (Gamma0 N).map (mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_J_iff, J_mul_mapGL_mul_J]
  exact ⟨_, conjJ_mem_Gamma0 hγ, rfl⟩

/-- Conjugation by {name}`J` preserves $`\Gamma_1(N)`, so the conjugate of a form on $`\Gamma_1(N)`
is again a form on $`\Gamma_1(N)`. -/
theorem Gamma1_map_le_conjAct_inv_J (N : ℕ) :
    ((Gamma1 N).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct J⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_J_iff, J_mul_mapGL_mul_J]
  exact ⟨_, conjJ_mem_Gamma1 hγ, rfl⟩

/-- Conjugation by {name}`J` preserves the full modular group. -/
theorem SL_le_conjAct_inv_J : 𝒮ℒ ≤ ConjAct.toConjAct J⁻¹ • 𝒮ℒ := by
  simpa only [Gamma1_one_map_eq_SL] using Gamma1_map_le_conjAct_inv_J 1

end Congruence

/-! ### Nebentypus -/

section Nebentypus

variable {N : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}

private lemma slash_conj_eq {f : ℍ → ℂ}
    (hf : ∀ g : ↥(Gamma0 N), f ∣[k] mapGL ℝ (g : SL(2, ℤ)) =
      (↑(χ ((Gamma0Map N).toHomUnits g)) : ℂ) • f) (g : ↥(Gamma0 N)) :
    (f ∣[k] J) ∣[k] mapGL ℝ (g : SL(2, ℤ)) =
      (↑(χ⁻¹ ((Gamma0Map N).toHomUnits g)) : ℂ) • (f ∣[k] J) := by
  rw [← SlashAction.slash_mul, J_mul_mapGL, SlashAction.slash_mul,
    hf ⟨conjJ (g : SL(2, ℤ)), conjJ_mem_Gamma0 g.property⟩, ModularForm.smul_slash,
    Gamma0Map_conjJ, sigma_J]
  congr 1
  rw [Complex.conjCAE_apply, ← MulChar.ofUnitHom_coe, ← MulChar.ofUnitHom_coe,
    MulChar.ofUnitHom_inv_eq_star, MulChar.star_apply, RCLike.star_def]

end Nebentypus

end TauCeti

open TauCeti TauCeti.UpperHalfPlane

namespace ModularForm

/-- *The conjugate form* $`f_{\rho}(\tau) = \operatorname{conj}(f(-\operatorname{conj}(\tau)))` of a
modular form {lean}`f` for {lean}`𝒢`, as a modular form for any {lean}`𝒢'` conjugated into {lean}`𝒢`
by {lean}`((J : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1]`. It is the slash of
{lean}`f` by the determinant $`-1` matrix {name}`J`, so its $`q`-expansion has the complex-conjugate
coefficients ({forward}`ModularForm.qExpansion_conj`).
-/
def conj (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : ModularForm 𝒢 k) : ModularForm 𝒢' k :=
  _root_.ModularForm.restrict hJ (_root_.ModularForm.translate f J)

lemma coe_conj (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    ⇑(conj hJ f) = ⇑f ∣[k] J := by
  rw [conj, _root_.ModularForm.coe_restrict, _root_.ModularForm.coe_translate]

@[simp]
lemma conj_apply (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : ModularForm 𝒢 k) (τ : ℍ) :
    conj hJ f τ = starRingEnd ℂ (f (J • τ)) := by
  rw [coe_conj, slash_J_apply]

/-- The conjugate form is an involution. -/
@[simp]
lemma conj_conj (hJ : 𝒢 ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    conj hJ (conj hJ f) = f := by
  ext τ
  simp [smul_smul, ← sq]

lemma conj_injective (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) :
    Function.Injective (conj (k := k) hJ) := by
  intro f g hfg
  ext τ
  simpa [smul_smul, ← sq] using congrArg (starRingEnd ℂ) (DFunLike.congr_fun hfg (J • τ))

@[simp]
lemma conj_zero (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) : conj hJ (0 : ModularForm 𝒢 k) = 0 := by
  ext τ
  simp

@[simp]
lemma conj_add (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f g : ModularForm 𝒢 k) :
    conj hJ (f + g) = conj hJ f + conj hJ g := by
  ext τ
  simp

@[simp]
lemma conj_smul [𝒢.HasDetOne] [𝒢'.HasDetOne] (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (c : ℂ)
    (f : ModularForm 𝒢 k) : conj hJ (c • f) = starRingEnd ℂ c • conj hJ f := by
  ext τ
  simp

/-- The conjugate form, as a $`\mathbb{C}`-antilinear map. -/
def conjₗ [𝒢.HasDetOne] [𝒢'.HasDetOne] (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) :
    ModularForm 𝒢 k →ₗ⋆[ℂ] ModularForm 𝒢' k where
  toFun := conj hJ
  map_add' := conj_add hJ
  map_smul' := conj_smul hJ

@[simp]
lemma conjₗ_apply [𝒢.HasDetOne] [𝒢'.HasDetOne] (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢)
    (f : ModularForm 𝒢 k) : conjₗ hJ f = conj hJ f :=
  (rfl)

/-- *The $`q`-expansion of the conjugate form has the conjugate coefficients*:
$`a_n(f_{\rho}) = \operatorname{conj}(a_n(f))`. -/
theorem qExpansion_conj {h : ℝ} (hh : 0 < h) (hΓ : h ∈ 𝒢.strictPeriods)
    (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    qExpansion h (conj hJ f) = PowerSeries.map (starRingEnd ℂ) (qExpansion h f) := by
  rw [coe_conj, qExpansion_slash_J f hh hΓ]

section Nebentypus

variable {N : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}

/-- *The conjugate of a form of nebentypus {lean}`χ` has nebentypus $`\chi^{-1}`*:
$`f_{\rho} \in M_k(N, \chi^{-1})`. -/
theorem conj_mem_modFormCharSpace
    {f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    ModularForm.conj (Gamma1_map_le_conjAct_inv_J N) f ∈ modFormCharSpace k χ⁻¹ := by
  rw [mem_modFormCharSpace_iff_nebentypus] at hf ⊢
  intro g
  rw [ModularForm.coe_conj]
  exact slash_conj_eq hf g

end Nebentypus

end ModularForm

namespace CuspForm

/-- *The conjugate cusp form*
$`f_{\rho}(\tau) = \operatorname{conj}(f(-\operatorname{conj}(\tau)))`, the cusp-form counterpart of
{name}`ModularForm.conj`. -/
def conj (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : CuspForm 𝒢 k) : CuspForm 𝒢' k :=
  _root_.CuspForm.restrict hJ (_root_.CuspForm.translate f J)

lemma coe_conj (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    ⇑(conj hJ f) = ⇑f ∣[k] J := by
  rw [conj, _root_.CuspForm.coe_restrict, _root_.CuspForm.coe_translate]

@[simp]
lemma conj_apply (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : CuspForm 𝒢 k) (τ : ℍ) :
    conj hJ f τ = starRingEnd ℂ (f (J • τ)) := by
  rw [coe_conj, slash_J_apply]

/-- The conjugate cusp form is the conjugate of the underlying modular form. -/
@[simp]
lemma coe_conj_toModularForm (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    (conj hJ f : ModularForm 𝒢' k) = ModularForm.conj hJ (f : ModularForm 𝒢 k) := by
  ext τ
  simp

/-- The conjugate cusp form is an involution. -/
@[simp]
lemma conj_conj (hJ : 𝒢 ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    conj hJ (conj hJ f) = f := by
  ext τ
  simp [smul_smul, ← sq]

lemma conj_injective (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) :
    Function.Injective (conj (k := k) hJ) := by
  intro f g hfg
  ext τ
  simpa [smul_smul, ← sq] using congrArg (starRingEnd ℂ) (DFunLike.congr_fun hfg (J • τ))

@[simp]
lemma conj_zero (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) : conj hJ (0 : CuspForm 𝒢 k) = 0 := by
  ext τ
  simp

@[simp]
lemma conj_add (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f g : CuspForm 𝒢 k) :
    conj hJ (f + g) = conj hJ f + conj hJ g := by
  ext τ
  simp

@[simp]
lemma conj_smul [𝒢.HasDetOne] [𝒢'.HasDetOne] (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (c : ℂ)
    (f : CuspForm 𝒢 k) : conj hJ (c • f) = starRingEnd ℂ c • conj hJ f := by
  ext τ
  simp

/-- The conjugate cusp form, as a $`\mathbb{C}`-antilinear map. -/
def conjₗ [𝒢.HasDetOne] [𝒢'.HasDetOne] (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) :
    CuspForm 𝒢 k →ₗ⋆[ℂ] CuspForm 𝒢' k where
  toFun := conj hJ
  map_add' := conj_add hJ
  map_smul' := conj_smul hJ

@[simp]
lemma conjₗ_apply [𝒢.HasDetOne] [𝒢'.HasDetOne] (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢)
    (f : CuspForm 𝒢 k) : conjₗ hJ f = conj hJ f :=
  (rfl)

/-- *The $`q`-expansion of the conjugate cusp form has the conjugate coefficients*. -/
theorem qExpansion_conj {h : ℝ} (hh : 0 < h) (hΓ : h ∈ 𝒢.strictPeriods)
    (hJ : 𝒢' ≤ ConjAct.toConjAct J⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    qExpansion h (conj hJ f) = PowerSeries.map (starRingEnd ℂ) (qExpansion h f) := by
  rw [coe_conj, qExpansion_slash_J f hh hΓ]

/-- *Conjugation commutes with the level-raising operators*: $`(V_d f)_{\rho} = V_d (f_{\rho})`,
since the reflection $`\tau \mapsto -\operatorname{conj}(\tau)` commutes with
$`\tau \mapsto d \tau`. -/
theorem conj_levelRaise {𝒢₁ 𝒢₁' : Subgroup (GL (Fin 2) ℝ)} [𝒢'.HasDetOne] [𝒢₁'.HasDetOne]
    {d : ℕ} [NeZero d] (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢)
    (hJ : 𝒢₁' ≤ ConjAct.toConjAct J⁻¹ • 𝒢') (hJ' : 𝒢₁ ≤ ConjAct.toConjAct J⁻¹ • 𝒢)
    (h' : 𝒢₁' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢₁) (f : CuspForm 𝒢 k) :
    conj hJ (TauCeti.CuspForm.levelRaise d h f) =
      TauCeti.CuspForm.levelRaise d h' (conj hJ' f) := by
  ext τ
  have hτ : J • scaleGL d • τ = scaleGL d • J • τ :=
    UpperHalfPlane.ext <| by simp only [coe_J_smul, coe_scaleGL_smul, map_mul, map_natCast]; ring
  simp [hτ]

/-! ### Nebentypus and Hecke operators -/

section Nebentypus

variable {N : ℕ} {χ : (ZMod N)ˣ →* ℂˣ}

/-- *The conjugate of a cusp form of nebentypus {lean}`χ` has nebentypus $`\chi^{-1}`*:
$`f_{\rho} \in S_k(N, \chi^{-1})`. -/
theorem conj_mem_cuspFormCharSpace
    {f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    CuspForm.conj (Gamma1_map_le_conjAct_inv_J N) f ∈ cuspFormCharSpace k χ⁻¹ := by
  rw [mem_cuspFormCharSpace_iff_nebentypus] at hf ⊢
  intro g
  rw [CuspForm.coe_conj]
  exact slash_conj_eq hf g

variable (k χ) in
/-- The conjugate cusp form as an antilinear equivalence $`S_k(N, \chi) \simeq S_k(N, \chi^{-1})`.
Its inverse is again $`f \mapsto f_{\rho}`, now on $`S_k(N, \chi^{-1})`. -/
def conjCharSpace : cuspFormCharSpace k χ ≃ₗ⋆[ℂ] cuspFormCharSpace k χ⁻¹ where
  toFun f := ⟨CuspForm.conj (Gamma1_map_le_conjAct_inv_J N) f,
      conj_mem_cuspFormCharSpace f.property⟩
  map_add' f g := by ext1; simp
  map_smul' c f := by ext1; simp
  invFun f := ⟨CuspForm.conj (Gamma1_map_le_conjAct_inv_J N) f, by
    simpa using conj_mem_cuspFormCharSpace f.property⟩
  left_inv f := by ext1; simp
  right_inv f := by ext1; simp

@[simp]
lemma coe_conjCharSpace_apply (f : cuspFormCharSpace k χ) :
    (CuspForm.conjCharSpace k χ f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      CuspForm.conj (Gamma1_map_le_conjAct_inv_J N) (f : _root_.CuspForm _ k) :=
  (rfl)

@[simp]
lemma coe_conjCharSpace_symm_apply (f : cuspFormCharSpace k χ⁻¹) :
    ((CuspForm.conjCharSpace k χ).symm f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      CuspForm.conj (Gamma1_map_le_conjAct_inv_J N) (f : _root_.CuspForm _ k) :=
  (rfl)

/-- Conjugating twice, first on $`S_k(N, \chi)` and then on $`S_k(N, \chi^{-1})`, gives back the
original form. -/
lemma coe_conjCharSpace_conjCharSpace (f : cuspFormCharSpace k χ) :
    (CuspForm.conjCharSpace k χ⁻¹ (CuspForm.conjCharSpace k χ f) :
      _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) = f := by
  simp

open HeckeRing.GL2 in
/-- *The conjugate form intertwines the Hecke operators*: for $`f \in S_k(N, \chi)`,
$`T_n (f_{\rho}) = (T_n f)_{\rho}`, where on the left $`T_n` acts on $`S_k(N, \chi^{-1})`. Since the
conjugation is antilinear, the conjugate of a $`T_n`-eigenform with eigenvalue $`\lambda` is a
$`T_n`-eigenform with eigenvalue $`\operatorname{conj}(\lambda)`. -/
theorem heckeRingHomCuspCharSpace_conjCharSpace [NeZero N] (n : ℕ)
    (f : cuspFormCharSpace k χ) :
    heckeRingHomCuspCharSpace k χ⁻¹ (heckeTCompositeGamma0 N n) (CuspForm.conjCharSpace k χ f) =
      CuspForm.conjCharSpace k χ (heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) f) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [heckeTCompositeGamma0_zero]
  have h1 := one_mem_strictPeriods_Gamma1_map N
  refine Subtype.ext <| _root_.CuspForm.qExpansion_injective one_pos h1 ?_
  ext m
  simp only [CuspForm.coe_conjCharSpace_apply, CuspForm.qExpansion_conj one_pos h1,
    PowerSeries.coeff_map, qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 hn,
    map_sum, map_mul, map_zpow₀, map_natCast, MulChar.ofUnitHom_inv_eq_star, MulChar.star_apply,
    RCLike.star_def]

open HeckeRing.GL2 in
/-- *The conjugate of a Hecke eigenform is an eigenform with the conjugate eigenvalue*: if
$`T_n f = \lambda f` on $`S_k(N, \chi)`, then
$`T_n f_{\rho} = \operatorname{conj}(\lambda) \cdot f_{\rho}` on $`S_k(N, \chi^{-1})`. -/
theorem heckeRingHomCuspCharSpace_conjCharSpace_eq_smul [NeZero N] (n : ℕ)
    {f : cuspFormCharSpace k χ} {c : ℂ}
    (hf : heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) f = c • f) :
    heckeRingHomCuspCharSpace k χ⁻¹ (heckeTCompositeGamma0 N n) (CuspForm.conjCharSpace k χ f) =
      starRingEnd ℂ c • CuspForm.conjCharSpace k χ f := by
  rw [heckeRingHomCuspCharSpace_conjCharSpace n, hf, map_smulₛₗ]

end Nebentypus

end CuspForm
