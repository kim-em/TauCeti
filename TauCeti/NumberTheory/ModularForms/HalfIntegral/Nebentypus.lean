/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.MulModularForm
import TauCeti.NumberTheory.DirichletCharacter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cusp forms with nebentypus and multiplication by $`\theta` in half-integral weight

Let $`4 \mid N`, let $`\theta(z) = \operatorname{jacobiTheta}(2 \cdot z)` and
$`j(\gamma, z) = \theta(\gamma z) / \theta(z)`. The cusp forms of weight $`k + 1/2` with nebentypus
$`\chi` are

  $`S_{k+1/2}(N, \chi) = S_{k+1/2}(\Gamma_1(N)) \cap M_{k+1/2}(N, \chi)`

({forward}`TauCeti.HalfIntegralForm.cuspCharSpace`). The slash operator by $`g \in \Gamma_0(4)`
carries the cusp quotient of $`f` at $`A` to that of $`f \mid g` at $`g^{-1} A`, so it preserves
vanishing at the cusps; in particular every diamond operator $`\langle d\rangle` preserves the cusp
forms on $`\Gamma_1(N)`. Since the diamond operators are the representation of a finite abelian
group, the cusp forms on $`\Gamma_1(N)` are then the direct sum of the spaces $`S_{k+1/2}(N, \chi)`,
and $`S_{k+1/2}(N, \chi) = 0` for odd $`\chi`.

*Multiplication by $`\theta`.* For $`f \in M_{k+1/2}(N, \chi)` and $`g \in M_{l+1/2}(N, \xi)` and
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)`, the laws
$`f(\gamma z) = \chi(d) j(\gamma, z)^{2k+1} f(z)`, $`g(\gamma z) = \xi(d) j(\gamma, z)^{2l+1} g(z)`
and the square law $`j(\gamma, z)^2 = \chi_4(d) (c z + d)` give

  $`(f g) \mid[k+l+1] \gamma = \chi(d) \xi(d) \chi_4(d)^{k+l+1} f g`,

so $`f g` has integral weight $`k + l + 1` and nebentypus $`\chi \xi \chi_4^{k+l+1}`, with $`\chi_4`
lifted to level $`N`. Since $`\theta \in M_{1/2}(N, 1)`, multiplication by $`\theta` carries
$`M_{k+1/2}(N, \chi)` into the integral-weight nebentypus space
$`M_{k+1}(\Gamma_1(N), \chi \chi_4^{k+1})` ({name}`TauCeti.modFormCharSpace`), and
$`S_{k+1/2}(N, \chi)` into $`S_{k+1}(\Gamma_1(N), \chi \chi_4^{k+1})`
({name}`TauCeti.cuspFormCharSpace`). This is the injection through which dimensions in half-integral
weight are bounded by dimensions in integral weight. Finally, multiplying a cusp form by an
integral-weight modular form gives a cusp form, with the nebentypus of
{name}`TauCeti.HalfIntegralForm.mulModularForm_mem_charSpace`.

## Main definitions

* {forward}`TauCeti.HalfIntegralForm.cuspCharSpace` applied to $`hN`, $`k` and $`\chi`: the space
  $`S_{k+1/2}(N, \chi)`.
* {forward}`TauCeti.HalfIntegralForm.mulThetaGamma1` applied to $`hN`: multiplication by $`\theta`,
  a linear map from forms of weight $`k + 1/2` on $`\Gamma_1(N)` to modular forms of weight $`k + 1`
  on $`\Gamma_1(N)`.

## Main results

* {forward}`TauCeti.HalfIntegralForm.ZeroAtCusps.thetaSlash`,
  {forward}`TauCeti.HalfIntegralForm.IsCuspForm.diamondOp`: slashing by $`g \in \Gamma_0(4)`, and in
  particular the diamond operators, preserve cusp forms.
* {forward}`TauCeti.HalfIntegralForm.iSup_cuspCharSpace_eq_cuspSpace`,
  {forward}`TauCeti.HalfIntegralForm.iSupIndep_cuspCharSpace`: the cusp forms on $`\Gamma_1(N)` are
  the direct sum of the spaces $`S_{k+1/2}(N, \chi)`.
* {forward}`TauCeti.HalfIntegralForm.cuspCharSpace_eq_bot_of_odd`: $`S_{k+1/2}(N, \chi) = 0` for odd
  $`\chi`.
* {forward}`TauCeti.HalfIntegralForm.coe_mul_mem_functionCharSpace`: the product of forms with
  nebentypus $`\chi` and $`\xi` transforms in weight $`k + l + 1` with nebentypus
  $`\chi \xi \chi_4^{k+l+1}`.
* {forward}`TauCeti.HalfIntegralForm.mulThetaGamma1_mem_modFormCharSpace`,
  {forward}`TauCeti.HalfIntegralForm.exists_mem_cuspFormCharSpace_mulThetaGamma1`: multiplication by
  $`\theta` maps $`M_{k+1/2}(N, \chi)` into $`M_{k+1}(\Gamma_1(N), \chi \chi_4^{k+1})` and
  $`S_{k+1/2}(N, \chi)` into $`S_{k+1}(\Gamma_1(N), \chi \chi_4^{k+1})`.
* {forward}`TauCeti.HalfIntegralForm.IsCuspForm.mulModularForm`,
  {forward}`TauCeti.HalfIntegralForm.mulModularForm_mem_cuspCharSpace`: products of cusp forms with
  integral-weight modular forms are cusp forms, with the product nebentypus.

## References

* G. Shimura, _On modular forms of half integral weight_, Ann. of Math. *97* (1973), §1.
* N. Koblitz, _Introduction to Elliptic Curves and Modular Forms_, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §§1–3.
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti

namespace HalfIntegralForm

variable {k l : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)} {N : ℕ}

/-! ### Slashing preserves cusp forms -/

/-- *Slashing by $`g \in \Gamma_0(4)` preserves vanishing at the cusps*: the cusp quotient of
$`f \mid g` at $`A \in \operatorname{SL}(2, \mathbb{Z})` is that of {lean}`f` at {lean}`g * A`
({name}`TauCeti.HalfIntegralForm.norm_thetaSlash_smul_div`). -/
theorem ZeroAtCusps.thetaSlash {f : ℍ → ℂ} (hf : ZeroAtCusps k f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 4) : ZeroAtCusps k (thetaSlash k g f) := zeroAtCusps_iff.mpr fun A ↦ by
  simpa only [norm_thetaSlash_smul_div hg] using zeroAtCusps_iff.mp hf (g * A)

/-- Translation by $`g \in \Gamma_0(4)` carries cusp forms on {lean}`Γ` to cusp forms on {lean}`Γ'`.
-/
theorem IsCuspForm.translate {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4)
    (hΓ : ∀ δ ∈ Γ', g * δ * g⁻¹ ∈ Γ) {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) :
    IsCuspForm (translate hg hΓ f) := by
  rw [isCuspForm_iff, coe_translate]
  exact hf.zeroAtCusps.thetaSlash hg

/-- *The diamond operators preserve cusp forms.* -/
theorem IsCuspForm.diamondOp (hN : 4 ∣ N) (d : (ZMod N)ˣ) {f : HalfIntegralForm k (Gamma1 N)}
    (hf : IsCuspForm f) : IsCuspForm (diamondOp hN k d f) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  rw [isCuspForm_iff, coe_diamondOp hN g hg]
  exact hf.zeroAtCusps.thetaSlash (Gamma0_le_Gamma0_of_dvd hN g.property)

/-- A form on $`\Gamma_1(N)` is a cusp form exactly when its image under a diamond operator is,
since $`\langle d^{-1}\rangle` inverts $`\langle d\rangle`. -/
@[simp]
theorem isCuspForm_diamondOp_iff (hN : 4 ∣ N) (d : (ZMod N)ˣ)
    {f : HalfIntegralForm k (Gamma1 N)} : IsCuspForm (diamondOp hN k d f) ↔ IsCuspForm f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diamondOp hN d⟩
  have hinv : diamondOp hN k d⁻¹ (diamondOp hN k d f) = f := by
    rw [← LinearMap.comp_apply, ← diamondOp_mul, inv_mul_cancel, diamondOp_one, LinearMap.id_apply]
  rw [← hinv]
  exact h.diamondOp hN d⁻¹

/-! ### The spaces $`S_{k+1/2}(N, \chi)` -/

/-- *The cusp forms with nebentypus* $`S_{k+1/2}(N, \chi)` for $`4 \mid N` and a Dirichlet character
{lean}`χ` modulo {lean}`N`: the cusp forms of weight $`k + 1/2` on $`\Gamma_1(N)` that lie in
$`M_{k+1/2}(N, \chi)`. -/
noncomputable def cuspCharSpace (hN : 4 ∣ N) (k : ℕ) (χ : DirichletCharacter ℂ N) :
    Submodule ℂ (HalfIntegralForm k (Gamma1 N)) :=
  cuspSpace k (Gamma1 N) ⊓ charSpace hN k χ

/-- {name}`TauCeti.HalfIntegralForm.cuspCharSpace` is the intersection of the cusp forms with the
nebentypus space. -/
theorem cuspCharSpace_def (hN : 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    cuspCharSpace hN k χ = cuspSpace k (Gamma1 N) ⊓ charSpace hN k χ :=
  (rfl)

/-- Membership in $`S_{k+1/2}(N, \chi)`: a cusp form in $`M_{k+1/2}(N, \chi)`. -/
@[simp]
theorem mem_cuspCharSpace (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} :
    f ∈ cuspCharSpace hN k χ ↔ IsCuspForm f ∧ f ∈ charSpace hN k χ := by
  rw [cuspCharSpace_def, Submodule.mem_inf, mem_cuspSpace]

/-- *Odd characters give the zero space*: $`S_{k+1/2}(N, \chi) = 0` when $`\chi(-1) = -1`. -/
theorem cuspCharSpace_eq_bot_of_odd (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) :
    cuspCharSpace hN k χ = ⊥ := by
  rw [cuspCharSpace_def, charSpace_eq_bot_of_odd hN hχ, inf_bot_eq]

/-- *The spaces $`S_{k+1/2}(N, \chi)` span the cusp forms*: every cusp form of weight $`k + 1/2` on
$`\Gamma_1(N)` is a sum of cusp forms with characters, because the diamond operators preserve the
cusp forms. -/
theorem iSup_cuspCharSpace_eq_cuspSpace (hN : 4 ∣ N) :
    ⨆ χ : DirichletCharacter ℂ N, cuspCharSpace hN k χ = cuspSpace k (Gamma1 N) :=
  iSup_inf_charSpace_of_invariant hN _ fun d _ hf ↦ by
    rw [diamondOpHom_apply, mem_cuspSpace]
    exact (mem_cuspSpace.mp hf).diamondOp hN d

/-- *The spaces $`S_{k+1/2}(N, \chi)` are independent.* -/
theorem iSupIndep_cuspCharSpace (hN : 4 ∣ N) : iSupIndep (cuspCharSpace (k := k) hN) :=
  (iSupIndep_charSpace hN).mono fun χ ↦ by
    rw [cuspCharSpace_def]
    exact inf_le_right

/-! ### The nebentypus of products -/

/-- *The nebentypus of a product.* For $`4 \mid N`, $`f \in M_{k+1/2}(N, \chi)` and
$`g \in M_{l+1/2}(N, \xi)`, the product $`f g` transforms under $`\Gamma_0(N)` in integral weight
$`k + l + 1` with the character $`\chi \xi \chi_4^{k+l+1}`, where $`\chi_4` is lifted to level
{lean}`N`. -/
theorem coe_mul_mem_functionCharSpace (hN : 4 ∣ N) {χ ξ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ)
    {g : HalfIntegralForm l (Gamma1 N)} (hg : g ∈ charSpace hN l ξ) :
    ⇑f * ⇑g ∈ functionCharSpace (k + l + 1) (MulChar.equivToUnitHom (χ * ξ *
      DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^
        (k + l + 1))) := by
  refine (mem_functionCharSpace_iff _ _ _).mpr fun γ ↦ ?_
  have h := mul_slash_of_apply_smul (Gamma0_le_Gamma0_of_dvd hN γ.property)
    ((mem_charSpace_iff_nebentypus hN).mp hf γ γ.property)
    ((mem_charSpace_iff_nebentypus hN).mp hg γ γ.property)
  -- the slash action of `γ : SL(2, ℤ)` is by definition that of its image `mapGL ℝ γ`
  refine (SL_slash (f := ⇑f * ⇑g) (k := k + l + 1) γ).symm.trans (h.trans ?_)
  congr 1
  simp only [MulChar.coe_equivToUnitHom, MonoidHom.coe_toHomUnits, Gamma0Map_apply,
    MulChar.mul_apply, DirichletCharacter.changeLevel_ringHomComp_pow_intCast_apply hN _ _
      (isCoprime_apply_one_one_of_mem_Gamma0 γ.property)]

/-! ### Multiplication by $`\theta` at level $`N` -/

/-- For $`4 \mid N`, the group $`\Gamma_1(N) \cap \Gamma_1(4)` on which
{name}`TauCeti.HalfIntegralForm.mulTheta` lands contains $`\Gamma_1(N)`. -/
private theorem map_Gamma1_le_map_inf_Gamma1_four (hN : 4 ∣ N) :
    (Gamma1 N).map (mapGL ℝ) ≤ (Gamma1 N ⊓ Gamma1 4 : Subgroup SL(2, ℤ)).map (mapGL ℝ) :=
  Subgroup.map_mono (le_inf le_rfl (Gamma1_le_Gamma1_of_dvd hN))

/-- *Multiplication by $`\theta` at level {lean}`N`*, for $`4 \mid N`: the injective linear map
$`f \mapsto f \theta` from forms of weight $`k + 1/2` on $`\Gamma_1(N)` to modular forms of weight
$`k + 1` on $`\Gamma_1(N)`. It is {name}`TauCeti.HalfIntegralForm.mulTheta`, whose target group
$`\Gamma_1(N) \cap \Gamma_1(4)` is $`\Gamma_1(N)`. -/
noncomputable def mulThetaGamma1 (hN : 4 ∣ N) :
    HalfIntegralForm k (Gamma1 N) →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) (k + 1) :=
  (ModularForm.restrictₗ (k + 1 : ℤ) ℂ (map_Gamma1_le_map_inf_Gamma1_four hN)).comp mulTheta

/-- The values of {name}`TauCeti.HalfIntegralForm.mulThetaGamma1`:
$`(f \theta)(z) = f(z) \theta(z)`. -/
@[simp]
theorem mulThetaGamma1_apply (hN : 4 ∣ N) (f : HalfIntegralForm k (Gamma1 N)) (z : ℍ) :
    mulThetaGamma1 hN f z = f z * jacobiTheta (2 * (z : ℂ)) := by
  simp [mulThetaGamma1]

/-- *Multiplication by $`\theta` at level {lean}`N` is injective*, since $`\theta` has no zero on
$`\mathbb{H}`. -/
theorem mulThetaGamma1_injective (hN : 4 ∣ N) :
    Function.Injective (mulThetaGamma1 (k := k) hN) :=
  (ModularForm.restrictₗ_injective (k + 1 : ℤ) ℂ (map_Gamma1_le_map_inf_Gamma1_four hN)).comp
    mulTheta_injective

/-- *Multiplication by $`\theta` and nebentypus.* For $`4 \mid N` and $`f \in M_{k+1/2}(N, \chi)`,
the product $`f \theta` lies in the integral-weight nebentypus space
$`M_{k+1}(\Gamma_1(N), \chi \chi_4^{k+1})`. -/
theorem mulThetaGamma1_mem_modFormCharSpace (hN : 4 ∣ N)
    {χ : DirichletCharacter ℂ N} {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ) :
    mulThetaGamma1 hN f ∈ modFormCharSpace (k + 1) (MulChar.equivToUnitHom (χ *
      DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^ (k + 1))) := by
  have e : ⇑(mulThetaGamma1 hN f) = ⇑f * ⇑(thetaPow 0 : HalfIntegralForm 0 (Gamma1 N)) :=
    funext fun z ↦ by simp
  have h := coe_mul_mem_functionCharSpace hN hf (thetaPow_mem_charSpace_one (k := 0) hN)
  simp only [mul_one, Nat.cast_zero, add_zero] at h
  rwa [← coe_mem_functionCharSpace_iff, e]

/-- Multiplication by $`\theta` at level {lean}`N` sends cusp forms to cusp forms. -/
theorem IsCuspForm.mulThetaGamma1 (hN : 4 ∣ N) {f : HalfIntegralForm k (Gamma1 N)}
    (hf : IsCuspForm f) : ModularForm.IsCuspForm (HalfIntegralForm.mulThetaGamma1 hN f) := by
  obtain ⟨F, hF⟩ := hf.mulTheta
  exact ⟨CuspForm.restrict (map_Gamma1_le_map_inf_Gamma1_four hN) F,
    ModularForm.ext fun z ↦ by simpa using DFunLike.congr_fun hF z⟩

/-- *Multiplication by $`\theta` on cusp forms with nebentypus.* For $`4 \mid N` and
$`f \in S_{k+1/2}(N, \chi)`, the product $`f \theta` is a cusp form in the integral-weight
nebentypus space $`S_{k+1}(\Gamma_1(N), \chi \chi_4^{k+1})`. -/
theorem exists_mem_cuspFormCharSpace_mulThetaGamma1 (hN : 4 ∣ N)
    {χ : DirichletCharacter ℂ N} {f : HalfIntegralForm k (Gamma1 N)}
    (hf : f ∈ cuspCharSpace hN k χ) :
    ∃ F ∈ cuspFormCharSpace (k + 1) (MulChar.equivToUnitHom (χ *
      DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^ (k + 1))),
      CuspForm.toModularFormₗ F = mulThetaGamma1 hN f := by
  obtain ⟨hcusp, hχ⟩ := (mem_cuspCharSpace hN).mp hf
  obtain ⟨F, hF⟩ := hcusp.mulThetaGamma1 hN
  refine ⟨F, ?_, hF⟩
  have e : ⇑F = ⇑(mulThetaGamma1 hN f) :=
    funext fun z ↦ by rw [← hF, CuspForm.toModularFormₗ_apply]
  rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, e, coe_mem_functionCharSpace_iff]
  exact mulThetaGamma1_mem_modFormCharSpace hN hχ

/-! ### Products of cusp forms with integral-weight modular forms -/

/-- *Products with a function vanishing at the cusps.* If {lean}`f` vanishes at every cusp in weight
$`k + 1/2` and {lean}`g` is a modular form of weight {lean}`l` on a finite-index {lean}`Γ`, then
$`f g` vanishes at every cusp in weight $`k + l + 1/2`. -/
theorem ZeroAtCusps.mul_modularForm [Γ.FiniteIndex] {f : ℍ → ℂ} (hf : ZeroAtCusps k f)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) : ZeroAtCusps (k + l) (f * ⇑g) :=
    zeroAtCusps_iff.mpr fun A ↦ by
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
  simp_rw [norm_mul_apply_smul_div]
  exact (zeroAtCusps_iff.mp hf A).mul_boundedAtFilter
    (ModularFormClass.bdd_at_infty_slash g A).norm_left

/-- *The product of a cusp form and an integral-weight modular form is a cusp form.* -/
theorem IsCuspForm.mulModularForm [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma0 4)
    (hχ : ∀ γ ∈ Γ, ZMod.χ₄ (γ 1 1 : ZMod 4) ^ l = 1) {f : HalfIntegralForm k Γ}
    (hf : IsCuspForm f) (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    IsCuspForm (mulModularForm hΓ hχ f g) := by
  rw [isCuspForm_iff, coe_mulModularForm]
  exact hf.zeroAtCusps.mul_modularForm g

/-- *The nebentypus of the product of a cusp form and a modular form.* For $`4 \mid N`, the product
of $`f \in S_{k+1/2}(N, \chi)` and $`g \in M_l(\Gamma_1(N), \xi)` lies in
$`S_{k+l+1/2}(N, \chi \xi \chi_4^l)`, where $`\chi_4` is lifted to level {lean}`N`. -/
theorem mulModularForm_mem_cuspCharSpace [NeZero N] (hN : 4 ∣ N) {χ ξ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ cuspCharSpace hN k χ)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) l}
    (hg : g ∈ modFormCharSpace l (MulChar.equivToUnitHom ξ)) :
    mulModularForm ((Gamma1_le_Gamma1_of_dvd hN).trans (Gamma1_le_Gamma0 4))
      (fun _ hγ ↦ χ₄_pow_eq_one_of_le_Gamma1 (Gamma1_le_Gamma1_of_dvd hN) hγ) f g ∈
      cuspCharSpace hN (k + l) (χ * ξ *
        DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^ l) := by
  obtain ⟨hcusp, hχ⟩ := (mem_cuspCharSpace hN).mp hf
  exact (mem_cuspCharSpace hN).mpr
    ⟨hcusp.mulModularForm _ _ g, mulModularForm_mem_charSpace hN hχ hg⟩

end HalfIntegralForm

end TauCeti
