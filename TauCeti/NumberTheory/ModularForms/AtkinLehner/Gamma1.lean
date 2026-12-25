/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator
public import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atkin–Lehner operators on $`\Gamma_1(N)` and the nebentypus

An Atkin–Lehner matrix $`W` for an exact divisor $`Q` of $`N` normalizes $`\Gamma_0(N)`, and the
operators of {module}`TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator` act on
$`M_k(\Gamma_0(N))`. It normalizes $`\Gamma_1(N)` as well, so the weight-$`k` slash by $`W` is also
an operator $`W_Q` on $`M_k(\Gamma_1(N))` and on $`S_k(\Gamma_1(N))`; that is the operator built
here, the carrier on which forms of nontrivial nebentypus live.

$`W_Q` does not commute with the diamond operators. Moving a representative
$`\gamma \in \Gamma_0(N)` of a label $`d \in (\operatorname{ZMod} N)^\times` across $`W` inverts the
residue of the label modulo $`Q` and keeps its residue modulo $`N / Q`
({name}`TauCeti.IsAtkinLehnerMatrix.toHomUnits_gamma0Map_of_mul_eq_mul`); writing $`\iota_Q` for
this automorphism {name}`TauCeti.Nat.IsExactDivisor.unitsInvPart` of {forward_lean}`(ZMod N)ˣ`,

$`W_Q \circ \langle d\rangle = \langle\iota_Q d\rangle \circ W_Q`.

Read on a nebentypus space this is Atkin and Li's transport of characters: $`W_Q` carries
$`M_k(N, \chi)` into $`M_k(N, \chi \circ \iota_Q)`, and for $`\chi = \chi_Q \cdot \chi_{N/Q}` split
along $`N = Q \cdot (N / Q)`, $`\chi \circ \iota_Q = \chi_Q^{-1} \cdot \chi_{N/Q}`
({name}`TauCeti.Nat.IsExactDivisor.comp_unitsInvPart`). So $`W_Q` preserves the nebentypus space
only when the $`Q`-part of $`\chi` is quadratic, which is why the Atkin–Lehner theory of a newform
of general nebentypus is a theory of pseudo-eigenvalues rather than eigenvalues.

On $`\Gamma_1(N)` the operator depends on the chosen Atkin–Lehner matrix, unlike on $`\Gamma_0(N)`:
two choices differ by $`\gamma \in \Gamma_0(N)` on the left, and replacing $`W` by $`\gamma W`
precomposes $`W_Q` with the diamond operator of $`\gamma`. On $`M_k(N, \chi)` that is the scalar
$`\chi(d_{\gamma})`, so the operator is determined by $`Q` up to a scalar there. At $`Q = N` the
Fricke matrix gives the Fricke operator of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Operator`, and $`\iota_N` is inversion.

## Main definitions

* {forward}`TauCeti.atkinLehnerOperatorGamma1`, {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp`:
  the slash by an Atkin–Lehner matrix on $`M_k(\Gamma_1(N))` and on $`S_k(\Gamma_1(N))`.
* {forward}`TauCeti.atkinLehnerGamma1CharRestrict`,
  {forward}`TauCeti.atkinLehnerGamma1CharCuspRestrict`: those operators restricted to linear maps
  $`M_k(N, \chi) \to M_k(N, \chi \circ \iota_Q)` and $`S_k(N, \chi) \to S_k(N, \chi \circ \iota_Q)`.

## Main results

* {forward}`TauCeti.Gamma1_map_inv_conjAct_atkinLehnerGL_eq`: $`W` normalizes the image of
  $`\Gamma_1(N)` in {lean}`GL (Fin 2) ℝ`.
* {forward}`TauCeti.atkinLehnerOperatorGamma1_injective`,
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_injective`: $`W_Q` is injective, slashing by
  $`W^{-1}` being its inverse on functions.
* {forward}`TauCeti.atkinLehnerOperatorGamma1_diamondOp`,
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_diamondOpCusp`: the diamond shift
  $`W_Q \circ \langle d\rangle = \langle\iota_Q d\rangle \circ W_Q`.
* {forward}`TauCeti.atkinLehnerOperatorGamma1_mem_modFormCharSpace`,
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_mem_cuspFormCharSpace`: $`W_Q` carries the
  nebentypus $`\chi` to $`\chi \circ \iota_Q`.
* {forward}`TauCeti.atkinLehnerOperatorGamma1_mul_left`,
  {forward}`TauCeti.atkinLehnerOperatorGamma1_mul_left_of_mem_modFormCharSpace`: the dependence on
  the matrix, $`W_{\gamma W} = W_W \circ \langle d_{\gamma}\rangle`, a scalar $`\chi(d_{\gamma})` on
  $`M_k(N, \chi)`; with cusp-form counterparts
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_mul_left` and
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_mul_left_of_mem_cuspFormCharSpace`.
* {forward}`TauCeti.atkinLehnerOperatorGamma1_fricke`,
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_fricke`: at the Fricke matrix the operator is
  {name}`TauCeti.frickeOperator`.
* {forward}`TauCeti.atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1`,
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp`: the square
  $`W_Q \circ W_Q = Q^{k - 2} \langle u\rangle`, with $`u \equiv -1` modulo $`Q` and
  $`Q u \equiv W_{11}^2` modulo $`N`.
* {forward}`TauCeti.atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1_of_mem_modFormCharSpace`,
  {forward}`TauCeti.atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp_of_mem_cuspFormCharSpace`:
  for $`W_{11} \equiv 1` modulo $`N / Q`, the square on $`M_k(N, \chi_Q \chi_{N/Q})` is the constant
  $`Q^{k - 2} \chi_Q(-1) \chi_{N/Q}(Q)^{-1}` of Atkin and Li.
* {forward (full := TauCeti.atkinLehnerNormalizer_sq_smul_atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1)}`atkinLehnerNormalizer_sq_smul_atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1`
  and its cusp-form counterpart: after normalizing by $`(\sqrt{Q})^{2 - k}`, that square on a
  nebentypus space is the constant $`\chi_Q(-1) \chi_{N/Q}(Q)^{-1}`.

## References

* A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of
  $`W`-operators*, Invent. Math. *48* (1978), 221–243, §1.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm Pointwise TauCeti.ExactDivisor

namespace TauCeti

variable {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ} {k : ℤ}

/-- *Moving $`\Gamma_0(N)` past $`W` in {lean}`GL (Fin 2) ℝ`, with the label shift*: $`g W = W g'`
for some $`g' \in \Gamma_0(N)` whose diamond label is the label of {lean}`g` with its residue modulo
{lean}`Q` inverted. -/
theorem exists_mapGL_mul_atkinLehnerGL_eq (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (g : ↥(Gamma0 N)) :
    ∃ g' : ↥(Gamma0 N), mapGL ℝ (g : SL(2, ℤ)) * atkinLehnerGL hQ h =
        atkinLehnerGL hQ h * mapGL ℝ (g' : SL(2, ℤ)) ∧
      (Gamma0Map N).toHomUnits g' =
        (h.isExactDivisor hQ.ne' hQN).unitsInvPart ((Gamma0Map N).toHomUnits g) := by
  obtain ⟨δ, hδ, hmul⟩ := h.exists_mem_Gamma0_mul_eq_mul_right hQN g.property
  refine ⟨⟨δ, hδ⟩, Units.ext ?_, h.toHomUnits_gamma0Map_of_mul_eq_mul hQ.ne' hQN g.property hδ hmul⟩
  simp only [Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL, mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, algebraMap_int_eq,
    Int.coe_castRingHom, ← Matrix.map_mul_intCast, hmul]

/-- *Moving $`W` past $`\Gamma_0(N)` in {lean}`GL (Fin 2) ℝ`, with the label shift*: $`W g = g' W`
for some $`g' \in \Gamma_0(N)` whose diamond label is the label of {lean}`g` with its residue modulo
{lean}`Q` inverted. -/
theorem exists_atkinLehnerGL_mul_mapGL_eq (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (g : ↥(Gamma0 N)) :
    ∃ g' : ↥(Gamma0 N), atkinLehnerGL hQ h * mapGL ℝ (g : SL(2, ℤ)) =
        mapGL ℝ (g' : SL(2, ℤ)) * atkinLehnerGL hQ h ∧
      (Gamma0Map N).toHomUnits g' =
        (h.isExactDivisor hQ.ne' hQN).unitsInvPart ((Gamma0Map N).toHomUnits g) := by
  -- `W g = g' W` is the relation `g' W = W g` of `toHomUnits_gamma0Map_of_mul_eq_mul` read
  -- backwards, which gives the label of `g` from that of `g'`; the shift is an involution.
  obtain ⟨δ, hδ, hmul⟩ := h.exists_mem_Gamma0_mul_eq_mul_left hQN g.property
  refine ⟨⟨δ, hδ⟩, Units.ext ?_, ?_⟩
  · simp only [Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL, mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, algebraMap_int_eq,
      Int.coe_castRingHom, ← Matrix.map_mul_intCast, hmul]
  · rw [h.toHomUnits_gamma0Map_of_mul_eq_mul hQ.ne' hQN hδ g.property hmul.symm,
      Nat.IsExactDivisor.unitsInvPart_unitsInvPart]

/-- *$`W` normalizes $`\Gamma_1(N)` in {lean}`GL (Fin 2) ℝ`.* Moving an element of $`\Gamma_1(N)`,
of diamond label $`1`, across $`W` gives an element of label $`\iota_Q 1 = 1`. This is what makes
the slash by $`W` an operator on modular forms of level $`\Gamma_1(N)`. -/
theorem Gamma1_map_inv_conjAct_atkinLehnerGL_eq (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) :
    ConjAct.toConjAct (atkinLehnerGL hQ h)⁻¹ • (Gamma1 N).map (mapGL ℝ) =
      (Gamma1 N).map (mapGL ℝ) := by
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, hτy⟩
    obtain ⟨δ, hmul, hδ⟩ :=
      exists_mapGL_mul_atkinLehnerGL_eq hQ hQN h ⟨τ, Gamma1_le_Gamma0 N hτ⟩
    rw [(mem_Gamma1_iff_toHomUnits_eq_one ⟨τ, Gamma1_le_Gamma0 N hτ⟩).mp hτ, map_one] at hδ
    refine ⟨δ, (mem_Gamma1_iff_toHomUnits_eq_one δ).mpr hδ, ?_⟩
    rw [hτy] at hmul
    refine (mul_left_cancel (a := atkinLehnerGL hQ h) ?_).symm
    rw [← hmul]
    group
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨δ, hmul, hδ⟩ :=
      exists_atkinLehnerGL_mul_mapGL_eq hQ hQN h ⟨σ, Gamma1_le_Gamma0 N hσ⟩
    rw [(mem_Gamma1_iff_toHomUnits_eq_one ⟨σ, Gamma1_le_Gamma0 N hσ⟩).mp hσ, map_one] at hδ
    exact ⟨δ, (mem_Gamma1_iff_toHomUnits_eq_one δ).mpr hδ, by rw [hmul]; group⟩

/-- *The Atkin–Lehner slash operator on $`M_k(\Gamma_1(N))`*: $`f \mapsto f \mid[k] W`, as a
$`\mathbb{C}`-linear endomorphism, for an Atkin–Lehner matrix $`W` of an exact divisor {lean}`Q` of
{lean}`N`. Like the operator on $`M_k(\Gamma_0(N))` it carries no normalizing scalar. It depends on
$`W`, through a diamond operator ({forward}`atkinLehnerOperatorGamma1_mul_left`). -/
noncomputable def atkinLehnerOperatorGamma1 (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ]
      ModularForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    ModularForm.mcast rfl (ModularForm.translate f (atkinLehnerGL hQ h))
      (Gamma1_map_inv_conjAct_atkinLehnerGL_eq hQ hQN h).symm
  map_add' f g := by
    ext z
    exact congr_fun (SlashAction.add_slash k (atkinLehnerGL hQ h) ⇑f ⇑g) z
  map_smul' c f := by
    ext z
    exact congr_fun
      (ModularForm.smul_slash_of_det_pos k (val_det_atkinLehnerGL_pos hQ h) ⇑f c) z

/-- On underlying functions the Atkin–Lehner operator on $`M_k(\Gamma_1(N))` is $`f \mid_{k} W`. -/
@[simp]
theorem coe_atkinLehnerOperatorGamma1 (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(atkinLehnerOperatorGamma1 hQ hQN h k f) : ℍ → ℂ) = ⇑f ∣[k] atkinLehnerGL hQ h := (rfl)

/-- *The Atkin–Lehner slash operator on $`S_k(\Gamma_1(N))`*, the cusp-form counterpart of
{name}`atkinLehnerOperatorGamma1`. -/
noncomputable def atkinLehnerOperatorGamma1Cusp (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun f :=
    CuspForm.mcast rfl (CuspForm.translate f (atkinLehnerGL hQ h))
      (Gamma1_map_inv_conjAct_atkinLehnerGL_eq hQ hQN h).symm
  map_add' f g := by
    ext z
    exact congr_fun (SlashAction.add_slash k (atkinLehnerGL hQ h) ⇑f ⇑g) z
  map_smul' c f := by
    ext z
    exact congr_fun
      (ModularForm.smul_slash_of_det_pos k (val_det_atkinLehnerGL_pos hQ h) ⇑f c) z

/-- On underlying functions the Atkin–Lehner operator on $`S_k(\Gamma_1(N))` is $`f \mid_{k} W`. -/
@[simp]
theorem coe_atkinLehnerOperatorGamma1Cusp (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(atkinLehnerOperatorGamma1Cusp hQ hQN h k f) : ℍ → ℂ) = ⇑f ∣[k] atkinLehnerGL hQ h :=
  (rfl)

/-- *The two Atkin–Lehner operators on $`\Gamma_1(N)` agree under the coercion*
$`S_k(\Gamma_1(N)) \to M_k(\Gamma_1(N))`: both slash by $`W`. -/
@[simp]
theorem atkinLehnerOperatorGamma1_coe_cuspForm (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    atkinLehnerOperatorGamma1 hQ hQN h k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (atkinLehnerOperatorGamma1Cusp hQ hQN h k f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  DFunLike.coe_injective <| by
    rw [coe_atkinLehnerOperatorGamma1, ModularFormClass.coe_modularForm,
      ModularFormClass.coe_modularForm, coe_atkinLehnerOperatorGamma1Cusp]

/-- *The Atkin–Lehner operator on $`M_k(\Gamma_1(N))` is injective*: slashing by $`W^{-1}` undoes
it. -/
theorem atkinLehnerOperatorGamma1_injective (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) :
    Function.Injective (atkinLehnerOperatorGamma1 hQ hQN h k) := fun f g hfg ↦
  DFunLike.coe_injective <| by
    simpa only [coe_atkinLehnerOperatorGamma1, ← SlashAction.slash_mul, mul_inv_cancel,
      SlashAction.slash_one] using
      congrArg (fun F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k ↦
        ⇑F ∣[k] (atkinLehnerGL hQ h)⁻¹) hfg

/-- *The Atkin–Lehner operator on $`S_k(\Gamma_1(N))` is injective*: slashing by $`W^{-1}` undoes
it. -/
theorem atkinLehnerOperatorGamma1Cusp_injective (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) :
    Function.Injective (atkinLehnerOperatorGamma1Cusp hQ hQN h k) := fun f g hfg ↦
  DFunLike.coe_injective <| by
    simpa only [coe_atkinLehnerOperatorGamma1Cusp, ← SlashAction.slash_mul, mul_inv_cancel,
      SlashAction.slash_one] using
      congrArg (fun F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k ↦
        ⇑F ∣[k] (atkinLehnerGL hQ h)⁻¹) hfg

/-- *The diamond shift* $`W_Q \circ \langle d\rangle = \langle\iota_Q d\rangle \circ W_Q` on
$`M_k(\Gamma_1(N))`, where $`\iota_Q` inverts the residue of {lean}`d` modulo {lean}`Q` and keeps
its residue modulo $`N / Q`. -/
theorem atkinLehnerOperatorGamma1_diamondOp (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) (d : (ZMod N)ˣ) :
    (atkinLehnerOperatorGamma1 hQ hQN h k).comp (diamondOp k d) =
      (diamondOp k ((h.isExactDivisor hQ.ne' hQN).unitsInvPart d)).comp
        (atkinLehnerOperatorGamma1 hQ hQN h k) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  obtain ⟨g', hmul, hg'⟩ := exists_mapGL_mul_atkinLehnerGL_eq hQ hQN h g
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_atkinLehnerOperatorGamma1,
    coe_diamondOp k d g hg, coe_diamondOp k _ g' (by rw [hg', hg]),
    coe_atkinLehnerOperatorGamma1, ← SlashAction.slash_mul, ← SlashAction.slash_mul, hmul]

/-- *The diamond shift on cusp forms*: the $`S_k(\Gamma_1(N))` counterpart of
{name}`atkinLehnerOperatorGamma1_diamondOp`. -/
theorem atkinLehnerOperatorGamma1Cusp_diamondOpCusp (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) (d : (ZMod N)ˣ) :
    (atkinLehnerOperatorGamma1Cusp hQ hQN h k).comp (diamondOpCusp k d) =
      (diamondOpCusp k ((h.isExactDivisor hQ.ne' hQN).unitsInvPart d)).comp
        (atkinLehnerOperatorGamma1Cusp hQ hQN h k) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  obtain ⟨g', hmul, hg'⟩ := exists_mapGL_mul_atkinLehnerGL_eq hQ hQN h g
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_atkinLehnerOperatorGamma1Cusp,
    coe_diamondOpCusp k d g hg, coe_diamondOpCusp k _ g' (by rw [hg', hg]),
    coe_atkinLehnerOperatorGamma1Cusp, ← SlashAction.slash_mul, ← SlashAction.slash_mul, hmul]

/-- *$`W_Q` shifts the nebentypus {lean}`χ` to $`\chi \circ \iota_Q`*: it carries $`M_k(N, \chi)`
into $`M_k(N, \chi \circ \iota_Q)`. For $`\chi = \chi_Q \cdot \chi_{N/Q}` the new nebentypus is
$`\chi_Q^{-1} \cdot \chi_{N/Q}` ({name}`Nat.IsExactDivisor.comp_unitsInvPart`). -/
theorem atkinLehnerOperatorGamma1_mem_modFormCharSpace (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    atkinLehnerOperatorGamma1 hQ hQN h k f ∈
      modFormCharSpace k
        (χ.comp ((h.isExactDivisor hQ.ne' hQN).unitsInvPart : (ZMod N)ˣ →* (ZMod N)ˣ)) := by
  rw [mem_modFormCharSpace_iff]
  intro d
  have hd := LinearMap.congr_fun (atkinLehnerOperatorGamma1_diamondOp hQ hQN h k
    ((h.isExactDivisor hQ.ne' hQN).unitsInvPart d)) f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Nat.IsExactDivisor.unitsInvPart_unitsInvPart,
    diamondOp_apply_of_mem_modFormCharSpace k χ _ hf, map_smul] at hd
  rw [diamondOpHom_apply, ← hd, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- *$`W_Q` shifts the nebentypus {lean}`χ` to $`\chi \circ \iota_Q` on cusp forms*: it carries
$`S_k(N, \chi)` into $`S_k(N, \chi \circ \iota_Q)`. -/
theorem atkinLehnerOperatorGamma1Cusp_mem_cuspFormCharSpace (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    atkinLehnerOperatorGamma1Cusp hQ hQN h k f ∈
      cuspFormCharSpace k
        (χ.comp ((h.isExactDivisor hQ.ne' hQN).unitsInvPart : (ZMod N)ˣ →* (ZMod N)ˣ)) := by
  rw [mem_cuspFormCharSpace_iff]
  intro d
  have hd := LinearMap.congr_fun (atkinLehnerOperatorGamma1Cusp_diamondOpCusp hQ hQN h k
    ((h.isExactDivisor hQ.ne' hQN).unitsInvPart d)) f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Nat.IsExactDivisor.unitsInvPart_unitsInvPart,
    diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ _ hf, map_smul] at hd
  rw [diamondOpCuspHom_apply, ← hd, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- *The Atkin–Lehner operator on $`\Gamma_1(N)` restricted to a nebentypus space*, as a
$`\mathbb{C}`-linear map from $`M_k(N, \chi)` to $`M_k(N, \chi \circ \iota_Q)`. This is
{name}`atkinLehnerOperatorGamma1` cut down by {name}`LinearMap.restrict`. -/
noncomputable def atkinLehnerGamma1CharRestrict (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    modFormCharSpace k χ →ₗ[ℂ]
      modFormCharSpace k
        (χ.comp ((h.isExactDivisor hQ.ne' hQN).unitsInvPart : (ZMod N)ˣ →* (ZMod N)ˣ)) :=
  (atkinLehnerOperatorGamma1 hQ hQN h k).restrict fun _ hf ↦
    atkinLehnerOperatorGamma1_mem_modFormCharSpace hQ hQN h hf

/-- On underlying modular forms, {name}`atkinLehnerGamma1CharRestrict` is
{name}`atkinLehnerOperatorGamma1`. -/
@[simp]
theorem coe_atkinLehnerGamma1CharRestrict_apply (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) (f : modFormCharSpace k χ) :
    (atkinLehnerGamma1CharRestrict hQ hQN h k χ f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      atkinLehnerOperatorGamma1 hQ hQN h k (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  -- Naming the restriction as a `def` destroys the `LinearMap.restrict` head symbol, so
  -- `LinearMap.coe_restrict_apply` does not fire as a `simp` lemma; it still applies by name.
  LinearMap.coe_restrict_apply _ _

/-- *The Atkin–Lehner operator on $`\Gamma_1(N)` restricted to a nebentypus space of cusp forms*, as
a $`\mathbb{C}`-linear map from $`S_k(N, \chi)` to $`S_k(N, \chi \circ \iota_Q)`. The cusp-form
counterpart of {name}`atkinLehnerGamma1CharRestrict`. -/
noncomputable def atkinLehnerGamma1CharCuspRestrict (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace k χ →ₗ[ℂ]
      cuspFormCharSpace k
        (χ.comp ((h.isExactDivisor hQ.ne' hQN).unitsInvPart : (ZMod N)ˣ →* (ZMod N)ˣ)) :=
  (atkinLehnerOperatorGamma1Cusp hQ hQN h k).restrict fun _ hf ↦
    atkinLehnerOperatorGamma1Cusp_mem_cuspFormCharSpace hQ hQN h hf

/-- On underlying cusp forms, {name}`atkinLehnerGamma1CharCuspRestrict` is
{name}`atkinLehnerOperatorGamma1Cusp`. The cusp-form counterpart of
{name}`coe_atkinLehnerGamma1CharRestrict_apply`, stated for the same reason. -/
@[simp]
theorem coe_atkinLehnerGamma1CharCuspRestrict_apply (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) (f : cuspFormCharSpace k χ) :
    (atkinLehnerGamma1CharCuspRestrict hQ hQN h k χ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      atkinLehnerOperatorGamma1Cusp hQ hQN h k (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  LinearMap.coe_restrict_apply _ _

/-- Replacing $`W` by $`\gamma W`, for $`\gamma \in \Gamma_0(N)`, multiplies the matrix read in
{lean}`GL (Fin 2) ℝ` by {lean}`γ` on the left. -/
private theorem atkinLehnerGL_mul_left (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    atkinLehnerGL hQ (h.mul_left hQN hγ) = mapGL ℝ γ * atkinLehnerGL hQ h := by
  refine Units.ext ?_
  simp only [Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL, mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, algebraMap_int_eq,
    Int.coe_castRingHom, ← Matrix.map_mul_intCast]

/-- *The dependence on the Atkin–Lehner matrix*: replacing $`W` by $`\gamma W`, for
$`\gamma \in \Gamma_0(N)`, precomposes the operator on $`M_k(\Gamma_1(N))` with the diamond operator
of {lean}`γ`. Every Atkin–Lehner matrix for {lean}`Q` is of the form $`\gamma W`
({name}`IsAtkinLehnerMatrix.exists_mem_Gamma0_eq_mul_left`). -/
theorem atkinLehnerOperatorGamma1_mul_left (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    atkinLehnerOperatorGamma1 hQ hQN (h.mul_left hQN hγ) k =
      (atkinLehnerOperatorGamma1 hQ hQN h k).comp
        (diamondOp k ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩)) := by
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [LinearMap.comp_apply, coe_atkinLehnerOperatorGamma1, coe_atkinLehnerOperatorGamma1,
    coe_diamondOp k _ ⟨γ, hγ⟩ rfl, atkinLehnerGL_mul_left hQ hQN h hγ, SlashAction.slash_mul]

/-- *On $`M_k(N, \chi)` the operator is determined by {lean}`Q` up to a scalar*: replacing $`W` by
$`\gamma W` multiplies $`W_Q f` by $`\chi(d_{\gamma})`, for $`d_{\gamma}` the diamond label of
$`\gamma \in \Gamma_0(N)`. -/
theorem atkinLehnerOperatorGamma1_mul_left_of_mem_modFormCharSpace (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    {χ : (ZMod N)ˣ →* ℂˣ} {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) :
    atkinLehnerOperatorGamma1 hQ hQN (h.mul_left hQN hγ) k f =
      (χ ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) : ℂ) • atkinLehnerOperatorGamma1 hQ hQN h k f := by
  rw [atkinLehnerOperatorGamma1_mul_left, LinearMap.comp_apply,
    diamondOp_apply_of_mem_modFormCharSpace k χ _ hf, map_smul]

/-- *The dependence on the Atkin–Lehner matrix, on cusp forms*: the $`S_k(\Gamma_1(N))` counterpart
of {name}`atkinLehnerOperatorGamma1_mul_left`. -/
theorem atkinLehnerOperatorGamma1Cusp_mul_left (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    atkinLehnerOperatorGamma1Cusp hQ hQN (h.mul_left hQN hγ) k =
      (atkinLehnerOperatorGamma1Cusp hQ hQN h k).comp
        (diamondOpCusp k ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩)) := by
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [LinearMap.comp_apply, coe_atkinLehnerOperatorGamma1Cusp, coe_atkinLehnerOperatorGamma1Cusp,
    coe_diamondOpCusp k _ ⟨γ, hγ⟩ rfl, atkinLehnerGL_mul_left hQ hQN h hγ, SlashAction.slash_mul]

/-- *On $`S_k(N, \chi)` the operator is determined by {lean}`Q` up to a scalar*: the cusp-form
counterpart of {name}`atkinLehnerOperatorGamma1_mul_left_of_mem_modFormCharSpace`. -/
theorem atkinLehnerOperatorGamma1Cusp_mul_left_of_mem_cuspFormCharSpace (hQ : 0 < Q)
    (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    {χ : (ZMod N)ˣ →* ℂˣ} {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) :
    atkinLehnerOperatorGamma1Cusp hQ hQN (h.mul_left hQN hγ) k f =
      (χ ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) : ℂ) • atkinLehnerOperatorGamma1Cusp hQ hQN h k f := by
  rw [atkinLehnerOperatorGamma1Cusp_mul_left, LinearMap.comp_apply,
    diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ _ hf, map_smul]

/-- *At the Fricke matrix the operator is the Fricke operator* {name}`frickeOperator` on
$`M_k(\Gamma_1(N))`. -/
theorem atkinLehnerOperatorGamma1_fricke [NeZero N] (k : ℤ) :
    atkinLehnerOperatorGamma1 (NeZero.pos N) dvd_rfl isAtkinLehnerMatrix_fricke k =
      frickeOperator k :=
  LinearMap.ext fun f ↦ DFunLike.coe_injective <| by
    rw [coe_atkinLehnerOperatorGamma1, coe_frickeOperator, atkinLehnerGL_fricke]

/-- *At the Fricke matrix the cusp-form operator is the Fricke operator* {name}`frickeOperatorCusp`
on $`S_k(\Gamma_1(N))`. -/
theorem atkinLehnerOperatorGamma1Cusp_fricke [NeZero N] (k : ℤ) :
    atkinLehnerOperatorGamma1Cusp (NeZero.pos N) dvd_rfl isAtkinLehnerMatrix_fricke k =
      frickeOperatorCusp k :=
  LinearMap.ext fun f ↦ DFunLike.coe_injective <| by
    rw [coe_atkinLehnerOperatorGamma1Cusp, coe_frickeOperatorCusp, atkinLehnerGL_fricke]

/-!
## The square of $`W_Q`

$`W \cdot W` is $`Q` times an element $`\gamma` of $`\Gamma_0(N)`
({name}`IsAtkinLehnerMatrix.exists_mem_Gamma0_mul_self`), and the scalar $`Q` slashes as
$`Q^{k - 2}`, so on $`M_k(\Gamma_1(N))` the square of $`W_Q` is $`Q^{k - 2}` times the diamond
operator of $`\gamma`. Its label is $`-1` modulo $`Q`, and modulo $`N / Q` it is fixed by
$`Q \cdot u \equiv W_{11}^2`. Under Atkin and Li's normalization $`W_{11} \equiv 1` modulo $`N / Q`
({name}`atkinLiMatrix`) the label is $`Q^{-1}` modulo $`N / Q`, so on $`M_k(N, \chi)` with
$`\chi = \chi_Q \cdot \chi_{N/Q}` the square is the constant
$`Q^{k - 2} \chi_Q(-1) \chi_{N/Q}(Q)^{-1}` of Atkin and Li.
-/

/-- *The square of $`W_Q` on $`M_k(\Gamma_1(N))` is a diamond operator*:
$`W_Q \circ W_Q = Q^{k - 2} \langle u\rangle`, where {lean}`u` is the unit that is $`-1` modulo
{lean}`Q` and satisfies $`Q \cdot u = W_{11}^2` modulo {lean}`N`, which determines it modulo
$`N / Q` ({name}`IsAtkinLehnerMatrix.toHomUnits_gamma0Map_of_mul_self_eq`). -/
theorem atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1 (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {u : (ZMod N)ˣ} (hu : ZMod.unitsMap hQN u = -1)
    (hu' : (Q : ZMod N) * u = ((M 1 1 : ℤ) : ZMod N) ^ 2)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    atkinLehnerOperatorGamma1 hQ hQN h k (atkinLehnerOperatorGamma1 hQ hQN h k f) =
      (Q : ℂ) ^ (k - 2) • diamondOp k u f := by
  obtain ⟨γ, hγ, hsq⟩ := h.exists_mem_Gamma0_mul_self
  refine DFunLike.coe_injective ?_
  rw [coe_atkinLehnerOperatorGamma1, coe_atkinLehnerOperatorGamma1,
    slash_atkinLehnerGL_slash_atkinLehnerGL_of_mul_self_eq hQ h hsq, FunLike.coe_smul,
    coe_diamondOp k u ⟨γ, hγ⟩ (h.toHomUnits_gamma0Map_of_mul_self_eq hQ.ne' hQN hγ hsq hu hu')]

/-- *The square of $`W_Q` on $`S_k(\Gamma_1(N))` is a diamond operator*: the cusp-form counterpart
of {name}`atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1`. -/
theorem atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp (hQ : 0 < Q) (hQN : Q ∣ N)
    (h : IsAtkinLehnerMatrix N Q M) {u : (ZMod N)ˣ} (hu : ZMod.unitsMap hQN u = -1)
    (hu' : (Q : ZMod N) * u = ((M 1 1 : ℤ) : ZMod N) ^ 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    atkinLehnerOperatorGamma1Cusp hQ hQN h k (atkinLehnerOperatorGamma1Cusp hQ hQN h k f) =
      (Q : ℂ) ^ (k - 2) • diamondOpCusp k u f := by
  obtain ⟨γ, hγ, hsq⟩ := h.exists_mem_Gamma0_mul_self
  refine DFunLike.coe_injective ?_
  rw [coe_atkinLehnerOperatorGamma1Cusp, coe_atkinLehnerOperatorGamma1Cusp,
    slash_atkinLehnerGL_slash_atkinLehnerGL_of_mul_self_eq hQ h hsq, FunLike.coe_smul,
    coe_diamondOpCusp k u ⟨γ, hγ⟩ (h.toHomUnits_gamma0Map_of_mul_self_eq hQ.ne' hQN hγ hsq hu hu')]

/-- *Atkin and Li's square of $`W_Q` on a nebentypus space*: if the lower-right entry of $`W` is
$`1` modulo $`N / Q` (as for {name}`atkinLiMatrix`) and $`f \in M_k(N, \chi)` with
$`\chi = \chi_Q \cdot \chi_{N/Q}` split along $`N = Q \cdot (N / Q)`, then
$`W_Q (W_Q f) = Q^{k - 2} \chi_Q(-1) \chi_{N/Q}(Q)^{-1} f`. -/
theorem atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1_of_mem_modFormCharSpace
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M)
    (hM : ((M 1 1 : ℤ) : ZMod (N / Q)) = 1) (ψ : (ZMod Q)ˣ →* ℂˣ) (φ : (ZMod (N / Q))ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k
      (ψ.comp (ZMod.unitsMap hQN) * φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hQN)))) :
    atkinLehnerOperatorGamma1 hQ hQN h k (atkinLehnerOperatorGamma1 hQ hQN h k f) =
      ((Q : ℂ) ^ (k - 2) *
        ↑(ψ (-1) * (φ (ZMod.unitOfCoprime Q (h.isExactDivisor hQ.ne' hQN).coprime))⁻¹)) • f := by
  obtain ⟨γ, hγ, hsq⟩ := h.exists_mem_Gamma0_mul_self
  rw [atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1 hQ hQN h
      (h.unitsMap_toHomUnits_gamma0Map_of_mul_self_eq hQ.ne' hQN hγ hsq)
      (h.natCast_mul_toHomUnits_gamma0Map_of_mul_self_eq hγ hsq) f,
    diamondOp_apply_of_mem_modFormCharSpace k _ _ hf, smul_smul,
    h.mul_comp_unitsMap_toHomUnits_gamma0Map_of_mul_self_eq hQ.ne' hQN hM ψ φ hγ hsq]

/-- *Atkin and Li's square of $`W_Q` on a nebentypus space of cusp forms*: the cusp-form counterpart
of {name}`atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1_of_mem_modFormCharSpace`. -/
theorem atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp_of_mem_cuspFormCharSpace
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M)
    (hM : ((M 1 1 : ℤ) : ZMod (N / Q)) = 1) (ψ : (ZMod Q)ˣ →* ℂˣ) (φ : (ZMod (N / Q))ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k
      (ψ.comp (ZMod.unitsMap hQN) * φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hQN)))) :
    atkinLehnerOperatorGamma1Cusp hQ hQN h k (atkinLehnerOperatorGamma1Cusp hQ hQN h k f) =
      ((Q : ℂ) ^ (k - 2) *
        ↑(ψ (-1) * (φ (ZMod.unitOfCoprime Q (h.isExactDivisor hQ.ne' hQN).coprime))⁻¹)) • f := by
  obtain ⟨γ, hγ, hsq⟩ := h.exists_mem_Gamma0_mul_self
  rw [atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp hQ hQN h
      (h.unitsMap_toHomUnits_gamma0Map_of_mul_self_eq hQ.ne' hQN hγ hsq)
      (h.natCast_mul_toHomUnits_gamma0Map_of_mul_self_eq hγ hsq) f,
    diamondOpCusp_apply_of_mem_cuspFormCharSpace k _ _ hf, smul_smul,
    h.mul_comp_unitsMap_toHomUnits_gamma0Map_of_mul_self_eq hQ.ne' hQN hM ψ φ hγ hsq]

/-- *Atkin and Li's square of the normalized $`\mathcal{W}_Q` on a nebentypus space*: under the
hypotheses of {name}`atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1_of_mem_modFormCharSpace`,
the square of $`\mathcal{W}_Q = (\sqrt{Q})^{2 - k} \cdot W_Q` is the constant
$`\chi_Q(-1) \chi_{N/Q}(Q)^{-1}`, the square of the normalizer cancelling the factor $`Q^{k - 2}`.
-/
theorem atkinLehnerNormalizer_sq_smul_atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M)
    (hM : ((M 1 1 : ℤ) : ZMod (N / Q)) = 1) (ψ : (ZMod Q)ˣ →* ℂˣ) (φ : (ZMod (N / Q))ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k
      (ψ.comp (ZMod.unitsMap hQN) * φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hQN)))) :
    atkinLehnerNormalizer Q k ^ 2 •
        atkinLehnerOperatorGamma1 hQ hQN h k (atkinLehnerOperatorGamma1 hQ hQN h k f) =
      (↑(ψ (-1) * (φ (ZMod.unitOfCoprime Q (h.isExactDivisor hQ.ne' hQN).coprime))⁻¹) : ℂ) •
        f := by
  rw [atkinLehnerOperatorGamma1_atkinLehnerOperatorGamma1_of_mem_modFormCharSpace hQ hQN h hM ψ φ
    hf, smul_smul, ← mul_assoc, atkinLehnerNormalizer_sq_mul hQ.ne', one_mul]

/-- *Atkin and Li's square of the normalized $`\mathcal{W}_Q` on a nebentypus space of cusp forms*:
under the hypotheses of
{name}`atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp_of_mem_cuspFormCharSpace`, the
square of $`\mathcal{W}_Q = (\sqrt{Q})^{2 - k} \cdot W_Q` is the constant
$`\chi_Q(-1) \chi_{N/Q}(Q)^{-1}`, the square of the normalizer cancelling the factor $`Q^{k - 2}`.
-/
theorem atkinLehnerNormalizer_sq_smul_atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp
    (hQ : 0 < Q) (hQN : Q ∣ N) (h : IsAtkinLehnerMatrix N Q M)
    (hM : ((M 1 1 : ℤ) : ZMod (N / Q)) = 1) (ψ : (ZMod Q)ˣ →* ℂˣ) (φ : (ZMod (N / Q))ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k
      (ψ.comp (ZMod.unitsMap hQN) * φ.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hQN)))) :
    atkinLehnerNormalizer Q k ^ 2 •
        atkinLehnerOperatorGamma1Cusp hQ hQN h k (atkinLehnerOperatorGamma1Cusp hQ hQN h k f) =
      (↑(ψ (-1) * (φ (ZMod.unitOfCoprime Q (h.isExactDivisor hQ.ne' hQN).coprime))⁻¹) : ℂ) •
        f := by
  rw [atkinLehnerOperatorGamma1Cusp_atkinLehnerOperatorGamma1Cusp_of_mem_cuspFormCharSpace hQ hQN
    h hM ψ φ hf, smul_smul, ← mul_assoc, atkinLehnerNormalizer_sq_mul hQ.ne', one_mul]

end TauCeti
