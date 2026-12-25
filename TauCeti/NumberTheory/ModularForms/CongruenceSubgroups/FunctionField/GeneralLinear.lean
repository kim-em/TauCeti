/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Diagonal
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` on the modular function field $`F_N`

The field $`F_N` of modular functions of level $`N` with Fourier coefficients in
$`\mathbb{Q}(\zeta_N)` carries two separate actions: $`\operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})`
acts on the right by fractional linear maps ({name}`TauCeti.modularFunctionFieldActionZMod`), and
$`\operatorname{diag}(1, d)` acts on the Fourier coefficients by $`\zeta_N \mapsto \zeta_N^d`
({name}`TauCeti.modularFunctionFieldDiagAction`). Every
$`\gamma \in \operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` factors uniquely as
$`\gamma = g \cdot \operatorname{diag}(1, \det \gamma)` with
$`g \in \operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})`, and letting $`\gamma` act by $`g` followed by
$`\operatorname{diag}(1, \det \gamma)` defines a right action of the whole of
$`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` on $`F_N`
({forward}`TauCeti.modularFunctionFieldGLAction`). Row vectors are acted on from the right, so the
Fricke function $`f_a` is sent to $`f_{a \gamma}`.

That this is a right action rests on the twisted commutation of the two actions: if
$`g \operatorname{diag}(1, d) = \operatorname{diag}(1, d) g'`, then acting by $`g` and then by
$`\operatorname{diag}(1, d)` is acting by $`\operatorname{diag}(1, d)` and then by $`g'`. We check
it on the generators of $`F_N`: the cyclotomic constants, on which $`\gamma` acts by
$`\zeta_N \mapsto \zeta_N^{\det \gamma}`, the modular invariant $`j`, which is fixed, and the Fricke
functions.

The kernel of the action is $`\{\pm 1\}`, so
$`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})/\{\pm 1\}` acts faithfully on $`F_N`
({forward}`TauCeti.modularFunctionFieldGLAction_eq_iff`). For $`N \mid 2` the two signs coincide,
and the action of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` itself is faithful
({forward}`TauCeti.modularFunctionFieldGLAction_injective_iff`); at $`N = 2` the group acting on
$`F_2` has order six ({forward}`TauCeti.natCard_range_modularFunctionFieldGLAction_two`). The
elements of $`F_N` fixed by all of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` are those pulled
back from the level-one field $`F_1 = \mathbb{Q}(j)`
({forward}`TauCeti.forall_unop_modularFunctionFieldGLAction_apply_eq_iff`).

## Main declarations

* {forward}`TauCeti.modularFunctionFieldGLAction`: the right action of
  $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` on $`F_N`.
* {forward}`TauCeti.modularFunctionFieldGLAction_toGL` and
  {forward}`TauCeti.unop_modularFunctionFieldGLAction_diagGL`: it restricts to the fractional linear
  action of $`\operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})` and to the coefficient action of
  $`\operatorname{diag}(1, d)`.
* {forward}`TauCeti.unop_modularFunctionFieldGLAction_modularFunctionFieldConst`,
  {forward}`TauCeti.unop_modularFunctionFieldGLAction_modularFunctionFieldMapOfLevelOne` and
  {forward}`TauCeti.unop_modularFunctionFieldGLAction_frickeModularFunction`: the action on
  generators.
* {forward}`TauCeti.modularFunctionFieldGLAction_eq_one_iff`: the kernel is $`\{\pm 1\}`.
* {forward}`TauCeti.natCard_range_modularFunctionFieldGLAction_two`: at level two,
  $`\operatorname{GL}(2, \mathbb{Z}/2\mathbb{Z})` of order six acts faithfully.
* {forward}`TauCeti.forall_unop_modularFunctionFieldGLAction_apply_eq_iff`: the fixed field is
  $`\mathbb{Q}(j)`.
* {forward}`TauCeti.forall_unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_eq_iff`:
  at a point $`\tau` with $`j(\tau) \ne 0, 1728`, the elements fixing the value at $`\tau` of every
  Fricke function $`f_a`, $`a \ne 0`, are $`\pm 1`.

## References

* Goro Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton
  University Press, 1971, §§6.1–6.2.
* Dong Hwa Shin, _Generation of class fields by Siegel-Ramachandra invariants_,
  arXiv:1009.2253, §2.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface
open Matrix.GeneralLinearGroup (det)
open scoped Matrix MatrixGroups

namespace TauCeti

variable {N : ℕ}

variable [NeZero N]

/-- The action of {lean}`γ`: the fractional linear map of the special linear factor of {lean}`γ`,
followed by $`\operatorname{diag}(1, \det \gamma)`. -/
private def glActionAux (γ : GL (Fin 2) (ZMod N)) :
    modularFunctionField N ≃+* modularFunctionField N :=
  modularFunctionFieldDiagAction N (det γ) * unop (modularFunctionFieldActionZMod N γ.slFactor)

private theorem glActionAux_modularFunctionFieldConst (γ : GL (Fin 2) (ZMod N))
    (c : Subfield.closure {z : ℂ | z ^ N = 1}) :
    glActionAux γ (modularFunctionFieldConst N c) =
      modularFunctionFieldConst N ((det γ).cyclotomicConjugate c) := by
  simp [glActionAux, RingAut.mul_apply]

private theorem glActionAux_modularFunctionFieldMapOfLevelOne (γ : GL (Fin 2) (ZMod N))
    (F : coeffSubfield ModularGroup.cuspDatumInfty ⊥) :
    glActionAux γ (modularFunctionFieldMapOfLevelOne N F) =
      modularFunctionFieldMapOfLevelOne N F := by
  simp [glActionAux, RingAut.mul_apply]

private theorem glActionAux_frickeModularFunction (γ : GL (Fin 2) (ZMod N))
    (a : Fin 2 → ZMod N) :
    glActionAux γ (frickeModularFunction a) =
      frickeModularFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  rw [glActionAux, RingAut.mul_apply, unop_modularFunctionFieldActionZMod_frickeModularFunction,
    modularFunctionFieldDiagAction_frickeModularFunction]
  conv_rhs => rw [← Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ]
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, Matrix.GeneralLinearGroup.coe_diagonal_apply,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  congr 1
  ext i
  fin_cases i <;> simp [Matrix.vecMul_diagonal, mul_comm]

variable (N) in
/-- *The right action of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` on $`F_N`.* Writing
$`\gamma = g \operatorname{diag}(1, \det \gamma)` with
$`g \in \operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})`, the element $`\gamma` acts by the fractional
linear map of $`g` followed by the coefficient action $`\zeta_N \mapsto \zeta_N^{\det \gamma}` of
$`\operatorname{diag}(1, \det \gamma)`. It sends the Fricke function $`f_a` to $`f_{a \gamma}`
({forward}`TauCeti.unop_modularFunctionFieldGLAction_frickeModularFunction`). -/
def modularFunctionFieldGLAction :
    GL (Fin 2) (ZMod N) →* (modularFunctionField N ≃+* modularFunctionField N)ᵐᵒᵖ where
  toFun γ := op (glActionAux γ)
  map_one' := by
    have h : (1 : GL (Fin 2) (ZMod N)).slFactor = 1 := by
      simpa using Matrix.GeneralLinearGroup.slFactor_toGL (1 : SL(2, ZMod N))
    simp [glActionAux, h]
  map_mul' γ δ := by
    apply unop_injective
    simp only [unop_op, unop_mul]
    apply RingEquiv.toRingHom_injective
    refine RingHom.eq_of_eqOn_of_field_closure_eq_top modularFunctionField_closure_eq_top ?_
    intro F hF
    simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_image] at hF
    rcases hF with ⟨c, rfl⟩ | rfl | ⟨a, -, rfl⟩ <;>
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingAut.mul_apply]
    · -- `det (γ δ) = det δ * det γ` in the commutative group of units, and the coefficient
      -- action is a homomorphism, so `γ δ` acts on constants by `det γ` and then by `det δ`.
      simp only [glActionAux_modularFunctionFieldConst]
      simp only [← modularFunctionFieldDiagAction_modularFunctionFieldConst]
      rw [map_mul, mul_comm (det γ) (det δ), map_mul, RingAut.mul_apply]
    · simp only [glActionAux_modularFunctionFieldMapOfLevelOne]
    · simp only [glActionAux_frickeModularFunction, Units.val_mul, Matrix.vecMul_vecMul]

private theorem unop_modularFunctionFieldGLAction (γ : GL (Fin 2) (ZMod N)) :
    unop (modularFunctionFieldGLAction N γ) = glActionAux γ :=
  rfl

/-- $`\gamma \in \operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` acts on cyclotomic constants by
$`\zeta_N \mapsto \zeta_N^{\det \gamma}`. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_modularFunctionFieldConst (γ : GL (Fin 2) (ZMod N))
    (c : Subfield.closure {z : ℂ | z ^ N = 1}) :
    unop (modularFunctionFieldGLAction N γ) (modularFunctionFieldConst N c) =
      modularFunctionFieldConst N ((det γ).cyclotomicConjugate c) := by
  rw [unop_modularFunctionFieldGLAction, glActionAux_modularFunctionFieldConst]

/-- $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` fixes every function pulled back from the
level-one field $`\mathbb{Q}(j)`. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_modularFunctionFieldMapOfLevelOne
    (γ : GL (Fin 2) (ZMod N)) (F : coeffSubfield ModularGroup.cuspDatumInfty ⊥) :
    unop (modularFunctionFieldGLAction N γ) (modularFunctionFieldMapOfLevelOne N F) =
      modularFunctionFieldMapOfLevelOne N F := by
  rw [unop_modularFunctionFieldGLAction, glActionAux_modularFunctionFieldMapOfLevelOne]

/-- $`\gamma \in \operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` sends the Fricke function $`f_a` to
$`f_{a \gamma}`. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_frickeModularFunction (γ : GL (Fin 2) (ZMod N))
    (a : Fin 2 → ZMod N) :
    unop (modularFunctionFieldGLAction N γ) (frickeModularFunction a) =
      frickeModularFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
  rw [unop_modularFunctionFieldGLAction, glActionAux_frickeModularFunction]

/-- On $`\operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})`, the action of
$`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` is the fractional linear action. -/
@[simp]
theorem modularFunctionFieldGLAction_toGL (g : SL(2, ZMod N)) :
    modularFunctionFieldGLAction N g = modularFunctionFieldActionZMod N g := by
  apply unop_injective
  rw [unop_modularFunctionFieldGLAction, glActionAux, Matrix.GeneralLinearGroup.slFactor_toGL,
    Matrix.SpecialLinearGroup.coeToGL_det, map_one, one_mul]

/-- On $`\operatorname{diag}(1, d)`, the action of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})`
is the coefficient action $`\zeta_N \mapsto \zeta_N^d`. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_diagGL (d : (ZMod N)ˣ) :
    unop (modularFunctionFieldGLAction N (Matrix.GeneralLinearGroup.diagonal ![1, d])) =
      modularFunctionFieldDiagAction N d := by
  rw [unop_modularFunctionFieldGLAction, glActionAux, Matrix.GeneralLinearGroup.slFactor_diagGL,
    map_one, unop_one, mul_one, det_diagGL_one_left]

/-- Opposite matrices act in the same way on $`F_N`. -/
@[simp]
theorem modularFunctionFieldGLAction_neg (γ : GL (Fin 2) (ZMod N)) :
    modularFunctionFieldGLAction N (-γ) = modularFunctionFieldGLAction N γ := by
  rw [← mul_neg_one, map_mul, ← Matrix.SpecialLinearGroup.toGL_neg_one,
    modularFunctionFieldGLAction_toGL,
    modularFunctionFieldActionZMod_neg, map_one, mul_one]

/-- *The kernel of the action of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` on $`F_N` is
$`\{\pm 1\}`.* This statement also applies when the two signs coincide. -/
@[simp]
theorem modularFunctionFieldGLAction_eq_one_iff (γ : GL (Fin 2) (ZMod N)) :
    modularFunctionFieldGLAction N γ = 1 ↔ γ = 1 ∨ γ = -1 := by
  refine ⟨fun hγ ↦ ?_, ?_⟩
  · have hdet : det γ = 1 := (det γ).eq_one_of_forall_cyclotomicConjugate_apply_eq fun c ↦ by
      apply (modularFunctionFieldConst N).injective
      rw [← unop_modularFunctionFieldGLAction_modularFunctionFieldConst, hγ, unop_one,
        RingAut.one_apply]
    have hγg : γ = (γ.slFactor : GL (Fin 2) (ZMod N)) :=
      (Matrix.GeneralLinearGroup.toGL_slFactor_of_det_eq_one hdet).symm
    rw [hγg, modularFunctionFieldGLAction_toGL, modularFunctionFieldActionZMod_eq_one_iff] at hγ
    rw [hγg]
    rcases hγ with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [modularFunctionFieldGLAction_neg, map_one]

/-- *$`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})/\{\pm 1\}` acts faithfully on $`F_N`.* Two
elements of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` act in the same way exactly when they
agree up to sign. -/
theorem modularFunctionFieldGLAction_eq_iff {γ γ' : GL (Fin 2) (ZMod N)} :
    modularFunctionFieldGLAction N γ = modularFunctionFieldGLAction N γ' ↔
      γ = γ' ∨ γ = -γ' := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, modularFunctionFieldGLAction_eq_one_iff,
    mul_inv_eq_one, mul_inv_eq_iff_eq_mul, neg_one_mul]

/-- The action of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` on $`F_N` is faithful exactly at
the positive levels dividing two, where the two signs coincide. -/
theorem modularFunctionFieldGLAction_injective_iff :
    Function.Injective (modularFunctionFieldGLAction N) ↔ N ∣ 2 := by
  have hsign : (-1 : GL (Fin 2) (ZMod N)) = 1 ↔ N ∣ 2 := by
    simpa using (Matrix.SpecialLinearGroup.toGL_inj (-1) 1).trans
      Matrix.SpecialLinearGroup.neg_one_eq_one_iff_dvd_two
  rw [← hsign, injective_iff_map_eq_one]
  simp [or_imp]

/-- *At level two, the group acting on $`F_2` is $`\operatorname{GL}(2, \mathbb{Z}/2\mathbb{Z})`, of
order six.* The signs $`\pm1` coincide modulo two, so no quotient of order three arises. -/
theorem natCard_range_modularFunctionFieldGLAction_two :
    Nat.card (modularFunctionFieldGLAction 2).range = 6 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective
      (modularFunctionFieldGLAction_injective_iff.mpr dvd_rfl)).toEquiv,
    Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
  norm_num

/-- *The fixed field of $`\operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` is $`F_1 = \mathbb{Q}(j)`.*
An element of $`F_N` is fixed by every $`\gamma \in \operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})`
exactly when it is pulled back from the level-one field $`\mathbb{Q}(j)`. -/
theorem forall_unop_modularFunctionFieldGLAction_apply_eq_iff {F : modularFunctionField N} :
    (∀ γ : GL (Fin 2) (ZMod N), unop (modularFunctionFieldGLAction N γ) F = F) ↔
      F ∈ (modularFunctionFieldMapOfLevelOne N).fieldRange := by
  rw [mem_fieldRange_modularFunctionFieldMapOfLevelOne_iff]
  refine ⟨fun h ↦ ⟨fun g ↦ ?_, fun d ↦ ?_⟩, fun ⟨hSL, hdiag⟩ γ ↦ ?_⟩
  · rw [← modularFunctionFieldGLAction_toGL]
    exact h g
  · rw [← unop_modularFunctionFieldGLAction_diagGL]
    exact h _
  · rw [← Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ, map_mul, unop_mul,
      RingAut.mul_apply, modularFunctionFieldGLAction_toGL, hSL,
      unop_modularFunctionFieldGLAction_diagGL, hdiag]

/-- *The common stabilizer of the Fricke values at a point.* At {lean}`τ` in the upper half-plane
with $`j(\tau) \ne 0, 1728`, an element $`M \in \operatorname{GL}(2, \mathbb{Z}/N\mathbb{Z})` fixes
the value at {lean}`τ` of every Fricke function $`f_a`, $`a \ne 0`, of $`F_N` exactly when
$`M = \pm 1`. -/
theorem forall_unop_modularFunctionFieldGLAction_frickeModularFunction_apply_ofQuotient_eq_iff
    {τ : UpperHalfPlane} (h₄ : ModularForm.E₄ τ ≠ 0) (h₆ : ModularForm.E₆ τ ≠ 0)
    (M : GL (Fin 2) (ZMod N)) :
    (∀ a : Fin 2 → ZMod N, a ≠ 0 →
      (unop (modularFunctionFieldGLAction N M) (frickeModularFunction a) :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) =
        (frickeModularFunction a :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ))) ↔ M = 1 ∨ M = -1 := by
  simp only [unop_modularFunctionFieldGLAction_frickeModularFunction, coe_frickeModularFunction,
    frickeMeromorphicFunction_ofQuotient_mk, OnePoint.coe_eq_coe]
  exact forall_frickeFunction_vecMul_apply_eq_iff h₄ h₆ M

end TauCeti
