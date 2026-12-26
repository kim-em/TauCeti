/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.StarSqrt
public import TauCeti.QuantumGroups.UqSl2.ClassicalSpecialization.Basic
public import TauCeti.QuantumGroups.UqSl2.LadderModule.NormalizedBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.HopfAlgebra.Antipode
import Mathlib.Tactic.FieldSimp
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental matrix representation of $`U_q(sl_2)`

For a parameter $`q` with $`q - q^{-1} \ne 0` and a unit $`\beta`, this file defines the algebra map
{forward}`TauCeti.UqSl2.fundamentalRep` $`q` hq $`\beta` from $`U_q(sl_2)` to
{lean}`Matrix (Fin 2) (Fin 2) ℂ` over $`\mathbb{C}` with

$`E \mapsto [[0, \beta], [0, 0]]`, $`F \mapsto [[0, 0], [\beta^{-1}, 0]]`,
$`K \mapsto \operatorname{diag}(q, q^{-1})`, $`K^{-1} \mapsto \operatorname{diag}(q^{-1}, q)`.

It is the action of $`U_q(sl_2)` on the two-dimensional positive ladder module $`L_1^+` in the basis
$`v_0, \beta v_1`; the scalar $`\beta` records the normalization of that basis. For $`\beta = 1`
this is the ladder basis ({forward}`TauCeti.UqSl2.fundamentalRep_one_eq_toMatrixAlgEquiv_basis`),
and for real $`q > 0` and $`\beta = q^{-1/2}` it is the orthonormal basis of the invariant inner
product ({forward}`TauCeti.UqSl2.fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis`). The matrices
of this representation are the values of the Hopf pairing of $`U_q(sl_2)` with the quantum
coordinate algebra $`O_q(\operatorname{SL}_2)` on its fundamental matrix, see
{module -checked}`TauCeti.QuantumGroups.OqSL2.Pairing`.

At $`\beta = 1`, coordinates in
{forward_lean (ns := TauCeti.UqSl2.LadderModule)}`LadderModule.basis q 1 1` give a
{forward_lean (ns := TauCeti.UqSl2.LadderModule)}`UqSl2 q`-linear equivalence from
{forward_lean (ns := TauCeti.UqSl2.LadderModule)}`LadderModule q 1 1` to {lean}`Fin 2 → ℂ`, with the
action through {forward}`TauCeti.UqSl2.fundamentalRep` for $`q`, hq and $`\beta = 1`.

The antipode acts on the fundamental representation by the quantum adjugate,
$`\rho(S x) = [[\rho(x)_{11}, -q^{-1} \rho(x)_{01}], [-q \rho(x)_{10}, \rho(x)_{00}]]`
({forward}`TauCeti.UqSl2.fundamentalRep_antipode`), matching the antipode of
$`O_q(\operatorname{SL}_2)` on its generators.

## Main definitions

* {forward}`TauCeti.UqSl2.fundamentalRep`: the fundamental representation as an algebra map to
  $`2 \times 2` matrices.
* {forward}`TauCeti.UqSl2.fundamentalColumnModule`: the named fundamental coordinate action.
* {forward}`TauCeti.UqSl2.fundamentalLadderEquiv`: the
  {forward_lean (ns := TauCeti.UqSl2.LadderModule)}`UqSl2 q`-linear equivalence from the positive
  ladder module at $`\beta = 1` to its two coordinates.

## Main results

* {forward}`TauCeti.UqSl2.fundamentalRep_e` and its companions: the values on the generators.
* {forward}`TauCeti.UqSl2.fundamentalRep_one_eq_toMatrixAlgEquiv_basis`,
  {forward}`TauCeti.UqSl2.fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis`: comparison with the
  action on $`L_1^+` in the ladder basis and in the orthonormal basis.
* {name}`Complex.star_mk0_inv_sqrt`: the orthonormal basis parameter satisfies the star
  normalization.
* {forward}`TauCeti.UqSl2.fundamentalRep_star`: preservation of the compact star structure in a
  unitary normalization.
* {forward}`TauCeti.UqSl2.fundamentalRep_antipode`: the antipode acts by the quantum adjugate.
* {forward}`TauCeti.UqSl2.fundamentalRep_surjective`: the image is the full $`2 \times 2` matrix
  algebra.
* {forward}`TauCeti.UqSl2.LadderModule.basis_one_equivFun_smul`: ladder coordinates intertwine the
  action with {forward}`TauCeti.UqSl2.fundamentalRep` for $`q`, hq and $`\beta = 1`.

## References

* A. Klimyk and K. Schmüdgen, _Quantum Groups and Their Representations_, Springer, 1997,
  Chapter 3, for the finite-dimensional representations of $`U_q(sl_2)`.
-/

public section

open Matrix

namespace TauCeti.UqSl2

/-- The generator tuple of the fundamental representation. -/
private noncomputable def fundamentalTuple (q : ℂ) (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) :
    GeneratorTuple q (Matrix (Fin 2) (Fin 2) ℂ) where
  e := !![0, (β : ℂ); 0, 0]
  f := !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0]
  k := !![q, 0; 0, q⁻¹]
  kInv := !![q⁻¹, 0; 0, q]
  k_mul_kInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ne_zero_of_sub_inv_ne_zero hq]
  kInv_mul_k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ne_zero_of_sub_inv_ne_zero hq]
  k_mul_e := by
    have := ne_zero_of_sub_inv_ne_zero hq
    rw [mul_fin_two, mul_fin_two, smul_of]
    simp
    field_simp
  k_mul_f := by
    have := ne_zero_of_sub_inv_ne_zero hq
    rw [mul_fin_two, mul_fin_two]
    simp
    field_simp
  e_mul_f_sub_f_mul_e := by
    have h : (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 := by rw [← neg_sub q q⁻¹, mul_neg, inv_mul_cancel₀ hq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq, h]

/-- *The fundamental representation of $`U_q(sl_2)`*, for $`q - q^{-1} \ne 0` and a unit {lean}`β`:
the algebra map to $`2 \times 2` matrices with $`E \mapsto [[0, \beta], [0, 0]]`,
$`F \mapsto [[0, 0], [\beta^{-1}, 0]]` and $`K \mapsto \operatorname{diag}(q, q^{-1})`. It is the
action on $`L_1^+` in the basis $`v_0, \beta v_1`. -/
noncomputable def fundamentalRep (q : ℂ) (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) :
    UqSl2 q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  lift (fundamentalTuple q hq β)

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ)

/-- The fundamental representation sends $`E` to $`[[0, \beta], [0, 0]]`. -/
@[simp]
theorem fundamentalRep_e : fundamentalRep q hq β (e q) = !![0, (β : ℂ); 0, 0] := by
  simp [fundamentalRep, fundamentalTuple]

/-- The fundamental representation sends $`F` to $`[[0, 0], [\beta^{-1}, 0]]`. -/
@[simp]
theorem fundamentalRep_f : fundamentalRep q hq β (f q) = !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0] := by
  simp [fundamentalRep, fundamentalTuple]

/-- The fundamental representation sends $`K` to $`\operatorname{diag}(q, q^{-1})`. -/
@[simp]
theorem fundamentalRep_k : fundamentalRep q hq β (k q) = !![q, 0; 0, q⁻¹] := by
  simp [fundamentalRep, fundamentalTuple]

/-- The fundamental representation sends $`K^{-1}` to $`\operatorname{diag}(q^{-1}, q)`. -/
@[simp]
theorem fundamentalRep_kInv : fundamentalRep q hq β (kInv q) = !![q⁻¹, 0; 0, q] := by
  simp [fundamentalRep, fundamentalTuple]

/-- For $`\beta = 1` the fundamental representation is the action on the positive ladder module
$`L_1^+` in its ladder basis $`v_0, v_1`. -/
theorem fundamentalRep_one_eq_toMatrixAlgEquiv_basis [Fact (q ≠ 0)] :
    fundamentalRep q hq 1 =
      (LinearMap.toMatrixAlgEquiv (LadderModule.basis q 1 1)).toAlgHom.comp
        (LadderModule.rep q 1 1) := by
  refine UqSl2.hom_ext ?_ ?_ ?_ <;>
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearMap.toMatrixAlgEquiv,
      AlgEquiv.ofLinearEquiv_apply, LadderModule.toMatrix_rep_e (m := 1) hq,
      LadderModule.toMatrix_rep_f (m := 1) hq, LadderModule.toMatrix_rep_k (m := 1)] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ladderMatrixE_apply, ladderMatrixF_apply, ladderMatrixK_apply]

/-- For real $`q > 0` and $`\beta = q^{-1/2}` the fundamental representation is the action on the
positive ladder module $`L_1^+` in the orthonormal basis of its invariant inner product. -/
theorem fundamentalRep_eq_toMatrixAlgEquiv_normalizedBasis {q : ℝ} (hq : 0 < q)
    (hd : q - q⁻¹ ≠ 0) [Fact ((q : ℂ) ≠ 0)] :
    fundamentalRep (q : ℂ) (by exact_mod_cast hd)
        (Units.mk0 (Real.sqrt q : ℂ)⁻¹
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))) =
      (LinearMap.toMatrixAlgEquiv (LadderModule.normalizedBasis hq hd 1)).toAlgHom.comp
        (LadderModule.rep (q : ℂ) 1 1) := by
  refine UqSl2.hom_ext ?_ ?_ ?_ <;>
    simp [LinearMap.toMatrixAlgEquiv, LadderModule.toMatrix_rep_e_normalizedBasis_one,
      LadderModule.toMatrix_rep_f_normalizedBasis_one,
      LadderModule.toMatrix_rep_k_normalizedBasis_one]

/-- The fundamental representation preserves the compact star structure when the basis normalization
satisfies $`\operatorname{conj}(\beta) = q^{-1}(\beta^{-1})`, equivalently $`|\beta|^2 = q^{-1}`. -/
@[simp]
theorem fundamentalRep_star [Fact (IsSelfAdjoint q)]
    (hβ : star (β : ℂ) = q⁻¹ * (β : ℂ)⁻¹) (x : UqSl2 q) :
    fundamentalRep q hq β (star x) = star (fundamentalRep q hq β x) := by
  have hqr : star q = q := (Fact.out : IsSelfAdjoint q).star_eq
  induction x using UqSl2.induction with
  | algebraMap r => simp [← algebraMap_star_comm]
  | generator g =>
    cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hqr, hβ]
  | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]
  | add x y hx hy => simp only [star_add, map_add, hx, hy]

/-- The antipode acts on the fundamental representation by the quantum adjugate:
$`\rho(S x) = [[\rho(x)_{11}, -q^{-1} \rho(x)_{01}], [-q \rho(x)_{10}, \rho(x)_{00}]]`. -/
theorem fundamentalRep_antipode [Fact (q ≠ 0)] (x : UqSl2 q) :
    fundamentalRep q hq β (HopfAlgebra.antipode ℂ x) =
      !![fundamentalRep q hq β x 1 1, -q⁻¹ * fundamentalRep q hq β x 0 1;
        -q * fundamentalRep q hq β x 1 0, fundamentalRep q hq β x 0 0] := by
  have hq0 : q ≠ 0 := Fact.out
  induction x using UqSl2.induction with
  | algebraMap c =>
    rw [TauCeti.HopfAlgebra.antipode_algebraMap, AlgHom.commutes]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
  | generator g => cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mul_comm]
  | mul x y hx hy =>
    rw [_root_.HopfAlgebra.antipode_mul_antidistrib, map_mul, hx, hy, map_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The fundamental representation has the full 2 × 2 matrix algebra as its image. -/
theorem fundamentalRep_surjective (q : ℂ) (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) :
    Function.Surjective (fundamentalRep q hq β) := by
  intro A
  refine ⟨A 0 0 • (e q * f q) + (A 0 1 * ((β⁻¹ : ℂˣ) : ℂ)) • e q +
    (A 1 0 * (β : ℂ)) • f q + A 1 1 • (f q * e q), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [map_add, map_smul, map_mul]


noncomputable section

/-- Coordinates in the ladder basis {lean}`LadderModule.basis q 1 1` intertwine the fundamental
matrix action at β=1. -/
theorem LadderModule.basis_one_equivFun_smul (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (x : UqSl2 q) (v : LadderModule q 1 1),
    (LadderModule.basis q 1 1).equivFun (x • v) =
      fundamentalRep q hq 1 x *ᵥ (LadderModule.basis q 1 1).equivFun v := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro x v
  have hm : LinearMap.toMatrixAlgEquiv (LadderModule.basis q 1 1)
      (LadderModule.rep q 1 1 x) = LinearMap.toMatrix (LadderModule.basis q 1 1)
        (LadderModule.basis q 1 1) (LadderModule.rep q 1 1 x) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [LadderModule.smul_def, fundamentalRep_one_eq_toMatrixAlgEquiv_basis]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [hm]
  simpa only [Module.Basis.equivFun_apply] using
    (LinearMap.toMatrix_mulVec_repr (LadderModule.basis q 1 1)
      (LadderModule.basis q 1 1) (LadderModule.rep q 1 1 x) v).symm

/-- The action on two coordinates pulled back through the fundamental representation at β = 1.
Use this structure as a local instance when working with {forward}`fundamentalLadderEquiv`. -/
abbrev fundamentalColumnModule (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    Module (UqSl2 q) (Fin 2 → ℂ) :=
  Module.compHom (Fin 2 → ℂ) (fundamentalRep q hq 1).toRingHom

/-- The named fundamental coordinate action is multiplication by its representation matrix. -/
@[simp] theorem fundamentalColumnModule_smul (q : ℂ) (hq : q - q⁻¹ ≠ 0)
    (x : UqSl2 q) (w : Fin 2 → ℂ) :
    letI := fundamentalColumnModule q hq
    x • w = fundamentalRep q hq 1 x *ᵥ w := rfl

/-- The {lean}`UqSl2 q`-linear equivalence from {lean}`LadderModule q 1 1` to {lean}`Fin 2 → ℂ`,
with the action through {lean}`fundamentalRep q hq 1`, given by coordinates in
{lean}`LadderModule.basis q 1 1`. -/
def fundamentalLadderEquiv (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    letI := fundamentalColumnModule q hq
    LadderModule q 1 1 ≃ₗ[UqSl2 q] (Fin 2 → ℂ) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  letI := fundamentalColumnModule q hq
  exact { (LadderModule.basis q 1 1).equivFun.toAddEquiv with
    map_smul' := by
      intro x v
      rw [fundamentalColumnModule_smul]
      exact LadderModule.basis_one_equivFun_smul q hq x v }

/-- The action equivalence uses coordinates in the ladder basis {lean}`LadderModule.basis q 1 1`. -/
@[simp] theorem fundamentalLadderEquiv_apply (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (v : LadderModule q 1 1),
    letI := fundamentalColumnModule q hq
    fundamentalLadderEquiv q hq v = (LadderModule.basis q 1 1).equivFun v := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro v
  rfl

/-- The inverse action equivalence reconstructs a vector from its coordinates in the ladder basis
{lean}`LadderModule.basis q 1 1`. -/
@[simp] theorem fundamentalLadderEquiv_symm_apply (q : ℂ) (hq : q - q⁻¹ ≠ 0) :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (w : Fin 2 → ℂ),
    letI := fundamentalColumnModule q hq
    (fundamentalLadderEquiv q hq).symm w = (LadderModule.basis q 1 1).equivFun.symm w := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro w
  rfl

end

end TauCeti.UqSl2
