/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.NumberTheory.ModularForms.BinaryForms
import scripts.DocRoles

set_option doc.verso true

/-!
# The polynomial coefficient modules $`V_k` of modular symbols

For a commutative ring $`R` and $`k : \mathbb{N}`, let $`V_k(R)` be the $`R`-module of homogeneous
polynomials of degree $`k` in $`X` $`=` {name}`MvPolynomial.X` $`0` and $`Y` $`=`
{name}`MvPolynomial.X` $`1`, modelled as {name}`MvPolynomial.homogeneousSubmodule` applied to
{lean}`Fin 2`, $`R` and $`k`. An integral matrix {forward_lean}`γ = !![a, b; c, d]` acts on it on
the right by $`(P \mid \gamma)(X, Y) = P(dX - cY, -bX + aY) = P((X, Y) \cdot \gamma^*)`, where
$`\gamma^* = \operatorname{adj}(\gamma)` is the adjugate. Since
$`(\gamma \delta)^* = \delta^* \gamma^*`, this is a right action,
$`P \mid (\gamma \delta) = (P \mid \gamma) \mid \delta`. The adjugate keeps the entries integral, so
the action is defined on all integral matrices, not only on $`\operatorname{GL}(2, \mathbb{Q})`; on
the monoid of integral matrices of nonzero determinant it is the coefficient action of the Hecke
operators on modular symbols of weight $`k + 2`, and on $`\operatorname{SL}(2, \mathbb{Z})` the
adjugate is the inverse. Restricted to a subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` it
gives the left representation $`\rho(\gamma) P = P \mid \gamma^{-1}`, the coefficient module of the
$`V_k(R)`-valued modular symbols $`\operatorname{Symb}_\Gamma(V_k(R))` and of the cohomology
$`H^1(\Gamma, V_k(R))` of the Eichler–Shimura isomorphism.

The action is the binary-form action {name}`TauCeti.binaryFormRep`,
$`(P \mid M)(X, Y) = P(aX + bY, cX + dY)`, evaluated at the transposed adjugate
$`\operatorname{adj}(\gamma)^T`, equivalently the adjugate action
{name}`TauCeti.binaryFormAdjugateRep` composed with transposition. It is not
{forward_lean (ns := TauCeti.ModularSymbol)}`binaryFormRep` itself: for
{forward_lean}`T = !![1, 1; 0, 1]` the action here fixes $`X` and sends $`Y` to $`Y - X`, whereas
{forward_lean (ns := TauCeti.ModularSymbol)}`binaryFormRep` sends $`X` to $`X + Y`.

On linear forms the action is the adjugate acting on coefficient vectors. In terms of the forms
$`(xY - yX)^k` of {name}`TauCeti.linearFormPow`, $`(xY - yX)^k \mid \gamma = (x'Y - y'X)^k` with
$`(x', y') = \gamma^T (x, y)`; for $`(x, y) = (1, -z)` this is the transformation rule of the
polynomial $`(zX + Y)^k` that appears in the period symbol of a cusp form.

## Main definitions

* {forward}`TauCeti.ModularSymbol.vkSlashRep` applied to $`R` and $`k`: the right action
  $`P \mapsto P \mid \gamma` of integral matrices on $`V_k(R)`, as a representation of the opposite
  matrix monoid.
* {forward}`TauCeti.ModularSymbol.vkRep` applied to $`R`, $`\Gamma` and $`k`: the left
  representation $`\gamma \mapsto (P \mapsto P \mid \gamma^{-1})` of a subgroup
  $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` on $`V_k(R)`.

## Main results

* {forward}`TauCeti.ModularSymbol.coe_vkSlashRep_apply`: $`P \mid \gamma` substitutes
  $`X \mapsto dX - cY` and $`Y \mapsto -bX + aY`.
* {forward}`TauCeti.ModularSymbol.eval_vkSlashRep_apply`:
  $`(P \mid \gamma)(x) = P(x \cdot \operatorname{adj}(\gamma))`.
* {forward}`TauCeti.ModularSymbol.vkSlashRep_op_mul_apply`:
  $`P \mid (\gamma \delta) = (P \mid \gamma) \mid \delta`.
* {forward}`TauCeti.ModularSymbol.vkSlashRep_op_eq_binaryFormRep` and
  {forward}`TauCeti.ModularSymbol.vkSlashRep_op_eq_binaryFormAdjugateRep`: the dictionary with the
  binary-form actions.
* {forward}`TauCeti.ModularSymbol.vkSlashRep_op_scalar`: the scalar matrix $`c \cdot 1` acts by
  $`c^k`.
* {forward}`TauCeti.ModularSymbol.vkSlashRep_op_neg`: $`-\gamma` acts by $`(-1)^k` times the action
  of $`\gamma`.
* {forward}`TauCeti.ModularSymbol.vkSlashRep_diagonal_binaryFormMonomialBasis`:
  $`\operatorname{diag}(a, d)` multiplies $`X^j Y^{k-j}` by $`d^j a^{k-j}`.
* {forward}`TauCeti.ModularSymbol.vkSlashRep_linearFormPow`: the action on powers of linear forms.
* {forward}`TauCeti.ModularSymbol.coe_vkRep_apply` and
  {forward}`TauCeti.ModularSymbol.vkRep_apply_eq_binaryFormRep`: on
  $`\operatorname{SL}(2, \mathbb{Z})`, $`\rho(\gamma) P = P(aX + cY, bX + dY)`.
* {forward}`TauCeti.ModularSymbol.vkRep_eq_neg_one_pow_smul_of_coe_eq_neg_one`: $`-1` acts on
  $`V_k(R)` by $`(-1)^k`.
* {forward}`TauCeti.ModularSymbol.isTrivial_vkRep_zero`: the representation
  {forward}`TauCeti.ModularSymbol.vkRep` applied to $`R`, $`\Gamma` and $`0` is trivial.

## References

* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §§2.1 and 3.4.
* G. Wiese, _Computational arithmetic of modular forms_, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  §1.2 (the modules $`V_n(R)`).
-/

public section

open Matrix MulOpposite MvPolynomial
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

/-! ### The right action of integral matrices -/

section Slash

variable (R : Type*) [CommRing R] (k : ℕ)

/-- *The coefficient module $`V_k(R)` with its right action* $`P \mapsto P \mid \gamma` of integral
$`2 \times 2` matrices, $`(P \mid \gamma)(X, Y) = P(dX - cY, -bX + aY)` for
{forward_lean}`γ = !![a, b; c, d]`, as a representation of the opposite matrix monoid on the
homogeneous polynomials of degree {lean}`k` in $`X` $`=` {name}`MvPolynomial.X` $`0`, $`Y` $`=`
{name}`MvPolynomial.X` $`1`. It is the adjugate action {name}`TauCeti.binaryFormAdjugateRep`
composed with transposition. -/
noncomputable def vkSlashRep :
    Representation R (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (homogeneousSubmodule (Fin 2) R k) :=
  (binaryFormAdjugateRep R k).comp (transposeRingEquiv (Fin 2) ℤ).symm.toMonoidHom

variable {R k}

/-- The action of $`\gamma` on $`V_k(R)` is the adjugate binary-form action of $`\gamma^T`. -/
theorem vkSlashRep_op_eq_binaryFormAdjugateRep (M : Matrix (Fin 2) (Fin 2) ℤ) :
    vkSlashRep R k (op M) = binaryFormAdjugateRep R k Mᵀ :=
  (rfl)

/-- The action of $`\gamma` on $`V_k(R)` is the binary-form action $`P \mapsto P(aX + bY, cX + dY)`
of the transposed adjugate
$`\operatorname{adj}(\gamma)^T = \begin{pmatrix} d & -c \\ -b & a \end{pmatrix}`. -/
theorem vkSlashRep_op_eq_binaryFormRep (M : Matrix (Fin 2) (Fin 2) ℤ) :
    vkSlashRep R k (op M) = binaryFormRep R k (op (adjugate M)ᵀ) := by
  rw [vkSlashRep_op_eq_binaryFormAdjugateRep, adjugate_transpose]
  exact LinearMap.ext fun P ↦ binaryFormAdjugateRep_apply _ P

/-- $`P \mid \gamma` substitutes for the variables the images of the standard vectors under
$`\operatorname{adj}(\gamma)`: $`X \mapsto dX - cY` and $`Y \mapsto -bX + aY`, that is
$`(P \mid \gamma)(X, Y) = P((X, Y) \cdot \operatorname{adj}(\gamma))`. -/
@[simp]
theorem coe_vkSlashRep_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (P : homogeneousSubmodule (Fin 2) R k) :
    (vkSlashRep R k (op M) P : MvPolynomial (Fin 2) R) =
      polynomialAction ((adjugate M).map (Int.cast : ℤ → R)) P := by
  rw [vkSlashRep_op_eq_binaryFormRep, coe_binaryFormRep_apply,
    polynomialAction_eq_linearSubst_transpose, transpose_map]

/-- The explicit form of the action:
$`\left(P \mid \begin{pmatrix} a & b \\ c & d \end{pmatrix}\right)(X, Y) = P(dX - cY, -bX + aY)`. -/
theorem coe_vkSlashRep_of_apply (a b c d : ℤ) (P : homogeneousSubmodule (Fin 2) R k) :
    (vkSlashRep R k (op !![a, b; c, d]) P : MvPolynomial (Fin 2) R) =
      aeval ![C (d : R) * X 0 - C (c : R) * X 1, C (a : R) * X 1 - C (b : R) * X 0]
        (P : MvPolynomial (Fin 2) R) := by
  rw [coe_vkSlashRep_apply, polynomialAction_eq_linearSubst_transpose, linearSubst_eq_aeval]
  refine congrArg (fun f ↦ aeval f (P : MvPolynomial (Fin 2) R)) (funext fun i ↦ ?_)
  fin_cases i <;> simp [adjugate_fin_two, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- The value of $`P \mid \gamma` at {lean}`x` is the value of {lean}`P` at the row vector
$`x \cdot \operatorname{adj}(\gamma)`. -/
theorem eval_vkSlashRep_apply (M : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R k) (x : Fin 2 → R) :
    eval x (vkSlashRep R k (op M) P : MvPolynomial (Fin 2) R) =
      eval (x ᵥ* (adjugate M).map (Int.cast : ℤ → R)) (P : MvPolynomial (Fin 2) R) := by
  rw [coe_vkSlashRep_apply, eval_polynomialAction, mulVec_transpose]

/-- The action is on the right: $`P \mid (\gamma \delta) = (P \mid \gamma) \mid \delta`. -/
theorem vkSlashRep_op_mul_apply (M N : Matrix (Fin 2) (Fin 2) ℤ)
    (P : homogeneousSubmodule (Fin 2) R k) :
    vkSlashRep R k (op (M * N)) P = vkSlashRep R k (op N) (vkSlashRep R k (op M) P) := by
  rw [op_mul, map_mul, mul_apply_eq_comp]

/-- The transposed adjugate of $`\operatorname{diag}(a, d)` is $`\operatorname{diag}(d, a)`. -/
private theorem transpose_adjugate_diagonal (a d : ℤ) :
    (adjugate !![a, 0; 0, d])ᵀ = !![d, 0; 0, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two_of]

/-- An integer scalar matrix $`c \cdot 1` acts on $`V_k(R)` by $`c^k`, its adjugate being
$`c \cdot 1`. -/
@[simp]
theorem vkSlashRep_op_scalar (c : ℤ) :
    vkSlashRep R k (op !![c, 0; 0, c]) =
      (c : R) ^ k • (1 : Module.End R (homogeneousSubmodule (Fin 2) R k)) := by
  rw [vkSlashRep_op_eq_binaryFormRep, transpose_adjugate_diagonal, binaryFormRep_op_scalar]

/-- Negating the matrix multiplies the action on $`V_k(R)` by $`(-1)^k`. -/
theorem vkSlashRep_op_neg (M : Matrix (Fin 2) (Fin 2) ℤ) :
    vkSlashRep R k (op (-M)) = (-1 : R) ^ k • vkSlashRep R k (op M) := by
  have h : (adjugate (-M))ᵀ = -(adjugate M)ᵀ := by
    rw [← neg_one_smul ℤ M, adjugate_smul, Fintype.card_fin, transpose_smul]
    simp
  rw [vkSlashRep_op_eq_binaryFormRep, h, binaryFormRep_op_neg, vkSlashRep_op_eq_binaryFormRep]

/-- The diagonal matrix $`\operatorname{diag}(a, d)` multiplies the monomial $`X^j Y^{k-j}` by
$`d^j a^{k-j}`: its adjugate is $`\operatorname{diag}(d, a)`. -/
theorem vkSlashRep_diagonal_binaryFormMonomialBasis (a d : ℤ) (j : Fin (k + 1)) :
    vkSlashRep R k (op !![a, 0; 0, d]) (binaryFormMonomialBasis R k j) =
      ((d : R) ^ (j : ℕ) * (a : R) ^ (k - j)) • binaryFormMonomialBasis R k j := by
  rw [vkSlashRep_op_eq_binaryFormRep, transpose_adjugate_diagonal]
  exact binaryFormRep_diagonal_binaryFormMonomialBasis (R := R) d a j

/-- *The action on powers of linear forms.* $`(xY - yX)^k \mid \gamma = (x'Y - y'X)^k`, where
$`(x', y') = \gamma^T (x, y)`. For $`(x, y) = (1, -z)` and {forward_lean}`γ = !![a, b; c, d]` this
reads $`(zX + Y)^k \mid \gamma = ((dz - b)X + (a - cz)Y)^k`. -/
theorem vkSlashRep_linearFormPow (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → R) :
    vkSlashRep R k (op M) (linearFormPow R k (v 0) (v 1)) =
      linearFormPow R k ((Mᵀ.map (Int.cast : ℤ → R) *ᵥ v) 0)
        ((Mᵀ.map (Int.cast : ℤ → R) *ᵥ v) 1) := by
  rw [vkSlashRep_op_eq_binaryFormAdjugateRep, binaryFormAdjugateRep_apply,
    binaryFormRep_adjugate_linearFormPow]

/-- Changing the coefficients along a ring homomorphism commutes with the action. -/
theorem mapHomogeneousSubmodule_vkSlashRep {S : Type*} [CommRing S] (f : S →+* R)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : homogeneousSubmodule (Fin 2) S k) :
    mapHomogeneousSubmodule f k (vkSlashRep S k (op M) P) =
      vkSlashRep R k (op M) (mapHomogeneousSubmodule f k P) := by
  simp only [vkSlashRep_op_eq_binaryFormRep, mapHomogeneousSubmodule_binaryFormRep]

/-- Every integral matrix acts trivially on the constants $`V_0(R) = R`
({name}`TauCeti.binaryFormRep_zero`). -/
@[simp]
theorem vkSlashRep_zero (M : (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ) :
    vkSlashRep R 0 M = 1 := by
  rw [← op_unop M, vkSlashRep_op_eq_binaryFormRep, binaryFormRep_zero]

end Slash

/-! ### The left representation of a subgroup of $`\operatorname{SL}(2, \mathbb{Z})` -/

section Rep

variable (R : Type*) [CommRing R] (Γ : Subgroup SL(2, ℤ)) (k : ℕ)

/-- *The left representation of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` on $`V_k(R)`*,
$`\rho(\gamma) P = P \mid \gamma^{-1}`, recording the right action
{name}`TauCeti.ModularSymbol.vkSlashRep` restricted to {lean}`Γ`. On
$`\operatorname{SL}(2, \mathbb{Z})` it is $`\rho(\gamma) P = P(aX + cY, bX + dY)`
({forward}`TauCeti.ModularSymbol.vkRep_apply_eq_binaryFormRep`). -/
noncomputable def vkRep : Representation R Γ (homogeneousSubmodule (Fin 2) R k) :=
  (vkSlashRep R k).comp
    { toFun := fun γ ↦ op ((((γ⁻¹ : Γ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      map_one' := by simp
      map_mul' := fun γ δ ↦ by simp }

variable {R Γ k}

/-- $`\rho(\gamma)` is the right action of $`\gamma^{-1}`. -/
theorem vkRep_apply (γ : Γ) :
    vkRep R Γ k γ = vkSlashRep R k (op ((((γ⁻¹ : Γ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) :=
  (rfl)

/-- On $`\operatorname{SL}(2, \mathbb{Z})` the left representation is the binary-form action of the
transpose, $`\rho(\gamma) P = P(aX + cY, bX + dY)` for {forward_lean}`γ = !![a, b; c, d]`. -/
theorem vkRep_apply_eq_binaryFormRep (γ : Γ) :
    vkRep R Γ k γ = binaryFormRep R k (op ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ) := by
  rw [vkRep_apply, vkSlashRep_op_eq_binaryFormRep]
  simp [adjugate_adjugate]

/-- $`\rho(\gamma) P` substitutes for the variables the images of the standard vectors under
{lean}`γ`: $`X \mapsto aX + cY` and $`Y \mapsto bX + dY` for {forward_lean}`γ = !![a, b; c, d]`. -/
@[simp]
theorem coe_vkRep_apply (γ : Γ) (P : homogeneousSubmodule (Fin 2) R k) :
    (vkRep R Γ k γ P : MvPolynomial (Fin 2) R) =
      polynomialAction (((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → R)) P := by
  rw [vkRep_apply_eq_binaryFormRep, coe_binaryFormRep_apply,
    polynomialAction_eq_linearSubst_transpose, transpose_map]

/-- The left representation of $`\Gamma' \le \Gamma` is the restriction of that of {lean}`Γ`. -/
theorem vkRep_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    (vkRep R Γ k).comp (Subgroup.inclusion h) = vkRep R Γ' k :=
  (rfl)

/-- An element of {lean}`Γ` that is $`-1` in $`\operatorname{SL}(2, \mathbb{Z})` acts on $`V_k(R)`
by $`(-1)^k`. -/
theorem vkRep_eq_neg_one_pow_smul_of_coe_eq_neg_one {γ : Γ} (hγ : (γ : SL(2, ℤ)) = -1) :
    vkRep R Γ k γ = (-1 : R) ^ k • (1 : Module.End R (homogeneousSubmodule (Fin 2) R k)) := by
  simpa [vkRep_apply, hγ] using vkSlashRep_op_neg (R := R) (k := k) 1

/-- The constants $`V_0(R) = R` carry the trivial representation. -/
instance isTrivial_vkRep_zero : (vkRep R Γ 0).IsTrivial where
  out γ := by rw [vkRep_apply, vkSlashRep_zero, Module.End.one_eq_id]

end Rep

end TauCeti.ModularSymbol
