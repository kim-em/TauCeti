/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.NumberTheory.Modular.SpecialLinearPresentation
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Homomorphisms out of $`\operatorname{SL}(2, \mathbb{Z})` in the coordinates $`S`, $`T`

Write $`S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` and
$`T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}`. A monoid homomorphism $`\rho` out of
$`\operatorname{SL}(2, \mathbb{Z})` is determined by the pair $`A = \rho S`, $`B = \rho T`, and a
pair $`(A, B)` in a monoid $`M` arises in this way exactly when

$`A^4 = 1` and $`(A B)^3 = A^2`.

These are the relations $`S^4 = 1` and $`S^2 = R^3` of the amalgam presentation
{name}`TauCeti.ModularGroup.slPresentation`, rewritten in terms of $`T = S^{-1} R`. The two
equations already force $`A` and $`B` to be invertible, so no invertibility witness is needed, and
the target may be any monoid: a group, the endomorphisms $`\operatorname{End}_k(V)` of a module (so
that the homomorphism is a {name}`Representation` of $`\operatorname{SL}(2, \mathbb{Z})` on
$`V` over $`k`), or a matrix ring. The order of the
product matters: the relation is about $`A B`, the image of $`R = S T`, not $`B A`.

A word in $`S^{\pm1}`, $`T^{\pm1}`, encoded as an element of {lean}`FreeGroup (Fin 2)` with
$`0 \mapsto S` and $`1 \mapsto T`, is sent by $`\rho` to the same word evaluated in $`A^{\pm1}`,
$`B^{\pm1}`, in the same order; every element of $`\operatorname{SL}(2, \mathbb{Z})` is such a word
({name}`TauCeti.ModularGroup.freeGroupLift_S_T_surjective`). Uniqueness uses
{name}`TauCeti.ModularGroup.monoidHom_ext`: homomorphisms agreeing on $`S` and $`T` are equal. Both
generation facts live in {module}`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup`.

Projective data are corrected by scalars: if $`A^4 = a \cdot 1` and $`(A B)^3 = b \cdot A^2` for
scalars $`a`, $`b` of a commutative monoid $`k` acting on $`M`, then any $`\lambda`, $`\mu` with
$`\lambda^4 a = 1` and $`\lambda \mu^3 b = 1` make $`(\lambda \cdot A, \mu \cdot B)` satisfy the
exact relations. The central element $`-1 = S^2` is then sent to $`\lambda^2 \cdot A^2`, so
different choices of $`\lambda` can change the sign by which $`-1` acts.

## Main declarations

* {forward}`TauCeti.ModularGroup.slLiftST`: the homomorphism from
  $`\operatorname{SL}(2, \mathbb{Z})` to $`M` with $`S \mapsto A` and $`T \mapsto B`, for $`A^4 = 1`
  and $`(A B)^3 = A^2` in a monoid $`M`.
* {forward}`TauCeti.ModularGroup.monoidHomEquiv`: homomorphisms from
  $`\operatorname{SL}(2, \mathbb{Z})` to $`M` correspond to pairs $`(A, B)` satisfying these two
  relations.
* {forward}`TauCeti.ModularGroup.slLiftST_freeGroupLift`: evaluation of words in $`S^{\pm1}`,
  $`T^{\pm1}`.
* {forward}`TauCeti.ModularGroup.slLiftSMul`: the homomorphism attached to scalar corrections
  $`(\lambda \cdot A, \mu \cdot B)` of a projective pair.

## References

* K. Conrad, _SL₂(ℤ)_, expository notes, Theorem 1.1 and Appendix C, for the generators $`S`, $`T`
  and the relations $`S^4 = 1`, $`S^2 = (S T)^3`.
-/

public section

open scoped MatrixGroups
open ModularGroup

namespace TauCeti.ModularGroup

section Monoid

variable {M : Type*} [Monoid M]

/-- The image of {name}`S` under a homomorphism out of $`\operatorname{SL}(2, \mathbb{Z})` has order
dividing $`4`. -/
theorem map_S_pow_four (f : SL(2, ℤ) →* M) : f S ^ 4 = 1 := by
  rw [← map_pow, S_pow_four, map_one]

/-- The images $`A = f(S)` and $`B = f(T)` of the generators under a homomorphism out of
$`\operatorname{SL}(2, \mathbb{Z})` satisfy $`(A B)^3 = A^2`: both sides are the image of $`-1`. -/
theorem map_S_mul_map_T_pow_three (f : SL(2, ℤ) →* M) : (f S * f T) ^ 3 = f S ^ 2 := by
  rw [← map_mul, ← R_def, ← map_pow, ← map_pow, R_pow_three, S_sq]

variable {a b : M}

variable (a b) in
/-- *Generator certificate for $`\operatorname{SL}(2, \mathbb{Z})` in the coordinates {name}`S`,
{name}`T`.* Elements {lean}`a`, {lean}`b` of a monoid with $`a^4 = 1` and $`(a b)^3 = a^2` define
the homomorphism {lean}`SL(2, ℤ) →* M` sending {name}`S` to {lean}`a` and {name}`T` to {lean}`b`
({forward}`slLiftST_S`, {forward}`slLiftST_T`); it is unique by {name}`monoidHom_ext`. For $`M` the
endomorphisms {name}`Module.End` of a $`k`-module $`V` this is a representation of
$`\operatorname{SL}(2, \mathbb{Z})` on $`V`. -/
noncomputable def slLiftST (h4 : a ^ 4 = 1) (h3 : (a * b) ^ 3 = a ^ 2) : SL(2, ℤ) →* M :=
  (Units.coeHom M).comp <|
    slLift (Units.ofPowEqOne a 4 h4 four_ne_zero)
      ((isUnit_pow_iff three_ne_zero).mp <| h3 ▸ (IsUnit.of_pow_eq_one h4 four_ne_zero).pow 2).unit
      (Units.pow_ofPowEqOne h4 four_ne_zero) (Units.ext <| by simp [h3])

variable (h4 : a ^ 4 = 1) (h3 : (a * b) ^ 3 = a ^ 2)

/-- The homomorphism {lean}`slLiftST a b h4 h3` sends {name}`S` to {lean}`a`. -/
@[simp]
theorem slLiftST_S : slLiftST a b h4 h3 S = a := by
  simp [slLiftST]

/-- The homomorphism {lean}`slLiftST a b h4 h3` sends $`R = S T` to {lean}`a * b`. -/
@[simp]
theorem slLiftST_R : slLiftST a b h4 h3 R = a * b := by
  simp [slLiftST]

/-- The homomorphism {lean}`slLiftST a b h4 h3` sends {name}`T` to {lean}`b`. -/
@[simp]
theorem slLiftST_T : slLiftST a b h4 h3 T = b :=
  (IsUnit.of_pow_eq_one h4 four_ne_zero).mul_left_cancel <| by
    simpa [R_def] using slLiftST_R h4 h3

/-- The homomorphism {lean}`slLiftST a b h4 h3` sends the central element $`-1 = S^2` to $`a^2`. -/
@[simp]
theorem slLiftST_neg_one : slLiftST a b h4 h3 (-1) = a ^ 2 := by
  rw [← S_sq, map_pow, slLiftST_S]

/-- *Existence and uniqueness for a generator certificate.* If $`a^4 = 1` and $`(a b)^3 = a^2`,
there is exactly one homomorphism {lean}`SL(2, ℤ) →* M` sending {name}`S` to {lean}`a` and {name}`T`
to {lean}`b`. -/
theorem existsUnique_monoidHom_S_T (h4 : a ^ 4 = 1) (h3 : (a * b) ^ 3 = a ^ 2) :
    ∃! f : SL(2, ℤ) →* M, f S = a ∧ f T = b :=
  ⟨slLiftST a b h4 h3, ⟨slLiftST_S h4 h3, slLiftST_T h4 h3⟩, fun _ hf ↦
    monoidHom_ext (by rw [hf.1, slLiftST_S]) (by rw [hf.2, slLiftST_T])⟩

/-- {name}`slLiftST` is natural in the target: composing with a monoid homomorphism
{lean}`φ : M →* N` gives the homomorphism attached to {lean}`(φ a, φ b)`. In particular a
certificate with entries in a ring $`K` is carried to one with entries in any ring receiving $`K`,
and a matrix certificate in a basis is carried to the corresponding linear maps. -/
theorem comp_slLiftST {N : Type*} [Monoid N] (φ : M →* N) :
    φ.comp (slLiftST a b h4 h3) =
      slLiftST (φ a) (φ b) (by rw [← map_pow, h4, map_one])
        (by rw [← map_mul, ← map_pow, ← map_pow, h3]) :=
  monoidHom_ext (by simp) (by simp)

end Monoid

section Equiv

variable {M : Type*} [Monoid M]

/-- *Homomorphisms out of $`\operatorname{SL}(2, \mathbb{Z})` are generator certificates.* A
homomorphism $`f` from $`\operatorname{SL}(2, \mathbb{Z})` to $`M` corresponds to the pair
$`(f(S), f(T))`, and the pairs that arise are exactly those $`(A, B)` with $`A^4 = 1` and
$`(A B)^3 = A^2`. -/
noncomputable def monoidHomEquiv :
    (SL(2, ℤ) →* M) ≃ {p : M × M // p.1 ^ 4 = 1 ∧ (p.1 * p.2) ^ 3 = p.1 ^ 2} where
  toFun f := ⟨(f S, f T), map_S_pow_four f, map_S_mul_map_T_pow_three f⟩
  invFun p := slLiftST p.val.1 p.val.2 p.property.1 p.property.2
  left_inv f := monoidHom_ext (by simp) (by simp)
  right_inv p := by ext <;> simp

/-- The pair attached to {lean}`f` by {name}`monoidHomEquiv` is {lean}`(f S, f T)`. -/
@[simp]
theorem monoidHomEquiv_apply_coe (f : SL(2, ℤ) →* M) :
    (monoidHomEquiv f : M × M) = (f S, f T) :=
  (rfl)

/-- The homomorphism attached to a pair by {lean}`(monoidHomEquiv (M := M)).symm` is
{name}`slLiftST`. -/
@[simp]
theorem monoidHomEquiv_symm_apply (p : {p : M × M // p.1 ^ 4 = 1 ∧ (p.1 * p.2) ^ 3 = p.1 ^ 2}) :
    monoidHomEquiv.symm p = slLiftST p.val.1 p.val.2 p.property.1 p.property.2 :=
  (rfl)

end Equiv

section Words

variable {M : Type*} [Monoid M]

/-- *Exact word evaluation.* Let {lean}`u`, {lean}`v` be units of a monoid with $`u^4 = 1` and
$`(u v)^3 = u^2`. A word in $`S^{\pm1}`, $`T^{\pm1}` is sent by {lean}`slLiftST u v` to the same
word evaluated in $`u^{\pm1}`, $`v^{\pm1}`, with the factors in the same order. -/
theorem slLiftST_freeGroupLift (u v : Mˣ) (h4 : (u : M) ^ 4 = 1)
    (h3 : ((u : M) * v) ^ 3 = (u : M) ^ 2) (w : FreeGroup (Fin 2)) :
    slLiftST (u : M) v h4 h3 (FreeGroup.lift ![S, T] w) = (FreeGroup.lift ![u, v] w : Mˣ) := by
  have : (slLiftST (u : M) v h4 h3).toHomUnits.comp (FreeGroup.lift ![S, T]) =
      FreeGroup.lift ![u, v] :=
    FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> ext <;> simp
  rw [← this, MonoidHom.comp_apply, MonoidHom.coe_toHomUnits]

end Words

section ScalarLift

variable {k M : Type*} [CommMonoid k] [Monoid M] [MulAction k M] [IsScalarTower k M M]
  [SMulCommClass k M M] {A B : M} {a b : k} (lam mu : k)

/-- *Scalar lift of a projective generator pair.* If $`A^4 = a \cdot 1` and
$`(A B)^3 = b \cdot A^2`, and the scalars $`\lambda`, $`\mu` satisfy $`\lambda^4 a = 1` and
$`\lambda \mu^3 b = 1`, then $`(\lambda \cdot A, \mu \cdot B)` is a generator certificate; this is
the homomorphism {lean}`SL(2, ℤ) →* M` sending {name}`S` to $`\lambda \cdot A` and {name}`T` to
$`\mu \cdot B`. The choice of $`\lambda`, $`\mu` is part of the data: it can change the image
$`\lambda^2 \cdot A^2` of $`-1`. -/
noncomputable def slLiftSMul (h4 : A ^ 4 = a • 1) (h3 : (A * B) ^ 3 = b • A ^ 2)
    (hc4 : lam ^ 4 * a = 1) (hc3 : lam * mu ^ 3 * b = 1) : SL(2, ℤ) →* M :=
  slLiftST (lam • A) (mu • B) (smul_pow_eq_one h4 hc4) <|
    smul_mul_smul_pow_eq_smul_pow h3 <| by
      rw [← mul_one (lam ^ 2), ← hc3]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_left_comm]

variable (h4 : A ^ 4 = a • 1) (h3 : (A * B) ^ 3 = b • A ^ 2) (hc4 : lam ^ 4 * a = 1)
  (hc3 : lam * mu ^ 3 * b = 1)

/-- The scalar lift {name}`slLiftSMul` sends {name}`S` to $`\lambda \cdot A`. -/
@[simp]
theorem slLiftSMul_S : slLiftSMul lam mu h4 h3 hc4 hc3 S = lam • A :=
  slLiftST_S ..

/-- The scalar lift {name}`slLiftSMul` sends {name}`T` to $`\mu \cdot B`. -/
@[simp]
theorem slLiftSMul_T : slLiftSMul lam mu h4 h3 hc4 hc3 T = mu • B :=
  slLiftST_T ..

/-- The scalar lift {name}`slLiftSMul` sends the central element $`-1` to $`\lambda^2 \cdot A^2`. -/
@[simp]
theorem slLiftSMul_neg_one : slLiftSMul lam mu h4 h3 hc4 hc3 (-1) = lam ^ 2 • A ^ 2 := by
  rw [slLiftSMul, slLiftST_neg_one, smul_pow]

end ScalarLift

end TauCeti.ModularGroup
