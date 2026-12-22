/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.DualNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# Products, nilpotency and ring homomorphisms out of trivial square-zero extensions

When the left and right actions of $`R` on $`M` agree, the $`M`-component of a product in
{forward_lean}`TrivSqZeroExt R M` is $`x_1 \cdot y_2 + y_1 \cdot x_2`, writing $`x = (x_1, x_2)` and
$`y = (y_1, y_2)` ({forward}`TrivSqZeroExt.snd_mul_of_isCentralScalar`).

Every element {forward_lean}`y : TrivSqZeroExt R M` differs from {name}`TrivSqZeroExt.inl` of the
first component {name}`TrivSqZeroExt.fst` of $`y` by {name}`TrivSqZeroExt.inr` of the second
component {name}`TrivSqZeroExt.snd` of $`y`, which is nilpotent by Mathlib's
{name}`TrivSqZeroExt.isNilpotent_inr` ({module}`TauCeti.Algebra.TrivSqZeroExt.Basic`:
{forward}`TrivSqZeroExt.isNilpotent_sub_inl_fst`).

For a finite type $`\iota`, a ring homomorphism $`\varphi` from $`B` to $`C` of commutative rings
and elements $`L(j)` of $`C` with pairwise products zero, for instance elements of the kernel of a
surjection with square-zero kernel, sending $`(b, v)` to
$`\varphi(b) + \sum_j \varphi(v(j)) \cdot L(j)` is a ring homomorphism from the trivial square-zero
extension $`B \oplus B^{\iota}` to $`C`.

For an ideal $`I` of $`R`, the ideal $`I \oplus M` of {forward_lean}`TrivSqZeroExt R M` is generated
by the ideal $`M` ({name}`TrivSqZeroExt.kerIdeal` $`R` $`M`) and the image of $`I`
({forward}`Ideal.kerIdeal_sup_map_inlHom`).

## Main definitions

* {forward}`TrivSqZeroExt.liftOfMulEqZero`: the ring homomorphism from $`B \oplus B^{\iota}` to $`C`
  extending $`\varphi` and sending the $`j`-th basis vector to $`L(j)`.

## Main results

* {forward}`TrivSqZeroExt.snd_mul_of_isCentralScalar`: the $`M`-component of a product when the two
  actions of $`R` on $`M` agree.
* {forward}`TrivSqZeroExt.fstHom_comp_inlAlgHom`: {name}`TrivSqZeroExt.fstHom` composed with
  {name}`TrivSqZeroExt.inlAlgHom` is {name}`AlgHom.id`.
* {forward}`TrivSqZeroExt.isNilpotent_sub_inl_fst`: $`y` minus
  {name (full := TrivSqZeroExt.inl)}`inl` of its first component {name}`TrivSqZeroExt.fst` is
  nilpotent.
* {forward}`Ideal.kerIdeal_sup_map_inlHom`:
  $`M \sqcup \operatorname{map}(\operatorname{inlHom}, I) = I \oplus M`.
* {forward}`TrivSqZeroExt.liftOfMulEqZero_apply`: the value of the lift at $`(b, v)` is
  $`\varphi(b) + \sum_j \varphi(v(j)) \cdot L(j)`.
* {forward}`TrivSqZeroExt.liftOfMulEqZero_comp_inlHom` and
  {forward}`TrivSqZeroExt.liftOfMulEqZero_inr_single`: the lift extends $`\varphi` and sends the
  basis vectors to the $`L(j)`.
-/

public section

namespace TrivSqZeroExt

/-- When the left and right actions of {lean}`R` on {lean}`M` agree, the {lean}`M`-component of a
product in {lean}`TrivSqZeroExt R M` is {lean}`x.fst • y.snd + y.fst • x.snd`. -/
theorem snd_mul_of_isCentralScalar {R M : Type*} [Mul R] [Add M] [SMul R M] [SMul Rᵐᵒᵖ M]
    [IsCentralScalar R M] (x y : TrivSqZeroExt R M) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [snd_mul, op_smul_eq_smul]

/-- Projecting the trivial square-zero extension $`R \oplus M` back to {lean}`R` after embedding
{lean}`R` is the identity algebra homomorphism. -/
@[simp]
theorem fstHom_comp_inlAlgHom (k R M : Type*) [CommSemiring k] [Semiring R] [AddCommMonoid M]
    [Algebra k R] [Module k M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M] :
    (fstHom k R M).comp (inlAlgHom k R M) = AlgHom.id k R := by
  ext
  simp

/-- Every element {lean}`y : TrivSqZeroExt R M` differs from
{lean}`(inl y.fst : TrivSqZeroExt R M)` by a nilpotent element. -/
theorem isNilpotent_sub_inl_fst {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (y : TrivSqZeroExt R M) :
    IsNilpotent (y - inl y.fst) := by
  have hy : y - inl y.fst = inr y.snd := by ext <;> simp
  rw [hy]
  exact isNilpotent_inr y.snd

variable {B C ι : Type*} [CommRing B] [CommRing C] [Fintype ι]

/-- The ring homomorphism from the trivial square-zero extension $`B \oplus B^{\iota}` to {lean}`C`
that extends {lean}`φ : B →+* C` and sends the $`j`-th basis vector of $`B^{\iota}` to $`L(j)`, for
elements $`L(j)` of {lean}`C` whose pairwise products vanish. -/
noncomputable def liftOfMulEqZero (φ : B →+* C) (L : ι → C) (hL : ∀ i j, L i * L j = 0) :
    TrivSqZeroExt B (ι → B) →+* C :=
  letI := φ.toAlgebra
  (liftEquivOfComm ⟨Fintype.linearCombination B L, fun v w ↦ by
    simp only [Fintype.linearCombination_apply, Finset.sum_mul_sum, Algebra.smul_def]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [mul_mul_mul_comm, hL, mul_zero]⟩).toRingHom

/-- The value of {lean}`TrivSqZeroExt.liftOfMulEqZero φ L hL` at $`(b, v)` is
$`\varphi(b) + \sum_j \varphi(v(j)) \cdot L(j)`. -/
theorem liftOfMulEqZero_apply (φ : B →+* C) (L : ι → C) (hL : ∀ i j, L i * L j = 0)
    (e : TrivSqZeroExt B (ι → B)) :
    liftOfMulEqZero φ L hL e = φ e.fst + ∑ j, φ (e.snd j) * L j := by
  let := φ.toAlgebra
  simp [liftOfMulEqZero, lift_def, Fintype.linearCombination_apply, Algebra.smul_def,
    RingHom.algebraMap_toAlgebra]

/-- {lean}`TrivSqZeroExt.liftOfMulEqZero φ L hL` extends {lean}`φ`. -/
@[simp]
theorem liftOfMulEqZero_comp_inlHom (φ : B →+* C) (L : ι → C) (hL : ∀ i j, L i * L j = 0) :
    (liftOfMulEqZero φ L hL).comp (inlHom B (ι → B)) = φ :=
  RingHom.ext fun b ↦ by simp [liftOfMulEqZero_apply]

/-- {lean}`TrivSqZeroExt.liftOfMulEqZero φ L hL` sends the {lean}`j`-th basis vector to {lean}`L j`.
-/
@[simp]
theorem liftOfMulEqZero_inr_single [DecidableEq ι] (φ : B →+* C) (L : ι → C)
    (hL : ∀ i j, L i * L j = 0) (j : ι) :
    liftOfMulEqZero φ L hL (inr (Pi.single j 1)) = L j := by
  simp [liftOfMulEqZero_apply, Pi.single_apply]

end TrivSqZeroExt

namespace Ideal

open TrivSqZeroExt

/-- The ideal $`I \oplus M` of {lean}`TrivSqZeroExt R M` is generated by the ideal {lean}`M`
({lean}`TrivSqZeroExt.kerIdeal R M`) and the image of {lean}`I`. -/
theorem kerIdeal_sup_map_inlHom {R : Type*} [CommSemiring R] (I : Ideal R) (M : Type*)
    [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    kerIdeal R M ⊔ I.map (inlHom R M) = I.comap (fstHom R R M : TrivSqZeroExt R M →+* R) := by
  refine le_antisymm (sup_le (fun x hx ↦ ?_) (map_le_iff_le_comap.2 fun a ha ↦ ?_))
    fun x hx ↦ ?_
  · have h0 : x.fst = 0 := by simpa [kerIdeal] using hx
    simp [h0]
  · simpa using ha
  · rw [← inl_fst_add_inr_snd_eq x, add_comm]
    refine Submodule.add_mem_sup ((mem_kerIdeal_iff_inr R M _).mpr (by rw [snd_inr])) ?_
    exact mem_map_of_mem (inlHom R M) hx

end Ideal
