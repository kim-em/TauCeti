/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.FieldTheory.Finite.SepClosedSubfield
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import TauCeti.FieldTheory.Galois.FixedField
import scripts.DocRoles

set_option doc.verso true

/-!
# The absolute Galois group of a finite field is $`\hat{\mathbb{Z}}`

Let $`k` be a finite field with $`q` elements and $`L` an algebraic extension of $`k` that is
separably closed, for instance an algebraic closure. The arithmetic Frobenius $`x \mapsto x^q` of
$`L` generates $`\operatorname{Gal}(L/k)` topologically: its fixed field is $`k`, so the closure of
the subgroup it generates is the fixing subgroup of $`k`. On the fixed field $`k_n` of its $`n`-th
power, of degree $`n` over $`k`, it restricts to the Frobenius of $`k_n / k`, of order $`n`, which
detects every finite quotient of $`\mathbb{Z}`. So the continuous homomorphism
$`\hat{\mathbb{Z}} \to \operatorname{Gal}(L/k)` sending the generator to Frobenius is bijective, and
$`\operatorname{Gal}(L/k) \simeq_{t*} \hat{\mathbb{Z}}` with Frobenius going to
{name (full := TauCeti.zHat.gen)}`zHat.gen` ({forward}`TauCeti.FiniteField.galoisGroupEquivZHat`).
The extension is Galois by {name}`TauCeti.isGalois_of_isSepClosed`.

The proof follows
{name (scope := "TauCeti.NumberTheory.LocalField.Unramified.ZHat")}`TauCeti.maximalUnramifiedGaloisGroupEquivZHat`
({module -checked}`TauCeti.NumberTheory.LocalField.Unramified.ZHat`), through the criteria
{name}`TauCeti.zHat.lift_surjective` and {name}`TauCeti.zHat.lift_injective_of_forall_orderOf` and
the equivalence {name}`TauCeti.zHat.liftContinuousMulEquiv` that both identifications share.

## Main results

* {forward}`TauCeti.FiniteField.topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic`: Frobenius
  generates $`\operatorname{Gal}(L/k)` topologically, since its fixed field is $`k`
  ({name}`TauCeti.fixedField_zpowers_frobeniusAlgEquivOfAlgebraic`).
* {forward}`TauCeti.FiniteField.galoisGroupEquivZHat`:
  $`\operatorname{Gal}(L/k) \simeq_{t*} \hat{\mathbb{Z}}`, with
  {forward (full := TauCeti.FiniteField.galoisGroupEquivZHat_symm_apply)}`galoisGroupEquivZHat_symm_apply`
  (its inverse is the lift of Frobenius),
  {forward (full := TauCeti.FiniteField.galoisGroupEquivZHat_apply_frobenius)}`galoisGroupEquivZHat_apply_frobenius`
  and
  {forward (full := TauCeti.FiniteField.galoisGroupEquivZHat_symm_apply_gen)}`galoisGroupEquivZHat_symm_apply_gen`.
-/

public section

noncomputable section

open IntermediateField

namespace TauCeti.FiniteField

universe u v

variable (k : Type u) (L : Type v) [Field k] [Fintype k] [Field L] [Algebra k L]
  [Algebra.IsAlgebraic k L]

/-- *Frobenius generates the absolute Galois group of a finite field topologically.* -/
theorem topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic [IsGalois k L] :
    (Subgroup.zpowers (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L)).topologicalClosure =
      ⊤ := by
  rw [← fixingSubgroup_fixedField_eq_topologicalClosure,
    fixedField_zpowers_frobeniusAlgEquivOfAlgebraic, fixingSubgroup_bot]

variable [IsSepClosed L]

/-- The fixed field $`k_n` of the {lean}`n`-th power of Frobenius, of degree {lean}`n` over
{lean}`k`. -/
private abbrev frobeniusLevel (n : ℕ+) : IntermediateField k L :=
  fixedField (Subgroup.zpowers (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ (n : ℕ)))

private instance (n : ℕ+) : FiniteDimensional k (frobeniusLevel k L n) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow k L n.ne_zero]; exact n.pos)

private instance (n : ℕ+) : Finite (frobeniusLevel k L n) := Module.finite_of_finite k

/-- Restricted to $`k_n`, Frobenius has order {lean}`n`. -/
private theorem orderOf_restrictNormalHom_frobeniusAlgEquivOfAlgebraic (n : ℕ+) :
    orderOf (AlgEquiv.restrictNormalHom (frobeniusLevel k L n)
      (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L)) = n := by
  have : Fintype (frobeniusLevel k L n) := Fintype.ofFinite _
  rw [restrictNormalHom_frobeniusAlgEquivOfAlgebraic,
    _root_.FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow k L n.ne_zero]

/-- The lift to $`\hat{\mathbb{Z}}` of the arithmetic Frobenius is bijective. -/
private theorem frobeniusAlgEquivOfAlgebraic_lift_bijective :
    Function.Bijective (zHat.lift (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L) :
      zHat.{v} →ₜ* Gal(L/k)) :=
  ⟨zHat.lift_injective_of_forall_orderOf _ (fun n ↦ Gal(frobeniusLevel k L n/k))
    (fun n ↦ ⟨AlgEquiv.restrictNormalHom _, InfiniteGalois.restrictNormalHom_continuous _⟩)
    (fun n ↦ by
      rw [IsGalois.card_aut_eq_finrank]
      exact finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow k L n.ne_zero)
    (orderOf_restrictNormalHom_frobeniusAlgEquivOfAlgebraic k L),
  zHat.lift_surjective _ (topologicalClosure_zpowers_frobeniusAlgEquivOfAlgebraic k L)⟩

/-- *The absolute Galois group of a finite field is the profinite integers.* For a finite field
{lean}`k` and a separably closed algebraic extension {lean}`L`, the continuous multiplicative
equivalence $`\operatorname{Gal}(L/k) \simeq_{t*} \hat{\mathbb{Z}}` sends the arithmetic Frobenius
$`x \mapsto x^q` to {name}`zHat.gen`.
-/
def galoisGroupEquivZHat : Gal(L/k) ≃ₜ* zHat.{v} :=
  zHat.liftContinuousMulEquiv _ (frobeniusAlgEquivOfAlgebraic_lift_bijective k L)

/-- The inverse equivalence is the lift of the arithmetic Frobenius to $`\hat{\mathbb{Z}}`. -/
@[simp]
theorem galoisGroupEquivZHat_symm_apply (x : zHat.{v}) :
    (galoisGroupEquivZHat k L).symm x =
      zHat.lift (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L) x :=
  zHat.liftContinuousMulEquiv_symm_apply _ _ x

/-- The inverse equivalence sends the canonical generator of $`\hat{\mathbb{Z}}` to the arithmetic
Frobenius. -/
theorem galoisGroupEquivZHat_symm_apply_gen :
    (galoisGroupEquivZHat k L).symm zHat.gen =
      _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L := by
  rw [galoisGroupEquivZHat_symm_apply, zHat.lift_gen]

/-- The equivalence sends the arithmetic Frobenius to the canonical generator of
$`\hat{\mathbb{Z}}`. -/
@[simp]
theorem galoisGroupEquivZHat_apply_frobenius :
    galoisGroupEquivZHat k L (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k L) = zHat.gen := by
  rw [← ContinuousMulEquiv.eq_symm_apply, galoisGroupEquivZHat_symm_apply_gen]

end TauCeti.FiniteField
