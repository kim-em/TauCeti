/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.Quaternion.BrauerClass` is imported publicly:
-- `TauCeti.BrauerGroup.quaternionClass` occurs in every statement below, and it supplies
-- `TauCeti.BrauerGroup.orderOf_quaternionClass_neg_one_neg_one`, which is what turns the generation
-- statement into the cardinality `2`. It re-exports the Brauer-group stack.
public import TauCeti.Algebra.Quaternion.BrauerClass
-- `Mathlib.FieldTheory.IsRealClosed.Basic` is imported publicly because `IsRealClosed` is the
-- hypothesis on the base field of every statement below.
public import Mathlib.FieldTheory.IsRealClosed.Basic
-- `Mathlib.Algebra.CharP.Invertible` is imported publicly for the instance `invertibleTwo`: it
-- supplies the `Invertible (2 : R)` argument of `TauCeti.BrauerGroup.quaternionClass` in every
-- statement below from `CharZero R`, which a real closed field has.
public import Mathlib.Algebra.CharP.Invertible
-- `Mathlib.GroupTheory.SpecificGroups.Cyclic` is imported publicly because
-- `Multiplicative (ZMod 2)` occurs in the isomorphism below, and `zmodMulEquivOfGenerator` is
-- what builds it.
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
-- Non-public: Frobenius' theorem and the division-algebra representatives are what the proof of
-- the two-element classification runs on, and neither occurs in a statement.
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.RealClosed
-- Proof-only: the worked examples over `ℝ`, through the Hamilton quaternions `ℍ[ℝ]`.
import TauCeti.Algebra.BrauerGroup.Quaternion
import Mathlib.FieldTheory.IsRealClosed.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brauer group of a real closed field is $`\mathbb{Z}/2`

Let $`R` be a real closed field, for instance $`\mathbb{R}`. The quaternion symbol $`[(-1, -1)]`,
the Brauer class of the Hamilton quaternions $`\mathbb{H}[R]`, has order $`2`, as over every
semireal field ({name}`TauCeti.BrauerGroup.orderOf_quaternionClass_neg_one_neg_one`). This file
shows that it is the only class besides the identity, so {name}`BrauerGroup` of $`R` is cyclic of
order $`2`.

The input is Frobenius' theorem over a real closed field,
{name}`TauCeti.nonempty_algEquiv_self_or_quaternion`: a finite-dimensional central division algebra
over $`R` is $`R` or $`\mathbb{H}[R]`. Every Brauer class has such a representative
({name}`TauCeti.BrauerGroup.exists_eq_mk_centralDivisionRing`), and the class of $`R` is the
identity, so there are at most the two classes already known. Mathlib's
{name}`zmodMulEquivOfGenerator` names the resulting isomorphism.

For an ordering $`P` of a field $`F` and a real closure $`F \to R` at $`P`, the composite
$`\operatorname{BrauerGroup}(F) \to \operatorname{BrauerGroup}(R) \simeq_{*} \operatorname{Multiplicative}(\operatorname{ZMod}(2))`
is the local invariant of a Brauer class at $`P`: a class vanishes at $`P`
({name (scope := "TauCeti.Algebra.BrauerGroup.Ordering")}`TauCeti.BrauerGroup.VanishesAt`) exactly
when this invariant is trivial for every real closure at $`P`.

## Main results

* {forward}`BrauerGroup.eq_one_or_eq_quaternionClass_neg_one_neg_one`: *every Brauer class of a
  real closed field is the identity or the quaternion symbol $`[(-1, -1)]`.*
* {forward}`TauCeti.BrauerGroup.zpowers_quaternionClass_neg_one_neg_one_eq_top`: that symbol
  generates the Brauer group.
* {forward}`TauCeti.BrauerGroup.card_eq_two_of_isRealClosed`: the Brauer group of a real closed
  field has exactly two elements.
* {forward}`TauCeti.BrauerGroup.mulEquivZModTwo`:
  *$`\mathrm{BrauerGroup}(R) \simeq_{*} \mathrm{Multiplicative}(\mathrm{ZMod}(2))`*,
  sending $`[(-1, -1)]` to the generator.

## References

* P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, CUP (2006), §1.1 and
  §2.4.
* J. Bochnak, M. Coste, M.-F. Roy, _Real Algebraic Geometry_, Springer (1998), §1.3.
* O. Benoist, _The period-index problem for real surfaces_, Publ. Math. IHÉS 130 (2019), §6.4.
-/

public section

open scoped Quaternion

universe u

namespace BrauerGroup

open TauCeti TauCeti.BrauerGroup

variable {R : Type u} [Field R] [IsRealClosed R]

/-- *Every Brauer class of a real closed field is the identity or the quaternion symbol
$`[(-1, -1)]`.*

The class has a central division-algebra representative, which by Frobenius' theorem is {lean}`R` or
$`\mathbb{H}[R]`; the class of {lean}`R` is the identity, and $`\mathbb{H}[R]` is the quaternion
algebra of the symbol $`(-1, -1)`
({name}`TauCeti.BrauerGroup.mk_eq_quaternionClass_neg_one_neg_one_of_algEquiv`). -/
theorem eq_one_or_eq_quaternionClass_neg_one_neg_one (x : BrauerGroup.{u, u} R) :
    x = 1 ∨ x = quaternionClass (-1 : Rˣ) (-1) := by
  obtain ⟨D, hring, halg, hcentral, hfinite, hx⟩ := exists_eq_mk_centralDivisionRing R x
  let _ : DivisionRing D := hring
  let _ : Algebra R D := halg
  let _ : Algebra.IsCentral R D := hcentral
  let _ : FiniteDimensional R D := hfinite
  subst hx
  rcases nonempty_algEquiv_self_or_quaternion R D with hD | hD
  · exact Or.inl <| by rw [mk_eq_mk_of_algEquiv (B := CSA.base R) hD.some, mk_base]
  · exact Or.inr <| mk_eq_quaternionClass_neg_one_neg_one_of_algEquiv hD.some

end BrauerGroup

namespace TauCeti

namespace BrauerGroup

variable {R : Type u} [Field R] [IsRealClosed R]

variable (R) in
/-- *The quaternion symbol $`[(-1, -1)]` generates the Brauer group of a real closed field.* -/
theorem zpowers_quaternionClass_neg_one_neg_one_eq_top :
    Subgroup.zpowers (quaternionClass (-1 : Rˣ) (-1)) = (⊤ : Subgroup (BrauerGroup.{u, u} R)) :=
  eq_top_iff.2 fun x _ ↦ by
    rcases BrauerGroup.eq_one_or_eq_quaternionClass_neg_one_neg_one x with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

variable (R) in
/-- *The Brauer group of a real closed field has exactly two elements.* It is generated by the
quaternion symbol $`[(-1, -1)]`, whose order is $`2`. -/
@[simp]
theorem card_eq_two_of_isRealClosed : Nat.card (BrauerGroup.{u, u} R) = 2 := by
  rw [← Subgroup.card_top (G := BrauerGroup.{u, u} R),
    ← zpowers_quaternionClass_neg_one_neg_one_eq_top R, Nat.card_zpowers,
    orderOf_quaternionClass_neg_one_neg_one]

variable (R) in
/-- *The Brauer group of a real closed field is $`\mathbb{Z}/2`*, generated by the quaternion symbol
$`[(-1, -1)]`, the class of the Hamilton quaternions $`\mathbb{H}[R]`.

For $`R = \mathbb{R}` this generator is the class of $`\mathbb{H}[\mathbb{R}]`
({name}`TauCeti.BrauerGroup.quaternionClass_neg_one_neg_one_real`). The isomorphism is characterised
by {forward}`TauCeti.BrauerGroup.mulEquivZModTwo_quaternionClass` and its inverse by
{forward}`TauCeti.BrauerGroup.mulEquivZModTwo_symm_ofAdd_one`. -/
noncomputable def mulEquivZModTwo : BrauerGroup.{u, u} R ≃* Multiplicative (ZMod 2) :=
  (zmodMulEquivOfGenerator
    (fun x ↦ zpowers_quaternionClass_neg_one_neg_one_eq_top R ▸ Subgroup.mem_top x)
    (card_eq_two_of_isRealClosed R)).symm

variable (R) in
/-- *The characterisation of {name}`TauCeti.BrauerGroup.mulEquivZModTwo`*: it sends the quaternion
symbol $`[(-1, -1)]` to {lean}`Multiplicative.ofAdd 1`, the generator of
{lean}`Multiplicative (ZMod 2)`. Since that symbol generates
({name}`TauCeti.BrauerGroup.zpowers_quaternionClass_neg_one_neg_one_eq_top`), this determines the
isomorphism. -/
@[simp]
theorem mulEquivZModTwo_quaternionClass :
    mulEquivZModTwo R (quaternionClass (-1 : Rˣ) (-1)) = Multiplicative.ofAdd 1 :=
  zmodMulEquivOfGenerator_symm_apply_generator _ _

variable (R) in
/-- *The inverse of {name}`TauCeti.BrauerGroup.mulEquivZModTwo` sends the generator
{lean}`Multiplicative.ofAdd 1` of {lean}`Multiplicative (ZMod 2)` back to the quaternion symbol
$`[(-1, -1)]`*, the other half of the characterisation in
{name}`TauCeti.BrauerGroup.mulEquivZModTwo_quaternionClass`. -/
@[simp]
theorem mulEquivZModTwo_symm_ofAdd_one :
    (mulEquivZModTwo R).symm (Multiplicative.ofAdd 1) = quaternionClass (-1 : Rˣ) (-1) := by
  rw [← mulEquivZModTwo_quaternionClass R, MulEquiv.symm_apply_apply]

end BrauerGroup

/-! ### Worked examples -/

section Examples

/-- *The Brauer group of `ℝ` is not the trivial group*, in contrast with the two Brauer groups
already computed: `TauCeti.subsingleton_brauerGroup_of_isAlgClosed` for `ℂ` and
`TauCeti.subsingleton_brauerGroup_of_finite` for a finite field. -/
example : Nat.card (BrauerGroup.{0, 0} ℝ) ≠ 1 := by
  rw [BrauerGroup.card_eq_two_of_isRealClosed]
  norm_num

/-- *Over `ℝ` the isomorphism sends the class of Hamilton's quaternions `ℍ[ℝ]` to the
generator*: the quaternion symbol `[(-1, -1)]` is the class of `ℍ[ℝ]`. -/
example : BrauerGroup.mulEquivZModTwo ℝ (BrauerGroup.mk (CSA.of ℝ ℍ[ℝ])) =
    Multiplicative.ofAdd 1 := by
  rw [← BrauerGroup.quaternionClass_neg_one_neg_one_real,
    BrauerGroup.mulEquivZModTwo_quaternionClass]

/-- *The Brauer class of an arbitrary central simple `ℝ`-algebra is the identity or the class of
`ℍ[ℝ]`.* The classification is stated for classes, so it applies to an arbitrary representative
and not only to a division algebra. -/
example (A : CSA.{0, 0} ℝ) :
    BrauerGroup.mk A = 1 ∨ BrauerGroup.mk A = BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]) := by
  rw [← BrauerGroup.quaternionClass_neg_one_neg_one_real]
  exact BrauerGroup.eq_one_or_eq_quaternionClass_neg_one_neg_one _

end Examples

end TauCeti
