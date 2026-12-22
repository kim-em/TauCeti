/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import TauCeti.Algebra.Lie.Weights.Integrality
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral weight lattice and the coroot pairings of a weight

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field $`K` of
characteristic zero and let $`H` be a splitting Cartan subalgebra. A linear form $`\mathrm{lam}` in
the dual {name}`Module.Dual` of $`H` over $`K` is _integral_ when $`\mathrm{lam}(\alpha^\vee)` is an
integer for every root $`\alpha` ({name}`TauCeti.IsIntegralWeight`). This file records the two
structures that condition carries: the *integer* $`\langle \mathrm{lam}, \alpha_i^\vee \rangle`
itself, and the *integral weight lattice* of all integral weights.

The point of naming the integer is that $`K` carries no order. Statements such as "$`\mathrm{lam}`
is dominant" or "$`\langle \mathrm{lam} + \rho, \alpha^\vee \rangle` is positive" are not about $`K`
at all: they are about the integers that integrality produces, and over an arbitrary
characteristic-zero field they can only be made by naming those integers.
{forward}`TauCeti.coweightPairing` applied to $`\mathrm{lam}` and $`i` is that name. Being
$`\mathbb{Z}`-valued it is total in $`\mathrm{lam}`: it is the integer that
$`\mathrm{lam}(\alpha_i^\vee)` names whenever that one value is an integer, and it is unconstrained
only at the roots where that value is not. Integrality is what guarantees this at every root at
once, so the cast equation {forward}`TauCeti.intCast_coweightPairing` saying what the integer _is_
-- a statement about all of $`\mathrm{lam}` -- and the algebraic laws that follow from it carry the
integrality hypothesis. What needs no hypothesis is a single coroot value already displayed as an
integer -- exhibiting that integer _is_ integrality at that root -- and that is how the pairing is
computed here ({forward}`TauCeti.coweightPairing_eq_of_apply_coroot_eq_intCast`).

The integral weights are closed under the operations of {name}`TauCeti.IsIntegralWeight.add`,
{name}`TauCeti.IsIntegralWeight.neg` and {name}`TauCeti.IsIntegralWeight.zsmul`, so they form a
$`\mathbb{Z}`-submodule {forward}`TauCeti.integralWeightLattice` of $`\operatorname{Dual}_K(H)` -- a
lattice and not a $`K`-subspace, the integrality condition being arithmetic rather than linear. The
roots lie in it; that the Weyl vector $`\rho` of a base does too is proved with the rest of the
dominance theory, in {module -checked}`TauCeti.Algebra.Lie.HighestWeight.Weight.Lattice`.

## Main definitions

* {forward}`TauCeti.coweightPairing` applied to $`\mathrm{lam}` and $`i`: the integer
  $`\langle \mathrm{lam}, \alpha_i^\vee \rangle` pairing a weight with the coroot of the root $`i`;
  the value of $`\mathrm{lam}` on that coroot whenever that value is an integer -- so at every root
  when $`\mathrm{lam}` is integral -- and unconstrained where it is not.
* {forward}`TauCeti.integralWeightLattice` of $`H`: the integral weights, as a
  $`\mathbb{Z}`-submodule of $`\operatorname{Dual}_K(H)`.

## Main results

* {forward}`TauCeti.intCast_coweightPairing`: the defining property,
  $`\langle \mathrm{lam}, \alpha_i^\vee \rangle = \mathrm{lam}(\alpha_i^\vee)` in $`K` for an
  integral weight $`\mathrm{lam}`. Together with {forward}`TauCeti.coweightPairing_eq_iff` it pins
  the pairing down, $`K` having characteristic zero.
* {forward}`TauCeti.coweightPairing_add`, {forward}`TauCeti.coweightPairing_neg`,
  {forward}`TauCeti.coweightPairing_sub` and {forward}`TauCeti.coweightPairing_zsmul`: the pairing
  is additive in an integral weight.
* {forward}`TauCeti.coweightPairing_root_eq_pairingIn`: at a root the pairing is the Cartan integer,
  in Mathlib's crystallographic root-pairing spelling.
* {forward}`TauCeti.root_mem_integralWeightLattice`: the roots are integral weights.

## Implementation notes

{forward}`TauCeti.coweightPairing` is the inverse image of $`\mathrm{lam}(\alpha_i^\vee)` under the
integer cast, taken with {name}`Function.invFun`; the cast is injective in characteristic zero, so
wherever that value is an integer -- in particular at every root of an integral weight -- this is
the unique integer with the right image, and no further choice is made.

{name (scope := "TauCeti.Algebra.Lie.Weights.Root.CorootSpan")}`TauCeti.rootCartanWeight` of
{module -checked}`TauCeti.Algebra.Lie.Weights.Root.CorootSpan` is the same integer for a _root_ in
the first argument, where the root-chain coefficients compute it outright. Neither subsumes the
other: the Cartan integers of
{name (scope := "TauCeti.Algebra.Lie.Weights.Root.CorootSpan")}`TauCeti.rootCartanWeight` are
available with no hypothesis, while the pairing here accepts the weight of a module, a sum
$`\mathrm{lam} + \rho`, or any other integral weight, which is what the dominance and dimension
statements pair against a coroot. The lemma identifying the two,
{name (scope := "TauCeti.Algebra.Lie.Weights.Root.CorootSpan")}`TauCeti.coweightPairing_toLinear_eq_rootCartanWeight`,
is stated beside
{name (scope := "TauCeti.Algebra.Lie.Weights.Root.CorootSpan")}`TauCeti.rootCartanWeight`, so that
nothing here depends on the root-chain theory.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §13.2.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-! ### The coroot pairings of a weight -/

/-- *The coroot pairing $`\langle \mathrm{lam}, \alpha_i^\vee \rangle` of a weight, as an integer.*
Whenever $`\mathrm{lam}(\alpha_i^\vee)` lies in the image of $`\mathbb{Z}` this is the unique
integer mapping to it ({forward}`TauCeti.coweightPairing_eq_of_apply_coroot_eq_intCast`), which for
an integral weight {lean}`lam` is the case at every root
({forward}`TauCeti.intCast_coweightPairing`); at a root where $`\mathrm{lam}(\alpha_i^\vee)` is not
an integer the value is unconstrained.

Making the pairing $`\mathbb{Z}`-valued is what lets dominance and positivity be stated over a field
with no order: see the module docstring. -/
noncomputable def coweightPairing (lam : Dual K H) (i : H.root) : ℤ :=
  Function.invFun (Int.cast : ℤ → K) (lam ((IsKilling.rootSystem H).coroot i))

/- The public lemmas below cannot unfold `TauCeti.coweightPairing` themselves: the module system
only lets an exported theorem unfold exposed definitions. -/
private theorem coweightPairing_def (lam : Dual K H) (i : H.root) :
    coweightPairing lam i =
      Function.invFun (Int.cast : ℤ → K) (lam ((IsKilling.rootSystem H).coroot i)) :=
  rfl

/-- *An integer value of {lean}`lam` on a coroot is its coroot pairing.* This is the only way the
pairing is ever computed, and it needs no integrality hypothesis: exhibiting the integer _is_
integrality at that root. -/
theorem coweightPairing_eq_of_apply_coroot_eq_intCast {lam : Dual K H} {i : H.root} {n : ℤ}
    (h : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) : coweightPairing lam i = n := by
  rw [coweightPairing_def, h, Function.leftInverse_invFun Int.cast_injective n]

/-- *The defining property of the coroot pairing*: on an integral weight it casts back to the
value of the weight on the coroot. -/
@[simp]
theorem intCast_coweightPairing {lam : Dual K H} (hlam : IsIntegralWeight lam) (i : H.root) :
    ((coweightPairing lam i : ℤ) : K) = lam ((IsKilling.rootSystem H).coroot i) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, lam ((IsKilling.rootSystem H).coroot i) = (n : K) := by
    simpa using hlam.exists_int_apply_coroot (i : Weight K H L)
  rw [coweightPairing_eq_of_apply_coroot_eq_intCast hn, hn]

/-- *The coroot pairing is characterized by its cast.* Characteristic zero makes the integer
unique, so this is the equation to reason with when the value is known in {lean}`K`. -/
theorem coweightPairing_eq_iff {lam : Dual K H} (hlam : IsIntegralWeight lam) {i : H.root}
    {n : ℤ} : coweightPairing lam i = n ↔ lam ((IsKilling.rootSystem H).coroot i) = (n : K) :=
  ⟨fun h ↦ by rw [← intCast_coweightPairing hlam i, h],
    coweightPairing_eq_of_apply_coroot_eq_intCast⟩

/-- *The zero weight pairs to zero.* -/
@[simp]
theorem coweightPairing_zero (i : H.root) : coweightPairing (0 : Dual K H) i = 0 :=
  coweightPairing_eq_of_apply_coroot_eq_intCast (by simp)

/-- *The coroot pairing is additive in the weight.* -/
@[simp]
theorem coweightPairing_add {lam mu : Dual K H} (hlam : IsIntegralWeight lam)
    (hmu : IsIntegralWeight mu) (i : H.root) :
    coweightPairing (lam + mu) i = coweightPairing lam i + coweightPairing mu i :=
  coweightPairing_eq_of_apply_coroot_eq_intCast <| by
    rw [LinearMap.add_apply, Int.cast_add, intCast_coweightPairing hlam,
      intCast_coweightPairing hmu]

/-- *The coroot pairing negates with the weight.* -/
@[simp]
theorem coweightPairing_neg {lam : Dual K H} (hlam : IsIntegralWeight lam) (i : H.root) :
    coweightPairing (-lam) i = -coweightPairing lam i :=
  coweightPairing_eq_of_apply_coroot_eq_intCast <| by
    rw [LinearMap.neg_apply, Int.cast_neg, intCast_coweightPairing hlam]

/-- *The coroot pairing subtracts with the weight.* -/
@[simp]
theorem coweightPairing_sub {lam mu : Dual K H} (hlam : IsIntegralWeight lam)
    (hmu : IsIntegralWeight mu) (i : H.root) :
    coweightPairing (lam - mu) i = coweightPairing lam i - coweightPairing mu i := by
  rw [sub_eq_add_neg, coweightPairing_add hlam hmu.neg, coweightPairing_neg hmu, ← sub_eq_add_neg]

/-- *The coroot pairing commutes with integer scaling of the weight.* -/
@[simp]
theorem coweightPairing_zsmul {lam : Dual K H} (hlam : IsIntegralWeight lam) (z : ℤ)
    (i : H.root) : coweightPairing (z • lam) i = z * coweightPairing lam i :=
  coweightPairing_eq_of_apply_coroot_eq_intCast <| by
    rw [LinearMap.smul_apply, Int.cast_mul, intCast_coweightPairing hlam, zsmul_eq_mul]

/-- *At a root the coroot pairing is the Cartan integer*, in the spelling of Mathlib's
crystallographic root-pairing API: the root system of a splitting Cartan subalgebra is valued in
$`\mathbb{Z}`, and {name}`RootPairing.pairingIn` names the same integers this file names for a
general weight. -/
-- Not a `simp` lemma: `LieAlgebra.IsKilling.rootSystem_root_apply` is one, so the left-hand side
-- rewrites to `TauCeti.coweightPairing (j : Dual K H) i` and is not in simp-normal form; tagging
-- it fails the `simpNF` linter.
theorem coweightPairing_root_eq_pairingIn (j i : H.root) :
    coweightPairing ((IsKilling.rootSystem H).root j) i =
      (IsKilling.rootSystem H).pairingIn ℤ j i :=
  coweightPairing_eq_of_apply_coroot_eq_intCast <| by
    simpa using (RootPairing.algebraMap_pairingIn (IsKilling.rootSystem H) ℤ j i).symm

/-! ### The integral weight lattice -/

variable (H) in
/-- *The integral weight lattice $`X`*: the integral weights, as a $`\mathbb{Z}`-submodule of
{lean}`Module.Dual K H`.

It is a lattice and not a {lean}`K`-subspace: integrality asks a value to be an _integer_, which is
an arithmetic condition and is destroyed by scaling by a general element of {lean}`K`. -/
def integralWeightLattice : Submodule ℤ (Dual K H) where
  carrier := {lam | IsIntegralWeight lam}
  zero_mem' := isIntegralWeight_zero
  add_mem' hlam hmu := hlam.add hmu
  smul_mem' z _ hlam := hlam.zsmul z

omit [CharZero K] [IsTriangularizable K H L] in
/-- *Membership in the integral weight lattice* is integrality. -/
@[simp]
theorem mem_integralWeightLattice_iff {lam : Dual K H} :
    lam ∈ integralWeightLattice H ↔ IsIntegralWeight lam :=
  Iff.rfl

/-- *The roots lie in the integral weight lattice.* A root is a weight of the adjoint module, so
its coroot pairings are the Cartan integers. -/
theorem root_mem_integralWeightLattice (j : H.root) :
    (IsKilling.rootSystem H).root j ∈ integralWeightLattice H := by
  rw [mem_integralWeightLattice_iff, IsKilling.rootSystem_root_apply]
  exact isIntegralWeight_of_weight (j : Weight K H L)

end TauCeti
