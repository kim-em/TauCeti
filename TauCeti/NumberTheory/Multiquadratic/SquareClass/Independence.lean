/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Degree
public import TauCeti.FieldTheory.SquareClassGroup.Basic
import TauCeti.Algebra.Group.Units.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Square-class independence as {lean}`ZMod 2`-linear independence

The multiquadratic degree theorem {name}`TauCeti.Multiquadratic.finrank_adjoin_range` takes the
*square-class independence* hypothesis in the elaboration-friendly _Finset form_: no nonempty
subset product $`\prod_{i \in S} d i` of the radicands is a square in $`K`. The Galois-theoretic
arguments instead want the structural form: the classes of the $`d(i)` in the square-class group
$`K^x / (K^x)^2` are {lean}`ZMod 2`-linearly independent.

The square-class group, the class of a unit, and the equivalence between linear independence of the
classes and the Finset form live in {module}`TauCeti.FieldTheory.SquareClassGroup.Basic`
({name}`TauCeti.linearIndependent_squareClass_iff`), field-generically and depending only on
Mathlib. This file consumes that equivalence to restate the degree theorem against the structural
form.

## Main results

* {forward}`TauCeti.Multiquadratic.finrank_adjoin_range_of_linearIndependent`: the degree theorem
  $`[K(\operatorname{root}_i : i) : K] = 2^{|\iota|}` restated against linear independence of the
  unit classes.
-/

public section

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

/-- *The multiquadratic degree theorem, restated via linear independence.* If the square classes of
the radicands $`d : \iota \to K^x` are {lean}`ZMod 2`-linearly independent, then the field generated
over {lean}`K` by their square roots $`\operatorname{root}(i)` has degree {lean}`2 ^ Nat.card ι`.
This is {name}`finrank_adjoin_range` consuming the structural form of square-class independence. -/
theorem finrank_adjoin_range_of_linearIndependent {ι : Type*} [Finite ι] {d : ι → Kˣ}
    {root : ι → L} (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i)) [NeZero (2 : K)]
    (hli : LinearIndependent (ZMod 2) (fun i => squareClass (d i))) :
    Module.finrank K (IntermediateField.adjoin K (Set.range root)) = 2 ^ Nat.card ι := by
  let := Fintype.ofFinite ι
  refine finrank_adjoin_range (d := fun i => (d i : K)) hroot (fun S hS => ?_)
  have hne := (linearIndependent_squareClass_iff d).mp hli S hS
  rw [← Units.coe_prod, Units.isSquare_coe_iff]
  exact hne

end TauCeti.Multiquadratic
