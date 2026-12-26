/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.RingTheory.Invariant.Free
public import TauCeti.Topology.LocallyConstant.Algebra

import TauCeti.Topology.Algebra.GroupAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois map with locally constant values

Let a topological group $`G` act on a commutative $`R`-algebra $`A` by $`R`-algebra automorphisms,
and suppose that every element of $`A` has an open stabiliser, as for the continuous action of a
profinite Galois group on a discrete ring. Then every orbit map $`g \mapsto g \cdot b` is locally
constant, and the Galois map $`A \otimes_{R} A \to (G \to A)`,
$`a \otimes b \mapsto (g \mapsto a \cdot g \cdot b)` ({name}`TauCeti.MulSemiringAction.tensorToPi`),
takes values in the locally constant functions. This file packages the orbit map and the Galois map
with these values. For infinite Galois groups the locally constant functions, not all functions, are
the right target: for the colimit of a tower of finite étale torsors, the Galois map is an
isomorphism onto them.

## Main definitions

* {forward}`TauCeti.MulSemiringAction.orbitAlgHom` applied to $`R`, $`A`, $`G`, $`h`: the
  $`R`-algebra map from $`A` to the {name}`LocallyConstant` functions from $`G` to $`A`,
  $`b \mapsto (g \mapsto g \cdot b)`.
* {forward}`TauCeti.MulSemiringAction.tensorToLocallyConstant` applied to $`R`, $`A`, $`G`, $`h`:
  the $`A`-algebra map from $`A \otimes_R A` to the {name}`LocallyConstant` functions from $`G` to
  $`A`, $`a \otimes b \mapsto (g \mapsto a \cdot g \cdot b)`.

## Main results

* {forward}`TauCeti.MulSemiringAction.tensorToLocallyConstant_apply`: as functions on $`G`, its
  values are those of {name}`TauCeti.MulSemiringAction.tensorToPi`.
-/

public section

open TensorProduct

namespace TauCeti.MulSemiringAction

variable (R A G : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] [MulSemiringAction G A] [SMulCommClass G R A]
  (h : ∀ b : A, IsOpen (MulAction.stabilizer G b : Set G))

/-- The orbit map {lean}`A → LocallyConstant G A`, $`b \mapsto (g \mapsto g \cdot b)`, of an action
by {lean}`R`-algebra automorphisms with open stabilisers, as an {lean}`R`-algebra map. -/
noncomputable def orbitAlgHom : A →ₐ[R] LocallyConstant G A where
  toFun b := ⟨fun g ↦ g • b, isLocallyConstant_smul_of_isOpen_stabilizer (h b)⟩
  map_one' := LocallyConstant.ext fun g ↦ smul_one g
  map_mul' b c := LocallyConstant.ext fun g ↦ smul_mul' g b c
  map_zero' := LocallyConstant.ext fun g ↦ smul_zero g
  map_add' b c := LocallyConstant.ext fun g ↦ smul_add g b c
  commutes' r := LocallyConstant.ext fun g ↦ smul_algebraMap g r

/-- The Galois map {lean}`A ⊗[R] A → LocallyConstant G A`,
$`a \otimes b \mapsto (g \mapsto a \cdot g \cdot b)`, of an action by {lean}`R`-algebra
automorphisms with open stabilisers, as an {lean}`A`-algebra map through the left factor. As
functions on {lean}`G`, its values are those of {name}`TauCeti.MulSemiringAction.tensorToPi`
({forward}`tensorToLocallyConstant_apply`). -/
noncomputable def tensorToLocallyConstant : A ⊗[R] A →ₐ[A] LocallyConstant G A :=
  Algebra.TensorProduct.lift (LocallyConstant.constₐ A) (orbitAlgHom R A G h) fun _ _ ↦ .all _ _

variable {R A G h}

/-- The orbit map sends {lean}`b` to the function $`g \mapsto g \cdot b`. -/
@[simp]
theorem orbitAlgHom_apply (b : A) (g : G) : orbitAlgHom R A G h b g = g • b :=
  (rfl)

/-- The locally constant Galois map sends $`a \otimes b` to the function
$`g \mapsto a \cdot g \cdot b`. -/
@[simp]
theorem tensorToLocallyConstant_tmul (a b : A) (g : G) :
    tensorToLocallyConstant R A G h (a ⊗ₜ b) g = a * g • b := by
  rw [tensorToLocallyConstant, Algebra.TensorProduct.lift_tmul, mul_apply,
    LocallyConstant.constₐ_apply_apply, orbitAlgHom_apply]

/-- As functions on {lean}`G`, the values of the locally constant Galois map are those of
{name}`TauCeti.MulSemiringAction.tensorToPi`. -/
theorem tensorToLocallyConstant_apply (x : A ⊗[R] A) (g : G) :
    tensorToLocallyConstant R A G h x g = tensorToPi R A G x g := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x x' hx hx' => simp [hx, hx']

end TauCeti.MulSemiringAction
