/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Algebra.Group.Subgroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of coset-space maps along homomorphisms

The coset-space map {name}`TauCeti.QuotientGroup.mapComap` along a homomorphism $`\psi` from $`G` to
$`G'`, and the coset-space bijections {name}`TauCeti.QuotientGroup.congrComapOfSurjectiveMk` and
{name}`TauCeti.QuotientGroup.congrOfMapEq` (all defined in
{module}`TauCeti.Algebra.Group.Subgroup.Map`), act on representatives by the underlying group
homomorphism or isomorphism, so they are equivariant for left translation on cosets.

These lemmas live in their own lightweight module so that:
* {module}`TauCeti.Algebra.Group.Subgroup.Map` does not pull in
  {module}`Mathlib.GroupTheory.GroupAction.Quotient`,
* {module -checked}`TauCeti.GroupTheory.QuotientGroup.Basic` does not publicly expose
  a Subgroup namespace nested in the TauCeti namespace (which would make
  {syntax command}`open Subgroup` ambiguous inside {syntax command}`namespace TauCeti` in
  downstream files), and
* callers needing only coset-translation equivariance do not depend on the
  permutation-representation and centralizer machinery in
  {module -checked}`TauCeti.Algebra.GroupAction.CosetRepresentation`.

## Main statements

* {forward}`TauCeti.QuotientGroup.mapComap_smul`:
  {name (full := TauCeti.QuotientGroup.mapComap)}`mapComap` intertwines left translation by $`g`
  with left translation by $`\psi g`.
* {forward}`TauCeti.QuotientGroup.congrComapOfSurjectiveMk_smul`:
  {name (full := TauCeti.QuotientGroup.congrComapOfSurjectiveMk)}`congrComapOfSurjectiveMk`
  intertwines left translation by $`g` with left translation by $`\psi g`.
* {forward}`TauCeti.QuotientGroup.congrOfMapEq_smul`:
  {name (full := TauCeti.QuotientGroup.congrOfMapEq)}`congrOfMapEq` intertwines left translation by
  $`g` with left translation by $`\varphi g`.
-/

public section

namespace TauCeti.QuotientGroup

variable {G G' : Type*} [Group G] [Group G']

/-- {name}`TauCeti.QuotientGroup.mapComap` intertwines left translation by {lean}`g` with left
translation by {lean}`ψ g`. -/
@[simp] theorem mapComap_smul (ψ : G →* G') (B : Subgroup G') (g : G) (q : G ⧸ B.comap ψ) :
    mapComap ψ B (g • q) = ψ g • mapComap ψ B q :=
  _root_.QuotientGroup.induction_on q fun _ ↦ by simp [smul_eq_mul]

/-- {name}`TauCeti.QuotientGroup.congrComapOfSurjectiveMk` intertwines left translation by {lean}`g`
with left translation by {lean}`ψ g`. -/
@[simp] theorem congrComapOfSurjectiveMk_smul (ψ : G →* G') (B : Subgroup G')
    (hψ : Function.Surjective fun g : G ↦ (ψ g : G' ⧸ B)) (g : G) (q : G ⧸ B.comap ψ) :
    congrComapOfSurjectiveMk ψ B hψ (g • q) = ψ g • congrComapOfSurjectiveMk ψ B hψ q := by
  rw [coe_congrComapOfSurjectiveMk, mapComap_smul]

/-- {name}`TauCeti.QuotientGroup.congrOfMapEq` intertwines left translation by {lean}`g` with left
translation by {lean}`φ g`. -/
@[simp] theorem congrOfMapEq_smul (φ : G ≃* G') {A : Subgroup G} {B : Subgroup G'}
    (h : A.map (φ : G →* G') = B) (g : G) (q : G ⧸ A) :
    congrOfMapEq φ h (g • q) = φ g • congrOfMapEq φ h q :=
  _root_.QuotientGroup.induction_on q fun _ ↦ by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, congrOfMapEq_mk, congrOfMapEq_mk, map_mul,
      MulAction.Quotient.smul_mk, smul_eq_mul]

end TauCeti.QuotientGroup
