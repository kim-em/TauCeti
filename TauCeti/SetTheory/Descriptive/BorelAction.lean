/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.SetTheory.Descriptive.BorelReducibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant Borel injections

A _Borel $`S_\infty`-space_ is a standard Borel space $`X` with an action of {lean}`Equiv.Perm ℕ`
that is jointly measurable, {name}`MeasurableSMul₂` for {lean}`Equiv.Perm ℕ` acting on $`X` (Becker
and Kechris); its orbit equivalence relation is {name}`MulAction.orbitRel`. The facts below hold for
the action of any group $`G`.

* The restriction of a jointly measurable action to an invariant subset (a {name}`SubMulAction`) is
  jointly measurable
  ({name (scope := "TauCeti.MeasureTheory.Group.Arithmetic")}`SubMulAction.instMeasurableSMul₂`, in
  {module -checked}`TauCeti.MeasureTheory.Group.Arithmetic`). An invariant Borel subset of a
  standard Borel space is standard Borel ({name}`MeasurableSet.standardBorel`), so an invariant
  Borel subset of a Borel $`S_\infty`-space is again one.
* The range of an equivariant map is invariant ({name}`MulActionHom.range`). For a measurable
  injection from a standard Borel space into a countably separated space it is Borel, by the
  Lusin–Souslin theorem ({name}`Measurable.measurableEmbedding`,
  {name}`MeasurableEmbedding.measurableSet_range`).
* An injective equivariant map preserves and reflects the orbit relation
  ({name}`TauCeti.MulAction.orbitRel_apply_iff_of_injective`), so an equivariant measurable
  injection is a Borel reduction of the orbit relations
  ({forward}`TauCeti.borelReducible_orbitRel`).

## References

* H. Becker and A. S. Kechris, _Borel actions of Polish groups_, arXiv:math/9304208; Bull. Amer.
  Math. Soc. 28 (1993).
-/

public section

namespace TauCeti

variable {G X Y F : Type*} [Group G] [MulAction G X] [MulAction G Y] [FunLike F X Y]
  [MulActionHomClass F G X Y]

/-- An equivariant measurable injection is a Borel reduction of the orbit relations. -/
theorem borelReducible_orbitRel [MeasurableSpace X] [MeasurableSpace Y] {f : F}
    (hmeas : Measurable f) (hinj : Function.Injective f) :
    (MulAction.orbitRel G X).BorelReducible (MulAction.orbitRel G Y) :=
  Setoid.borelReducible_iff.2
    ⟨f, hmeas, fun _ _ => (MulAction.orbitRel_apply_iff_of_injective hinj).symm⟩

end TauCeti
