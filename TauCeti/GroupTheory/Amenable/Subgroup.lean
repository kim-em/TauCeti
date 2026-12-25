/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.GroupTheory.Amenable.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgroups of amenable discrete groups

Every subgroup of an amenable discrete group is amenable. More generally, if a group homomorphism
$`\varphi` from $`H` to $`G` (a {name}`MonoidHom`) is injective and $`G` is an amenable discrete
group, then $`H` is amenable for every group topology.

Restricting a mean on $`G` to the subgroup does not work, since the subgroup can have mass zero.
Instead, choose a right transversal $`T` of the image $`\operatorname{range}(\varphi)`, so that
every $`x : G` factors uniquely as $`x = \varphi(r(x)) \cdot t` with $`t \in T` (Mathlib's
{name}`Subgroup.IsComplement.equiv`). The map $`r : G \to H` satisfies
$`r(\varphi(h) \cdot x) = h \cdot r(x)`, so for a left-invariant mean $`m` on $`G` the mean
$`f \mapsto m (f \circ r)` on $`H` ({name}`TauCeti.Mean.mapOfDiscrete`) is left invariant: the
pullback along $`r` of the translate $`L_h f` is the translate $`L_{\varphi h} (f \circ r)`.

Subgroups of amenable topological groups need not be amenable, so the discreteness of $`G` cannot
be dropped.

## Main results

* {forward}`TauCeti.Amenable.of_injective`, {forward}`TauCeti.AddAmenable.of_injective`: a group
  embedding in an amenable discrete group is amenable.
* {forward}`TauCeti.Amenable.subgroup`, {forward}`TauCeti.AddAmenable.addSubgroup`: every subgroup
  of an amenable discrete group is amenable.

## References

* A. Garrido, _An introduction to amenable groups_, Proposition 2.2.
-/

public section

namespace TauCeti

variable {G H : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A group {lean}`H` which embeds by an injective homomorphism in an amenable discrete group is
amenable, for every group topology on {lean}`H`. -/
theorem Amenable.of_injective [Amenable G] (φ : H →* G) (hφ : Function.Injective φ) :
    Amenable H := by
  -- Factor `x = φ (r x) * t` along a right transversal `T` of the image of `φ`.
  obtain ⟨T, hT, -⟩ := φ.range.exists_isComplement_right 1
  let e := MonoidHom.ofInjective hφ
  obtain ⟨m, hm⟩ := Amenable.exists_isLeftInvariant (G := G)
  refine ⟨m.mapOfDiscrete (fun x => e.symm (hT.equiv x).1), hm.mapOfDiscrete φ fun h x => ?_⟩
  rw [hT.equiv_mul_left_of_mem ⟨h, rfl⟩, map_mul,
    e.symm_apply_eq.2 (Subtype.ext (MonoidHom.ofInjective_apply hφ).symm)]

/-- Every subgroup of an amenable discrete group is amenable. -/
instance Amenable.subgroup [Amenable G] (K : Subgroup G) : Amenable K :=
  .of_injective K.subtype K.subtype_injective

section Additive

variable {A B : Type*} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]

/-- An additive group {lean}`B` which embeds by an injective homomorphism in an amenable discrete
additive group is amenable, for every additive-group topology on {lean}`B`. -/
theorem AddAmenable.of_injective [AddAmenable A] (φ : B →+ A) (hφ : Function.Injective φ) :
    AddAmenable B :=
  ⟨.of_injective φ.toMultiplicative fun _ _ hxy =>
    Multiplicative.toAdd.injective (hφ (Multiplicative.ofAdd.injective hxy))⟩

attribute [to_additive existing] Amenable.of_injective

/-- Every additive subgroup of an amenable discrete additive group is amenable. -/
instance AddAmenable.addSubgroup [AddAmenable A] (K : AddSubgroup A) : AddAmenable K :=
  .of_injective K.subtype K.subtype_injective

attribute [to_additive existing] Amenable.subgroup

end Additive

end TauCeti
