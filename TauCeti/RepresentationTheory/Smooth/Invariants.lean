/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Smooth.Abelian
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of smooth representations under subgroups

For a subgroup $`U` of a topological group $`G`, in practice a compact open subgroup of a locally
profinite group, the $`U`-invariants of a representation $`V` of $`G` are Mathlib's invariants of
the restriction, $`V^U`, the invariants of the composite of $`\rho` with the inclusion of $`U`. On
smooth representations this is the functor {forward}`TauCeti.SmoothRep.invariantsFunctor` $`U`
from {name}`TauCeti.SmoothRep` $`A` $`G` to {name}`ModuleCat` $`A`: the inclusion into
{name}`Rep` $`A` $`G`, then restriction to $`U`, then Mathlib's {name}`Rep.invariantsFunctor`. It is
$`A`-linear and left exact, since the inclusion of the smooth representations preserves kernels and
the other two functors preserve limits.

Invariants may be taken in stages. For a normal subgroup $`S` of $`G`, the $`G`-invariants of $`V`
are the $`G / S`-invariants of the representation
{name}`Representation.quotientToInvariants` of $`\rho` and $`S` on $`V^S`. Applied to the
restriction to $`U`, for $`U' \le U` with $`U'` normal in $`U`, this is
$`V^U = (V^{U'})^{U/U'}`: the invariants of the restriction of $`\rho|_U` to
{name}`Subgroup.subgroupOf` of $`U'` and $`U` are the $`U'`-invariants of $`\rho`
({name (scope := "TauCeti.RepresentationTheory.Invariants")}`Representation.invariants_comp_subtype_subgroupOf`).
These statements use no topology, so they live with the other generic results on invariants in
{module -checked}`TauCeti.RepresentationTheory.Invariants`, as
{name (scope := "TauCeti.RepresentationTheory.Invariants")}`Representation.map_subtype_invariants_quotientToInvariants`
and
{name (scope := "TauCeti.RepresentationTheory.Invariants")}`Representation.quotientToInvariantsInvariantsEquiv`.

## Main definitions

* {forward}`TauCeti.SmoothRep.invariantsFunctor` $`U`: the functor $`V \mapsto V^U` on smooth
  representations, with {forward}`TauCeti.SmoothRep.invariantsFunctor_obj` and
  {forward}`TauCeti.SmoothRep.coe_invariantsFunctor_map_hom_apply` describing its objects and maps.

## Main results

* {forward}`TauCeti.SmoothRep.preservesFiniteLimits_invariantsFunctor`: taking $`U`-invariants of
  smooth representations is left exact.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.2, Proposition 6(1) and its proof, p. 14.
-/

public section

open CategoryTheory Limits

universe w u v

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- The functor $`V \mapsto V^U` of {lean}`U`-invariants on smooth representations, for a subgroup
{lean}`U` of {lean}`G` (in practice compact open): the inclusion into {lean}`Rep A G`, then
restriction to {lean}`U`, then Mathlib's {name}`Rep.invariantsFunctor`. Morphisms act by
restriction. -/
noncomputable abbrev invariantsFunctor (U : Subgroup G) : SmoothRep.{w} A G ⥤ ModuleCat.{w} A :=
  ι A G ⋙ Rep.resFunctor U.subtype ⋙ Rep.invariantsFunctor A U

variable {A}

/-- The object {lean}`(invariantsFunctor A U).obj V` is the module $`V^U` of {lean}`U`-invariants of
{lean}`V`. Not a simp lemma: {tactic}`simp` unfolds the abbreviation {name}`invariantsFunctor`
through {name}`Functor.comp_obj` first. -/
theorem invariantsFunctor_obj (U : Subgroup G) (V : SmoothRep.{w} A G) :
    (invariantsFunctor A U).obj V =
      ModuleCat.of A (Representation.invariants (V.obj.ρ.comp U.subtype)) :=
  rfl

/-- The map induced by {lean}`invariantsFunctor A U` on {lean}`U`-invariants is the restriction of
the underlying map of representations. Not a simp lemma: {tactic}`simp` unfolds the abbreviation
{name}`invariantsFunctor` through {name}`Functor.comp_map` first, so use it with {tactic}`rw` or as
a term. -/
theorem coe_invariantsFunctor_map_hom_apply (U : Subgroup G) {V W : SmoothRep.{w} A G}
    (f : V ⟶ W) (v : Representation.invariants (V.obj.ρ.comp U.subtype)) :
    Subtype.val (((invariantsFunctor A U).map f).hom v) = f.hom.hom v :=
  rfl

/-- *Invariants are left exact.* The inclusion {lean}`SmoothRep A G ⥤ Rep A G` preserves kernels,
hence finite limits, while restriction preserves limits and Mathlib's invariants functor is a
right adjoint. -/
instance preservesFiniteLimits_invariantsFunctor [SeparatelyContinuousMul G] (U : Subgroup G) :
    PreservesFiniteLimits (invariantsFunctor.{w} A U) :=
  haveI : PreservesFiniteLimits (ι.{w} A G) := Functor.preservesFiniteLimits_of_preservesKernels _
  inferInstance

end SmoothRep

end TauCeti
