/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Étale paths and connected components

An étale path between geometric points $`x : \operatorname{Spec} \Omega \longrightarrow S` and
$`y : \operatorname{Spec} \Omega' \longrightarrow S` of a scheme $`S` is an isomorphism
$`\operatorname{fiber}(x) \cong \operatorname{fiber}(y)` of geometric fibre functors
({name}`TauCeti.FiniteEtaleScheme.fiber`). Over a connected base any two geometric points are
joined by an étale path ({name}`TauCeti.FiniteEtaleScheme.nonempty_fiber_iso`). This file treats
disconnected bases.

An open and closed subset $`U` of $`S` is a finite étale $`S`-scheme, whose geometric fibre at $`x`
is a point if $`x` lies in $`U` and is empty otherwise. Hence no étale path joins a point of $`U` to
a point outside $`U`. Conversely, if $`x` and $`y` both factor through a connected $`S`-scheme $`T`,
an étale path in $`T` is carried to an étale path in $`S` by base change along
$`T \longrightarrow S`. Applying this to the connected component of $`x`, with its reduced induced
scheme structure, shows that geometric points of the same connected component are joined by an étale
path. When that component is open, this characterises the geometric points joined to $`x` by an
étale path.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.isEmpty_fiber_iso_of_isClopen`: geometric points separated by
  an open and closed subset of the base are not joined by an étale path.
* {forward}`TauCeti.FiniteEtaleScheme.nonempty_fiber_iso_of_mem_connectedComponent`: geometric
  points of the same connected component are joined by an étale path.
* {forward}`TauCeti.FiniteEtaleScheme.nonempty_fiber_iso_iff_mem_connectedComponent_of_isOpen`: if
  the connected component of $`x` is open, a geometric point is joined to $`x` by an étale path if
  and only if it lies in that component.
* {forward}`TauCeti.FiniteEtaleScheme.nonempty_fiber_iso_iff_mem_connectedComponent`: if the base is
  locally connected, for instance locally Noetherian, two geometric points are joined by an étale
  path if and only if they lie in the same connected component.

## References

* A. Grothendieck, _SGA 1_, Exposé V, §§5–7.
* The Stacks Project, Section 58.5 (tag 0BL8), _Finite étale covers of schemes_.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- Geometric points {lean}`x` and {lean}`y` separated by an open and closed subset {lean}`U` of the
base are not joined by an étale path: the geometric fibres of {lean}`U`, as a finite étale
{lean}`S`-scheme, are a point at {lean}`x` and empty at {lean}`y`. -/
theorem isEmpty_fiber_iso_of_isClopen {U : Set S} (hU : IsClopen U) {x : Spec (.of Ω) ⟶ S}
    {y : Spec (.of Ω') ⟶ S} (hx : x default ∈ U) (hy : y default ∉ U) :
    IsEmpty (fiber x ≅ fiber y) := by
  refine ⟨fun e ↦ hy ?_⟩
  let V : S.Opens := ⟨U, hU.isOpen⟩
  have : IsClosedImmersion V.ι :=
    (Scheme.Opens.isClosedImmersion_ι_iff V).mpr hU.isClosed
  obtain ⟨a⟩ := (nonempty_fiber_obj_ofHom_ι_iff V x).mpr hx
  exact (nonempty_fiber_obj_ofHom_ι_iff V y).mp ⟨e.hom.app _ a⟩

/-- Geometric points that factor through a connected {lean}`S`-scheme {lean}`T` are joined by an
étale path: base change along $`T \longrightarrow S` carries an étale path in {lean}`T` to one in
{lean}`S`. -/
theorem nonempty_fiber_comp_iso {T : Scheme.{u}} [ConnectedSpace T] (f : T ⟶ S)
    (x : Spec (.of Ω) ⟶ T) (y : Spec (.of Ω') ⟶ T) : Nonempty (fiber (x ≫ f) ≅ fiber (y ≫ f)) :=
  (nonempty_fiber_iso x y).map fun e ↦
    (pullbackCompFiberIso f x).symm ≪≫ Functor.isoWhiskerLeft (pullback f) e ≪≫
      pullbackCompFiberIso f y

/-- Geometric points {lean}`x` and {lean}`y` of the same connected component of the base are joined
by an étale path: both factor through the connected component with its reduced induced scheme
structure, since $`\operatorname{Spec} \Omega` and $`\operatorname{Spec} \Omega'` are reduced. -/
theorem nonempty_fiber_iso_of_mem_connectedComponent {x : Spec (.of Ω) ⟶ S}
    {y : Spec (.of Ω') ⟶ S} (hy : y default ∈ connectedComponent (x default)) :
    Nonempty (fiber x ≅ fiber y) := by
  let I := Scheme.IdealSheafData.vanishingIdeal
    ⟨connectedComponent (x default), isClosed_connectedComponent⟩
  have hker {Ω'' : Type u} [Field Ω''] (z : Spec (.of Ω'') ⟶ S)
      (hz : z default ∈ connectedComponent (x default)) : I.subschemeι.ker ≤ z.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset z
      (by rwa [Set.range_unique, Set.singleton_subset_iff])
  let x' := IsClosedImmersion.lift _ x (hker x mem_connectedComponent)
  have : ConnectedSpace I.subscheme := by
    refine connectedSpace_iff_univ.mpr ⟨⟨x' default, trivial⟩,
      I.subschemeι.isClosedEmbedding.isInducing.isPreconnected_image.mp ?_⟩
    rw [Set.image_univ, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact isPreconnected_connectedComponent
  have := nonempty_fiber_comp_iso I.subschemeι x' (IsClosedImmersion.lift _ y (hker y hy))
  rwa [IsClosedImmersion.lift_fac, IsClosedImmersion.lift_fac] at this

/-- If the connected component of {lean}`x` is open, a geometric point {lean}`y` is joined to
{lean}`x` by an étale path if and only if it lies in that component. -/
theorem nonempty_fiber_iso_iff_mem_connectedComponent_of_isOpen {x : Spec (.of Ω) ⟶ S}
    {y : Spec (.of Ω') ⟶ S} (hC : IsOpen (connectedComponent (x default))) :
    Nonempty (fiber x ≅ fiber y) ↔ y default ∈ connectedComponent (x default) :=
  ⟨fun ⟨e⟩ ↦ by_contra fun hy ↦ (isEmpty_fiber_iso_of_isClopen ⟨isClosed_connectedComponent, hC⟩
      mem_connectedComponent hy).false e,
    nonempty_fiber_iso_of_mem_connectedComponent⟩

/-- Over a locally connected base, for instance a locally Noetherian one
({name (scope := "TauCeti.AlgebraicGeometry.Noetherian")}`TauCeti.AlgebraicGeometry.locallyConnectedSpace_of_isLocallyNoetherian`),
two geometric points are joined by an étale path if and only if they lie in the same connected
component. In particular, geometric points of different connected components admit no étale path. -/
theorem nonempty_fiber_iso_iff_mem_connectedComponent [LocallyConnectedSpace S]
    {x : Spec (.of Ω) ⟶ S} {y : Spec (.of Ω') ⟶ S} :
    Nonempty (fiber x ≅ fiber y) ↔ y default ∈ connectedComponent (x default) :=
  nonempty_fiber_iso_iff_mem_connectedComponent_of_isOpen isOpen_connectedComponent

end TauCeti.FiniteEtaleScheme
