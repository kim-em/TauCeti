/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.K3Surface.Basic
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of K3 surfaces

A K3 surface over a field $`k` stays a K3 surface after every extension of the base field $`K / k`,
separable or not: if $`X \longrightarrow \operatorname{Spec} k` is a K3 surface, then so is
$`X_K = X \times_k K \longrightarrow \operatorname{Spec} K`. Conversely, if $`X_K` is a K3 surface
over $`K`, then $`X` is a K3 surface over $`k`. Each of the defining conditions is checked
separately, in both directions.

* Smoothness of relative dimension two, properness and geometric integrality are stable under
  base change, and they descend along the flat, surjective, quasi-compact morphism
  $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k`.
* Differential forms commute with base change, $`g^* \Omega^2_{X/k} \cong \Omega^2_{X_K/K}` along
  the projection $`g : X_K \longrightarrow X`, and $`g^* \mathcal{O}_X \cong \mathcal{O}_{X_K}`, so
  a trivialization of $`\Omega^2_{X/k}` pulls back to one of $`\Omega^2_{X_K/K}`. Conversely, once
  $`X` is known to be smooth of relative dimension two, proper and integral, the invertible sheaf
  $`\Omega^2_{X/k}` is trivial as soon as its pullback to $`X_K` is, because pullback of line-bundle
  classes along $`X_K \longrightarrow X` is injective
  ({name}`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective`).
* By flat base change, $`H^1(X_K, \mathcal{O}_{X_K}) \cong K \otimes_k H^1(X, \mathcal{O}_X)`, which
  vanishes exactly when $`H^1(X, \mathcal{O}_X)` does.

The base change is stated for an arbitrary cartesian square over
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k`. Taking $`K = k`, a cartesian square
over the identity of $`\operatorname{Spec} k` is an isomorphism over $`k`, so being a K3 surface is
invariant under isomorphisms of schemes over $`k`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.IsK3.of_isPullback`: the base change of a K3 surface along a
  field extension, given as a cartesian square, is a K3 surface;
* {forward}`TauCeti.AlgebraicGeometry.IsK3.pullback_snd`: the same for the fibre product
  $`X \times_{\operatorname{Spec} k} \operatorname{Spec} K`;
* {forward}`TauCeti.AlgebraicGeometry.isK3_iff_of_isPullback`: a scheme over $`k` is a K3 surface
  exactly when its base change along a field extension, given as a cartesian square, is one;
* {forward}`TauCeti.AlgebraicGeometry.isK3_fieldExtension_iff`: the same for the fibre product
  $`X \times_{\operatorname{Spec} k} \operatorname{Spec} K`;
* {forward}`TauCeti.AlgebraicGeometry.isK3_comp_iff`: for an isomorphism
  $`e : X' \longrightarrow X`, $`e \gg f` is a K3 surface exactly when $`f` is.

## References

* D. Huybrechts, _Lectures on K3 Surfaces_, Chapter 1, Definition 1.1, and Chapter 17, §2.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{u}}
  {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of K)} {g : X' ⟶ X}

/-- *A K3 surface stays a K3 surface after extension of the base field.* If
$`f : X \longrightarrow \operatorname{Spec} k` is a K3 surface and {lean}`X'` is the base change of
{lean}`X` along $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k` for a field extension
$`K / k`, given as a cartesian square with projection $`g : X' \longrightarrow X`, then
$`X' \longrightarrow \operatorname{Spec} K` is a K3 surface. The extension is arbitrary; it need not
be algebraic or separable. Huybrechts, _Lectures on K3 Surfaces_, Chapter 17, §2.1. -/
theorem IsK3.of_isPullback
    (H : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (h : IsK3 k f) :
    IsK3 K f' := by
  -- The base change isomorphisms for differential forms and cohomology are stated for the
  -- structure morphisms of `Over` instances; for these instances `X ↘ Spec k` is `f` and
  -- `X' ↘ Spec K` is `f'`.
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : X'.Over (Spec (.of K)) := ⟨f'⟩
  have H' : IsPullback g (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := H
  have : IsProper f := h.isProper
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨e⟩ := h.nonempty_differentialFormsIso
  refine ⟨MorphismProperty.of_isPullback H h.smoothOfRelativeDimension,
    MorphismProperty.of_isPullback H h.isProper,
    MorphismProperty.of_isPullback H h.geometricallyIntegral,
    ⟨(differentialFormsBaseChangeIso H' 2).symm ≪≫ (Scheme.Modules.pullback g).mapIso e ≪≫
      pullbackObjUnitIso g⟩, ?_⟩
  exact (subsingleton_cohomology_unit_iff_of_isPullback H' 1).2 h.subsingleton_cohomology_one

/-- *Being a K3 surface is preserved and reflected by extension of the base field.* If {lean}`X'` is
the base change of {lean}`X` along $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k`
for a field extension $`K / k`, given as a cartesian square, then
$`X' \longrightarrow \operatorname{Spec} K` is a K3 surface exactly when
$`X \longrightarrow \operatorname{Spec} k` is. The extension is arbitrary; it need not be algebraic
or separable. Huybrechts, _Lectures on K3 Surfaces_, Chapter 17, §2.1. -/
theorem isK3_iff_of_isPullback
    (H : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    IsK3 K f' ↔ IsK3 k f := by
  refine ⟨fun h ↦ ?_, IsK3.of_isPullback H⟩
  -- As in `IsK3.of_isPullback`, the base change isomorphisms are stated for the structure
  -- morphisms of `Over` instances; for these instances `X ↘ Spec k` is `f` and `X' ↘ Spec K` is
  -- `f'`, so `H'` is `H` up to definitional unfolding.
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : X'.Over (Spec (.of K)) := ⟨f'⟩
  have H' : IsPullback g (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := H
  -- Smoothness of relative dimension two, properness and geometric integrality descend along the
  -- flat, surjective, quasi-compact morphism `Spec K ⟶ Spec k`.
  have : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip
      h.smoothOfRelativeDimension
  have : IsProper f :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact H.flip h.isProper
  have : GeometricallyIntegral f := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective) H.flip inferInstance h.geometricallyIntegral
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  refine ⟨‹_›, ‹_›, ‹_›, ?_,
    (subsingleton_cohomology_unit_iff_of_isPullback H' 1).1 h.subsingleton_cohomology_one⟩
  -- The invertible sheaf `Ω²_{X/k}` becomes trivial over `K`, so it is trivial: line-bundle
  -- classes on the proper integral `k`-scheme `X` are detected after extension of the base field.
  have : SmoothOfRelativeDimension 2 (X' ↘ Spec (.of K)) := h.smoothOfRelativeDimension
  obtain ⟨e'⟩ := h.nonempty_differentialFormsIso
  have hL : LineBundleClass.pullback g (LineBundleClass.mk (X.canonicalBundle k 2)) =
      LineBundleClass.pullback g 1 := by
    rw [LineBundleClass.pullback_mk_canonicalBundle H', LineBundleClass.pullback_one]
    exact LineBundleClass.mk_eq_one_iff.2 ⟨eqToIso (Scheme.canonicalBundle_obj K X' 2) ≪≫ e'⟩
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.1 (LineBundleClass.pullback_injective H hL)
  exact ⟨eqToIso (Scheme.canonicalBundle_obj k X 2).symm ≪≫ e⟩

/-- *A K3 surface stays a K3 surface after extension of the base field*, for the fibre product
$`X \times_{\operatorname{Spec} k} \operatorname{Spec} K` with its second projection to
$`\operatorname{Spec} K`. -/
theorem IsK3.pullback_snd (h : IsK3 k f) :
    IsK3 K (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  h.of_isPullback (IsPullback.of_hasPullback _ _)

/-- *Being a K3 surface is invariant under isomorphisms over the base field.* For an isomorphism of
schemes $`e : X' \longrightarrow X` and $`f : X \longrightarrow \operatorname{Spec} k`, the
composite $`e \gg f` is a K3 surface exactly when {lean}`f` is. -/
theorem isK3_comp_iff (e : X' ⟶ X) [IsIso e] (f : X ⟶ Spec (.of k)) :
    IsK3 k (e ≫ f) ↔ IsK3 k f := by
  -- A commutative square over the identity of `Spec k` whose top side is an isomorphism is
  -- cartesian, so `IsK3.of_isPullback` applies with `K = k`.
  have key {Y Y' : Scheme.{u}} (e : Y' ⟶ Y) [IsIso e] (f : Y ⟶ Spec (.of k)) (h : IsK3 k f) :
      IsK3 k (e ≫ f) := by
    -- With `f` and `e ≫ f` as structure morphisms, `e` is a morphism over `Spec k`.
    let : Y.Over (Spec (.of k)) := ⟨f⟩
    let : Y'.Over (Spec (.of k)) := ⟨e ≫ f⟩
    have : e.IsOver (Spec (.of k)) := ⟨rfl⟩
    exact h.of_isPullback (e.isPullback_specMap_algebraMap_self k)
  refine ⟨fun h ↦ ?_, key e f⟩
  simpa using key (inv e) _ h

/-- *Being a K3 surface is preserved and reflected by every extension of the base field*, including
purely inseparable ones: the base change
$`X \times_{\operatorname{Spec} k} \operatorname{Spec} K \longrightarrow \operatorname{Spec} K` is a
K3 surface exactly when $`X \longrightarrow \operatorname{Spec} k` is. Huybrechts, _Lectures on K3
Surfaces_, Chapter 17, §2.1. -/
theorem isK3_fieldExtension_iff (k K : Type u) [Field k] [Field K] [Algebra k K]
    (f : X ⟶ Spec (.of k)) :
    IsK3 K (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔ IsK3 k f :=
  isK3_iff_of_isPullback (IsPullback.of_hasPullback _ _)

end TauCeti.AlgebraicGeometry
