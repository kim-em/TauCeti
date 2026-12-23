/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Affine

import TauCeti.CategoryTheory.Sites.Sieves.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The quasi-compact small Nisnevich site

Let $`X` be a scheme. The category {forward_lean}`AlgebraicGeometry.Scheme.QcEtale X` is the full
subcategory of the category {forward_lean}`AlgebraicGeometry.Scheme.Etale X` of étale $`X`-schemes
on the objects whose structure morphism is quasi-compact. It is the basis on which the Nisnevich
sheaf condition is tested by elementary distinguished squares (Morel–Voevodsky, §3.1, Proposition
1.4); it contains the identity of $`X` and the empty étale $`X`-scheme, but not, for example, an
infinite coproduct of points over a point.

When $`X` is quasi-separated, every affine scheme étale over $`X` is quasi-compact over $`X`, so
every étale $`X`-scheme is Zariski-covered by objects of
{forward_lean}`AlgebraicGeometry.Scheme.QcEtale X`: the inclusion
{forward_lean}`CategoryTheory.Functor (AlgebraicGeometry.Scheme.QcEtale X) (AlgebraicGeometry.Scheme.Etale X)`
is cover-dense for the small Nisnevich topology, and
{forward_lean}`AlgebraicGeometry.Scheme.QcEtale X` carries the induced topology
{forward_lean}`AlgebraicGeometry.Scheme.qcNisnevichTopology X`, whose covering families are again
those whose underlying morphisms of schemes form a Nisnevich covering, and
{forward_lean}`AlgebraicGeometry.Scheme.QcEtale X` is a dense subsite of the small Nisnevich site.

## Main declarations

* {forward_lean}`AlgebraicGeometry.Scheme.QcEtale X`: the full subcategory of
  {forward_lean}`AlgebraicGeometry.Scheme.Etale X` on quasi-compact structure morphisms, with the
  inclusion {forward_lean}`AlgebraicGeometry.Scheme.QcEtale.ι X`.
* {forward}`AlgebraicGeometry.Scheme.QcEtale.isCoverDense_smallNisnevichTopology`: for
  quasi-separated $`X`, the inclusion is cover-dense for the small Nisnevich topology.
* {forward_lean}`AlgebraicGeometry.Scheme.qcNisnevichTopology X`: the topology on
  {forward_lean}`AlgebraicGeometry.Scheme.QcEtale X` induced from the small Nisnevich topology, with
  {forward (full := AlgebraicGeometry.Scheme.mem_qcNisnevichTopology_iff)}`mem_qcNisnevichTopology_iff`
  and
  {forward (full := AlgebraicGeometry.Scheme.ofArrows_mem_qcNisnevichTopology_iff)}`ofArrows_mem_qcNisnevichTopology_iff`.

## References

* F. Morel and V. Voevodsky, _𝔸¹-homotopy theory of schemes_, Publ. Math. IHÉS 90 (1999),
  §3.1, Proposition 1.4.
-/

public noncomputable section

universe u

open CategoryTheory Limits MorphismProperty TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The property of an étale {lean}`X`-scheme that its structure morphism is quasi-compact. -/
def isQuasiCompactEtale : ObjectProperty X.Etale :=
  fun U ↦ QuasiCompact U.hom

variable {X} in
/-- An étale {lean}`X`-scheme belongs to {lean}`isQuasiCompactEtale X` exactly when its structure
morphism is quasi-compact. -/
theorem isQuasiCompactEtale_iff (U : X.Etale) : isQuasiCompactEtale X U ↔ QuasiCompact U.hom :=
  Iff.rfl

/-- The *quasi-compact small étale site* of {lean}`X`: the full subcategory of the category
{lean}`X.Etale` of étale {lean}`X`-schemes on the objects whose structure morphism is quasi-compact.
-/
@[expose] def QcEtale : Type (u + 1) :=
  (isQuasiCompactEtale X).FullSubcategory

instance : Category X.QcEtale :=
  inferInstanceAs (Category (isQuasiCompactEtale X).FullSubcategory)

namespace QcEtale

/-- The inclusion of the quasi-compact small étale site into the small étale site. -/
@[expose] def ι : X.QcEtale ⥤ X.Etale :=
  (isQuasiCompactEtale X).ι

instance : (ι X).Full :=
  inferInstanceAs (isQuasiCompactEtale X).ι.Full

instance : (ι X).Faithful :=
  inferInstanceAs (isQuasiCompactEtale X).ι.Faithful

variable {X}

/-- An étale and quasi-compact morphism $`f : U \longrightarrow X`, as an object of
{lean}`X.QcEtale`. Its body is exposed, as for Mathlib's {name}`AffineEtale.mk`, so that morphisms
out of and into {lean}`mk f` can be built directly from morphisms of schemes over {lean}`X`. -/
@[expose]
def mk {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [QuasiCompact f] : X.QcEtale :=
  ⟨MorphismProperty.Over.mk ⊤ f ‹_›, ‹_›⟩

@[simp]
lemma ι_obj_mk {U : Scheme.{u}} (f : U ⟶ X) [Etale f] [QuasiCompact f] :
    (ι X).obj (mk f) = MorphismProperty.Over.mk ⊤ f ‹_› :=
  (rfl)

instance quasiCompact_ι_obj_hom (U : X.QcEtale) : QuasiCompact ((ι X).obj U).hom :=
  U.property

/-- A morphism of étale {lean}`X`-schemes between objects of {lean}`X.QcEtale` is a morphism of
{lean}`X.QcEtale`. Its body is exposed so that the underlying morphism of schemes of {lean}`homMk f`
is definitionally that of {lean}`f`: families of such morphisms appear in
{name}`IsNisnevichCovering`, whose sources depend on the family, so {forward}`ι_map_homMk` cannot be
used to rewrite them there. -/
@[expose]
def homMk {U V : X.QcEtale} (f : (ι X).obj U ⟶ (ι X).obj V) : U ⟶ V :=
  ObjectProperty.homMk f

@[simp]
lemma ι_map_homMk {U V : X.QcEtale} (f : (ι X).obj U ⟶ (ι X).obj V) : (ι X).map (homMk f) = f :=
  (rfl)

@[simp]
lemma homMk_ι_map {U V : X.QcEtale} (f : U ⟶ V) : homMk ((ι X).map f) = f :=
  (rfl)

/-- Morphisms of {lean}`X.QcEtale` are determined by their images in {lean}`X.Etale`. -/
@[ext]
lemma hom_ext {U V : X.QcEtale} {f g : U ⟶ V} (h : (ι X).map f = (ι X).map g) : f = g :=
  (ι X).map_injective h

/-- Over a quasi-separated scheme, every étale {lean}`X`-scheme has a Nisnevich covering by objects
of {lean}`X.QcEtale`: the members of an affine open cover, which are quasi-compact over {lean}`X`
because their sources are affine. -/
theorem exists_mem_smallNisnevichTopology [QuasiSeparatedSpace X] (V : X.Etale) :
    ∃ (ι' : Type u) (U : ι' → X.QcEtale) (f : ∀ i, (ι X).obj (U i) ⟶ V),
      Sieve.ofArrows _ f ∈ X.smallNisnevichTopology V := by
  obtain ⟨ι', U, f, hf⟩ := AffineEtale.exists_mem_smallNisnevichTopology V
  -- The source of `(AffineEtale.Spec X).obj (U i)` is `Spec` of a ring, hence compact.
  have (i : ι') : QuasiCompact ((AffineEtale.Spec X).obj (U i)).hom :=
    quasiCompact_of_compactSpace (X := Spec (U i).left.unop) (Y := X) _
  -- `(ι X).obj (mk A.hom)` is `Over.mk ⊤ A.hom _`, which is `A` by structure eta, so `f` and `hf`
  -- apply unchanged.
  exact ⟨ι', fun i ↦ mk ((AffineEtale.Spec X).obj (U i)).hom, f, hf⟩

instance isCoverDense_smallNisnevichTopology [QuasiSeparatedSpace X] :
    (ι X).IsCoverDense X.smallNisnevichTopology where
  is_cover V := by
    obtain ⟨ι', U, f, hf⟩ := exists_mem_smallNisnevichTopology V
    refine GrothendieckTopology.superset_covering _ ?_ hf
    rw [Sieve.ofArrows_le_iff]
    exact fun i ↦ Presieve.in_coverByImage _ (f i)

end QcEtale

/-- The *quasi-compact small Nisnevich site* of {lean}`X`: the topology on {lean}`X.QcEtale` induced
by the inclusion from the small Nisnevich topology. Its covering sieves are described by
{forward}`mem_qcNisnevichTopology_iff` when {lean}`X` is quasi-separated, where the inclusion is
cover-dense. -/
def qcNisnevichTopology : GrothendieckTopology X.QcEtale :=
  (QcEtale.ι X).inducedTopology X.smallNisnevichTopology

theorem qcNisnevichTopology_def :
    X.qcNisnevichTopology = (QcEtale.ι X).inducedTopology X.smallNisnevichTopology :=
  (rfl)

variable {X} [QuasiSeparatedSpace X]

/-- A sieve is a covering sieve for the quasi-compact Nisnevich topology if and only if its image
in {lean}`X.Etale` is a covering sieve for the small Nisnevich topology. -/
@[simp]
theorem mem_qcNisnevichTopology_iff {U : X.QcEtale} (R : Sieve U) :
    R ∈ X.qcNisnevichTopology U ↔
      R.functorPushforward (QcEtale.ι X) ∈ X.smallNisnevichTopology ((QcEtale.ι X).obj U) :=
  Functor.mem_inducedTopology_iff_of_isCoverDense _ _ R

/-- The sieve generated by a family of morphisms of {lean}`X.QcEtale` is a covering sieve for the
quasi-compact Nisnevich topology if and only if the underlying morphisms of schemes form a Nisnevich
covering. It takes precedence over {name}`mem_qcNisnevichTopology_iff` in {tactic}`simp`. -/
@[simp 1100]
theorem ofArrows_mem_qcNisnevichTopology_iff {U : X.QcEtale} {ι' : Type*}
    {V : ι' → X.QcEtale} (f : ∀ i, V i ⟶ U) :
    Sieve.ofArrows V f ∈ X.qcNisnevichTopology U ↔
      IsNisnevichCovering (fun i ↦ ((QcEtale.ι X).map (f i)).left) := by
  rw [mem_qcNisnevichTopology_iff, Sieve.functorPushforward_ofArrows,
    ofArrows_mem_smallNisnevichTopology_iff]

instance QcEtale.isDenseSubsite_qcNisnevichTopology :
    Functor.IsDenseSubsite X.qcNisnevichTopology X.smallNisnevichTopology (QcEtale.ι X) := by
  rw [qcNisnevichTopology_def]
  infer_instance

end AlgebraicGeometry.Scheme
