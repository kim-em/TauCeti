/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth locus of a morphism

For a morphism $`f : X \longrightarrow S` locally of finite presentation, Mathlib's
{name (full := AlgebraicGeometry.Scheme.Hom.smoothLocus)}`Scheme.Hom.smoothLocus` is the open
subscheme of points of $`X` at which $`f` is smooth. This file records that $`f` is smooth on its
smooth locus, and that the smooth locus is preserved by base change: for every
$`g : T \longrightarrow S`, a point of $`X \times_S T` lying over the smooth locus of $`f` lies in
the smooth locus of the projection $`X \times_S T \longrightarrow T`.

Over a perfect field, a reduced scheme locally of finite type is smooth if its
automorphisms over the field act transitively on closed points. This spreads the dense
smooth locus to the whole scheme, following Andrew Yang's proof underlying Mathlib's
{name (scope := "Mathlib.AlgebraicGeometry.Group.Smooth")}`AlgebraicGeometry.smooth_of_grpObj`.

Over an affine base $`\operatorname{Spec} R`, the smooth locus can also be tested directly on the
localizations of affine source charts as $`R`-algebras.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra`: a
  morphism is smooth at a point exactly when its stalk map there is formally smooth.
* {forward}`AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_isSmoothAt`: the affine-base chart
  criterion.
* {forward}`AlgebraicGeometry.Scheme.Hom.smooth_smoothLocus_ι_comp`: the restriction of $`f` to its
  smooth locus is smooth.
* {forward}`AlgebraicGeometry.Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus`: $`f` is smooth on an
  open $`U` exactly when $`U` lies in the smooth locus of $`f`.
* {forward}`TauCeti.AlgebraicGeometry.smooth_smoothLocus_over`: the same for the smooth locus of a
  scheme over $`S`, regarded as a scheme over $`S`.
* {forward}`AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd`: the
  preimage of the smooth locus of $`f` in $`X \times_S T` lies in the smooth locus of
  $`X \times_S T \longrightarrow T`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smooth_of_closedPoints_subset_smoothLocus`: on a Jacobson
  scheme, a morphism locally of finite presentation that is smooth at every closed point is smooth.
* {forward}`AlgebraicGeometry.Scheme.Hom.smooth_of_transitive_on_closedPoints`: a reduced scheme
  locally of finite type over a perfect field is smooth if its automorphisms over the field
  act transitively on closed points.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S T : Scheme.{u}}

/-- A morphism locally of finite presentation is smooth on its smooth locus. -/
instance smooth_smoothLocus_ι_comp (f : X ⟶ S) [LocallyOfFinitePresentation f] :
    Smooth (f.smoothLocus.ι ≫ f) := by
  rw [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq, Scheme.Opens.ι_preimage_self]

/-- A morphism {lean}`f` locally of finite presentation is smooth on an open {lean}`U` exactly when
{lean}`U` lies in the smooth locus of {lean}`f`. -/
theorem smooth_ι_comp_iff_le_smoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (U : X.Opens) : Smooth (U.ι ≫ f) ↔ U ≤ f.smoothLocus := by
  rw [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq, ← top_le_iff]
  exact ⟨fun h x hx ↦ h (Set.mem_univ (⟨x, hx⟩ : U)), fun h x _ ↦ h x.property⟩

/-- *The smooth locus is stable under base change.* For $`f : X \longrightarrow S` locally of finite
presentation and $`g : T \longrightarrow S`, the preimage of the smooth locus of {lean}`f` under the
projection $`X \times_S T \longrightarrow X` lies in the smooth locus of the projection
$`X \times_S T \longrightarrow T`. -/
theorem preimage_smoothLocus_le_smoothLocus_pullback_snd (f : X ⟶ S) (g : T ⟶ S)
    [LocallyOfFinitePresentation f] :
    pullback.fst f g ⁻¹ᵁ f.smoothLocus ≤ (pullback.snd f g).smoothLocus := by
  set V := pullback.fst f g ⁻¹ᵁ f.smoothLocus
  -- `V ⟶ T` is the base change of the restriction of `f` to its smooth locus, so it is smooth.
  have h : IsPullback (pullback.fst f g ∣_ f.smoothLocus) (V.ι ≫ pullback.snd f g)
      (f.smoothLocus.ι ≫ f) g :=
    (isPullback_morphismRestrict _ _).paste_vert (IsPullback.of_hasPullback f g)
  have : Smooth (V.ι ≫ pullback.snd f g) := MorphismProperty.of_isPullback h inferInstance
  intro x hx
  have : (⟨x, hx⟩ : V) ∈ (V.ι ≫ pullback.snd f g).smoothLocus :=
    (smoothLocus_eq_top (V.ι ≫ pullback.snd f g)).ge trivial
  rwa [← preimage_smoothLocus_eq] at this

/-- *Smoothness on a Jacobson scheme is tested at closed points.* If {lean}`X` is a Jacobson scheme
and $`f : X \longrightarrow S` is locally of finite presentation and smooth at every closed point of
{lean}`X`, then {lean}`f` is smooth. -/
theorem smooth_of_closedPoints_subset_smoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [JacobsonSpace X] (h : closedPoints X ⊆ f.smoothLocus) : Smooth f := by
  rw [← smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro hne
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne
    f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  exact hx (h hxc)

/-- A reduced scheme locally of finite type over a perfect field is smooth if its
automorphisms over the field act transitively on closed points. Empty schemes are allowed. -/
theorem smooth_of_transitive_on_closedPoints {k : Type u} [Field k] [PerfectField k]
    (f : X ⟶ Spec (.of k)) [IsReduced X] [LocallyOfFiniteType f]
    (htrans : ∀ y ∈ closedPoints X, ∀ z ∈ closedPoints X,
      ∃ e : X ≅ X, e.hom ≫ f = f ∧ e.hom y = z) : Smooth f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine f.smooth_of_closedPoints_subset_smoothLocus fun y hyc ↦ ?_
  have : Nonempty X := ⟨y⟩
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    f.dense_smoothLocus_of_perfectField.nonempty f.smoothLocus.isOpen.isLocallyClosed
  obtain ⟨e, he, hyz⟩ := htrans y hyc z hzc
  have hz' : y ∈ e.hom ⁻¹ᵁ f.smoothLocus := by
    rw [mem_preimage, hyz]
    exact hz
  simpa only [preimage_smoothLocus_eq, he, SetLike.mem_coe] using hz'

/-- A morphism {lean}`f` locally of finite presentation is smooth at {lean}`x` exactly when the
stalk map at {lean}`x`, as an algebra, is formally smooth. -/
theorem mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {x : X} :
    letI := (f.stalkMap x).hom.toAlgebra
    x ∈ f.smoothLocus ↔ Algebra.FormallySmooth (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  rw [← RingHom.formallySmooth_algebraMap, RingHom.algebraMap_toAlgebra]
  exact f.mem_smoothLocus

/-- Over an affine base, membership in the smooth locus is smoothness of the local algebra of any
affine source neighbourhood, with scalars restricted along
$`R \cong \Gamma(\operatorname{Spec} R, \top)`. -/
theorem mem_smoothLocus_iff_isSmoothAt {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation f]
    {U : X.affineOpens} {x : X} (hx : x ∈ U.val) :
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U.val le_top).hom.toAlgebra
    x ∈ f.smoothLocus ↔ Algebra.IsSmoothAt R (U.property.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let φ := f.appLE ⊤ U.val le_top
  let ψ := (Scheme.ΓSpecIso (.of R)).inv ≫ φ
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  let q := (U.property.primeIdealOf ⟨x, hx⟩).asIdeal
  let A := Localization.AtPrime q
  rw [mem_smoothLocus, formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) U.val U.property le_top
      hx]
  have h := RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (Scheme.ΓSpecIso (.of R)).inv (φ ≫ CommRingCat.ofHom (algebraMap Γ(X, U) A))
  simp only [Algebra.smoothLocus, Set.mem_ofPred_eq, Algebra.IsSmoothAt]
  rw [← RingHom.formallySmooth_algebraMap, ← RingHom.formallySmooth_algebraMap]
  have hφ : (algebraMap Γ(X, U) A).comp φ.hom =
      algebraMap Γ(Spec (.of R), ⊤) A :=
    (IsScalarTower.algebraMap_eq Γ(Spec (.of R), ⊤) Γ(X, U) A).symm
  have hψ : (algebraMap Γ(X, U) A).comp
      (φ.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) = algebraMap R A :=
    (IsScalarTower.algebraMap_eq R Γ(X, U) A).symm
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h
  rw [RingHom.comp_assoc, hψ, hφ] at h
  exact h.symm

end AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- A morphism locally of finite presentation over {lean}`S` is smooth over {lean}`S` on its smooth
locus, with the smooth locus regarded as a scheme over {lean}`S`. -/
instance smooth_smoothLocus_over {X S : Scheme.{u}} [X.Over S]
    [LocallyOfFinitePresentation (X ↘ S)] : Smooth ((X ↘ S).smoothLocus.toScheme ↘ S) :=
  (X ↘ S).smooth_smoothLocus_ι_comp

end TauCeti.AlgebraicGeometry
