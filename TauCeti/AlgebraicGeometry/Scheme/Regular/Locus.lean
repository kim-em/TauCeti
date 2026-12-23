/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.JacobsonSpace
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.RegularLocalRing.Locus
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.SerreCondition.Normal
import TauCeti.RingTheory.Smooth.Regular
import scripts.DocRoles

set_option doc.verso true

/-!
# The regular locus of a scheme

The regular locus {forward_lean (ns := AlgebraicGeometry)}`Scheme.regularLocus X` of a scheme $`X`
is the set of points of $`X` whose local ring is a regular local ring. On $`\operatorname{Spec} R`
it is the regular locus {name}`TauCeti.Excellence.regularLocus` $`R` of the ring $`R`, étale
morphisms and open immersions identify regular loci, and a locally Noetherian scheme is regular
exactly when its regular locus is everything.

For $`X` locally of finite type over a perfect field $`k`, the regular locus is the smooth locus of
the structure morphism $`X \longrightarrow \operatorname{Spec} k` (The Stacks Project, Section
10.140). For any morphism $`f : X \longrightarrow Y` locally of finite presentation and smooth at
$`x`, the local ring of $`X` at $`x` is essentially of finite type and formally smooth over the
local ring of $`Y` at $`f(x)`, so it is regular when the latter is
({name}`TauCeti.IsRegularLocalRing.of_formallySmooth`). Conversely, over a perfect field every
regular point is smooth
({name}`AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_isRegularLocalRing_stalk`), since a regular
local ring essentially of finite type over $`k` is formally smooth over $`k`. Perfectness cannot be
dropped: over $`\mathbb{F}_p(t)` with $`p` an odd prime, the curve $`y^2 = x^p - t` is regular at
its point $`y = 0` but not smooth there. In particular the regular locus over a perfect field is
open, which fails for general locally Noetherian schemes (Stacks, Section 15.48).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.regularLocus`: the points of $`X` with regular local ring.
* {forward}`AlgebraicGeometry.Scheme.regularLocus_Spec`: on $`\operatorname{Spec} R` it is the
  regular locus of $`R`.
* {forward}`AlgebraicGeometry.Scheme.Hom.mem_regularLocus_of_mem_smoothLocus`: a point at which a
  morphism is smooth and whose image is regular is regular.
* {forward}`AlgebraicGeometry.Scheme.Hom.preimage_regularLocus`: flat, formally unramified morphisms
  locally of finite type (for instance étale morphisms and open immersions) identify regular loci.
* {forward}`TauCeti.AlgebraicGeometry.isRegular_iff_regularLocus_eq_univ`: a locally Noetherian
  scheme is regular exactly when its regular locus is everything.
* {forward}`AlgebraicGeometry.Scheme.Hom.regularLocus_eq_smoothLocus`: over a perfect field, the
  regular locus of a scheme locally of finite type is the smooth locus of its structure morphism.
* {forward}`AlgebraicGeometry.Scheme.Hom.smooth_iff_isRegularLocalRing_closedPoints`: over a perfect
  field, a scheme locally of finite type is smooth exactly when its local rings at closed points are
  regular.
* {forward}`AlgebraicGeometry.IsAffineOpen.mem_regularLocus_of_mem_minimalPrimes_span_singleton`: on
  an affine open of a normal locally Noetherian scheme, the sections are regular at every minimal
  prime over a principal ideal.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The _regular locus_ of a scheme {lean}`X`: the points of {lean}`X` whose local ring is a regular
local ring. It need not be open (Stacks, Section 15.48). -/
def regularLocus (X : Scheme.{u}) : Set X :=
  {x | IsRegularLocalRing (X.presheaf.stalk x)}

variable {X : Scheme.{u}}

@[simp]
theorem mem_regularLocus {x : X} :
    x ∈ X.regularLocus ↔ IsRegularLocalRing (X.presheaf.stalk x) :=
  Iff.rfl

/-- The regular locus of {lean}`X` is everything exactly when all local rings of {lean}`X` are
regular. -/
theorem regularLocus_eq_univ_iff :
    X.regularLocus = Set.univ ↔ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
  Set.eq_univ_iff_forall

/-- The regular locus of a regular scheme is everything. -/
theorem regularLocus_eq_univ [IsRegular X] : X.regularLocus = Set.univ :=
  regularLocus_eq_univ_iff.mpr inferInstance

/-- The regular locus of {lean}`Spec R` is the regular locus of the ring {lean}`R`: the local ring
of {lean}`Spec R` at a prime $`p` is $`R_p`. -/
theorem regularLocus_Spec (R : CommRingCat.{u}) :
    (Spec R).regularLocus = Excellence.regularLocus R := by
  ext x
  exact (isRegularLocalRing_stalk_Spec_iff R x).trans
    (Excellence.mem_regularLocus (p := (x : PrimeSpectrum R))).symm

/-- A flat, formally unramified morphism $`f : X \longrightarrow Y` locally of finite type (for
instance an étale morphism or an open immersion) identifies the regular locus of {lean}`X` with the
preimage of the regular locus of {lean}`Y`. -/
theorem Hom.preimage_regularLocus {Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [FormallyUnramified f]
    [LocallyOfFiniteType f] :
    f ⁻¹' Y.regularLocus = X.regularLocus := by
  ext x
  exact f.isRegularLocalRing_stalk_iff_of_flat_of_formallyUnramified x

/-- *Smooth points over regular points are regular.* Let $`f : X \longrightarrow Y` be locally of
finite presentation and smooth at {lean}`x`. If the local ring of {lean}`Y` at {lean}`f x` is
regular, then so is the local ring of {lean}`X` at {lean}`x`: it is essentially of finite type and
formally smooth over the local ring of {lean}`Y` at {lean}`f x`. -/
theorem Hom.mem_regularLocus_of_mem_smoothLocus {Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] {x : X} (hx : x ∈ f.smoothLocus)
    (hfx : f x ∈ Y.regularLocus) : x ∈ X.regularLocus := by
  let := (f.stalkMap x).hom.toAlgebra
  have := f.essFiniteType_stalkMap_toAlgebra x
  have := f.mem_smoothLocus_iff_formallySmooth_stalkMap_toAlgebra.mp hx
  have : IsRegularLocalRing (Y.presheaf.stalk (f x)) := hfx
  exact IsRegularLocalRing.of_formallySmooth (R := Y.presheaf.stalk (f x))

/-- *Regular points over a perfect field are smooth points.* Let {lean}`k` be a perfect field and
$`f : X \longrightarrow \operatorname{Spec} k` locally of finite type. The local ring of {lean}`X`
at {lean}`x` is regular exactly when {lean}`f` is smooth at {lean}`x` (The Stacks Project, Section
10.140). -/
theorem Hom.mem_regularLocus_iff_mem_smoothLocus {k : Type u} [Field k] [PerfectField k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {x : X} :
    x ∈ X.regularLocus ↔ x ∈ f.smoothLocus :=
  ⟨fun (_ : IsRegularLocalRing _) ↦ f.mem_smoothLocus_of_isRegularLocalRing_stalk,
    fun h ↦ f.mem_regularLocus_of_mem_smoothLocus h (isRegularLocalRing_stalk_Spec _ _)⟩

/-- *The regular locus over a perfect field is the smooth locus.* If {lean}`k` is a perfect field
and $`f : X \longrightarrow \operatorname{Spec} k` is locally of finite type, the points of
{lean}`X` with regular local ring are exactly the points at which {lean}`f` is smooth. -/
theorem Hom.regularLocus_eq_smoothLocus {k : Type u} [Field k] [PerfectField k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    X.regularLocus = f.smoothLocus := by
  ext x
  exact f.mem_regularLocus_iff_mem_smoothLocus

/-- *Smoothness over a perfect field is tested at closed points.* If {lean}`k` is a perfect field
and $`f : X \longrightarrow \operatorname{Spec} k` is locally of finite type, then {lean}`f` is
smooth exactly when the local ring of {lean}`X` at every closed point is regular (The Stacks
Project, Lemma 33.25.8, tag 0B8X, for reduced {lean}`X`). -/
theorem Hom.smooth_iff_isRegularLocalRing_closedPoints {k : Type u} [Field k] [PerfectField k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ ∀ x ∈ closedPoints X, IsRegularLocalRing (X.presheaf.stalk x) := by
  refine ⟨fun _ x _ ↦ ?_, fun h ↦ ?_⟩
  · have hx : x ∈ f.smoothLocus := f.smoothLocus_eq_top ▸ TopologicalSpace.Opens.mem_top x
    exact f.mem_regularLocus_iff_mem_smoothLocus.mpr hx
  · have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
    exact f.smooth_of_closedPoints_subset_smoothLocus fun x hxc ↦
      f.mem_regularLocus_iff_mem_smoothLocus.mp (h x hxc)

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A locally Noetherian scheme is regular exactly when its regular locus is everything. -/
theorem isRegular_iff_regularLocus_eq_univ [IsLocallyNoetherian X] :
    IsRegular X ↔ X.regularLocus = Set.univ := by
  rw [Scheme.regularLocus_eq_univ_iff, isRegular_iff_forall_stalk]
  exact and_iff_right ‹_›

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.IsAffineOpen

variable {X : Scheme.{u}}

/-- Over an affine open {lean}`U` of a normal locally Noetherian scheme, the sections are regular at
every minimal prime over a principal ideal: such a prime has height at most one, and a normal
Noetherian ring satisfies Serre's condition $`(R_1)`. -/
theorem mem_regularLocus_of_mem_minimalPrimes_span_singleton [IsLocallyNoetherian X]
    [IsNormalScheme X] {U : X.Opens} (hU : IsAffineOpen U) {a : Γ(X, U)} (q : PrimeSpectrum Γ(X, U))
    (hq : q.asIdeal ∈ (Ideal.span {a}).minimalPrimes) :
    q ∈ Excellence.regularLocus Γ(X, U) := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  -- The normal ring `Γ(X, U)` satisfies `(R₁)`, and `q` has height at most one.
  have hR := satisfiesSerreR_one_of_forall_isIntegrallyClosed
    ((isNormalScheme_Spec_iff_forall_localization Γ(X, U)).mp
      (isNormalScheme_iff_forall_affineOpens.mp ‹_› ⟨U, hU⟩))
  exact Excellence.mem_regularLocus.mpr <| Ring.satisfiesSerreR_iff.mp hR q.asIdeal <| by
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq

end AlgebraicGeometry.IsAffineOpen
