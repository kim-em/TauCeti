/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
public import TauCeti.Topology.Sets.Opens
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The ramification, non-étale and branch loci of a morphism of schemes

For a morphism of schemes $`f : X \longrightarrow Y` this file defines three sets:

* {forward (full := AlgebraicGeometry.Scheme.Hom.ramificationLocus)}`Scheme.Hom.ramificationLocus`
  $`f` : {name}`Set` $`X`, the points $`x` at which $`f` is not unramified, that is, at which the
  stalk map $`\mathcal{O}_{Y, f x} \to \mathcal{O}_{X, x}` is not formally unramified;
* {forward (full := AlgebraicGeometry.Scheme.Hom.nonEtaleLocus)}`Scheme.Hom.nonEtaleLocus` $`f` :
  {name}`Set` $`X`, the points with no open neighbourhood on which $`f` is étale, the complement of
  the points at which $`f` is étale in the sense of Stacks, Definition 29.37.1 (02GI);
* {forward (full := AlgebraicGeometry.Scheme.Hom.branchLocus)}`Scheme.Hom.branchLocus` $`f` :
  {name}`Set` $`Y`, the image of the ramification locus.

When the branch locus is closed,
{forward (full := AlgebraicGeometry.Scheme.Hom.branchLocusCompl)}`Scheme.Hom.branchLocusCompl` gives
its complement as an open of $`Y`.

This API reserves
{forward (full := AlgebraicGeometry.Scheme.Hom.ramificationLocus)}`ramificationLocus` for failure of
formal unramifiedness and
{forward (full := AlgebraicGeometry.Scheme.Hom.nonEtaleLocus)}`nonEtaleLocus` for failure of
étaleness. The Stacks Project uses ramification-locus terminology in both settings; the definitions
here fix the distinction used in Stacks, Section 58.21 and SGA 1, Exposé X, Théorème 3.1.

On $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` the ramification locus is the
complement of Mathlib's {name}`Algebra.unramifiedLocus` of $`S` over $`R`, and for $`S` of finite
presentation the non-étale locus is the complement of $`\operatorname{etaleLocus}(R, S)`. For $`f`
locally of finite type, the complement of the ramification locus is the union of the opens on which
$`f` is unramified
({name (full := AlgebraicGeometry.Scheme.Hom.unramifiedAt_iff_stalkMap)}`unramifiedAt_iff_stalkMap`),
so the ramification locus is closed, and so is the branch locus of a universally closed morphism.
The non-étale locus is closed directly from its definition.

The two loci in $`X` differ in general (a closed immersion is unramified but rarely flat), but they
agree for a dominant morphism of integral schemes, locally of finite type, onto a locally Noetherian
normal scheme
({forward (full := AlgebraicGeometry.Scheme.Hom.ramificationLocus_eq_nonEtaleLocus)}`ramificationLocus_eq_nonEtaleLocus`,
SGA 1, Exposé I, 9.5 (ii)). At an unramified point $`x` the morphism is quasi-finite, so
$`\dim \mathcal{O}_{X, x} = \dim \mathcal{O}_{Y, f x}`
({name (full := AlgebraicGeometry.Scheme.Hom.ringKrullDim_stalk_eq_of_quasiFiniteAt)}`Scheme.Hom.ringKrullDim_stalk_eq_of_quasiFiniteAt`),
and an unramified point over a normal local ring of the same dimension is étale
({name (full := AlgebraicGeometry.Scheme.Hom.exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le)}`Scheme.Hom.exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.ramificationLocus_eq_setOf_not_exists`: for $`f` locally of
  finite type, the ramification locus is the complement of the points with an open neighbourhood on
  which $`f` is unramified in Stacks' sense (Definition 29.36.1 (02G4)).
* {forward}`AlgebraicGeometry.Scheme.Hom.mem_nonEtaleLocus_iff_stalkMap`: for $`f` locally of finite
  presentation, $`f` is not étale at $`x` iff its stalk map at $`x` is not both flat and formally
  unramified (Stacks 02GU).
* {forward}`AlgebraicGeometry.Scheme.Hom.isClosed_ramificationLocus`,
  {forward}`AlgebraicGeometry.Scheme.Hom.isClosed_nonEtaleLocus`,
  {forward}`AlgebraicGeometry.Scheme.Hom.isClosed_branchLocus` (for $`f` universally closed and
  locally of finite type, in particular finite, Stacks 01WM).
* {forward}`AlgebraicGeometry.Scheme.Hom.branchLocusCompl` is the open complement of the closed
  branch locus.
* {forward}`AlgebraicGeometry.Scheme.Hom.branchLocus_finite_of_etaleAt_genericPoint`: the branch
  locus is finite when the integral Noetherian source has dimension at most one and the morphism is
  étale near its generic point.
* {forward}`AlgebraicGeometry.Scheme.Hom.etale_morphismRestrict_branchLocusCompl`: for a dominant
  morphism of integral schemes, locally of finite type, with locally Noetherian normal
  target and closed branch locus, the restriction over the complement is étale.
* {forward}`AlgebraicGeometry.Scheme.Hom.etale_morphismRestrict_iff`: the restriction of $`f` over
  an open $`U` is étale iff $`f^{-1} U` does not meet the non-étale locus.
* {forward}`AlgebraicGeometry.Scheme.Hom.nonEtaleLocus_eq_empty_iff`: $`f` is étale iff its
  non-étale locus is empty.
* {forward}`AlgebraicGeometry.Scheme.Hom.ramificationLocus_subset_nonEtaleLocus`.
* {forward}`AlgebraicGeometry.Scheme.Hom.ramificationLocus_eq_nonEtaleLocus`: for a dominant
  morphism of integral schemes, locally of finite type, onto a locally Noetherian normal (for
  instance, regular) scheme, the ramification locus is the non-étale locus.
* {forward}`AlgebraicGeometry.Scheme.Hom.ramificationLocus_specMap`,
  {forward}`AlgebraicGeometry.Scheme.Hom.nonEtaleLocus_specMap`,
  {forward}`AlgebraicGeometry.Scheme.Hom.branchLocus_specMap`: the affine comparisons with
  {name}`Algebra.unramifiedLocus` and {name}`Algebra.etaleLocus`.
* {forward}`RingHom.support_subset_ramificationLocus_specMap`,
  {forward}`AlgHom.ramificationLocus_specMap_subset_zeroLocus`: the ramification locus of
  $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` contains the support of any module
  spanned by the image of a derivation vanishing on $`R`, and lies in the zero locus of any element
  of $`S` annihilating every such derivation.

## References

* [Stacks Project, Definition 29.36.1](https://stacks.math.columbia.edu/tag/02G4),
  [Definition 29.37.1](https://stacks.math.columbia.edu/tag/02GI),
  [Lemma 29.45.7](https://stacks.math.columbia.edu/tag/01WM), and Section 58.21.
* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé X, Théorème 3.1,
  and Exposé I, Théorème 9.5.
* The affine non-étale locus the complement of {name}`Algebra.etaleLocus` of $`S` over $`R` and its
  closedness appear in T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  [9a20b3f351446d64e6015d704198bc71c7002008][pcfawdformalization-9a20b3f] (Apache-2.0),
  [lean/Pcf/NonEtaleLocus.lean][NonEtaleLocus] (the source's definition of the non-étale locus, the
  source's closedness lemma for it). Here the affine locus corresponds to
  {forward (full := AlgebraicGeometry.Scheme.Hom.nonEtaleLocus_specMap)}`nonEtaleLocus_specMap`, and
  its closedness follows from
  {forward (full := AlgebraicGeometry.Scheme.Hom.isClosed_nonEtaleLocus)}`isClosed_nonEtaleLocus`
  and {forward (full := AlgebraicGeometry.Scheme.Hom.nonEtaleLocus_specMap)}`nonEtaleLocus_specMap`.

[pcfawdformalization-9a20b3f]: https://github.com/tdupu/pcfawd-formalization/tree/9a20b3f351446d64e6015d704198bc71c7002008
[NonEtaleLocus]: https://github.com/tdupu/pcfawd-formalization/blob/9a20b3f351446d64e6015d704198bc71c7002008/lean/Pcf/NonEtaleLocus.lean
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The *ramification locus* of {lean}`f`: the points of {lean}`X` at which {lean}`f` is not
unramified, with "unramified at $`x`" meaning that the stalk map
$`\mathcal{O}_{Y, f x} \to \mathcal{O}_{X, x}` is formally unramified. For {lean}`f` locally of
finite type it is the complement of the set of points at which {lean}`f` is unramified in the sense
of Stacks, Definition 29.36.1 (02G4); see {forward}`ramificationLocus_eq_setOf_not_exists`. -/
def ramificationLocus : Set X :=
  {x | ¬ (f.stalkMap x).hom.FormallyUnramified}

/-- The *non-étale locus* of {lean}`f`: the points of {lean}`X` with no open neighbourhood on which
{lean}`f` is étale, the complement of the points at which {lean}`f` is étale in the sense of Stacks,
Definition 29.37.1 (02GI). Stacks, Sections 58.28 and 58.29, calls this set the ramification locus;
here that name is reserved for {name}`ramificationLocus`. -/
def nonEtaleLocus : Set X :=
  {x | ¬ ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)}

/-- The *branch locus* of {lean}`f`: the image of the ramification locus, the points of {lean}`Y`
over which {lean}`f` is ramified at some point. -/
def branchLocus : Set Y :=
  f '' f.ramificationLocus

/-- The open complement of the branch locus of a morphism with closed branch locus. -/
def branchLocusCompl (hB : IsClosed f.branchLocus) : Y.Opens :=
  (⟨f.branchLocus, hB⟩ : TopologicalSpace.Closeds Y).compl

/-- The underlying set of the branch-locus complement is the set-theoretic complement. -/
@[simp]
theorem coe_branchLocusCompl (hB : IsClosed f.branchLocus) :
    (f.branchLocusCompl hB : Set Y) = f.branchLocusᶜ := by
  unfold branchLocusCompl
  rfl

/-- A point lies in the open branch-locus complement precisely when it is outside the locus. -/
@[simp]
theorem mem_branchLocusCompl_iff (hB : IsClosed f.branchLocus) {y : Y} :
    y ∈ f.branchLocusCompl hB ↔ y ∉ f.branchLocus :=
  Iff.rfl

/-- Unfolding of {name}`ramificationLocus`. -/
lemma ramificationLocus_def :
    f.ramificationLocus = {x | ¬ (f.stalkMap x).hom.FormallyUnramified} := by
  unfold ramificationLocus
  rfl

/-- Unfolding of {name}`nonEtaleLocus`. -/
lemma nonEtaleLocus_def :
    f.nonEtaleLocus = {x | ¬ ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)} := by
  unfold nonEtaleLocus
  rfl

/-- Unfolding of {name}`branchLocus`. -/
lemma branchLocus_def : f.branchLocus = f '' f.ramificationLocus := by
  unfold branchLocus
  rfl

variable {f}

/-- {lean}`f` is ramified at {lean}`x` iff its stalk map at {lean}`x` is not formally unramified. -/
@[simp]
lemma mem_ramificationLocus_iff {x : X} :
    x ∈ f.ramificationLocus ↔ ¬ (f.stalkMap x).hom.FormallyUnramified :=
  Iff.rfl

/-- {lean}`x` lies in the non-étale locus iff no open neighbourhood of {lean}`x` makes {lean}`f`
étale. -/
@[simp]
lemma mem_nonEtaleLocus_iff {x : X} :
    x ∈ f.nonEtaleLocus ↔ ¬ ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) :=
  Iff.rfl

/-- {lean}`y` lies in the branch locus iff {lean}`f` is ramified at some point over {lean}`y`. -/
@[simp]
lemma mem_branchLocus_iff {y : Y} : y ∈ f.branchLocus ↔ ∃ x ∈ f.ramificationLocus, f x = y :=
  Iff.rfl

variable (f)

/-- *The non-étale locus in stalk form.* For {lean}`f` locally of finite presentation, {lean}`f` is
not étale at {lean}`x` iff its stalk map at {lean}`x` is not both flat and formally unramified
(Stacks, Lemma 29.37.15 (02GU), conditions (1) and (4)). -/
@[stacks 02GU "(1) ⇔ (4)"]
theorem mem_nonEtaleLocus_iff_stalkMap [LocallyOfFinitePresentation f] {x : X} :
    x ∈ f.nonEtaleLocus ↔
      ¬ ((f.stalkMap x).hom.Flat ∧ (f.stalkMap x).hom.FormallyUnramified) :=
  not_congr (etaleAt_iff_stalkMap f x)

/-- *The ramification locus in the form of Stacks, Definition 29.36.1 (02G4).* For {lean}`f` locally
of finite type, {lean}`f` is ramified at $`x` iff no open neighbourhood $`U` of $`x` makes the
composite of {name}`AlgebraicGeometry.Scheme.Opens.ι` for $`U` with {lean}`f` locally of finite type
and formally unramified. -/
@[stacks 02G4 "complement of the unramified points"]
theorem ramificationLocus_eq_setOf_not_exists [LocallyOfFiniteType f] :
    f.ramificationLocus = {x | ¬ ∃ U : X.Opens, x ∈ U ∧ LocallyOfFiniteType (U.ι ≫ f) ∧
      FormallyUnramified (U.ι ≫ f)} := by
  ext x
  exact not_congr (unramifiedAt_iff_stalkMap f x).symm

/-- The ramification locus of a morphism locally of finite type is closed: its complement, the
set of points where {lean}`f` is unramified, is open (Stacks, Section 29.36 (02G3), the remark after
Definition 29.36.1). -/
theorem isClosed_ramificationLocus [LocallyOfFiniteType f] : IsClosed f.ramificationLocus := by
  rw [ramificationLocus_eq_setOf_not_exists]
  exact TopologicalSpace.Opens.isClosed_setOf_not_exists _

/-- The non-étale locus is closed, with no hypothesis on {lean}`f`: the étale points form an open
set by Stacks, Definition 29.37.1 (02GI). -/
theorem isClosed_nonEtaleLocus : IsClosed f.nonEtaleLocus :=
  TopologicalSpace.Opens.isClosed_setOf_not_exists _

/-- The restriction of {lean}`f` over an open $`U \subseteq Y` is étale iff the non-étale locus of
{lean}`f` does not meet $`f^{-1} U`. -/
theorem etale_morphismRestrict_iff (U : Y.Opens) :
    Etale (f ∣_ U) ↔ Disjoint (f ⁻¹ᵁ U : Set X) f.nonEtaleLocus := by
  refine ⟨fun _ ↦ Set.disjoint_left.mpr fun x hx hne ↦ hne ⟨f ⁻¹ᵁ U, hx, ?_⟩, fun h ↦ ?_⟩
  · rw [← morphismRestrict_ι]
    infer_instance
  -- Instance search does not derive this from `HasRingHomProperty @Etale RingHom.Etale` by itself.
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun z ↦ ?_
  obtain ⟨O, hzO, hO⟩ : ∃ O : X.Opens, (f ⁻¹ᵁ U).ι z ∈ O ∧ Etale (O.ι ≫ f) :=
    not_not.mp (Set.disjoint_left.mp h z.property)
  refine ⟨(f ⁻¹ᵁ U).ι ⁻¹ᵁ O, hzO, ?_⟩
  -- On `(f ⁻¹ᵁ U).ι ⁻¹ᵁ O` the restriction of `f` factors as the open immersion
  -- `(f ⁻¹ᵁ U).ι ∣_ O` into `O`, followed by `O.ι ≫ f`, which is étale.
  have hfac : (((f ⁻¹ᵁ U).ι ⁻¹ᵁ O).ι ≫ f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ∣_ O ≫ O.ι ≫ f := by
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc]
  have : Etale ((((f ⁻¹ᵁ U).ι ⁻¹ᵁ O).ι ≫ f ∣_ U) ≫ U.ι) := by
    rw [hfac]
    infer_instance
  exact Etale.of_comp _ U.ι

/-- A morphism is étale iff its non-étale locus is empty: being étale is local on the source. -/
theorem nonEtaleLocus_eq_empty_iff : f.nonEtaleLocus = ∅ ↔ Etale f := by
  -- Instance search does not derive this from `HasRingHomProperty @Etale RingHom.Etale` by itself.
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨fun h ↦ IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦
    not_not.mp fun hx ↦ (h ▸ hx : x ∈ (∅ : Set X)), fun _ ↦
    Set.eq_empty_of_forall_notMem fun x hx ↦ hx ⟨⊤, trivial, inferInstance⟩⟩

/-- An étale point is unramified: the ramification locus is contained in the non-étale locus. -/
theorem ramificationLocus_subset_nonEtaleLocus : f.ramificationLocus ⊆ f.nonEtaleLocus := by
  rintro x hx ⟨U, hxU, hU⟩
  exact hx <| formallyUnramified_stalkMap_of_isOpenImmersion_comp f U.ι ⟨x, hxU⟩

/-- On a Noetherian integral scheme of dimension at most one, a morphism that is étale
near the generic point has finite branch locus. -/
theorem branchLocus_finite_of_etaleAt_genericPoint [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1)
    (he : ∃ U : X.Opens, genericPoint X ∈ U ∧ Etale (U.ι ≫ f)) :
    f.branchLocus.Finite := by
  have hg : genericPoint X ∉ f.nonEtaleLocus := fun h ↦ mem_nonEtaleLocus_iff.mp h he
  have hfinite := TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    hX f.isClosed_nonEtaleLocus hg
  rw [branchLocus_def]
  exact (hfinite.subset (ramificationLocus_subset_nonEtaleLocus f)).image f

/-- *Unramified points are étale over a normal base* (SGA 1, Exposé I, 9.5 (ii)). For a dominant
morphism $`f : X \longrightarrow Y` of integral schemes, locally of finite type, with {lean}`Y`
locally Noetherian and normal (for instance, regular), the ramification locus of {lean}`f` is its
non-étale locus. Normality of {lean}`X` is not needed. -/
theorem ramificationLocus_eq_nonEtaleLocus [IsLocallyNoetherian Y] [IsIntegral X] [IsIntegral Y]
    [IsDominant f] [LocallyOfFiniteType f] [TauCeti.AlgebraicGeometry.IsNormalScheme Y] :
    f.ramificationLocus = f.nonEtaleLocus := by
  refine (ramificationLocus_subset_nonEtaleLocus f).antisymm fun x hx hfu ↦ hx ?_
  -- `f` is unramified, hence quasi-finite, near `x`, so the local rings have equal dimension.
  obtain ⟨U, hxU, _, _⟩ := (unramifiedAt_iff_stalkMap f x).mpr hfu
  have hqf : f.QuasiFiniteAt x :=
    (quasiFiniteAt_comp_iff_of_isOpenImmersion (f := U.ι) (x := ⟨x, hxU⟩)).mp
      ((U.ι ≫ f).quasiFiniteAt ⟨x, hxU⟩)
  exact f.exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le hfu
    (f.ringKrullDim_stalk_eq_of_quasiFiniteAt hqf).ge

/-- A dominant, locally finite type morphism of integral schemes with locally Noetherian
normal target is étale over the complement of its closed branch locus. -/
theorem etale_morphismRestrict_branchLocusCompl [IsLocallyNoetherian Y]
    [IsIntegral X] [IsIntegral Y] [IsDominant f] [LocallyOfFiniteType f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Y] (hB : IsClosed f.branchLocus) :
    Etale (f ∣_ f.branchLocusCompl hB) := by
  apply (f.etale_morphismRestrict_iff _).mpr
  refine Set.disjoint_left.mpr fun x hx hn ↦
    (f.mem_branchLocusCompl_iff hB).mp hx (mem_branchLocus_iff.mpr ⟨x, ?_, rfl⟩)
  rwa [f.ramificationLocus_eq_nonEtaleLocus]

/-- The image of the closed ramification locus under a closed map is closed, for {lean}`f` locally
of finite type. -/
theorem isClosed_branchLocus_of_isClosedMap [LocallyOfFiniteType f] (hf : IsClosedMap f) :
    IsClosed f.branchLocus :=
  hf _ (isClosed_ramificationLocus f)

/-- The branch locus of a universally closed morphism locally of finite type, in particular a
finite morphism (Stacks, Lemma 29.45.7 (01WM)), is closed. -/
theorem isClosed_branchLocus [UniversallyClosed f] [LocallyOfFiniteType f] :
    IsClosed f.branchLocus :=
  isClosed_branchLocus_of_isClosedMap f f.isClosedMap

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- On $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` the ramification locus is the
complement of Mathlib's {name}`Algebra.unramifiedLocus`. No finiteness is needed. -/
theorem ramificationLocus_specMap :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).ramificationLocus =
      (Algebra.unramifiedLocus R S)ᶜ := by
  ext q
  exact not_congr (formallyUnramified_stalkMap_specMap_iff q)

/-- On $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` the branch locus is the image
under {name}`PrimeSpectrum.comap` of the complement of {name}`Algebra.unramifiedLocus`. -/
theorem branchLocus_specMap :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).branchLocus =
      PrimeSpectrum.comap (algebraMap R S) '' (Algebra.unramifiedLocus R S)ᶜ := by
  rw [branchLocus_def, ramificationLocus_specMap]
  exact Set.image_congr fun q _ ↦ Spec.map_apply _ q

/-- On $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`, for {lean}`S` of finite
presentation, the non-étale locus is the complement of Mathlib's {name}`Algebra.etaleLocus`. -/
theorem nonEtaleLocus_specMap [Algebra.FinitePresentation R S] :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).nonEtaleLocus =
      (Algebra.etaleLocus R S)ᶜ := by
  ext q
  exact not_congr (etaleAt_spec_iff q)

end Scheme.Hom

end AlgebraicGeometry

namespace RingHom

open AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S]

/-- If a derivation $`S \to M`, over any base, vanishes on the image of {lean}`φ : R →+* S` and its
image spans {lean}`M`, then the support of {lean}`M` lies in the ramification locus of
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`. -/
theorem support_subset_ramificationLocus_specMap (φ : R →+* S) {A : Type*} [CommRing A]
    [Algebra A S] {M : Type u} [AddCommGroup M] [Module A M] [Module S M]
    (D : Derivation A S M) (hφ : ∀ r, D (φ r) = 0) (hD : Submodule.span S (Set.range D) = ⊤) :
    Module.support S M ⊆ (Spec.map (CommRingCat.ofHom φ)).ramificationLocus := by
  algebraize [φ]
  let : Module R M := Module.compHom M (algebraMap R S)
  have : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  -- Vanishing on the image of `φ` makes `D` linear over `R`, which acts on `M` through `φ`.
  let D' : Derivation R S M := D.ofMapAlgebraMap fun r ↦ by
    rw [RingHom.algebraMap_toAlgebra, hφ]
  have hsurj : Function.Surjective D'.liftKaehlerDifferential := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hD, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact ⟨KaehlerDifferential.D R S s, by simp [D']⟩
  refine (Module.support_subset_of_surjective _ hsurj).trans ?_
  rw [Scheme.Hom.ramificationLocus_specMap, Algebra.unramifiedLocus_eq_compl_support,
    compl_compl]

end RingHom

namespace AlgHom

open AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S]

/-- If $`s : S` annihilates every {lean}`A`-derivation $`S \to M` vanishing on the image of the
{lean}`A`-algebra map {lean}`φ : R →ₐ[A] S`, then the ramification locus of
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` lies in the zero locus of {lean}`s`.
Taking $`A = \mathbb{Z}` covers an arbitrary ring homomorphism. -/
theorem ramificationLocus_specMap_subset_zeroLocus {A : Type*} [CommRing A] [Algebra A R]
    [Algebra A S] (φ : R →ₐ[A] S) (s : S)
    (hs : ∀ (M : Type u) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M]
      (D : Derivation A S M), (∀ r, D (φ r) = 0) → ∀ t, s • D t = 0) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).ramificationLocus ⊆
      PrimeSpectrum.zeroLocus {s} := by
  algebraize [φ.toRingHom]
  have : IsScalarTower A R S := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  rw [Scheme.Hom.ramificationLocus_specMap, Algebra.unramifiedLocus_eq_compl_support,
    compl_compl]
  intro p hp
  -- Apply the hypothesis to the universal derivation: `s` annihilates `Ω[S⁄R]`.
  have hann : s ∈ Module.annihilator S Ω[S⁄R] := by
    rw [← Submodule.annihilator_top, ← KaehlerDifferential.span_range_derivation,
      Submodule.mem_annihilator_span]
    rintro ⟨_, t, rfl⟩
    exact hs _ ((KaehlerDifferential.D R S).restrictScalars A)
      (KaehlerDifferential.D R S).map_algebraMap t
  exact Set.singleton_subset_iff.mpr (Module.annihilator_le_of_mem_support hp hann)

end AlgHom
