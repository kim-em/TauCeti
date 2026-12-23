/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.RingTheory.Etale.Locus
public import TauCeti.RingTheory.QuasiFinite.Localization
public import TauCeti.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.Unramified.Normal
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified, étale and quasi-finite at a point, read off from the stalk map

For a morphism of schemes $`f : X \longrightarrow Y` and a point $`x : X`, the Stacks Project calls
$`f` _unramified at $`x`_ (Definition 29.36.1 (02G4)) if $`x` has an open neighbourhood $`U` such
that {name}`AlgebraicGeometry.Scheme.Opens.ι` of $`U` composed with $`f` is locally of finite type
and formally unramified, and _étale at $`x`_ (Definition 29.37.1 (02GI)) if $`x` has an open
neighbourhood $`U` such that {name}`AlgebraicGeometry.Scheme.Opens.ι` of $`U` composed with $`f` is
étale. This file shows that both conditions only depend on the stalk map
{name}`AlgebraicGeometry.Scheme.Hom.stalkMap` of $`f` at $`x`:

* for $`f` locally of finite type, $`f` is unramified at $`x` iff
  {name}`AlgebraicGeometry.Scheme.Hom.stalkMap` of $`f` at $`x` is formally unramified
  ({forward}`AlgebraicGeometry.Scheme.Hom.unramifiedAt_iff_stalkMap`);
* for $`f` locally of finite presentation, $`f` is étale at $`x` iff
  {name}`AlgebraicGeometry.Scheme.Hom.stalkMap` of $`f` at $`x` is flat and formally unramified
  ({forward}`AlgebraicGeometry.Scheme.Hom.etaleAt_iff_stalkMap`, Stacks, Lemma 29.37.15 (02GU),
  conditions (1) and (4)).

Both stalk conditions descend along flat morphisms: for $`g : X' \longrightarrow X` with flat stalk
map at $`x'`, if the stalk map of $`g \gg f` at $`x'` is flat (resp. formally unramified, with $`f`
and $`g \gg f` locally of finite type), then so is the stalk map of $`f` at $`g(x')`; the flat case
is {name}`AlgebraicGeometry.Scheme.Hom.flat_stalkMap_of_comp`. Hence if $`f` is locally of finite
presentation, $`g` is flat and surjective and $`g \gg f` is étale, then $`f` is étale
({forward}`AlgebraicGeometry.Etale.of_comp_surjective`), because a morphism étale on an open
neighbourhood of every point is étale
({name}`AlgebraicGeometry.IsZariskiLocalAtSource.of_forall_exists_ι_comp`). For an étale surjective
$`g` this is the statement of Stacks, Lemma 35.31.1 (036W), that étaleness is étale local on the
source, for $`f` locally of finite presentation. Similarly, if $`g` is flat and surjective, $`f` and
$`g \gg f` are locally of finite type and $`g \gg f` is formally unramified, then $`f` is formally
unramified ({forward}`AlgebraicGeometry.FormallyUnramified.of_comp_surjective`). No
quasi-compactness assumption on $`g` is needed for either descent statement.

In a commutative square with étale vertical maps, the horizontal maps are étale at corresponding
points simultaneously, provided the bottom map is locally of finite presentation
({forward}`AlgebraicGeometry.Scheme.Hom.exists_etale_iff_of_etale_square`). Neither a cartesian
square nor surjective vertical maps are needed. This permits passage to finite local models in
purity of the branch locus (Stacks, Lemma 58.21.4 (0BMB)).

When the local ring of $`Y` at $`f(x)` is a Dedekind domain, for instance a discrete valuation ring,
and the local ring of $`X` at $`x` is a domain but not a field, flatness of the stalk map is
automatic, so $`f` is étale at $`x` as soon as its stalk map is formally unramified
({forward}`AlgebraicGeometry.Scheme.Hom.exists_etale_of_formallyUnramified_stalkMap_of_isDedekindDomain`).
This is purity of the branch locus in dimension one, the case from which the proof of Stacks, Lemma
58.21.4 (0BMB) starts.

These are compared with Mathlib's affine pointwise notions: on affine opens $`V \subseteq f^{-1} U`,
the stalk map at $`x` is formally unramified iff $`\Gamma(X, V)` is unramified over $`\Gamma(Y, U)`
at the prime of $`x` ({forward}`AlgebraicGeometry.formallyUnramified_stalkMap_iff`), in parallel
with Mathlib's {name}`AlgebraicGeometry.formallySmooth_stalkMap_iff` and with the flat analogue
{name}`AlgebraicGeometry.flat_stalkMap_iff`. For
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` this gives
{forward}`AlgebraicGeometry.Scheme.Hom.etaleAt_spec_iff` and
{forward}`AlgebraicGeometry.Scheme.Hom.unramifiedAt_spec_iff`:
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` is étale (resp. unramified) at $`q`
exactly when {name}`Algebra.IsEtaleAt` holds for $`R` and $`q` (resp. {name}`Algebra.IsUnramifiedAt`
holds for $`R` and $`q`).

For $`f` locally of finite type over a locally Noetherian $`Y` whose local ring at $`f(x)` is a
normal domain, a formally unramified stalk map at $`x` already makes $`f` étale near $`x` as soon as
$`\dim \mathcal{O}_{Y, f x} \le \dim \mathcal{O}_{X, x}`
({forward}`AlgebraicGeometry.Scheme.Hom.exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le`,
the scheme form of {name}`Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`).

Mathlib defines quasi-finiteness at $`x` in stalk form,
{name}`AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt` of $`f` at $`x`, and shows that it implies
quasi-finiteness of $`\Gamma(X, V)` over $`\Gamma(Y, U)` at the prime of $`x` for affine opens
$`x \in V \subseteq f^{-1} U` ({name}`AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt.quasiFiniteAt`).
The converse is {forward}`AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_of_appLE`. With both
directions, {forward}`AlgebraicGeometry.Scheme.Hom.exists_appLE_quasiFiniteAt_iff` shows that $`f`
is quasi-finite at $`x` in the sense of the Stacks Project, Tag 01TD, iff $`f` is locally of finite
type near $`x` and {name}`AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt` of $`f` at $`x`. For
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`,
{forward}`AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_spec_iff` identifies quasi-finiteness at $`q`
with {name}`Algebra.QuasiFiniteAt` for $`R` and $`q`.

Viewing the stalk map as an algebra $`\mathcal{O}_{Y, f x} \to \mathcal{O}_{X, x}`, it is local
({forward}`AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra`), essentially of finite type
when $`f` is locally of finite type
({forward}`AlgebraicGeometry.Scheme.Hom.essFiniteType_stalkMap_toAlgebra`), and formally unramified
when $`f` is ({forward}`AlgebraicGeometry.Scheme.Hom.formallyUnramified_stalkMap_toAlgebra`). When
$`f` is moreover flat, the stalk map is faithfully flat, so $`\mathcal{O}_{Y, f x}` is Noetherian
exactly when $`\mathcal{O}_{X, x}` is
({forward}`AlgebraicGeometry.Scheme.Hom.isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType`).
For $`f` formally unramified and locally of finite type, the maximal ideal of
$`\mathcal{O}_{Y, f x}` generates the maximal ideal of $`\mathcal{O}_{X, x}` along the stalk map
({forward}`AlgebraicGeometry.Scheme.Hom.map_maximalIdeal_stalkMap_of_formallyUnramified`).

The passage from the stalk to a neighbourhood follows Mathlib's
{name}`AlgebraicGeometry.exists_smooth_of_formallySmooth_stalk`: Mathlib's
{name}`Algebra.exists_formallyUnramified_of_isUnramifiedAt` and
{name}`Algebra.exists_etale_of_isEtaleAt` spread the condition from the prime of $`x` to a basic
open $`D(r)`, and {forward}`AlgebraicGeometry.HasRingHomProperty.exists_ι_comp_of_away` turns this
into an open neighbourhood of $`x`. For étaleness the stalk condition is first turned into
{name}`Algebra.IsEtaleAt` by {name}`Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`.

## References

* [The Stacks Project, Tag 01TD](https://stacks.math.columbia.edu/tag/01TD)
* [The Stacks Project, Definition 29.36.1 (02G4)](https://stacks.math.columbia.edu/tag/02G4)
* [The Stacks Project, Definition 29.37.1 (02GI)](https://stacks.math.columbia.edu/tag/02GI)
* [The Stacks Project, Lemma 29.37.15 (02GU)](https://stacks.math.columbia.edu/tag/02GU)
* [The Stacks Project, Lemma 35.31.1 (036W)](https://stacks.math.columbia.edu/tag/036W)
* [The Stacks Project, Lemma 58.21.4 (0BMB)](https://stacks.math.columbia.edu/tag/0BMB)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- On affine opens $`x \in V \subseteq f^{-1} U`, the stalk map of {lean}`f` at {lean}`x` is
formally unramified iff $`\Gamma(X, V)` is unramified over $`\Gamma(Y, U)` at the prime of
{lean}`x`. -/
theorem formallyUnramified_stalkMap_iff {f : X ⟶ Y} {x : X} (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    (f.stalkMap x).hom.FormallyUnramified ↔
      Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  algebraize [(f.appLE U V hVU).hom]
  rw [RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
    (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)]
  exact Localization.formallyUnramified_localRingHom_iff _ _
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The stalk map of $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` at {lean}`q` is
formally unramified iff {lean}`S` is unramified over {lean}`R` at {lean}`q`. -/
theorem formallyUnramified_stalkMap_specMap_iff (q : PrimeSpectrum S) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap q).hom.FormallyUnramified ↔
      Algebra.IsUnramifiedAt R q.asIdeal := by
  have h := RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) q)
  simp only [CommRingCat.hom_ofHom] at h
  exact h.trans (Localization.formallyUnramified_localRingHom_iff _ _ _)

/-- For an open immersion {lean}`i`, a ring-hom property $`Q` stable under isomorphisms holds for
the stalk map of $`i \gg f` at {lean}`x` iff it holds for the stalk map of {lean}`f` at {lean}`i x`.
-/
theorem _root_.RingHom.RespectsIso.stalkMap_comp_isOpenImmersion_iff
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hQ : RingHom.RespectsIso Q) {U : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] (f : X ⟶ Y)
    (x : U) : Q ((i ≫ f).stalkMap x).hom ↔ Q (f.stalkMap (i x)).hom := by
  refine Iff.trans ?_ (hQ.cancel_right_isIso _ (i.stalkMap x))
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
  -- The stalks at `(i ≫ f) x` and `f (i x)` agree definitionally, but not reducibly.
  exact Iff.rfl

/-- Let $`V \subseteq f^{-1} U` with {lean}`U` and {lean}`V` affine, and let {lean}`P` be a morphism
property attached to the ring-hom property $`Q`. If $`Q` holds for
$`\Gamma(Y, U) \to \Gamma(X, V)_r`, then {lean}`P` holds for the restriction
$`D(r) \longrightarrow U` of {lean}`f`. -/
theorem HasRingHomProperty.resLE_basicOpen (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    {f : X ⟶ Y} {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (r : Γ(X, V))
    (H : Q ((algebraMap Γ(X, V) (Localization.Away r)).comp (f.appLE U V hVU).hom)) :
    P (f.resLE U (X.basicOpen r) ((X.basicOpen_le r).trans hVU)) := by
  have hQ := (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso
  refine (resLE_iff P hU (hV.basicOpen r) _).mpr ?_
  have := hV.isLocalization_basicOpen r
  -- Transport `H` along `Γ(X, V)_r ≃ Γ(X, D(r))` and identify the composite with `f.appLE`.
  convert hQ.1 _ (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv H
  ext a
  simp [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]

/-- Let $`x \in V \subseteq f^{-1} U` with {lean}`U` and {lean}`V` affine, and let {lean}`P` be a
morphism property attached to the ring-hom property $`Q`, stable under composition and containing
identities. If $`Q` holds for $`\Gamma(Y, U) \to \Gamma(X, V)_r` for some {lean}`r` not in the prime
of {lean}`x`, then {lean}`x` has an open neighbourhood $`W` with $`P(\iota_W \gg f)`, namely
$`W = D(r)`.
-/
theorem HasRingHomProperty.exists_ι_comp_of_away (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    [P.IsMultiplicative] {f : X ⟶ Y} {x : X} {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (r : Γ(X, V)) (hr : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
    (H : Q ((algebraMap Γ(X, V) (Localization.Away r)).comp (f.appLE U V hVU).hom)) :
    ∃ W : X.Opens, x ∈ W ∧ P (W.ι ≫ f) := by
  refine ⟨X.basicOpen r, (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ r).mpr hr, ?_⟩
  rw [← f.resLE_comp_ι ((X.basicOpen_le r).trans hVU)]
  exact P.comp_mem _ _ (resLE_basicOpen P hU hV hVU r H)
    (IsZariskiLocalAtSource.of_isOpenImmersion _)

namespace Scheme.Hom

/-- If $`i \gg f` is formally unramified for an open immersion {lean}`i`, the stalk map of {lean}`f`
at {lean}`i x` is formally unramified. -/
theorem formallyUnramified_stalkMap_of_isOpenImmersion_comp (f : X ⟶ Y) {U : Scheme.{u}}
    (i : U ⟶ X) [IsOpenImmersion i] (x : U) [FormallyUnramified (i ≫ f)] :
    (f.stalkMap (i x)).hom.FormallyUnramified :=
  (RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff i f x).mp
    (FormallyUnramified.stalkMap _ _)

/-- A morphism locally of finite type is unramified at {lean}`x` in the sense of Stacks, Definition
29.36.1 (02G4), iff its stalk map at {lean}`x` is formally unramified. -/
@[stacks 02G4 "equivalence with the stalk form"]
theorem unramifiedAt_iff_stalkMap (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) :
    (∃ U : X.Opens, x ∈ U ∧ LocallyOfFiniteType (U.ι ≫ f) ∧ FormallyUnramified (U.ι ≫ f)) ↔
      (f.stalkMap x).hom.FormallyUnramified := by
  refine ⟨fun ⟨U, hxU, _, _⟩ ↦ ?_, fun H ↦ ?_⟩
  · exact formallyUnramified_stalkMap_of_isOpenImmersion_comp f U.ι ⟨x, hxU⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have := (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mp H
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  obtain ⟨W, hxW, hW⟩ := HasRingHomProperty.exists_ι_comp_of_away @FormallyUnramified hU hV hVU
    hxV r hrx (RingHom.formallyUnramified_algebraMap.mpr hr)
  exact ⟨W, hxW, inferInstance, hW⟩

/-- A morphism locally of finite presentation is étale at {lean}`x` in the sense of Stacks,
Definition 29.37.1 (02GI), iff its stalk map at {lean}`x` is flat and formally unramified. -/
@[stacks 02GU "(1) ⇔ (4)"]
theorem etaleAt_iff_stalkMap (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) :
    (∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)) ↔
      (f.stalkMap x).hom.Flat ∧ (f.stalkMap x).hom.FormallyUnramified := by
  refine ⟨fun ⟨U, hxU, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨hflat, hfu⟩ ↦ ?_⟩
  · exact (RingHom.Flat.respectsIso.stalkMap_comp_isOpenImmersion_iff U.ι f
      ⟨x, hxU⟩).mp (Flat.stalkMap _ _)
  · exact formallyUnramified_stalkMap_of_isOpenImmersion_comp f U.ι ⟨x, hxU⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.IsEtaleAt Γ(Y, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    (Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt _).mpr
      ⟨(flat_stalkMap_iff U hU V hV hVU hxV).mp hflat,
        (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mp hfu⟩
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  exact HasRingHomProperty.exists_ι_comp_of_away @Etale hU hV hVU hxV r hrx
    (RingHom.etale_algebraMap.mpr hr)

/-- Formal unramifiedness of stalk maps descends along flat morphisms: for {lean}`f` and $`g \gg f`
locally of finite type, if {lean}`g` has flat stalk map at {lean}`x'` and $`g \gg f` has formally
unramified stalk map at {lean}`x'`, then {lean}`f` has formally unramified stalk map at
{lean}`g x'`. -/
theorem formallyUnramified_stalkMap_of_comp {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [LocallyOfFiniteType f] [LocallyOfFiniteType (g ≫ f)] (x' : X')
    (hg : (g.stalkMap x').hom.Flat) (h : ((g ≫ f).stalkMap x').hom.FormallyUnramified) :
    (f.stalkMap (g x')).hom.FormallyUnramified := by
  have h' : ((g.stalkMap x').hom.comp (f.stalkMap (g x')).hom).FormallyUnramified := by
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    -- The stalks at `(g ≫ f) x'` and `f (g x')` agree definitionally, but not reducibly.
    exact h
  have he : ((g.stalkMap x').hom.comp (f.stalkMap (g x')).hom).EssFiniteType := by
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    -- As above, the two stalks of `Y` agree definitionally.
    exact LocallyOfFiniteType.stalkMap (g ≫ f) x'
  have := LocallyOfFiniteType.stalkMap f (g x')
  algebraize [(f.stalkMap (g x')).hom, (g.stalkMap x').hom,
    (g.stalkMap x').hom.comp (f.stalkMap (g x')).hom]
  -- The algebra structures are those of the stalk maps, which are local homomorphisms.
  have : IsLocalHom (algebraMap (X.presheaf.stalk (g x')) (X'.presheaf.stalk x')) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x').hom)
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f (g x'))) (X.presheaf.stalk (g x'))) :=
    inferInstanceAs (IsLocalHom (f.stalkMap (g x')).hom)
  exact Algebra.FormallyUnramified.of_flat_of_formallyUnramified (C := X'.presheaf.stalk x')

/-- In a commutative square with flat, formally unramified source map and formally
unramified target map, formal unramifiedness of the horizontal stalk maps is equivalent at
corresponding points. The source map and bottom horizontal map are locally of finite type;
no finite-type assumption is needed on the top horizontal map or the target map. -/
theorem formallyUnramified_stalkMap_iff_of_flat_square {X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (e : X' ⟶ X) (b : Y' ⟶ Y)
    [LocallyOfFiniteType f] [LocallyOfFiniteType e] [Flat e]
    [FormallyUnramified e] [FormallyUnramified b]
    (w : e ≫ f = f' ≫ b) (x' : X') :
    (f'.stalkMap x').hom.FormallyUnramified ↔
      (f.stalkMap (e x')).hom.FormallyUnramified := by
  -- Transport the predicate, including its source stalk, along the equality of composites.
  have hw := congrArg (fun k : X' ⟶ Y ↦ (k.stalkMap x').hom.FormallyUnramified) w
  constructor
  · intro h
    have hc := (FormallyUnramified.stalkMap b (f' x')).comp h
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp] at hc
    exact formallyUnramified_stalkMap_of_comp e f x' (Flat.stalkMap e x') (hw.mpr hc)
  · intro h
    have hc := h.comp (FormallyUnramified.stalkMap e x')
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp] at hc
    have hc' := hw.mp hc
    rw [Scheme.Hom.stalkMap_comp] at hc'
    exact RingHom.FormallyUnramified.of_comp hc'

/-- *Étaleness descends along flat morphisms.* Let {lean}`f` be locally of finite presentation and
$`g : X' \longrightarrow X` a morphism with flat stalk map at {lean}`x'` such that $`g \gg f` is
étale. Then {lean}`f` is étale on an open neighbourhood of {lean}`g x'`. -/
theorem exists_etale_of_etale_comp {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [Etale (g ≫ f)] (x' : X') (hg : (g.stalkMap x').hom.Flat) :
    ∃ U : X.Opens, g x' ∈ U ∧ Etale (U.ι ≫ f) :=
  (etaleAt_iff_stalkMap f (g x')).mpr
    ⟨flat_stalkMap_of_comp g f x' hg (Flat.stalkMap _ _),
      formallyUnramified_stalkMap_of_comp g f x' hg (FormallyUnramified.stalkMap _ _)⟩

/-- In a commutative square with étale vertical maps, the horizontal maps are étale
at corresponding points simultaneously. No cartesian or surjectivity hypothesis is needed. -/
theorem exists_etale_iff_of_etale_square {X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (e : X' ⟶ X) (b : Y' ⟶ Y)
    [LocallyOfFinitePresentation f] [Etale e] [Etale b]
    (w : e ≫ f = f' ≫ b) (x' : X') :
    (∃ U : X.Opens, e x' ∈ U ∧ Etale (U.ι ≫ f)) ↔
      (∃ U' : X'.Opens, x' ∈ U' ∧ Etale (U'.ι ≫ f')) := by
  constructor
  · rintro ⟨U, hxU, _⟩
    refine ⟨e ⁻¹ᵁ U, hxU, ?_⟩
    have hcomp : ((e ⁻¹ᵁ U).ι ≫ f') ≫ b = (e ∣_ U) ≫ U.ι ≫ f := by
      rw [Category.assoc, ← w, morphismRestrict_ι_assoc]
    have : Etale (((e ⁻¹ᵁ U).ι ≫ f') ≫ b) := by
      rw [hcomp]
      infer_instance
    exact Etale.of_comp _ b
  · rintro ⟨U', hxU', _⟩
    have hcomp : (U'.ι ≫ e) ≫ f = (U'.ι ≫ f') ≫ b := by
      simp only [Category.assoc, w]
    have : Etale ((U'.ι ≫ e) ≫ f) := by
      rw [hcomp]
      infer_instance
    exact exists_etale_of_etale_comp (U'.ι ≫ e) f ⟨x', hxU'⟩
      (Flat.stalkMap _ _)

/-- *Purity in dimension one.* Let {lean}`f` be locally of finite presentation, for instance locally
of finite type with {lean}`Y` locally Noetherian, and let $`x : X` be a point at which the local
ring of {lean}`X` is a domain but not a field (so {lean}`x` is not the generic point of an
irreducible component of {lean}`X`), while the local ring of {lean}`Y` at {lean}`f x` is a Dedekind
domain, for instance a discrete valuation ring. If the stalk map of {lean}`f` at {lean}`x` is
formally unramified, then {lean}`f` is étale on an open neighbourhood of {lean}`x`. -/
theorem exists_etale_of_formallyUnramified_stalkMap_of_isDedekindDomain (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X) [IsDedekindDomain (Y.presheaf.stalk (f x))]
    [IsDomain (X.presheaf.stalk x)] (hx : ¬IsField (X.presheaf.stalk x))
    (hfu : (f.stalkMap x).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  refine (etaleAt_iff_stalkMap f x).mpr ⟨?_, hfu⟩
  have := LocallyOfFiniteType.stalkMap f x
  algebraize [(f.stalkMap x).hom]
  -- The algebra structure is that of the stalk map, which is a local homomorphism.
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  -- The stalk at `x` is torsion-free over the Dedekind domain `𝒪_{Y, f x}`, hence flat over it.
  have := Algebra.FormallyUnramified.faithfulSMul_of_not_isField
    (R := Y.presheaf.stalk (f x)) hx
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- *Unramified over a normal base of the same dimension implies étale* (compare SGA 1, Exposé I,
Théorème 9.5 (ii)). Let {lean}`f` be locally of finite type over a locally Noetherian {lean}`Y`,
with formally unramified stalk map at {lean}`x`. If the local ring of {lean}`Y` at {lean}`f x` is a
normal domain of dimension at most that of the local ring of {lean}`X` at {lean}`x`, then {lean}`f`
is étale on an open neighbourhood of {lean}`x`. -/
theorem exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] {x : X}
    [IsDomain (Y.presheaf.stalk (f x))] [IsIntegrallyClosed (Y.presheaf.stalk (f x))]
    (hfu : (f.stalkMap x).hom.FormallyUnramified)
    (hdim : ringKrullDim (Y.presheaf.stalk (f x)) ≤ ringKrullDim (X.presheaf.stalk x)) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := f.finiteType_appLE hU hV hVU
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  -- Transport the hypotheses on the stalks to the localizations of `Γ(Y, U) → Γ(X, V)`.
  set q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  set p := (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  have : q.LiesOver p :=
    ⟨(congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV)).symm⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  let := Y.presheaf.algebra_section_stalk ⟨f x, hVU hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have := hU.isLocalization_stalk ⟨f x, hVU hxV⟩
  let e := IsLocalization.algEquiv p.primeCompl (Y.presheaf.stalk (f x)) (Localization.AtPrime p)
  have : IsDomain (Localization.AtPrime p) := e.symm.toMulEquiv.isDomain _
  have : IsIntegrallyClosed (Localization.AtPrime p) := .of_equiv e.toRingEquiv
  have : Algebra.IsUnramifiedAt Γ(Y, U) q :=
    (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mp hfu
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (X.presheaf.stalk x),
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Y.presheaf.stalk (f x))] at hdim
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le p q (by exact_mod_cast hdim)
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, U)) q
  exact HasRingHomProperty.exists_ι_comp_of_away @Etale hU hV hVU hxV r hrx
    (RingHom.etale_algebraMap.mpr hr)

/-- For a finitely presented {lean}`R`-algebra {lean}`S`, the morphism
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` is étale at {lean}`q` in the sense of
Stacks, Definition 29.37.1 (02GI), iff {lean}`S` is étale over {lean}`R` at {lean}`q` in Mathlib's
sense {name}`Algebra.IsEtaleAt`. -/
theorem etaleAt_spec_iff [Algebra.FinitePresentation R S] (q : PrimeSpectrum S) :
    (∃ U : (Spec (.of S)).Opens,
        q ∈ U ∧ Etale (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))) ↔
      Algebra.IsEtaleAt R q.asIdeal := by
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr ‹_›)
  rw [Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt]
  exact (etaleAt_iff_stalkMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) q).trans <|
    and_congr (flat_stalkMap_specMap_iff q) (formallyUnramified_stalkMap_specMap_iff q)

/-- For a finite type {lean}`R`-algebra {lean}`S`, the morphism
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` is unramified at {lean}`q` in the
sense of Stacks, Definition 29.36.1 (02G4), iff {lean}`S` is unramified over {lean}`R` at {lean}`q`
in Mathlib's sense {name}`Algebra.IsUnramifiedAt`. -/
theorem unramifiedAt_spec_iff [Algebra.FiniteType R S] (q : PrimeSpectrum S) :
    (∃ U : (Spec (.of S)).Opens, q ∈ U ∧
        LocallyOfFiniteType (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
        FormallyUnramified (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))) ↔
      Algebra.IsUnramifiedAt R q.asIdeal := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ‹_›)
  exact (unramifiedAt_iff_stalkMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) q).trans
    (formallyUnramified_stalkMap_specMap_iff q)

/-- Let $`x \in V \subseteq f^{-1} U` with {lean}`U` and {lean}`V` affine. If $`\Gamma(X, V)` is
quasi-finite over $`\Gamma(Y, U)` at the prime of {lean}`x`, then {lean}`f` is quasi-finite at
{lean}`x`. This is the converse of Mathlib's
{name}`AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt.quasiFiniteAt`. -/
theorem quasiFiniteAt_of_appLE {f : X ⟶ Y} {x : X} {V : X.Opens} (hV : IsAffineOpen V)
    {U : Y.Opens} (hU : IsAffineOpen U) (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V)
    (h : (f.appLE U V hVU).hom.QuasiFiniteAt (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    f.QuasiFiniteAt x := by
  algebraize [(f.appLE U V hVU).hom]
  rw [QuasiFiniteAt, RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff
    (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hxV)]
  exact (Localization.quasiFinite_localRingHom_iff _ _
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).asIdeal).symm).mpr h

/-- The morphism $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` is quasi-finite at
{lean}`q` iff {lean}`S` is quasi-finite over {lean}`R` at {lean}`q` in Mathlib's sense
{name}`Algebra.QuasiFiniteAt`. -/
theorem quasiFiniteAt_spec_iff (q : PrimeSpectrum S) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).QuasiFiniteAt q ↔
      Algebra.QuasiFiniteAt R q.asIdeal := by
  have h := RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) q)
  simp only [CommRingCat.hom_ofHom] at h
  exact h.trans (Localization.quasiFinite_localRingHom_iff _ _ _)

/-- A morphism {lean}`f` is quasi-finite at {lean}`x` in the sense of the Stacks Project, Tag 01TD,
that is, there are affine opens $`x \in V \subseteq f^{-1} U` such that $`\Gamma(X, V)` is of finite
type over $`\Gamma(Y, U)` and quasi-finite over it at the prime of {lean}`x`, iff {lean}`f` is
locally of finite type on an open neighbourhood of {lean}`x` and quasi-finite at {lean}`x` in
Mathlib's stalk form {name}`Scheme.Hom.QuasiFiniteAt`.

Quasi-finiteness at a prime is Mathlib's {name}`Algebra.QuasiFiniteAt`; for algebras of finite type
it agrees with the Stacks Project's notion (the prime is isolated in its fibre) by Mathlib's
{name (scope := "Mathlib.RingTheory.ZariskisMainTheorem")}`Algebra.quasiFiniteAt_iff_isOpen_singleton_fiber`.
-/
@[stacks 01TD "equivalence with the stalk form"]
theorem exists_appLE_quasiFiniteAt_iff (f : X ⟶ Y) (x : X) :
    (∃ (U : Y.Opens) (_ : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
        (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V), (f.appLE U V hVU).hom.FiniteType ∧
          (f.appLE U V hVU).hom.QuasiFiniteAt (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) ↔
      (∃ W : X.Opens, x ∈ W ∧ LocallyOfFiniteType (W.ι ≫ f)) ∧ f.QuasiFiniteAt x := by
  refine ⟨fun ⟨U, hU, V, hV, hVU, hxV, hft, hqf⟩ ↦
    ⟨⟨V, hxV, ?_⟩, quasiFiniteAt_of_appLE hV hU hVU hxV hqf⟩, fun ⟨⟨W, hxW, _⟩, hqf⟩ ↦ ?_⟩
  · have := (HasRingHomProperty.resLE_iff @LocallyOfFiniteType hU hV hVU).mpr hft
    rw [← f.resLE_comp_ι hVU]
    infer_instance
  obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_inter hxW hxU) (W.is_open'.inter (U.is_open'.preimage f.continuous))
  have hVU : V ≤ f ⁻¹ᵁ U := fun _ hy ↦ (hVWU hy).2
  -- `V.ι ≫ f` factors through `W.ι ≫ f`, hence so does the restriction `V ⟶ U` of `f`.
  have : LocallyOfFiniteType (f.resLE U V hVU ≫ U.ι) := by
    rw [f.resLE_comp_ι hVU, ← X.homOfLE_ι fun _ hy ↦ (hVWU hy).1, Category.assoc]
    infer_instance
  have := locallyOfFiniteType_of_comp (f.resLE U V hVU) U.ι
  exact ⟨U, hU, V, hV, hVU, hxV, (HasRingHomProperty.resLE_iff @LocallyOfFiniteType hU hV hVU).mp
    this, hqf.quasiFiniteAt hV hU hVU hxV⟩

section StalkAlgebra

open IsLocalRing

variable (f : X ⟶ Y) (x : X)

/-- The stalk map at {lean}`x` of a morphism $`f : X \longrightarrow Y`, as an algebra, is local. -/
theorem isLocalHom_stalkMap_toAlgebra :
    letI := (f.stalkMap x).hom.toAlgebra
    IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom

/-- The stalk map at {lean}`x` of a morphism $`f : X \longrightarrow Y` locally of finite type, as
an algebra, is essentially of finite type. -/
theorem essFiniteType_stalkMap_toAlgebra [LocallyOfFiniteType f] :
    letI := (f.stalkMap x).hom.toAlgebra
    Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
  exact LocallyOfFiniteType.stalkMap f x

/-- A flat morphism $`f : X \longrightarrow Y` locally of finite type preserves and reflects
Noetherian local rings: the local ring of {lean}`Y` at {lean}`f x` is Noetherian exactly when the
local ring of {lean}`X` at {lean}`x` is. -/
theorem isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType [Flat f]
    [LocallyOfFiniteType f] :
    IsNoetherianRing (Y.presheaf.stalk (f x)) ↔ IsNoetherianRing (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  have := essFiniteType_stalkMap_toAlgebra f x
  refine ⟨fun _ ↦
    Algebra.EssFiniteType.isNoetherianRing (Y.presheaf.stalk (f x)) (X.presheaf.stalk x),
    fun _ ↦ ?_⟩
  -- a flat local homomorphism is faithfully flat, and Noetherianity descends along it
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    f.faithfullyFlat_stalkMap x (Flat.stalkMap f x)
  exact .of_faithfullyFlat (X.presheaf.stalk x)

/-- The stalk map at {lean}`x` of a formally unramified morphism $`f : X \longrightarrow Y`, as an
algebra, is formally unramified. -/
theorem formallyUnramified_stalkMap_toAlgebra [FormallyUnramified f] :
    letI := (f.stalkMap x).hom.toAlgebra
    Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
  exact FormallyUnramified.stalkMap f x

/-- Along the stalk map at {lean}`x` of a morphism $`f : X \longrightarrow Y` that is formally
unramified and locally of finite type, the maximal ideal of the local ring of {lean}`Y` at
{lean}`f x` generates the maximal ideal of the local ring of {lean}`X` at {lean}`x`. -/
theorem map_maximalIdeal_stalkMap_of_formallyUnramified [FormallyUnramified f]
    [LocallyOfFiniteType f] :
    (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  have := isLocalHom_stalkMap_toAlgebra f x
  have := essFiniteType_stalkMap_toAlgebra f x
  have := formallyUnramified_stalkMap_toAlgebra f x
  exact Algebra.FormallyUnramified.map_maximalIdeal

end StalkAlgebra

end Scheme.Hom

/-- *Étaleness descends along flat surjections.* Let {lean}`f` be locally of finite presentation and
{lean}`g` flat and surjective. If $`g \gg f` is étale, then {lean}`f` is étale. For an étale
surjective {lean}`g`, this is Stacks, Lemma 35.31.1 (036W) for {lean}`f` locally of finite
presentation. -/
@[stacks 036W "for `f` locally of finite presentation, with `g` flat and surjective"]
theorem Etale.of_comp_surjective {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y) [Flat g]
    [Surjective g] [LocallyOfFinitePresentation f] [Etale (g ≫ f)] : Etale f := by
  -- Instance search does not derive this from `HasRingHomProperty @Etale RingHom.Etale` by itself.
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦ ?_
  obtain ⟨x', rfl⟩ := g.surjective x
  exact g.exists_etale_of_etale_comp f x' (Flat.stalkMap g x')

/-- Formal unramifiedness of a morphism locally of finite type descends along a flat
surjection of its source. The composite is also assumed locally of finite type. -/
theorem FormallyUnramified.of_comp_surjective {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [Flat g] [Surjective g] [LocallyOfFiniteType f] [LocallyOfFiniteType (g ≫ f)]
    [FormallyUnramified (g ≫ f)] : FormallyUnramified f := by
  apply HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
  intro x
  obtain ⟨x', rfl⟩ := g.surjective x
  exact g.formallyUnramified_stalkMap_of_comp f x' (Flat.stalkMap g x')
    (FormallyUnramified.stalkMap (g ≫ f) x')

end AlgebraicGeometry
