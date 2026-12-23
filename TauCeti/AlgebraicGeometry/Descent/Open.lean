/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.AffineMorphism

import TauCeti.AlgebraicGeometry.Pullback.Carrier
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of stable open subschemes

Let $`p : S' \longrightarrow S` be a morphism of schemes and $`D` a descent datum relative to $`p`
on a scheme $`X \longrightarrow S'`, with action
$`\operatorname{act}_D : S' \times_S X \longrightarrow X`, $`(s, x) \mapsto s \cdot x`. An open
subscheme $`U` of $`X` is _stable_ under $`D`
({forward (full := TauCeti.DescentDatum.IsStable)}`DescentDatum.IsStable`) when
$`s \cdot x \in U \leftrightarrow x \in U`, that is, when the preimages of $`U` under the action and
under the second projection $`S' \times_S X \longrightarrow X` agree. The action then restricts to a
descent datum {forward}`TauCeti.DescentDatum.restrict` applied to $`D`, $`U` and the stability proof
hU on $`U`, and the inclusion of $`U` is a morphism of descent data
{forward}`TauCeti.DescentDatum.restrictHom` applied to $`D`, $`U` and the stability proof hU;
morphisms of descent data with image in $`U` factor through it
({forward (full := TauCeti.DescentDatum.Hom.codRestrict)}`DescentDatum.Hom.codRestrict`). Since
$`x = \pi x \cdot (s \cdot x)`, an open is stable as soon as the action maps the points over $`U`
into $`U`
({forward (full := TauCeti.DescentDatum.isStable_of_forall_mem)}`DescentDatum.isStable_of_forall_mem`);
in particular the image of a morphism of descent data which is an open immersion is stable
({forward (full := TauCeti.DescentDatum.Hom.isStable_opensRange)}`DescentDatum.Hom.isStable_opensRange`).

For the canonical descent datum on a base change $`X_0 \times_S S'`, the preimage of every open of
$`X_0` is stable. Conversely, if $`p` is surjective, flat and quasi-compact, every stable open of
$`X_0 \times_S S'` is the preimage of a unique open of $`X_0`
({forward (full := TauCeti.DescentDatum.isStable_baseChange_iff)}`DescentDatum.isStable_baseChange_iff`,
{forward (full := TauCeti.DescentDatum.existsUnique_preimage_eq_of_isStable)}`DescentDatum.existsUnique_preimage_eq_of_isStable`):
the projection $`X_0 \times_S S' \longrightarrow X_0` is then a topological quotient map, and
stability says that the open is a union of its fibres.

Consequently, effectivity passes to stable opens: if $`D` is isomorphic to the canonical descent
datum on $`X_0 \times_S S'`, then for every stable open $`U` of $`X` there is an open $`U_0` of
$`X_0` such that {forward}`TauCeti.DescentDatum.restrict` applied to $`D`, $`U` and the stability
proof hU is isomorphic to the canonical descent datum on $`U_0 \times_S S'`, compatibly with the
inclusions
({forward (full := TauCeti.DescentDatum.exists_baseChange_hom_isIso_restrict)}`DescentDatum.exists_baseChange_hom_isIso_restrict`).
In particular a descent datum on a stable open subscheme of a scheme affine over $`S'`, relative to
an affine, flat and surjective $`p`, is effective
({forward (full := TauCeti.DescentDatum.exists_baseChange_hom_isIso_restrict_of_isAffineHom)}`DescentDatum.exists_baseChange_hom_isIso_restrict_of_isAffineHom`).
More generally, a descent datum admitting an open immersion, as a morphism of descent data, into the
canonical descent datum on a base change $`X_0 \times_S S'` is effective, with model an open of
$`X_0`
({forward (full := TauCeti.DescentDatum.Hom.exists_baseChange_hom_isIso_of_isOpenImmersion)}`DescentDatum.Hom.exists_baseChange_hom_isIso_of_isOpenImmersion`).
This is how descent data are descended on schemes which are only open in a scheme whose descent is
known, such as a quasi-projective scheme embedded as an open of the projective spectrum of its
section ring.

## Main declarations

* {forward_lean}`TauCeti.DescentDatum.IsStable D U`: the open $`U` is stable under $`D`; for
  instance the preimage in $`X` of an open of $`S` is stable
  ({forward}`TauCeti.DescentDatum.isStable_comp_preimage`).
* $`\operatorname{restrict}(D, U, hU)`: the descent datum induced on a stable open $`U`, with the
  inclusion $`\operatorname{restrictHom}(D, U, hU)` and the factorization
  {forward}`TauCeti.DescentDatum.Hom.codRestrict`.
* {forward}`TauCeti.DescentDatum.isStable_baseChange_iff`: for $`p` surjective, flat and
  quasi-compact, the stable opens of $`X_0 \times_S S'` are exactly the preimages of opens of
  $`X_0`.
* {forward}`TauCeti.DescentDatum.exists_baseChange_hom_isIso_restrict`: for such $`p`, the
  restriction of an effective descent datum to a stable open is effective.
* {forward}`TauCeti.DescentDatum.Hom.exists_baseChange_hom_isIso_of_isOpenImmersion`: for such $`p`,
  a descent datum which is open in the canonical descent datum on a base change $`X_0 \times_S S'`
  is the base change of an open of $`X_0`.
* {forward}`TauCeti.DescentDatum.exists_baseChange_hom_isIso_restrict_of_le`: for such $`p`, if the
  restriction of a descent datum to a stable open is effective, so is its restriction to every
  smaller stable open.
* {forward}`TauCeti.DescentDatum.Hom.exists_baseChange_hom_isIso_restrict_of_pullbackAlong`:
  effectivity of the base change of a descent datum to an open of the base gives effectivity of its
  restriction to the preimage of that open.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Chapter _Descent_, Section _Descent data for schemes over schemes_.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

/-- An open {lean}`U` of the carrier of a descent datum {lean}`D` is _stable_ under {lean}`D` when
$`s \cdot x \in U` exactly when $`x \in U`: its preimages under the action and under the second
projection $`S' \times_S X \longrightarrow X` agree. -/
def IsStable (U : X.left.Opens) : Prop :=
  D.act ⁻¹ᵁ U = pullback.snd p (X.hom ≫ p) ⁻¹ᵁ U

variable {D} in
/-- An open {lean}`U` is stable exactly when, for every point $`(s, x)` of $`S' \times_S X`,
$`s \cdot x \in U` exactly when $`x \in U`. -/
theorem isStable_iff {U : X.left.Opens} :
    D.IsStable U ↔ ∀ z, D.act z ∈ U ↔ pullback.snd p (X.hom ≫ p) z ∈ U :=
  SetLike.ext_iff

variable {D} in
/-- An open {lean}`U` is stable as soon as the action maps points over {lean}`U` into {lean}`U`: if
$`x \in U` always gives $`s \cdot x \in U`, then conversely $`s \cdot x \in U` gives
$`x = \pi x \cdot (s \cdot x) \in U`. -/
theorem isStable_of_forall_mem {U : X.left.Opens}
    (h : ∀ z, pullback.snd p (X.hom ≫ p) z ∈ U → D.act z ∈ U) : D.IsStable U := by
  refine isStable_iff.mpr fun z ↦ ⟨fun hz ↦ ?_, h z⟩
  have := h (D.isEquivalenceRelation.symm z) (by
    rwa [← Scheme.Hom.comp_apply, IsEquivalenceRelation.symmetry₂])
  rwa [← Scheme.Hom.comp_apply, IsEquivalenceRelation.symmetry₁] at this

@[simp]
theorem isStable_top : D.IsStable ⊤ := by
  simp [IsStable]

variable {D} in
theorem IsStable.inf {U V : X.left.Opens} (hU : D.IsStable U) (hV : D.IsStable V) :
    D.IsStable (U ⊓ V) := by
  unfold IsStable at *
  rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf, hU, hV]

variable {D} in
theorem IsStable.iSup {ι : Sort*} {U : ι → X.left.Opens} (hU : ∀ i, D.IsStable (U i)) :
    D.IsStable (⨆ i, U i) := by
  unfold IsStable at *
  simp only [Scheme.Hom.preimage_iSup, hU]

variable {D} in
/-- Stability is preserved by preimages under morphisms of descent data. -/
theorem IsStable.preimage {Y : Over S'} {E : DescentDatum p Y} (f : Hom D E) {U : Y.left.Opens}
    (hU : E.IsStable U) : D.IsStable (f.hom.left ⁻¹ᵁ U) := by
  unfold IsStable at hU ⊢
  rw [← Scheme.Hom.comp_preimage, ← f.map_act, Scheme.Hom.comp_preimage, hU]
  simp only [← Scheme.Hom.comp_preimage, pullback.lift_snd]

variable {D} in
/-- The image of a morphism of descent data which is an open immersion is stable. -/
theorem Hom.isStable_opensRange {Y : Over S'} {E : DescentDatum p Y} (f : Hom D E)
    [IsOpenImmersion f.hom.left] : E.IsStable f.hom.left.opensRange := by
  -- The action space `S' ×_S X` is the part of `S' ×_S Y` lying over the image of `f`.
  have hpb : IsPullback (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') f.hom.left (𝟙 S)
      (by simp) (by simp)) (pullback.snd p (X.hom ≫ p)) (pullback.snd p (Y.hom ≫ p))
      f.hom.left := by
    refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback p (Y.hom ≫ p))
    simpa using IsPullback.of_hasPullback p (X.hom ≫ p)
  refine isStable_of_forall_mem fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hz
  have hz' : z ∈ (pullback.snd p (Y.hom ≫ p)).base ⁻¹' (f.hom.left.base '' Set.univ) :=
    ⟨x, trivial, hx⟩
  rw [← Scheme.image_preimage_eq_of_isPullback hpb.flip] at hz'
  obtain ⟨w, -, rfl⟩ := hz'
  rw [← Scheme.Hom.comp_apply, f.map_act, Scheme.Hom.comp_apply]
  exact Scheme.Hom.mem_opensRange.mpr ⟨_, rfl⟩

/-- The preimage in {lean}`X` of an open of {lean}`S` is stable: the action
$`(s, x) \mapsto s \cdot x` does not change the image of a point in {lean}`S`. -/
theorem isStable_comp_preimage (U : S.Opens) : D.IsStable ((X.hom ≫ p) ⁻¹ᵁ U) := by
  refine isStable_iff.mpr fun z ↦ ?_
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply, act_comp_hom_comp]

section Restrict

variable (U : X.left.Opens)

/-- The inclusion $`S' \times_S U \longrightarrow S' \times_S X` of action spaces induced by an open
{lean}`U` of {lean}`X`.
-/
noncomputable abbrev restrictActionMap :
    pullback p ((Over.mk (U.ι ≫ X.hom)).hom ≫ p) ⟶ pullback p (X.hom ≫ p) :=
  pullback.map _ _ _ _ (𝟙 S') U.ι (𝟙 S) (by simp) (by simp)

variable {U}

private theorem range_restrictActionMap_comp_act_subset (hU : D.IsStable U) :
    Set.range (restrictActionMap U ≫ D.act) ⊆ Set.range U.ι := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply, isStable_iff.mp hU,
    ← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
  exact Subtype.prop _

/-- The descent datum induced by {lean}`D` on a stable open {lean}`U`: the action of {lean}`D`
restricted to $`S' \times_S U`, which lands in {lean}`U` by stability. -/
noncomputable def restrict (U : X.left.Opens) (hU : D.IsStable U) :
    DescentDatum p (Over.mk (U.ι ≫ X.hom)) where
  act := IsOpenImmersion.lift U.ι _ (D.range_restrictActionMap_comp_act_subset hU)
  act_hom := by
    simp [IsOpenImmersion.lift_fac_assoc]
  lift_act := by
    have h : pullback.lift (f := p) (Over.mk (U.ι ≫ X.hom)).hom (𝟙 _) (by simp) ≫
        restrictActionMap U = U.ι ≫ pullback.lift (f := p) X.hom (𝟙 X.left) (by simp) :=
      pullback.hom_ext (by simp) (by simp)
    rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, reassoc_of% h]
    simp
  act_assoc := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, IsOpenImmersion.lift_fac]
    have := pullback.map p (pullback.fst p ((Over.mk (U.ι ≫ X.hom)).hom ≫ p) ≫ p) p
      (pullback.fst p (X.hom ≫ p) ≫ p) (𝟙 S') (restrictActionMap U) (𝟙 S) (by simp)
      (by simp) ≫= D.act_assoc
    convert this using 1 <;>
    · simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [IsOpenImmersion.lift_fac]

/-- The restricted action is the action of {lean}`D` on points of {lean}`U`. -/
@[reassoc (attr := simp)]
theorem restrict_act_ι (hU : D.IsStable U) :
    (D.restrict U hU).act ≫ U.ι = restrictActionMap U ≫ D.act :=
  IsOpenImmersion.lift_fac _ _ _

/-- The inclusion of a stable open {lean}`U` as a morphism of descent data
{lean}`Hom (D.restrict U hU) D`. -/
noncomputable def restrictHom (U : X.left.Opens) (hU : D.IsStable U) : Hom (D.restrict U hU) D where
  hom := Over.homMk U.ι
  map_act := (D.restrict_act_ι hU).symm

@[simp]
theorem restrictHom_hom_left (hU : D.IsStable U) : (D.restrictHom U hU).hom.left = U.ι :=
  (rfl)

variable {D} in
/-- A morphism of descent data into {lean}`D` whose image lies in a stable open {lean}`U` factors
through the restriction of {lean}`D` to {lean}`U`. -/
noncomputable def Hom.codRestrict {Y : Over S'} {E : DescentDatum p Y} (f : Hom E D)
    (hU : D.IsStable U) (hf : Set.range f.hom.left ⊆ U) : Hom E (D.restrict U hU) where
  hom := Over.homMk (IsOpenImmersion.lift U.ι f.hom.left (by rwa [Scheme.Opens.range_ι]))
    (by simp [IsOpenImmersion.lift_fac_assoc])
  map_act := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc, restrict_act_ι, Over.homMk_left, IsOpenImmersion.lift_fac]
    rw [← f.map_act, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [IsOpenImmersion.lift_fac]

variable {D} in
@[reassoc (attr := simp)]
theorem Hom.codRestrict_hom_left_ι {Y : Over S'} {E : DescentDatum p Y} (f : Hom E D)
    (hU : D.IsStable U) (hf : Set.range f.hom.left ⊆ U) :
    (f.codRestrict hU hf).hom.left ≫ U.ι = f.hom.left :=
  IsOpenImmersion.lift_fac _ _ _

variable {D} in
@[simp]
theorem Hom.restrictHom_comp_codRestrict {Y : Over S'} {E : DescentDatum p Y} (f : Hom E D)
    (hU : D.IsStable U) (hf : Set.range f.hom.left ⊆ U) :
    (D.restrictHom U hU).comp (f.codRestrict hU hf) = f :=
  Hom.ext (Over.OverMorphism.ext (by simp))

variable {D} in
/-- {name}`Hom.codRestrict` is the unique factorization through the restriction of {lean}`D` to
{lean}`U`. -/
theorem Hom.eq_codRestrict_iff {Y : Over S'} {E : DescentDatum p Y} (f : Hom E D)
    (hU : D.IsStable U) (hf : Set.range f.hom.left ⊆ U) (g : Hom E (D.restrict U hU)) :
    g = f.codRestrict hU hf ↔ (D.restrictHom U hU).comp g = f := by
  refine ⟨fun h ↦ h ▸ f.restrictHom_comp_codRestrict hU hf, fun h ↦ ?_⟩
  refine Hom.ext (Over.OverMorphism.ext ?_)
  rw [← cancel_mono U.ι, Hom.codRestrict_hom_left_ι, ← h]
  simp

variable {D} in
/-- A morphism of descent data into {lean}`D` which is an open immersion with image a stable open
{lean}`U` is an isomorphism onto the restriction of {lean}`D` to {lean}`U`. -/
theorem Hom.isIso_codRestrict_hom {Y : Over S'} {E : DescentDatum p Y} (f : Hom E D)
    [IsOpenImmersion f.hom.left] (hU : D.IsStable U) (hf : Set.range f.hom.left = U) :
    IsIso (f.codRestrict hU hf.subset).hom := by
  suffices IsIso ((Over.forget S').map (f.codRestrict hU hf.subset).hom) from
    isIso_of_reflects_iso _ (Over.forget S')
  have hrange : Set.range f.hom.left = Set.range U.ι := hf.trans (Scheme.Opens.range_ι U).symm
  -- The corestriction is the isomorphism between two open immersions with the same range.
  have : (f.codRestrict hU hf.subset).hom.left =
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom := by
    rw [← cancel_mono U.ι, Hom.codRestrict_hom_left_ι, IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [Over.forget_map, this]
  infer_instance

end Restrict

section BaseChange

variable (p) in
/-- For the canonical descent datum on a base change $`X_0 \times_S S'`, the preimage of every open
of {lean}`X₀` is stable. -/
theorem isStable_baseChange_preimage (X₀ : Over S) (U₀ : X₀.left.Opens) :
    (baseChange p X₀).IsStable (pullback.fst X₀.hom p ⁻¹ᵁ U₀) := by
  rw [IsStable, ← Scheme.Hom.comp_preimage, baseChange_act_fst, Scheme.Hom.comp_preimage]

/-- Stability under the canonical descent datum on $`X_0 \times_S S'` says that the open is a union
of fibres of the projection $`X_0 \times_S S' \longrightarrow X_0`. -/
theorem IsStable.mem_of_fst_eq {X₀ : Over S} {V : (pullback X₀.hom p).Opens}
    (hV : (baseChange p X₀).IsStable V) {v w : ((pullback X₀.hom p : Scheme.{u}) : Type u)}
    (h : pullback.fst X₀.hom p v = pullback.fst X₀.hom p w) (hv : v ∈ V) : w ∈ V := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback v w h
  -- The point `z` of `(X₀ ×_S S') ×_{X₀} (X₀ ×_S S')` over `(v, w)` gives the point
  -- `(π w, v)` of the action space, which the canonical action sends to `w`.
  let φ : pullback (pullback.fst X₀.hom p) (pullback.fst X₀.hom p) ⟶
      pullback p (((Over.pullback p).obj X₀).hom ≫ p) :=
    pullback.lift (pullback.snd _ _ ≫ pullback.snd X₀.hom p) (pullback.fst _ _) <| by
      simp only [Over.pullback_obj_hom, Category.assoc, ← pullback.condition,
        pullback.condition_assoc]
  have hφ₁ : φ ≫ (baseChange p X₀).act = pullback.snd _ _ := by
    refine pullback.hom_ext ?_ ?_
    · simp [φ, pullback.condition]
    · simp [φ]
  have hφ₂ : φ ≫ pullback.snd _ _ = pullback.fst _ _ := pullback.lift_snd _ _ _
  have hz : φ z ∈ pullback.snd p (((Over.pullback p).obj X₀).hom ≫ p) ⁻¹ᵁ V := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hφ₂, hz₁]
    exact hv
  rw [← hV, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hφ₁, hz₂] at hz
  exact hz

variable [Surjective p] [Flat p] [QuasiCompact p]

/-- *Descent of opens.* For {lean}`p` surjective, flat and quasi-compact, every open of
$`X_0 \times_S S'` which is stable under the canonical descent datum is the preimage of a unique
open of {lean}`X₀`. -/
theorem existsUnique_preimage_eq_of_isStable {X₀ : Over S} {V : (pullback X₀.hom p).Opens}
    (hV : (baseChange p X₀).IsStable V) :
    ∃! U₀ : X₀.left.Opens, pullback.fst X₀.hom p ⁻¹ᵁ U₀ = V := by
  let g := pullback.fst X₀.hom p
  have hsat : g ⁻¹' (g '' V) = V := by
    refine subset_antisymm ?_ (Set.subset_preimage_image _ _)
    rintro w ⟨v, hv, h⟩
    exact IsStable.mem_of_fst_eq hV h hv
  refine ⟨⟨g '' V, ?_⟩, Opens.ext hsat, fun U₀ hU₀ ↦ ?_⟩
  · rw [← (Flat.isQuotientMap_of_surjective g).isOpen_preimage, hsat]
    exact V.isOpen
  · exact Opens.ext (Set.preimage_injective.mpr g.surjective
      ((congrArg SetLike.coe hU₀).trans hsat.symm))

variable (p) in
/-- For {lean}`p` surjective, flat and quasi-compact, the opens of $`X_0 \times_S S'` which are
stable under the canonical descent datum are exactly the preimages of opens of {lean}`X₀`. -/
theorem isStable_baseChange_iff {X₀ : Over S} {V : (pullback X₀.hom p).Opens} :
    (baseChange p X₀).IsStable V ↔ ∃ U₀ : X₀.left.Opens, pullback.fst X₀.hom p ⁻¹ᵁ U₀ = V :=
  ⟨fun hV ↦ (existsUnique_preimage_eq_of_isStable hV).exists,
    fun ⟨U₀, hU₀⟩ ↦ hU₀ ▸ isStable_baseChange_preimage p X₀ U₀⟩

end BaseChange

section Effective

variable [Surjective p] [Flat p] [QuasiCompact p]

variable {D} in
/-- *Effectivity passes to stable opens.* Let {lean}`p` be surjective, flat and quasi-compact, and
let {lean}`f` be an isomorphism from the canonical descent datum on $`X_0 \times_S S'` to {lean}`D`.
For every stable open {lean}`U` of {lean}`X` there is an open $`U_0` of {lean}`X₀` such that the
restriction of {lean}`D` to {lean}`U` is isomorphic to the canonical descent datum on
$`U_0 \times_S S'`, compatibly with {lean}`f` and the two inclusions. -/
theorem exists_baseChange_hom_isIso_restrict {X₀ : Over S} (f : Hom (baseChange p X₀) D)
    [IsIso f.hom] {U : X.left.Opens} (hU : D.IsStable U) :
    ∃ (U₀ : X₀.left.Opens) (g : Hom (baseChange p (Over.mk (U₀.ι ≫ X₀.hom))) (D.restrict U hU)),
      IsIso g.hom ∧
        (D.restrictHom U hU).comp g = f.comp (baseChangeHom p (Over.homMk U₀.ι)) := by
  obtain ⟨U₀, hU₀⟩ := (isStable_baseChange_iff p).mp (hU.preimage f)
  let m := baseChangeHom p (Over.homMk U₀.ι : Over.mk (U₀.ι ≫ X₀.hom) ⟶ X₀)
  -- `U₀ ×_S S'` is the preimage of `U₀` in `X₀ ×_S S'`.
  have hm : IsPullback (pullback.fst (U₀.ι ≫ X₀.hom) p) m.hom.left U₀.ι (pullback.fst X₀.hom p) :=
    (isPullback_baseChangeHom p (Over.homMk U₀.ι : Over.mk (U₀.ι ≫ X₀.hom) ⟶ X₀)).flip
  -- The image of `U₀ ×_S S'` in `X₀ ×_S S'` is the preimage of `U₀`, which `f` maps onto `U`.
  have hrange : Set.range m.hom.left = SetLike.coe (pullback.fst X₀.hom p ⁻¹ᵁ U₀) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (isPullback_baseChangeHom p _)]
    exact congrArg (pullback.fst X₀.hom p ⁻¹' ·) (Scheme.Opens.range_ι U₀)
  -- `f` maps the image `pullback.fst X₀.hom p ⁻¹ᵁ U₀` of `U₀ ×_S S'` onto `U`.
  have hrange' : Set.range (f.comp m).hom.left = Set.range U.ι := by
    simp [Set.range_comp, hrange, hU₀, Set.image_preimage_eq _ f.hom.left.surjective]
  have : IsOpenImmersion m.hom.left := MorphismProperty.of_isPullback hm inferInstance
  have : IsOpenImmersion (f.comp m).hom.left := by
    rw [Hom.comp_hom, Over.comp_left]
    infer_instance
  exact ⟨U₀, _, (f.comp m).isIso_codRestrict_hom hU (hrange'.trans (Scheme.Opens.range_ι U)),
    Hom.restrictHom_comp_codRestrict _ _ _⟩

variable {D} in
/-- *Descent of schemes open in a descended scheme.* Let {lean}`p` be surjective, flat and
quasi-compact, and let $`f : X \longrightarrow X_0 \times_S S'` be an open immersion which is a
morphism of descent data from {lean}`D` to the canonical descent datum on a base change. Then
{lean}`D` is effective: it is isomorphic to the canonical descent datum on $`U_0 \times_S S'` for an
open $`U_0` of {lean}`X₀`, under an isomorphism which identifies {lean}`f` with the base change of
the inclusion of $`U_0`. -/
theorem Hom.exists_baseChange_hom_isIso_of_isOpenImmersion {X₀ : Over S}
    (f : Hom D (baseChange p X₀)) [IsOpenImmersion f.hom.left] :
    ∃ (U₀ : X₀.left.Opens) (g : Hom (baseChange p (Over.mk (U₀.ι ≫ X₀.hom))) D),
      IsIso g.hom ∧ f.comp g = baseChangeHom p (Over.homMk U₀.ι) := by
  have hV := f.isStable_opensRange
  obtain ⟨U₀, g, hg, hgf⟩ := exists_baseChange_hom_isIso_restrict (Hom.id _) hV
  -- `f` identifies `D` with the restriction of the canonical descent datum to the image of `f`.
  have hf : Set.range f.hom.left = f.hom.left.opensRange := (Scheme.Hom.coe_opensRange _).symm
  have := f.isIso_codRestrict_hom hV hf
  set e := f.codRestrict hV hf.subset
  have he : ((baseChange p X₀).restrictHom _ hV).comp e = f :=
    Hom.restrictHom_comp_codRestrict _ _ _
  refine ⟨U₀, e.inv.comp g, by rw [Hom.comp_hom]; infer_instance, ?_⟩
  calc f.comp (e.inv.comp g)
      = (((baseChange p X₀).restrictHom _ hV).comp e).comp (e.inv.comp g) := by rw [he]
    _ = _ := by simp [hgf]

/-- *Effectivity passes to smaller stable opens.* Let {lean}`p` be surjective, flat and
quasi-compact, and let $`V \le U` be stable opens of {lean}`X`. If the restriction of {lean}`D` to
{lean}`U` is effective, so is its restriction to {lean}`V`. -/
theorem exists_baseChange_hom_isIso_restrict_of_le {U V : X.left.Opens} (hU : D.IsStable U)
    (hV : D.IsStable V) (hVU : V ≤ U) {X₀ : Over S} (f : Hom (baseChange p X₀) (D.restrict U hU))
    [IsIso f.hom] :
    ∃ (V₀ : X₀.left.Opens) (g : Hom (baseChange p (Over.mk (V₀.ι ≫ X₀.hom))) (D.restrict V hV)),
      IsIso g.hom := by
  -- The inclusion of `V` factors through `U`, and so is an open immersion into `X₀ ×_S S'`.
  let i := (D.restrictHom V hV).codRestrict hU (by simpa using hVU)
  have : IsOpenImmersion i.hom.left := by
    have : IsOpenImmersion (i.hom.left ≫ U.ι) := by
      rw [Hom.codRestrict_hom_left_ι, restrictHom_hom_left]
      infer_instance
    exact IsOpenImmersion.of_comp _ U.ι
  have : IsOpenImmersion (f.inv.comp i).hom.left := by
    rw [Hom.comp_hom, Over.comp_left, Hom.inv_hom]
    infer_instance
  obtain ⟨V₀, g, hg, -⟩ := (f.inv.comp i).exists_baseChange_hom_isIso_of_isOpenImmersion
  exact ⟨V₀, g, hg⟩

end Effective

variable {D} in
/-- A descent datum relative to an affine, flat and surjective {lean}`p`, on a stable open {lean}`U`
of a scheme {lean}`X` affine over {lean}`S'`, is effective: it is isomorphic to the canonical
descent datum on $`U_0 \times_S S'` for an open $`U_0` of the descended scheme {lean}`D.descended`.
-/
theorem exists_baseChange_hom_isIso_restrict_of_isAffineHom [IsAffineHom p] [Flat p]
    [Surjective p] [IsAffineHom X.hom] {U : X.left.Opens} (hU : D.IsStable U) :
    ∃ (U₀ : D.descended.left.Opens)
      (g : Hom (baseChange p (Over.mk (U₀.ι ≫ D.descended.hom))) (D.restrict U hU)),
      IsIso g.hom := by
  obtain ⟨U₀, g, hg, -⟩ := exists_baseChange_hom_isIso_restrict D.toBaseChangeDescended.inv hU
  exact ⟨U₀, g, hg⟩

section PullbackAlong

variable {D} {U : S.Opens} {Y₀ : Over U.toScheme}
  (f : Hom (baseChange (pullback.fst U.ι p) Y₀) (D.pullbackAlong U.ι)) [IsIso f.hom]

/-- An isomorphism from a canonical descent datum to the base change of {lean}`D` to an open
{lean}`U` of {lean}`S` gives an open immersion $`Y_0 \times_S S' \longrightarrow X`. -/
instance Hom.isOpenImmersion_ofPullbackAlong_hom_left :
    IsOpenImmersion f.ofPullbackAlong.hom.left := by
  have : IsIso f.hom.left := (Over.forget _).map_isIso f.hom
  rw [Hom.ofPullbackAlong_hom_left]
  infer_instance

/-- The open immersion $`Y_0 \times_S S' \longrightarrow X` given by an isomorphism onto the base
change of {lean}`D` to an open {lean}`U` of {lean}`S` has image the preimage of {lean}`U` in
{lean}`X`. -/
theorem Hom.opensRange_ofPullbackAlong_hom_left :
    f.ofPullbackAlong.hom.left.opensRange = (X.hom ≫ p) ⁻¹ᵁ U := by
  have : IsIso f.hom.left := (Over.forget _).map_isIso f.hom
  simp only [Hom.ofPullbackAlong_hom_left]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackSnd,
    Scheme.Opens.opensRange_ι, Scheme.Hom.comp_preimage]

/-- *Effectivity after base change to an open gives effectivity of the restriction.* If the base
change {lean}`D.pullbackAlong U.ι` of {lean}`D` to an open {lean}`U` of {lean}`S` is isomorphic to
the canonical descent datum on $`Y_0 \times_U (U \times_S S')`, then the restriction of {lean}`D` to
the preimage of {lean}`U` in {lean}`X` is isomorphic to the canonical descent datum on
$`Y_0 \times_S S'`, with {lean}`Y₀` viewed over {lean}`S`, compatibly with
{name}`Hom.ofPullbackAlong`. -/
theorem Hom.exists_baseChange_hom_isIso_restrict_of_pullbackAlong :
    ∃ g : Hom (baseChange p ((Over.map U.ι).obj Y₀)) (D.restrict _ (D.isStable_comp_preimage U)),
      IsIso g.hom ∧ (D.restrictHom _ _).comp g = f.ofPullbackAlong := by
  have hrange : Set.range f.ofPullbackAlong.hom.left = (X.hom ≫ p) ⁻¹ᵁ U := by
    rw [← Scheme.Hom.coe_opensRange, f.opensRange_ofPullbackAlong_hom_left]
  exact ⟨_, f.ofPullbackAlong.isIso_codRestrict_hom _ hrange,
    Hom.restrictHom_comp_codRestrict _ _ _⟩

end PullbackAlong

end TauCeti.DescentDatum
