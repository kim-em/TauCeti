/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

set_option doc.verso true

/-!
# The graph of a rational map

For a rational map $`f \colon X \dashrightarrow Y` with representative $`(V, g)` (Mathlib's
{name}`AlgebraicGeometry.Scheme.RationalMap.representative`), the _graph_ $`\Gamma_f` is the
scheme-theoretic image of $`\gamma_f = (\iota_V, g) \colon V \to X \times Y`, and its _projections_
$`\pi_1 \colon \Gamma_f \to X` and $`\pi_2 \colon \Gamma_f \to Y` are the closed immersion
$`\Gamma_f \to X \times Y` followed by the projections of the product. The map $`\gamma_f` factors
through $`\Gamma_f`, with $`\pi_1 \circ \gamma_f = \iota_V` and $`\pi_2 \circ \gamma_f = g`.

This is Tau Ceti's graph closure {name}`TauCeti.AlgebraicGeometry.graphClosure` over the terminal
scheme: $`X \times Y` is the fibre product $`X \times_{\operatorname{Spec} \mathbb{Z}} Y`
(Mathlib's {name}`prodIsoPullback` identifies it with the categorical product), and the
definitions below are abbreviations, so the graph closure API applies to them. For instance,
{name}`TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureFst` and
{name}`TauCeti.AlgebraicGeometry.toGraphClosure_graphClosureSnd` give
$`\pi_1 \circ \gamma_f = \iota_V` and $`\pi_2 \circ \gamma_f = g`, and
{name}`TauCeti.AlgebraicGeometry.isIso_graphClosureFst_restrict` shows that $`\pi_1` is an
isomorphism over $`V` when $`Y` is separated and $`V \to X` is quasi-compact.

Tau Ceti's {name}`AlgebraicGeometry.Scheme.Hom.isIntegral_image` (in
{module}`TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic`) gives that $`\Gamma_f` is integral
when $`X` is integral. When $`X` is reduced,
{name}`AlgebraicGeometry.Scheme.Hom.range_imageι_of_isReduced` and
{name}`AlgebraicGeometry.Scheme.Hom.isDominant_toImage_of_isReduced` (same file) show that
$`\Gamma_f` is supported on the closure of the image of $`V` and that the factorization
$`V \to \Gamma_f` is dominant. When $`\gamma_f` is quasi-compact (for instance when $`X` is a
Noetherian topological space, or when $`V \to X` is quasi-compact and $`Y` is quasi-separated),
the same holds by Mathlib's instances and Tau Ceti's
{name}`AlgebraicGeometry.Scheme.Hom.range_imageι`, and $`V \to \Gamma_f` is quasi-compact.

A morphism $`a \colon U \to X \times Y` such that $`a \circ i` is $`\gamma_f` after some morphism,
for a scheme-theoretically dominant $`i \colon V \to U` (for instance the inclusion of an open
dense in a reduced open $`U`), has its scheme-theoretic image inside $`\Gamma_f`
({forward}`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le_of_comp_eq`), since kernels can
be compared along a scheme-theoretically dominant morphism
({name}`AlgebraicGeometry.Scheme.Hom.ker_le_ker_of_comp_eq`). In particular, let $`r` be any
partial map representing $`f` and $`U \subseteq X` a reduced open contained in the domain of
$`r`. A morphism with source $`U` that is the graph of the restriction of $`r` to all of $`U` has
its image inside $`\Gamma_f` ({forward}`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le`):
its restriction to $`U \cap W`, for a dense open $`W` on which $`r` and the representative of
$`f` agree, factors through $`\gamma_f`, and $`U \cap W` is dense in $`U`.

When $`X` is reduced, or more generally when the domains of the representative and of a partial
map $`g` representing $`f` are, $`\Gamma_f` does not depend on the representative: the graph of
$`g` has the same kernel as $`\gamma_f`. When $`g` is over a separated base $`S`, $`\gamma_g`
factors through the closed subscheme $`X \times_S Y` of $`X \times Y`, and $`\Gamma_f` is the
graph closure over $`S` of $`g`
({forward}`AlgebraicGeometry.Scheme.RationalMap.graphIsoGraphClosure`), with no separatedness
hypothesis on $`Y`. For $`X` reduced and $`f` an $`S`-rational map over a separated base $`S`,
this gives the properties of the projections: $`\pi_1` is proper when $`Y` is proper over $`S`,
an isomorphism over the domain of definition of $`f` when $`Y` is separated and the inclusion of
that domain is quasi-compact, and a modification when both hold. Over a field $`K`, with $`X`
reduced and irreducible and $`X` and $`Y` locally of finite type over $`K`, $`\Gamma_f` has the
dimension of $`X`.

For any rational map $`f` over a base $`S` (with no reducedness or separatedness hypotheses),
$`\pi_2` is surjective when $`f` is dominant and $`X` is proper over $`S`: the graph closure over
$`S` of the restriction of the representative of $`f` to a dense open on which it is over $`S`
maps into $`\Gamma_f` over $`Y`.

Together these give the properties of the graph for a $`K`-rational map
$`f \colon X \dashrightarrow Y` with $`X` integral and $`X` and $`Y` proper over a field $`K`, for
instance projective varieties: $`X` is then Noetherian and $`Y` separated, so all the hypotheses
above hold.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.RationalMap.graphLift`: the morphism
  $`\gamma_f = (\iota_V, g) \colon V \to X \times Y`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.graph`: the graph $`\Gamma_f`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.graphι`: the closed immersion
  $`\Gamma_f \to X \times Y`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.graphFst`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.graphSnd`: the projections $`\pi_1` and $`\pi_2`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.toGraph`: the factorization $`V \to \Gamma_f` of
  $`\gamma_f`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.graphIsoGraphClosure`: for a separated base
  $`S` and a partial map $`g` over $`S` representing $`f` with reduced domains, the isomorphism of
  $`\Gamma_f` with the graph closure of $`g` in $`X \times_S Y`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le_of_comp_eq`: a morphism which,
  after a scheme-theoretically dominant morphism into its source, is $`\gamma_f` after some
  morphism has its image inside $`\Gamma_f`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le`: for a partial map $`r`
  representing $`f` and a reduced open $`U` contained in the domain of $`r`, a morphism with
  source $`U` that is the graph of the restriction of $`r` to all of $`U` has its image inside
  $`\Gamma_f`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isIntegral_graph`: the graph of a rational map
  out of an integral scheme is integral.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.ker_opensGraph_eq_ker_graphLift`: independence
  of the representative.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isProper_graphFst`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.isIso_graphFst_restrict` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.isModification_graphFst`: for $`X` reduced and
  $`f` over a separated base $`S`, $`\pi_1` is proper when $`Y` is proper over $`S`, an
  isomorphism over the domain of definition of $`f` when $`Y` is separated and the inclusion of
  that domain is quasi-compact, and a modification when $`Y` is proper over $`S` and that
  inclusion is quasi-compact.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isDominant_graphFst` and
  {forward}`AlgebraicGeometry.Scheme.RationalMap.isDominant_graphSnd`: $`\pi_1` is dominant, and
  so is $`\pi_2` when $`f` is dominant.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.comp_graphSnd_eq_of_comp_graphFst`: a morphism
  into $`\Gamma_f` whose composite with $`\pi_1` lands in the domain of definition of $`f` has
  composite with $`\pi_2` given by $`f` on that domain.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.surjective_graphSnd`: $`\pi_2` is surjective for
  dominant $`f` over a base $`S` over which $`X` is proper.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.topologicalKrullDim_graph`: over a field $`K`,
  for $`X` reduced and irreducible and $`X` and $`Y` locally of finite type over $`K`, $`\Gamma_f`
  has the dimension of $`X`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.graph_isIntegral_and_projections`: for $`X`
  integral and $`f` a $`K`-rational map between schemes proper over a field $`K`, $`\Gamma_f` is
  integral of the dimension of $`X`, $`\pi_1` is proper and an isomorphism over the domain of
  definition of $`f`, and $`\pi_2` is surjective when $`f` is dominant.

## References

* [T.-C. Dinh and N. Sibony, _Une borne supérieure pour l'entropie topologique d'une application
  rationnelle_, Ann. of Math. 161 (2005)](https://arxiv.org/abs/math/0303271), the graph of a
  rational map and its projections.
-/

public section

open CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

variable {X Y S : Scheme.{u}} (f : X ⤏ Y)

/-- The morphism $`\gamma_f = (\iota_V, g) : V \to X \times Y` for the representative $`(V, g)` of
{lean}`f`, with $`X \times Y` the fibre product over the terminal scheme. -/
abbrev graphLift :
    f.representative.domain.toScheme ⟶ pullback (terminal.from X) (terminal.from Y) :=
  opensGraph (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The graph $`\Gamma_f` of a rational map {lean}`f : X ⤏ Y`: the scheme-theoretic image of
$`\gamma_f = (\iota_V, g) : V \to X \times Y` for the representative $`(V, g)` of {lean}`f`, that
is, the graph closure of $`g` over the terminal scheme. -/
abbrev graph : Scheme.{u} :=
  graphClosure (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The closed immersion of the graph $`\Gamma_f` into $`X \times Y`. -/
abbrev graphι : graph f ⟶ pullback (terminal.from X) (terminal.from Y) :=
  (graphLift f).imageι

/-- The first projection $`\pi_1 : \Gamma_f \to X` of the graph. -/
abbrev graphFst : graph f ⟶ X :=
  graphClosureFst (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The second projection $`\pi_2 : \Gamma_f \to Y` of the graph. -/
abbrev graphSnd : graph f ⟶ Y :=
  graphClosureSnd (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- The factorization $`V \to \Gamma_f` of $`\gamma_f` through the graph. -/
abbrev toGraph : f.representative.domain.toScheme ⟶ graph f :=
  toGraphClosure (terminal.from X) (terminal.from Y) f.representative.domain f.representative.hom
    (terminal.hom_ext _ _)

/-- Out of a Noetherian space, $`\gamma_f` is quasi-compact: its source is an open subspace of a
Noetherian space. -/
instance quasiCompact_graphLift [NoetherianSpace X] : QuasiCompact (graphLift f) :=
  have : NoetherianSpace f.representative.domain.toScheme :=
    NoetherianSpace.set (f.representative.domain : Set X)
  quasiCompact_of_noetherianSpace_source _

/-- The graph of a rational map out of an integral scheme is integral. -/
instance isIntegral_graph [IsIntegral X] : IsIntegral (graph f) :=
  inferInstance

/-- The closed immersion $`\Gamma_f \to X \times Y` has the kernel of $`\gamma_f`. -/
theorem ker_graphι : (graphι f).ker = (graphLift f).ker := by
  rw [graphι, Hom.imageι, IdealSheafData.ker_subschemeι]

/-- *Independence of the representative.* If the domains of a partial map {lean}`g` representing
{lean}`f` and of the representative of {lean}`f` are reduced (for instance if {lean}`X` is), the
graph of {lean}`g` has the same kernel as $`\gamma_f`, so the same scheme-theoretic image
$`\Gamma_f`. -/
theorem ker_opensGraph_eq_ker_graphLift (g : X.PartialMap Y) [IsReduced g.domain]
    [IsReduced f.representative.domain] (hg : g.toRationalMap = f) :
    (opensGraph (terminal.from X) (terminal.from Y) g.domain g.hom
      (terminal.hom_ext _ _)).ker = (graphLift f).ker := by
  -- `g` and the representative of `f` agree on a dense open `W`, and restricting a graph to a
  -- dense open of a reduced open does not change its kernel
  obtain ⟨W, hW, hWg, hWf, e⟩ :=
    PartialMap.toRationalMap_eq_iff.mp (hg.trans f.toRationalMap_representative.symm)
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (fun x _ ↦ hW x) hWg
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (fun x _ ↦ hW x) hWf
  rw [graphLift, ← ker_opensGraph_homOfLE_comp hWg, ← ker_opensGraph_homOfLE_comp hWf]
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom] at e
  congr 2

section Base

variable (sX : X ⟶ S) (sY : Y ⟶ S)

/-- *The second projection of the graph of a dominant rational map is surjective* when {lean}`X` is
proper over a base {lean}`S` over which {lean}`f` is defined. -/
theorem surjective_graphSnd [f.IsOver sX sY] [IsProper sX] [f.IsDominant] :
    Surjective (graphSnd f) := by
  -- restrict the representative of `f` to a dense open `U` on which it is over `S`
  have : f.representative.toRationalMap.IsOver sX sY := by
    rwa [f.toRationalMap_representative]
  obtain ⟨U, hU, hUV, _⟩ := f.representative.exists_restrict_isOver sX sY
  set g := f.representative.restrict U hU hUV
  set h := opensGraph sX sY g.domain g.hom (g.over sX sY)
  have hgV : g.domain ≤ f.representative.domain := hUV
  have hg : g.hom = X.homOfLE hgV ≫ f.representative.hom := PartialMap.restrict_hom ..
  -- the graph closure of `g` over `S` maps to `Γ_f` over `Y`
  have e : h ≫ pullbackToProd sX sY = X.homOfLE hgV ≫ graphLift f := by
    apply pullback.hom_ext <;> simp [h, hg, Scheme.homOfLE_ι]
  have H : (graphι f).ker ≤ (h.imageι ≫ pullbackToProd sX sY).ker := by
    rw [Scheme.Hom.ker_imageι_comp, e, IdealSheafData.ker_subschemeι]
    exact Scheme.Hom.le_ker_comp _ _
  have e' : IsClosedImmersion.lift _ _ H ≫ graphSnd f =
      graphClosureSnd sX sY g.domain g.hom (g.over sX sY) := by
    simp [h, graphSnd, graphClosureSnd_def]
  suffices Surjective (graphClosureSnd sX sY g.domain g.hom (g.over sX sY)) by
    rw [← e'] at this
    exact Surjective.of_comp (IsClosedImmersion.lift _ _ H) _
  -- the second projection is dominant, since `g` is, and has closed range
  have : IsDominant (toGraphClosure sX sY g.domain g.hom (g.over sX sY) ≫
      graphClosureSnd sX sY g.domain g.hom (g.over sX sY)) := by
    rw [toGraphClosure_graphClosureSnd]
    infer_instance
  have := IsDominant.of_comp (toGraphClosure sX sY g.domain g.hom (g.over sX sY))
    (graphClosureSnd sX sY g.domain g.hom (g.over sX sY))
  exact surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range

variable (g : X.PartialMap Y) [g.IsOver sX sY] [IsReduced g.domain]
  [IsReduced f.representative.domain]

private theorem ker_imageι_comp_pullbackToProd (hg : g.toRationalMap = f) :
    ((opensGraph sX sY g.domain g.hom (g.over sX sY)).imageι ≫ pullbackToProd sX sY).ker =
      (graphι f).ker := by
  rw [Scheme.Hom.ker_imageι_comp, IdealSheafData.ker_subschemeι,
    ← ker_opensGraph_eq_ker_graphLift f g hg]
  congr 1
  apply pullback.hom_ext <;> simp

variable [S.IsSeparated]

/-- *The graph lies in $`X \times_S Y`.* For a separated base {lean}`S` and a partial map {lean}`g`
over {lean}`S` representing {lean}`f : X ⤏ Y` whose domain and that of {lean}`f.representative` are
reduced (for instance {lean}`X` reduced), the graph $`\Gamma_f \subseteq X \times Y` is isomorphic
to the graph closure of {lean}`g` in $`X \times_S Y`, compatibly with the projections. -/
def graphIsoGraphClosure (hg : g.toRationalMap = f) :
    graph f ≅ graphClosure sX sY g.domain g.hom (g.over sX sY) :=
  have := IsClosedImmersion.isIso_lift _ _ (ker_imageι_comp_pullbackToProd f sX sY g hg)
  asIso (IsClosedImmersion.lift _ (graphι f) (ker_imageι_comp_pullbackToProd f sX sY g hg).le)

/-- The isomorphism {name}`graphIsoGraphClosure` is compatible with the closed immersions into
$`X \times Y`: the graph closure embeds in $`X \times Y` through the closed immersion
$`X \times_S Y \to X \times Y`. -/
@[reassoc (attr := simp)]
theorem graphIsoGraphClosure_hom_imageι_pullbackToProd (hg : g.toRationalMap = f) :
    (graphIsoGraphClosure f sX sY g hg).hom ≫
      (opensGraph sX sY g.domain g.hom (g.over sX sY)).imageι ≫ pullbackToProd sX sY = graphι f :=
  IsClosedImmersion.lift_fac _ _ _

/-- The isomorphism {name}`graphIsoGraphClosure` is compatible with the first projections. -/
@[reassoc (attr := simp)]
theorem graphIsoGraphClosure_hom_graphClosureFst (hg : g.toRationalMap = f) :
    (graphIsoGraphClosure f sX sY g hg).hom ≫
      graphClosureFst sX sY g.domain g.hom (g.over sX sY) = graphFst f := by
  have := graphIsoGraphClosure_hom_imageι_pullbackToProd f sX sY g hg =≫ pullback.fst _ _
  simp only [Category.assoc, pullback.lift_fst, Category.comp_id] at this
  rw [graphClosureFst_def, this]
  exact (graphClosureFst_def _ _ _ _ _).symm

/-- The isomorphism {name}`graphIsoGraphClosure` is compatible with the second projections. -/
@[reassoc (attr := simp)]
theorem graphIsoGraphClosure_hom_graphClosureSnd (hg : g.toRationalMap = f) :
    (graphIsoGraphClosure f sX sY g hg).hom ≫
      graphClosureSnd sX sY g.domain g.hom (g.over sX sY) = graphSnd f := by
  have := graphIsoGraphClosure_hom_imageι_pullbackToProd f sX sY g hg =≫ pullback.snd _ _
  simp only [Category.assoc, pullback.lift_snd, Category.comp_id] at this
  rw [graphClosureSnd_def, this]
  exact (graphClosureSnd_def _ _ _ _ _).symm

end Base

section Projections

variable [IsReduced X]

/-- *The first projection of the graph is proper*, for {lean}`X` reduced, when {lean}`Y` is proper
over a separated base {lean}`S` over which {lean}`f` is defined. -/
theorem isProper_graphFst (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [f.IsOver sX sY]
    [IsProper sY] : IsProper (graphFst f) := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  rw [← graphIsoGraphClosure_hom_graphClosureFst g.toRationalMap sX sY g rfl]
  infer_instance

/-- *The first projection of the graph is an isomorphism over the domain of definition* of
{lean}`f`, for {lean}`X` reduced, {lean}`Y` separated and the inclusion of the domain quasi-compact
(for instance when {lean}`X` is locally Noetherian). -/
instance isIso_graphFst_restrict [Y.IsSeparated] [QuasiCompact f.domain.ι] :
    IsIso (graphFst f ∣_ f.domain) := by
  have : QuasiCompact f.toPartialMap.domain.ι := by rwa [f.toPartialMap_domain]
  have : f.toPartialMap.IsOver (terminal.from X) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  rw [← graphIsoGraphClosure_hom_graphClosureFst f (terminal.from X) (terminal.from Y)
    f.toPartialMap f.toRationalMap_toPartialMap, morphismRestrict_comp]
  have h : IsIso (graphClosureFst (terminal.from X) (terminal.from Y) f.toPartialMap.domain
      f.toPartialMap.hom (f.toPartialMap.over _ _) ∣_ f.domain) := by
    rw [← f.toPartialMap_domain]
    infer_instance
  exact IsIso.comp_isIso' (isPullback_morphismRestrict _ _).isIso_fst_of_isIso h

/-- For {lean}`X` reduced, {lean}`Y` separated and the inclusion of the domain of definition $`U` of
{lean}`f` quasi-compact, let $`a : T \longrightarrow \Gamma_f` be a morphism with $`\pi_1 \circ a`
landing in $`U`, through $`b : T \longrightarrow U`. Then $`\pi_2 \circ a` is $`f_U \circ b`, for
the representative $`f_U` of {lean}`f` on $`U`. -/
theorem comp_graphSnd_eq_of_comp_graphFst [Y.IsSeparated] [QuasiCompact f.domain.ι]
    {T : Scheme.{u}} (a : T ⟶ graph f) (b : T ⟶ f.toPartialMap.domain.toScheme)
    (h : b ≫ f.toPartialMap.domain.ι = a ≫ graphFst f) :
    a ≫ graphSnd f = b ≫ f.toPartialMap.hom := by
  have : QuasiCompact f.toPartialMap.domain.ι := by rwa [f.toPartialMap_domain]
  have : f.toPartialMap.IsOver (terminal.from X) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  set e := graphIsoGraphClosure f (terminal.from X) (terminal.from Y) f.toPartialMap
    f.toRationalMap_toPartialMap
  set p := graphClosureFst (terminal.from X) (terminal.from Y) f.toPartialMap.domain
    f.toPartialMap.hom (f.toPartialMap.over _ _)
  set q := graphClosureSnd (terminal.from X) (terminal.from Y) f.toPartialMap.domain
    f.toPartialMap.hom (f.toPartialMap.over _ _)
  have hc : (a ≫ e.hom) ≫ p = b ≫ f.toPartialMap.domain.ι := by
    rw [Category.assoc, graphIsoGraphClosure_hom_graphClosureFst]
    exact h.symm
  -- `a ≫ e.hom` lands in the preimage of the domain of definition
  have hr : Set.range (a ≫ e.hom).base ⊆ Set.range (p ⁻¹ᵁ f.toPartialMap.domain).ι.base := by
    rintro _ ⟨t, rfl⟩
    rw [Opens.range_ι, SetLike.mem_coe, Hom.mem_preimage, ← Hom.comp_apply, hc, Hom.comp_apply]
    exact (b t).property
  set c := IsOpenImmersion.lift (p ⁻¹ᵁ f.toPartialMap.domain).ι (a ≫ e.hom) hr
  have hb : c ≫ (p ∣_ f.toPartialMap.domain) = b := by
    rw [← cancel_mono f.toPartialMap.domain.ι, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, hc]
  have hq : (p ∣_ f.toPartialMap.domain) ≫ f.toPartialMap.hom =
      (p ⁻¹ᵁ f.toPartialMap.domain).ι ≫ q :=
    graphClosureFst_restrict_comp
  calc a ≫ graphSnd f = (a ≫ e.hom) ≫ q := by
        rw [Category.assoc, graphIsoGraphClosure_hom_graphClosureSnd]
    _ = c ≫ (p ⁻¹ᵁ f.toPartialMap.domain).ι ≫ q := by rw [IsOpenImmersion.lift_fac_assoc]
    _ = b ≫ f.toPartialMap.hom := by rw [← hq, ← Category.assoc, hb]

/-- *The first projection of the graph is a modification*, for {lean}`X` reduced, when {lean}`Y` is
proper over a separated base {lean}`S` over which {lean}`f` is defined and the inclusion of the
domain of definition of {lean}`f` is quasi-compact: it is proper, and an isomorphism over that dense
open. -/
theorem isModification_graphFst (sX : X ⟶ S) (sY : Y ⟶ S) [S.IsSeparated] [f.IsOver sX sY]
    [IsProper sY] [QuasiCompact f.domain.ι] : IsModification (graphFst f) := by
  have := Scheme.IsSeparated.of_isSeparated sY
  have : QuasiCompact f.toPartialMap.domain.ι := by rwa [f.toPartialMap_domain]
  have := isModification_graphClosureFst (hg := f.toPartialMap.over sX sY) f.dense_domain
  rw [← graphIsoGraphClosure_hom_graphClosureFst f sX sY f.toPartialMap
    f.toRationalMap_toPartialMap]
  infer_instance

omit [IsReduced X] in
/-- The first projection $`\pi_1 : \Gamma_f \to X` is dominant: it maps the factorization of
$`\gamma_f` through $`\Gamma_f` onto the dense domain of the representative of {lean}`f`. -/
instance isDominant_graphFst : IsDominant (graphFst f) := by
  have := Opens.isDominant_ι f.representative.dense_domain
  have : IsDominant (toGraph f ≫ graphFst f) := by
    rw [toGraphClosure_graphClosureFst]
    infer_instance
  exact IsDominant.of_comp (toGraph f) (graphFst f)

omit [IsReduced X] in
/-- The second projection $`\pi_2 : \Gamma_f \to Y` of the graph of a dominant rational map is
dominant: after the factorization of $`\gamma_f` through $`\Gamma_f` it is the dominant
representative of {lean}`f`. -/
instance isDominant_graphSnd [f.IsDominant] : IsDominant (graphSnd f) := by
  have : IsDominant (toGraph f ≫ graphSnd f) := by
    rw [toGraphClosure_graphClosureSnd]
    infer_instance
  exact IsDominant.of_comp (toGraph f) (graphSnd f)

/-- *The dimension of the graph.* Over a field {lean}`K`, for {lean}`X` reduced and irreducible and
{lean}`f : X ⤏ Y` a {lean}`K`-rational map with {lean}`X` and {lean}`Y` locally of finite type over
{lean}`K`, the graph $`\Gamma_f` has the topological Krull dimension of {lean}`X`. -/
theorem topologicalKrullDim_graph {K : Type u} [Field K]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K)) [IrreducibleSpace X] [f.IsOver sX sY]
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] :
    topologicalKrullDim (graph f) = topologicalKrullDim X := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  rw [← topologicalKrullDim_graphClosure (g.over sX sY)]
  exact IsHomeomorph.topologicalKrullDim_eq _
    (graphIsoGraphClosure g.toRationalMap sX sY g rfl).hom.homeomorph.isHomeomorph

end Projections

/-- *The graph of a rational map between proper schemes over a field.* For {lean}`X` integral and
{lean}`f : X ⤏ Y` a {lean}`K`-rational map with {lean}`X` and {lean}`Y` proper over a field
{lean}`K` (for instance projective varieties, by
{name (scope := "TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic")}`AlgebraicGeometry.Scheme.IsProjectiveOver.isProper`),
the graph $`\Gamma_f` is integral and has the dimension of {lean}`X`, the first projection is proper
and an isomorphism over the domain of definition of {lean}`f`, and the second projection is
surjective when {lean}`f` is dominant. -/
theorem graph_isIntegral_and_projections {K : Type u} [Field K] (sX : X ⟶ Spec (.of K))
    (sY : Y ⟶ Spec (.of K)) [IsIntegral X] [IsProper sX] [IsProper sY] [f.IsOver sX sY] :
    IsIntegral (graph f) ∧ topologicalKrullDim (graph f) = topologicalKrullDim X ∧
      IsProper (graphFst f) ∧ IsIso (graphFst f ∣_ f.domain) ∧
      (f.IsDominant → Function.Surjective (graphSnd f)) := by
  -- `X` is Noetherian and `Y` is separated, since both are proper over a field
  have := LocallyOfFiniteType.isLocallyNoetherian sX
  have := Scheme.IsSeparated.of_isSeparated sY
  exact ⟨inferInstance, topologicalKrullDim_graph f sX sY, isProper_graphFst f sX sY,
    inferInstance, fun _ ↦ (surjective_graphSnd f sX sY).surj⟩

/-- Let $`a : U \longrightarrow Y \times T` be a morphism such that $`i \gg a` is $`\gamma_h` after
some $`m : V \longrightarrow V_h`, for a scheme-theoretically dominant $`i : V \longrightarrow U`,
where $`(V_h, g)` is the representative of {lean}`h : Y ⤏ T`. Then {lean}`a` has kernel containing
that of $`\gamma_h`: its image lies in the graph $`\Gamma_h`. -/
theorem ker_graphLift_le_of_comp_eq {Y T U V : Scheme.{u}} (h : Y ⤏ T) (i : V ⟶ U)
    [IsSchemeTheoreticallyDominant i] (a : U ⟶ pullback (terminal.from Y) (terminal.from T))
    (m : V ⟶ h.representative.domain)
    (hfst : i ≫ a ≫ pullback.fst _ _ = m ≫ h.representative.domain.ι)
    (hsnd : i ≫ a ≫ pullback.snd _ _ = m ≫ h.representative.hom) :
    (graphLift h).ker ≤ a.ker :=
  Hom.ker_le_ker_of_comp_eq i a m _
    (pullback.hom_ext (by simpa using hfst) (by simpa using hsnd))

/-- Let {lean}`r` be a partial map representing {lean}`h : X ⤏ T`, and {lean}`U` a reduced open
contained in the domain of {lean}`r`. Let {lean}`c` be a morphism with source {lean}`U` and
$`p : Q \longrightarrow X \times T` a morphism such that $`c \gg p` is the graph of the restriction
of {lean}`r` to all of {lean}`U`. Then $`c \gg p` has kernel containing that of $`\gamma_h`: its
image lies in the graph $`\Gamma_h`. -/
theorem ker_graphLift_le {X T Q : Scheme.{u}} (h : X ⤏ T) (r : X.PartialMap T)
    (hr : r.toRationalMap = h) {U : X.Opens} [IsReduced U] (hUr : U ≤ r.domain)
    (c : U.toScheme ⟶ Q) (p : Q ⟶ pullback (terminal.from X) (terminal.from T))
    (hc : c ≫ p ≫ pullback.fst _ _ = U.ι)
    (hc' : c ≫ p ≫ pullback.snd _ _ = X.homOfLE hUr ≫ r.hom) :
    (graphLift h).ker ≤ (c ≫ p).ker := by
  -- `r` and the representative of `h` agree on a dense open `W`, and `U ∩ W` is dense in `U`
  obtain ⟨W, hW, hWr, hWh, e⟩ :=
    PartialMap.toRationalMap_eq_iff.mp (hr.trans h.toRationalMap_representative.symm)
  rw [PartialMap.restrict_hom, PartialMap.restrict_hom] at e
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (hW.open_subset_closure_inter U.isOpen)
    (inf_le_left : U ⊓ W ≤ U)
  refine ker_graphLift_le_of_comp_eq h (X.homOfLE inf_le_left) _
    (X.homOfLE (inf_le_right.trans hWh)) (by simp [hc]) ?_
  rw [Category.assoc, hc', Scheme.homOfLE_homOfLE_assoc]
  simpa using X.homOfLE (inf_le_right : U ⊓ W ≤ W) ≫= e

end AlgebraicGeometry.Scheme.RationalMap
