/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Birational.Graph.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import scripts.DocRoles

set_option doc.verso true

/-!
# The correspondence of a composite of rational maps

Let $`f : X \dashrightarrow Y` be a dominant rational map and $`g : Y \dashrightarrow Z` a rational
map, all over a base $`S`, with $`X` reduced and $`Y`, $`Z` separated. Let $`U` be the intersection
of the domains of definition of $`f` and of $`g \circ f`, a dense open of $`X`, and let $`f_U` and
$`(g \circ f)_U` be the restrictions to $`U` of the representatives of $`f` and $`g \circ f` on
their domains. The *correspondence of the composite* $`W_{f,g}` is the scheme-theoretic image of
$`(\iota_U, f_U, (g \circ f)_U) : U \to X \times_S Y \times_S Z`, with $`X \times_S Y \times_S Z`
written as $`X \times_S (Y \times_S Z)`. It is Tau Ceti's graph closure
{name}`TauCeti.AlgebraicGeometry.graphClosure` of $`(f_U, (g \circ f)_U) : U \to Y \times_S Z`, so
the graph closure API applies to it.

For $`X` integral, $`W_{f,g}` is integral: instance search finds this through the graph closure,
from {name}`AlgebraicGeometry.Scheme.Hom.isIntegral_image`. For $`X` reduced, restricting
$`(\iota_U, f_U, (g \circ f)_U)` to a dense open $`V \subseteq U` gives the graph of the restriction
of {forward (full := AlgebraicGeometry.Scheme.RationalMap.compositeLift)}`compositeLift` to $`V`
({name}`TauCeti.AlgebraicGeometry.homOfLE_comp_opensGraph`), which has the same kernel, hence the
same scheme-theoretic image $`W_{f,g}`
({name}`TauCeti.AlgebraicGeometry.ker_opensGraph_homOfLE_comp`). Over a field $`K`, for $`X`
integral and $`X`, $`Y`, $`Z` locally of finite type, $`W_{f,g}` has the dimension of $`X`.

The projections of $`X \times_S (Y \times_S Z)` to the absolute products $`X \times Y`,
$`X \times Z` and $`Y \times Z` carry $`W_{f,g}` into the graphs $`\Gamma_f`, $`\Gamma_{g \circ f}`
and $`\Gamma_g` of {name}`AlgebraicGeometry.Scheme.RationalMap.graph` (through their closed
immersions), giving $`(q_X, q_Y)`, $`(q_X, q_Z)` and $`(q_Y, q_Z)`. For the first two this is
{name}`AlgebraicGeometry.Scheme.RationalMap.ker_graphLift_le`, since $`f_U` and $`(g \circ f)_U` are
restrictions of the representatives of $`f` and $`g \circ f` on their domains. For $`(q_Y, q_Z)` the
kernels are compared on the dense open $`U \cap f^{-1}(V_g)`
({forward}`AlgebraicGeometry.Scheme.RationalMap.compositeDomainYZ`), $`U` intersected with the
domain of the composite of the representatives of $`f` and $`g`: there $`(f_U, (g \circ f)_U)` is
$`\gamma_g` after the restriction
{forward}`AlgebraicGeometry.Scheme.RationalMap.compositeYZToDomain` of the representative of $`f`
({forward}`AlgebraicGeometry.Scheme.RationalMap.homOfLE_opensGraph_tripleToYZ`). The three morphisms
are proper when their composites with the first projection of the target graph ($`q_X`, $`q_X`,
$`q_Y`) are, since the projections are separated: for the first two when $`Y` and $`Z` are proper
over $`S`, and for the third when $`X` and $`Z` are.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeDomain`: the open $`U`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeToY`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeToZ`: the morphisms $`f_U` and
  $`(g \circ f)_U`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeLift`: the morphism
  $`(f_U, (g \circ f)_U)`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeDomainYZ`: the dense open
  $`U \cap f^{-1}(V_g)`, with $`V_g` the domain of the representative of $`g`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeYZToDomain`: the restriction of the
  representative of $`f` to $`U \cap f^{-1}(V_g)`, as a morphism into $`V_g`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondence`: the correspondence
  $`W_{f,g}`, with its closed immersion
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondenceι)}`compositeCorrespondenceι`
  into $`X \times_S (Y \times_S Z)`, its projections
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondenceFst)}`compositeCorrespondenceFst`,
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondenceSndY)}`compositeCorrespondenceSndY`,
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondenceSndZ)}`compositeCorrespondenceSndZ`,
  and the factorization
  {forward (full := AlgebraicGeometry.Scheme.RationalMap.toCompositeCorrespondence)}`toCompositeCorrespondence`
  of $`U` through it.
* {forward}`AlgebraicGeometry.Scheme.tripleToXY`, {forward}`AlgebraicGeometry.Scheme.tripleToXZ`,
  {forward}`AlgebraicGeometry.Scheme.tripleToYZ`: the projections of $`X \times_S (Y \times_S Z)` to
  the absolute products $`X \times Y`, $`X \times Z` and $`Y \times Z`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondenceToGraphXY`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondenceToGraphXZ`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.compositeCorrespondenceToGraphYZ`: the morphisms
  $`(q_X, q_Y) : W_{f,g} \to \Gamma_f`, $`(q_X, q_Z) : W_{f,g} \to \Gamma_{g \circ f}` and
  $`(q_Y, q_Z) : W_{f,g} \to \Gamma_g`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.topologicalKrullDim_compositeCorrespondence`: over
  a field, for $`X` integral and $`X`, $`Y`, $`Z` locally of finite type, $`W_{f,g}` has the
  dimension of $`X`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isDominant_compositeCorrespondenceToGraphYZ`: for
  $`\gamma_g` quasi-compact, $`(q_Y, q_Z)` is dominant: on $`U \cap f^{-1}(V_g)`
  ({forward}`AlgebraicGeometry.Scheme.RationalMap.compositeDomainYZ`) it is the dominant restriction
  of $`f` followed by the dominant inclusion of $`V_g` into $`\Gamma_g`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.surjective_compositeCorrespondenceToGraphYZ`: for
  $`X`, $`Z` proper over $`S` and $`\gamma_g` quasi-compact, $`(q_Y, q_Z)` is surjective, being
  proper and dominant.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isProper_compositeCorrespondenceToGraphXY`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.isProper_compositeCorrespondenceToGraphXZ`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.isProper_compositeCorrespondenceToGraphYZ`: the
  three morphisms to the graphs are proper, the first two for $`Y`, $`Z` proper over $`S` and the
  third for $`X`, $`Z` proper over $`S`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isModification_compositeCorrespondenceToGraphXY`,
  {forward}`AlgebraicGeometry.Scheme.RationalMap.isModification_compositeCorrespondenceToGraphXZ`:
  $`(q_X, q_Y)` and $`(q_X, q_Z)` are modifications, so proper and birational, for $`Y`, $`Z` proper
  over $`S` and the relevant open inclusions quasi-compact.

## References

* N.-B. Dang, _Degrees of iterates of rational maps on normal projective varieties_, Proc. London
  Math. Soc. 121 (2020), [arXiv:1701.07760](https://arxiv.org/abs/1701.07760), §5 and
  diagram (5.1).
-/

public section

open CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme

universe u

section Triple

variable {S X Y Z : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) (sZ : Z ⟶ S)

/-- The projection $`X \times_S (Y \times_S Z) \to X \times Y`. -/
def tripleToXY : pullback sX (pullback.fst sY sZ ≫ sY) ⟶
    pullback (terminal.from X) (terminal.from Y) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst sY sZ)
    (terminal.hom_ext _ _)

/-- The projection $`X \times_S (Y \times_S Z) \to X \times Z`. -/
def tripleToXZ : pullback sX (pullback.fst sY sZ ≫ sY) ⟶
    pullback (terminal.from X) (terminal.from Z) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd sY sZ)
    (terminal.hom_ext _ _)

/-- The projection $`X \times_S (Y \times_S Z) \to Y \times Z`. -/
def tripleToYZ : pullback sX (pullback.fst sY sZ ≫ sY) ⟶
    pullback (terminal.from Y) (terminal.from Z) :=
  pullback.lift (pullback.snd _ _ ≫ pullback.fst sY sZ) (pullback.snd _ _ ≫ pullback.snd sY sZ)
    (terminal.hom_ext _ _)

@[reassoc (attr := simp)]
theorem tripleToXY_fst : tripleToXY sX sY sZ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem tripleToXY_snd :
    tripleToXY sX sY sZ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.fst sY sZ :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem tripleToXZ_fst : tripleToXZ sX sY sZ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem tripleToXZ_snd :
    tripleToXZ sX sY sZ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd sY sZ :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem tripleToYZ_fst :
    tripleToYZ sX sY sZ ≫ pullback.fst _ _ = pullback.snd _ _ ≫ pullback.fst sY sZ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem tripleToYZ_snd :
    tripleToYZ sX sY sZ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd sY sZ :=
  pullback.lift_snd _ _ _

end Triple

namespace RationalMap

variable {S X Y Z : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) (sZ : Z ⟶ S)
  [IsReduced X] [PreirreducibleSpace X] [Nonempty Y] [Y.IsSeparated] [Z.IsSeparated]
  (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z)

/-- The open $`U` on which the correspondence of the composite is cut out: the intersection of the
domains of definition of {lean}`f` and of $`g \circ f`. -/
def compositeDomain : X.Opens :=
  f.domain ⊓ (f.comp g).domain

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] in
/-- The open $`U` is the intersection of the domains of definition of {lean}`f` and of $`g \circ f`.
-/
theorem compositeDomain_def : compositeDomain f g = f.domain ⊓ (f.comp g).domain := (rfl)

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] in
/-- The open $`U` lies in the domain of definition of {lean}`f`. -/
theorem compositeDomain_le_domain : compositeDomain f g ≤ f.domain :=
  inf_le_left

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] in
/-- The open $`U` lies in the domain of definition of $`g \circ f`. -/
theorem compositeDomain_le_domain_comp : compositeDomain f g ≤ (f.comp g).domain :=
  inf_le_right

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] in
/-- The open $`U` is dense in {lean}`X`. -/
theorem dense_compositeDomain : Dense (compositeDomain f g : Set X) :=
  f.dense_domain.inter_of_isOpen_left (f.comp g).dense_domain f.domain.isOpen

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] in
/-- The open $`U` is nonempty when {lean}`X` is: it is dense. -/
instance nonempty_compositeDomain [Nonempty X] : Nonempty (compositeDomain f g) :=
  (dense_compositeDomain f g).nonempty.to_subtype

/-- The restriction $`f_U` of the representative of {lean}`f` on its domain to $`U`. -/
def compositeToY : (compositeDomain f g).toScheme ⟶ Y :=
  (f.toPartialMap.restrict (compositeDomain f g) (dense_compositeDomain f g)
    ((compositeDomain_le_domain f g).trans_eq f.toPartialMap_domain.symm)).hom

/-- The restriction $`(g \circ f)_U` of the representative of $`g \circ f` on its domain to $`U`. -/
def compositeToZ : (compositeDomain f g).toScheme ⟶ Z :=
  ((f.comp g).toPartialMap.restrict (compositeDomain f g) (dense_compositeDomain f g)
    ((compositeDomain_le_domain_comp f g).trans_eq (f.comp g).toPartialMap_domain.symm)).hom

omit [Z.IsSeparated] in
/-- $`f_U` is the representative of {lean}`f` on its domain, precomposed with the inclusion of $`U`.
-/
theorem compositeToY_eq :
    compositeToY f g = X.homOfLE ((compositeDomain_le_domain f g).trans_eq
      f.toPartialMap_domain.symm) ≫ f.toPartialMap.hom :=
  PartialMap.restrict_hom _ _ _ _

omit [Y.IsSeparated] in
/-- $`(g \circ f)_U` is the representative of $`g \circ f` on its domain, precomposed with the
inclusion of $`U`. -/
theorem compositeToZ_eq :
    compositeToZ f g = X.homOfLE ((compositeDomain_le_domain_comp f g).trans_eq
      (f.comp g).toPartialMap_domain.symm) ≫ (f.comp g).toPartialMap.hom :=
  PartialMap.restrict_hom _ _ _ _

section Over

variable [S.IsSeparated] [f.IsOver sX sY] [(f.comp g).IsOver sX sZ]

omit [Z.IsSeparated] in
/-- $`f_U` is a morphism over {lean}`S`. -/
theorem compositeToY_comp : compositeToY f g ≫ sY = (compositeDomain f g).ι ≫ sX := by
  rw [compositeToY_eq, Category.assoc, f.toPartialMap.over sX sY,
    Scheme.homOfLE_ι_assoc]

omit [Y.IsSeparated] in
/-- $`(g \circ f)_U` is a morphism over {lean}`S`. -/
theorem compositeToZ_comp : compositeToZ f g ≫ sZ = (compositeDomain f g).ι ≫ sX := by
  rw [compositeToZ_eq, Category.assoc, (f.comp g).toPartialMap.over sX sZ,
    Scheme.homOfLE_ι_assoc]

/-- The morphism $`(f_U, (g \circ f)_U) : U \to Y \times_S Z`. -/
def compositeLift : (compositeDomain f g).toScheme ⟶ pullback sY sZ :=
  pullback.lift (compositeToY f g) (compositeToZ f g)
    ((compositeToY_comp sX sY f g).trans (compositeToZ_comp sX sZ f g).symm)

@[reassoc (attr := simp)]
theorem compositeLift_fst : compositeLift sX sY sZ f g ≫ pullback.fst sY sZ = compositeToY f g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem compositeLift_snd : compositeLift sX sY sZ f g ≫ pullback.snd sY sZ = compositeToZ f g :=
  pullback.lift_snd _ _ _

/-- $`(f_U, (g \circ f)_U)` is a morphism over {lean}`S`. -/
theorem compositeLift_comp :
    compositeLift sX sY sZ f g ≫ pullback.fst sY sZ ≫ sY = (compositeDomain f g).ι ≫ sX := by
  rw [compositeLift_fst_assoc, compositeToY_comp sX]

/-- The _correspondence of the composite_ $`W_{f,g}`: the scheme-theoretic image of
$`(\iota_U, f_U, (g \circ f)_U) : U \to X \times_S (Y \times_S Z)`, the graph closure of
{name}`compositeLift`. -/
abbrev compositeCorrespondence : Scheme.{u} :=
  graphClosure sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g) (compositeLift sX sY sZ f g)
    (compositeLift_comp sX sY sZ f g)

/-- The closed immersion of $`W_{f,g}` into $`X \times_S (Y \times_S Z)`. -/
abbrev compositeCorrespondenceι :
    compositeCorrespondence sX sY sZ f g ⟶ pullback sX (pullback.fst sY sZ ≫ sY) :=
  (opensGraph sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g) (compositeLift sX sY sZ f g)
    (compositeLift_comp sX sY sZ f g)).imageι

/-- The projection $`q_X : W_{f,g} \to X`. -/
abbrev compositeCorrespondenceFst : compositeCorrespondence sX sY sZ f g ⟶ X :=
  graphClosureFst sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
    (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g)

/-- The projection $`q_Y : W_{f,g} \to Y`. -/
abbrev compositeCorrespondenceSndY : compositeCorrespondence sX sY sZ f g ⟶ Y :=
  graphClosureSnd sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
    (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g) ≫ pullback.fst sY sZ

/-- The projection $`q_Z : W_{f,g} \to Z`. -/
abbrev compositeCorrespondenceSndZ : compositeCorrespondence sX sY sZ f g ⟶ Z :=
  graphClosureSnd sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
    (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g) ≫ pullback.snd sY sZ

/-- The factorization $`U \to W_{f,g}` of $`(\iota_U, f_U, (g \circ f)_U)`. -/
abbrev toCompositeCorrespondence :
    (compositeDomain f g).toScheme ⟶ compositeCorrespondence sX sY sZ f g :=
  toGraphClosure sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
    (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g)

/-- $`q_Y` restricts to $`f_U` on $`U`. -/
@[reassoc]
theorem toCompositeCorrespondence_sndY :
    toCompositeCorrespondence sX sY sZ f g ≫ compositeCorrespondenceSndY sX sY sZ f g =
      compositeToY f g := by
  simp

/-- $`q_Z` restricts to $`(g \circ f)_U` on $`U`. -/
@[reassoc]
theorem toCompositeCorrespondence_sndZ :
    toCompositeCorrespondence sX sY sZ f g ≫ compositeCorrespondenceSndZ sX sY sZ f g =
      compositeToZ f g := by
  simp

/-- The ideal of $`\Gamma_f` lies in the pushforward along
$`X \times_S (Y \times_S Z) \to X \times Y` of the ideal of $`W_{f,g}`, so this projection carries
$`W_{f,g}` into $`\Gamma_f`. -/
theorem ker_graphLift_le_map_tripleToXY :
    (graphLift f).ker ≤ (opensGraph sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
      (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g)).ker.map
      (tripleToXY sX sY sZ) := by
  rw [Scheme.IdealSheafData.map_ker]
  exact ker_graphLift_le f f.toPartialMap f.toRationalMap_toPartialMap
    ((compositeDomain_le_domain f g).trans_eq f.toPartialMap_domain.symm) _ _
    (by simp) (by simp [compositeToY_eq])

/-- The ideal of $`\Gamma_{g \circ f}` lies in the pushforward along
$`X \times_S (Y \times_S Z) \to X \times Z` of the ideal of $`W_{f,g}`, so this projection carries
$`W_{f,g}` into $`\Gamma_{g \circ f}`. -/
theorem ker_graphLift_le_map_tripleToXZ :
    (graphLift (f.comp g)).ker ≤ (opensGraph sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
      (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g)).ker.map
      (tripleToXZ sX sY sZ) := by
  rw [Scheme.IdealSheafData.map_ker]
  exact ker_graphLift_le (f.comp g) (f.comp g).toPartialMap (f.comp g).toRationalMap_toPartialMap
    ((compositeDomain_le_domain_comp f g).trans_eq (f.comp g).toPartialMap_domain.symm) _ _
    (by simp) (by simp [compositeToZ_eq])

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- The open $`U \cap f^{-1}(V_g)` of {lean}`X`: $`U` intersected with the domain of the composite
of the representatives of {lean}`f` and {lean}`g`, on which the representative of {lean}`f` maps
into the domain $`V_g` of the representative of {lean}`g`. -/
def compositeDomainYZ : X.Opens :=
  compositeDomain f g ⊓ (f.representative.comp g.representative).domain

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- Unfolding lemma for {name}`compositeDomainYZ`. -/
theorem compositeDomainYZ_def : compositeDomainYZ f g =
    compositeDomain f g ⊓ (f.representative.comp g.representative).domain := (rfl)

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- $`U \cap f^{-1}(V_g)` lies in $`U`. -/
theorem compositeDomainYZ_le_compositeDomain : compositeDomainYZ f g ≤ compositeDomain f g :=
  inf_le_left

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- $`U \cap f^{-1}(V_g)` lies in the domain of the composite of the representatives of {lean}`f`
and {lean}`g`. -/
theorem compositeDomainYZ_le_comp_domain :
    compositeDomainYZ f g ≤ (f.representative.comp g.representative).domain :=
  inf_le_right

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- The open $`U \cap f^{-1}(V_g)` is dense. -/
theorem dense_compositeDomainYZ : Dense (compositeDomainYZ f g : Set X) :=
  (dense_compositeDomain f g).inter_of_isOpen_left
    (f.representative.comp g.representative).dense_domain (compositeDomain f g).isOpen

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- The restriction of the representative of {lean}`f` to $`U \cap f^{-1}(V_g)`, as a morphism into
the domain $`V_g` of the representative of {lean}`g`. -/
def compositeYZToDomain : (compositeDomainYZ f g).toScheme ⟶ g.representative.domain :=
  X.homOfLE (compositeDomainYZ_le_comp_domain f g) ≫
    PartialMap.compDomainRestrict f.representative g.representative

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- Unfolding lemma for {name}`compositeYZToDomain`. -/
theorem compositeYZToDomain_def : compositeYZToDomain f g =
    X.homOfLE (compositeDomainYZ_le_comp_domain f g) ≫
      PartialMap.compDomainRestrict f.representative g.representative := (rfl)

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- {name}`compositeYZToDomain`, read in {lean}`Y`, is the representative of {lean}`f` on
$`U \cap f^{-1}(V_g)`. -/
@[reassoc (attr := simp)]
theorem compositeYZToDomain_ι :
    compositeYZToDomain f g ≫ g.representative.domain.ι =
      X.homOfLE ((compositeDomainYZ_le_comp_domain f g).trans
        (PartialMap.comp_domain_le _ _)) ≫ f.representative.hom := by
  rw [compositeYZToDomain_def, Category.assoc, PartialMap.compDomainRestrict_ι,
    Scheme.homOfLE_homOfLE_assoc]

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- {name}`compositeYZToDomain` followed by the representative of {lean}`g` is the composite of the
representatives of {lean}`f` and {lean}`g` on $`U \cap f^{-1}(V_g)`. -/
@[reassoc (attr := simp)]
theorem compositeYZToDomain_hom :
    compositeYZToDomain f g ≫ g.representative.hom =
      X.homOfLE (compositeDomainYZ_le_comp_domain f g) ≫
        (f.representative.comp g.representative).hom := by
  rw [compositeYZToDomain_def, Category.assoc, PartialMap.compDomainRestrict_hom]

omit [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] [S.IsSeparated] [f.IsOver sX sY]
  [(f.comp g).IsOver sX sZ] in
/-- The restriction of the representative of {lean}`f` to $`U \cap f^{-1}(V_g)` is dominant, as
{lean}`f` is. -/
instance isDominant_compositeYZToDomain : IsDominant (compositeYZToDomain f g) := by
  have := Opens.isDominant_homOfLE (dense_compositeDomainYZ f g)
    ((compositeDomainYZ_le_comp_domain f g).trans (PartialMap.comp_domain_le _ _))
  have : IsDominant (compositeYZToDomain f g ≫ g.representative.domain.ι) := by
    rw [compositeYZToDomain_ι]
    infer_instance
  exact IsDominant.of_comp_of_isOpenImmersion _ g.representative.domain.ι

/-- On $`U \cap f^{-1}(V_g)`, $`(f_U, (g \circ f)_U) : U \to Y \times Z` is $`\gamma_g` after the
restriction of the representative of {lean}`f`. -/
theorem homOfLE_opensGraph_tripleToYZ :
    X.homOfLE (compositeDomainYZ_le_compositeDomain f g) ≫
      opensGraph sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
        (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g) ≫ tripleToYZ sX sY sZ =
      compositeYZToDomain f g ≫ graphLift g := by
  have hP := (f.representative.comp g.representative).hom_eq_homOfLE_comp_toPartialMap
    (toRationalMap_representative_comp_representative f g)
    ((f.representative.comp g.representative).le_domain_toRationalMap.trans_eq
      (by rw [toRationalMap_representative_comp_representative, toPartialMap_domain]))
  apply pullback.hom_ext
  · simp [compositeToY_eq, representative_hom_eq f]
  · simp only [Category.assoc, tripleToYZ_snd, opensGraph_snd_assoc, compositeLift_snd,
      compositeToZ_eq, Scheme.homOfLE_homOfLE_assoc, opensGraph_snd]
    rw [compositeYZToDomain_hom, hP, Scheme.homOfLE_homOfLE_assoc]

/-- The ideal of $`\Gamma_g` lies in the pushforward along
$`X \times_S (Y \times_S Z) \to Y \times Z` of the ideal of $`W_{f,g}`, so this projection carries
$`W_{f,g}` into $`\Gamma_g`. The comparison is made on $`U \cap f^{-1}(V_g)`
({name}`homOfLE_opensGraph_tripleToYZ`). -/
theorem ker_graphLift_le_map_tripleToYZ :
    (graphLift g).ker ≤ (opensGraph sX (pullback.fst sY sZ ≫ sY) (compositeDomain f g)
      (compositeLift sX sY sZ f g) (compositeLift_comp sX sY sZ f g)).ker.map
      (tripleToYZ sX sY sZ) := by
  rw [Scheme.IdealSheafData.map_ker]
  have := Opens.isSchemeTheoreticallyDominant_homOfLE (fun x _ ↦ dense_compositeDomainYZ f g x)
    (compositeDomainYZ_le_compositeDomain f g)
  exact Hom.ker_le_ker_of_comp_eq _ _ _ _ (homOfLE_opensGraph_tripleToYZ sX sY sZ f g)

/-- The morphism $`(q_X, q_Y) : W_{f,g} \to \Gamma_f`. -/
def compositeCorrespondenceToGraphXY : compositeCorrespondence sX sY sZ f g ⟶ graph f :=
  IdealSheafData.subschemeMap _ _ _ (ker_graphLift_le_map_tripleToXY sX sY sZ f g)

/-- The morphism $`(q_X, q_Z) : W_{f,g} \to \Gamma_{g \circ f}`. -/
def compositeCorrespondenceToGraphXZ :
    compositeCorrespondence sX sY sZ f g ⟶ graph (f.comp g) :=
  IdealSheafData.subschemeMap _ _ _ (ker_graphLift_le_map_tripleToXZ sX sY sZ f g)

/-- The morphism $`(q_Y, q_Z) : W_{f,g} \to \Gamma_g`. -/
def compositeCorrespondenceToGraphYZ : compositeCorrespondence sX sY sZ f g ⟶ graph g :=
  IdealSheafData.subschemeMap _ _ _ (ker_graphLift_le_map_tripleToYZ sX sY sZ f g)

/-- $`(q_X, q_Y)` followed by the closed immersion $`\Gamma_f \to X \times Y` is the projection of
$`W_{f,g}`. -/
@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphXY_graphι :
    compositeCorrespondenceToGraphXY sX sY sZ f g ≫ graphι f =
      compositeCorrespondenceι sX sY sZ f g ≫ tripleToXY sX sY sZ :=
  IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- $`(q_X, q_Z)` followed by the closed immersion $`\Gamma_{g \circ f} \to X \times Z` is the
projection of $`W_{f,g}`. -/
@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphXZ_graphι :
    compositeCorrespondenceToGraphXZ sX sY sZ f g ≫ graphι (f.comp g) =
      compositeCorrespondenceι sX sY sZ f g ≫ tripleToXZ sX sY sZ :=
  IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- $`(q_Y, q_Z)` followed by the closed immersion $`\Gamma_g \to Y \times Z` is the projection of
$`W_{f,g}`. -/
@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphYZ_graphι :
    compositeCorrespondenceToGraphYZ sX sY sZ f g ≫ graphι g =
      compositeCorrespondenceι sX sY sZ f g ≫ tripleToYZ sX sY sZ :=
  IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- On $`U`, $`(q_X, q_Y)` followed by $`\Gamma_f \to X \times Y` is $`(\iota_U, f_U)`. -/
@[reassoc]
theorem toCompositeCorrespondence_compositeCorrespondenceToGraphXY_graphι :
    toCompositeCorrespondence sX sY sZ f g ≫ compositeCorrespondenceToGraphXY sX sY sZ f g ≫
      graphι f =
      pullback.lift (compositeDomain f g).ι (compositeToY f g) (terminal.hom_ext _ _) := by
  ext <;> simp

/-- On $`U`, $`(q_X, q_Z)` followed by $`\Gamma_{g \circ f} \to X \times Z` is
$`(\iota_U, (g \circ f)_U)`. -/
@[reassoc]
theorem toCompositeCorrespondence_compositeCorrespondenceToGraphXZ_graphι :
    toCompositeCorrespondence sX sY sZ f g ≫ compositeCorrespondenceToGraphXZ sX sY sZ f g ≫
      graphι (f.comp g) =
      pullback.lift (compositeDomain f g).ι (compositeToZ f g) (terminal.hom_ext _ _) := by
  ext <;> simp

/-- On $`U`, $`(q_Y, q_Z)` followed by $`\Gamma_g \to Y \times Z` is $`(f_U, (g \circ f)_U)`. -/
@[reassoc]
theorem toCompositeCorrespondence_compositeCorrespondenceToGraphYZ_graphι :
    toCompositeCorrespondence sX sY sZ f g ≫ compositeCorrespondenceToGraphYZ sX sY sZ f g ≫
      graphι g = pullback.lift (compositeToY f g) (compositeToZ f g) (terminal.hom_ext _ _) := by
  ext <;> simp

@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphXY_graphFst :
    compositeCorrespondenceToGraphXY sX sY sZ f g ≫ graphFst f =
      compositeCorrespondenceFst sX sY sZ f g := by
  simp [graphClosureFst_def]

@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphXY_graphSnd :
    compositeCorrespondenceToGraphXY sX sY sZ f g ≫ graphSnd f =
      compositeCorrespondenceSndY sX sY sZ f g := by
  simp [graphClosureSnd_def, compositeCorrespondenceSndY]

@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphXZ_graphFst :
    compositeCorrespondenceToGraphXZ sX sY sZ f g ≫ graphFst (f.comp g) =
      compositeCorrespondenceFst sX sY sZ f g := by
  simp [graphClosureFst_def]

@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphXZ_graphSnd :
    compositeCorrespondenceToGraphXZ sX sY sZ f g ≫ graphSnd (f.comp g) =
      compositeCorrespondenceSndZ sX sY sZ f g := by
  simp [graphClosureSnd_def, compositeCorrespondenceSndZ]

@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphYZ_graphFst :
    compositeCorrespondenceToGraphYZ sX sY sZ f g ≫ graphFst g =
      compositeCorrespondenceSndY sX sY sZ f g := by
  simp [graphClosureFst_def, graphClosureSnd_def, compositeCorrespondenceSndY]

@[reassoc (attr := simp)]
theorem compositeCorrespondenceToGraphYZ_graphSnd :
    compositeCorrespondenceToGraphYZ sX sY sZ f g ≫ graphSnd g =
      compositeCorrespondenceSndZ sX sY sZ f g := by
  simp [graphClosureSnd_def, compositeCorrespondenceSndZ]

/-- For {lean}`Y` and {lean}`Z` proper over {lean}`S`, $`(q_X, q_Y) : W_{f,g} \to \Gamma_f` is
proper. -/
instance isProper_compositeCorrespondenceToGraphXY [IsProper sY] [IsProper sZ] :
    IsProper (compositeCorrespondenceToGraphXY sX sY sZ f g) := by
  have : IsProper (compositeCorrespondenceToGraphXY sX sY sZ f g ≫ graphFst f) := by
    rw [compositeCorrespondenceToGraphXY_graphFst]
    infer_instance
  exact IsProper.of_comp _ (graphFst f)

/-- For {lean}`Y` and {lean}`Z` proper over {lean}`S`,
$`(q_X, q_Z) : W_{f,g} \to \Gamma_{g \circ f}` is proper. -/
instance isProper_compositeCorrespondenceToGraphXZ [IsProper sY] [IsProper sZ] :
    IsProper (compositeCorrespondenceToGraphXZ sX sY sZ f g) := by
  have : IsProper (compositeCorrespondenceToGraphXZ sX sY sZ f g ≫ graphFst (f.comp g)) := by
    rw [compositeCorrespondenceToGraphXZ_graphFst]
    infer_instance
  exact IsProper.of_comp _ (graphFst (f.comp g))

/-- For {lean}`X` and {lean}`Z` proper over {lean}`S`, $`(q_Y, q_Z) : W_{f,g} \to \Gamma_g` is
proper. -/
instance isProper_compositeCorrespondenceToGraphYZ [IsProper sX] [IsProper sZ] :
    IsProper (compositeCorrespondenceToGraphYZ sX sY sZ f g) := by
  have : IsProper (compositeCorrespondenceToGraphYZ sX sY sZ f g ≫ graphFst g) := by
    rw [compositeCorrespondenceToGraphYZ_graphFst]
    infer_instance
  exact IsProper.of_comp _ (graphFst g)

/-- *$`(q_X, q_Y)` is birational.* For {lean}`Y` and {lean}`Z` proper over {lean}`S` and the
inclusions of $`U` and of the domain of definition of {lean}`f` quasi-compact (for instance for
{lean}`X` Noetherian), $`(q_X, q_Y) : W_{f,g} \to \Gamma_f` is a modification: its composite with
the modification $`\pi_1 : \Gamma_f \to X` is the modification $`q_X`, an isomorphism over $`U`. -/
theorem isModification_compositeCorrespondenceToGraphXY [IsProper sY] [IsProper sZ]
    [QuasiCompact (compositeDomain f g).ι] [QuasiCompact f.domain.ι] :
    IsModification (compositeCorrespondenceToGraphXY sX sY sZ f g) := by
  have := isModification_graphFst f sX sY
  have : IsModification (compositeCorrespondenceToGraphXY sX sY sZ f g ≫ graphFst f) := by
    rw [compositeCorrespondenceToGraphXY_graphFst]
    exact isModification_graphClosureFst (dense_compositeDomain f g)
  exact IsModification.of_comp _ (graphFst f)

/-- *$`(q_X, q_Z)` is birational.* For {lean}`Y` and {lean}`Z` proper over {lean}`S` and the
inclusions of $`U` and of the domain of definition of $`g \circ f` quasi-compact (for instance for
{lean}`X` Noetherian), $`(q_X, q_Z) : W_{f,g} \to \Gamma_{g \circ f}` is a modification: its
composite with the modification $`\pi_1 : \Gamma_{g \circ f} \to X` is the modification $`q_X`, an
isomorphism over $`U`. -/
theorem isModification_compositeCorrespondenceToGraphXZ [IsProper sY] [IsProper sZ]
    [QuasiCompact (compositeDomain f g).ι] [QuasiCompact (f.comp g).domain.ι] :
    IsModification (compositeCorrespondenceToGraphXZ sX sY sZ f g) := by
  have := isModification_graphFst (f.comp g) sX sZ
  have : IsModification
      (compositeCorrespondenceToGraphXZ sX sY sZ f g ≫ graphFst (f.comp g)) := by
    rw [compositeCorrespondenceToGraphXZ_graphFst]
    exact isModification_graphClosureFst (dense_compositeDomain f g)
  exact IsModification.of_comp _ (graphFst (f.comp g))

end Over

section Field

variable {K : Type u} [Field K] (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
  (sZ : Z ⟶ Spec (.of K)) [f.IsOver sX sY] [(f.comp g).IsOver sX sZ]
  [IsIntegral X]
  [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] [LocallyOfFiniteType sZ]

/-- *The dimension of the correspondence.* Over a field {lean}`K`, for {lean}`X` integral and
{lean}`X`, {lean}`Y`, {lean}`Z` locally of finite type over {lean}`K`, $`W_{f,g}` has the same
topological Krull dimension as {lean}`X`. -/
theorem topologicalKrullDim_compositeCorrespondence :
    topologicalKrullDim (compositeCorrespondence sX sY sZ f g) = topologicalKrullDim X := by
  have := LocallyOfFiniteType.isLocallyNoetherian sX
  exact topologicalKrullDim_graphClosure (compositeLift_comp sX sY sZ f g)

end Field

section Surjective

variable [S.IsSeparated] [f.IsOver sX sY] [(f.comp g).IsOver sX sZ]

/-- On $`U \cap f^{-1}(V_g)`, the inclusion into $`W_{f,g}` followed by $`(q_Y, q_Z)` is the
restriction of the representative of {lean}`f` followed by the inclusion $`V_g \to \Gamma_g`. -/
theorem homOfLE_toCompositeCorrespondence_compositeCorrespondenceToGraphYZ :
    X.homOfLE (compositeDomainYZ_le_compositeDomain f g) ≫
      toCompositeCorrespondence sX sY sZ f g ≫ compositeCorrespondenceToGraphYZ sX sY sZ f g =
      compositeYZToDomain f g ≫ toGraph g := by
  rw [← cancel_mono (graphι g)]
  simpa using homOfLE_opensGraph_tripleToYZ sX sY sZ f g

/-- *$`(q_Y, q_Z)` is dominant.* For $`\gamma_g` quasi-compact (for instance for {lean}`Y`
Noetherian), $`(q_Y, q_Z) : W_{f,g} \to \Gamma_g` is dominant: on $`U \cap f^{-1}(V_g)` it is the
dominant restriction of {lean}`f` followed by the inclusion $`V_g \to \Gamma_g`, which is dominant
as $`\gamma_g` is quasi-compact. -/
instance isDominant_compositeCorrespondenceToGraphYZ [QuasiCompact (graphLift g)] :
    IsDominant (compositeCorrespondenceToGraphYZ sX sY sZ f g) := by
  have : IsDominant ((X.homOfLE (compositeDomainYZ_le_compositeDomain f g) ≫
      toCompositeCorrespondence sX sY sZ f g) ≫ compositeCorrespondenceToGraphYZ sX sY sZ f g) := by
    rw [Category.assoc, homOfLE_toCompositeCorrespondence_compositeCorrespondenceToGraphYZ]
    infer_instance
  exact IsDominant.of_comp (X.homOfLE (compositeDomainYZ_le_compositeDomain f g) ≫
      toCompositeCorrespondence sX sY sZ f g) (compositeCorrespondenceToGraphYZ sX sY sZ f g)

/-- *$`(q_Y, q_Z)` is surjective.* For {lean}`X` and {lean}`Z` proper over {lean}`S` and $`\gamma_g`
quasi-compact (for instance for {lean}`Y` Noetherian), $`(q_Y, q_Z) : W_{f,g} \to \Gamma_g` is
surjective: it is proper, hence closed, and dominant
({name}`isDominant_compositeCorrespondenceToGraphYZ`). -/
instance surjective_compositeCorrespondenceToGraphYZ [IsProper sX] [IsProper sZ]
    [QuasiCompact (graphLift g)] :
    Surjective (compositeCorrespondenceToGraphYZ sX sY sZ f g) :=
  surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range

end Surjective

end RationalMap

end AlgebraicGeometry.Scheme
