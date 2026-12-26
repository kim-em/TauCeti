/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
public import TauCeti.Topology.FiberBundle.ModelFiber
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.Topology.VectorBundle.Smul
import scripts.DocRoles

set_option doc.verso true

/-!
# Thom classes and Euler classes of vector bundles

Let $`E \to B` be a real vector bundle with finite-dimensional model fibre $`F` of rank $`r`, and
let $`E_0 \subseteq E` be the complement of the zero section ({name}`TauCeti.zeroSectionCompl`), an
open set ({name}`TauCeti.isOpen_zeroSectionCompl`). The _Thom pair_ of the bundle is the topological
pair $`(E, E_0)` ({forward}`TauCeti.thomPair`). A _Thom class_ is a relative class
$`u \in H^r(E, E_0)` whose restriction to every fibre pair $`(E_b, E_b \setminus \{0\})` generates
the cohomology of that pair ({forward}`TauCeti.IsThomClass`). With ordinary integral coefficients
(specified below) this is a cohomological orientation of the bundle; by the Thom isomorphism
theorem, which is not formalized here, every orientation determines a unique Thom class, and $`-u`
belongs to the opposite orientation.

The _Euler class_ of a relative class $`u \in H^n(E, E_0)` is its image in $`H^n(B)` under the
restriction $`H^n(E, E_0) \longrightarrow H^n(E)` followed by pullback along the zero section
({forward}`TauCeti.eulerClass`). With ordinary integral coefficients, for a Thom class this is the
Euler class of the oriented bundle, the characteristic class whose evaluation on surfaces appears in
the Euler class inequalities for foliations.

The Euler class is natural under maps of Thom pairs covering a map of bases
({forward}`TauCeti.eulerClass_naturality`), in particular under pullback of bundles
({forward}`TauCeti.eulerClass_pullback`). A map of Thom pairs restricting to isomorphisms of fibre
pairs carries Thom classes to Thom classes ({forward}`TauCeti.IsThomClass.singularCohomologyMap`);
in particular, pullback of bundles does ({forward}`TauCeti.IsThomClass.pullback`). Coefficient
postcomposition also preserves Thom classes when it is surjective in the Thom degree on the
cohomology of each fibre pair ({forward}`TauCeti.IsThomClass.homologyMap_linearYonedaObjMap`). The
zero section is homotopic, through $`t \cdot s`, to any continuous section $`s`
({forward}`TauCeti.zeroSectionHomotopy`), so the Euler class of $`u` is the pull-back along $`s` of
its image in $`H^n(E)`
({forward}`TauCeti.eulerClass_eq_singularCohomologyπ_comp_singularCohomologyMap`). So if $`s` is
nonzero off a set $`S`, the Euler class of $`u` is the image of the pull-back
$`s^* u \in H^n(B, B \setminus S)`
({forward}`TauCeti.eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero`). In particular, a
bundle with a nowhere-vanishing continuous section has zero Euler class
({forward}`TauCeti.eulerClass_eq_zero_of_forall_ne_zero`): every relative class restricts to zero on
$`E_0`. So a trivial bundle of positive rank has zero Euler class
({forward}`TauCeti.eulerClass_trivial_eq_zero`).

Changing only the model fibre $`F` of the same fibres $`E`, for a topology on
{name}`Bundle.TotalSpace` of $`F'` and $`E` making the identity of points to
{name}`Bundle.TotalSpace` of $`F` and $`E` inducing, gives the isomorphism of Thom pairs
{forward}`TauCeti.thomPairModelFiberIso`. It is the identity over the base
({forward}`TauCeti.thomPairModelFiberIso_hom_fst_comp_thomPairProj`) and on every fibre
({forward}`TauCeti.fiberThomPairMap_comp_thomPairModelFiberIso_hom`), so the bundle has a Thom class
for one model fibre exactly when it has one for the other
({forward}`TauCeti.exists_isThomClass_iff_of_isInducing`). Statements proved for a model fibre in
the universe of the base can be transported along it to model fibres in any universe; this is how
the homology Thom isomorphism
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Homology")}`TauCeti.isIso_homologyThomMap`,
{name (scope := "TauCeti.Topology.VectorBundle.Thom.Homology")}`TauCeti.homologyThomIso`) and the
existence of Thom classes
({name (scope := "TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion")}`TauCeti.exists_isThomClass_of_two_eq_zero`,
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.ThomClass")}`TauCeti.VectorBundleOrientation.exists_isThomClass`)
hold for model fibres in any universe.

The projection $`\pi : E \to B` is a homotopy equivalence with homotopy inverse the zero section
({name}`TauCeti.VectorBundle.totalSpaceHomotopyEquiv`), so pullback along the zero section is an
isomorphism $`H^n(E) \cong H^n(B)` with inverse $`\pi^*`
({forward}`TauCeti.singularCohomologyMap_zeroSectionHom_comp_singularCohomologyMap_thomPairProj`,
{forward}`TauCeti.isIso_singularCohomologyMap_zeroSectionHom`,
{forward}`TauCeti.isIso_singularCohomologyMap_thomPairProj`); so pulling the Euler class of $`u`
back along $`\pi` gives the image of $`u` in $`H^n(E)`
({forward}`TauCeti.singularCohomologyMap_thomPairProj_eulerClass`). Replacing $`H^n(E)` by $`H^n(B)`
in the long exact sequence of the Thom pair gives the exact sequence

$`\cdots \longrightarrow H^m(E, E_0) \longrightarrow H^m(B) \longrightarrow H^m(E_0) \longrightarrow H^{m+1}(E, E_0) \longrightarrow H^{m+1}(B) \longrightarrow \cdots`

of the Euler class maps, the pullback along the restriction $`\pi_0 : E_0 \to B` of the projection
({forward}`TauCeti.zeroSectionComplProjHom`) and the connecting morphisms of the pair
({forward}`TauCeti.exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom`,
{forward}`TauCeti.exact_singularCohomologyMap_zeroSectionComplProjHom_singularCohomologyδ`,
{forward}`TauCeti.exact_singularCohomologyδ_eulerClass`), the start of the Gysin sequence. So the
Euler class map $`H^{l+1}(E, E_0) \longrightarrow H^{l+1}(B)` is injective as soon as $`\pi_0^*` is
onto $`H^l(E_0)` ({forward}`TauCeti.injective_eulerClass_of_surjective`). For a line bundle whose
nonzero vectors form a path-connected space this holds in degree $`0`, so a nonzero class of
$`H^1(E, E_0)` has nonzero Euler class
({forward}`TauCeti.injective_eulerClass_of_pathConnectedSpace`). The nonzero vectors of the trivial
line $`B \times \mathbb{R}` form two components, and its Euler class vanishes
({forward}`TauCeti.eulerClass_trivial_eq_zero`).

Cohomology is the singular cohomology of TauCeti/AlgebraicTopology/Cohomology/, with the same
general coefficients: $`\operatorname{Hom}(C(X; R), M)` in a $`k`-linear abelian category $`C`.
Integral cohomology uses $`C :=` {lean}`ModuleCat ℤ`, $`k := \mathbb{Z}`, and $`R = M =`
{lean}`ModuleCat.of ℤ ℤ`.

## Main definitions

* {forward}`TauCeti.thomPair`: the Thom pair $`(E, E_0)`.
* {forward}`TauCeti.thomPairOver`: the Thom pair $`(E|_W, E_0|_W)` of the restriction to a subset
  $`W` of the base; over the whole base it is the Thom pair $`(E, E_0)`
  ({forward}`TauCeti.thomPairOverUnivIso`).
* {forward}`TauCeti.thomPairOverMap`: the restriction map
  $`(E|_W, E_0|_W) \longrightarrow (E|_{W'}, E_0|_{W'})` for $`W \subseteq W'`.
* {forward}`TauCeti.fiberThomPairMap`, {forward}`TauCeti.fiberThomPairOverMap`: the inclusions of
  the fibre pair $`(E_b, E_b \setminus \{0\})` into the Thom pair and into the Thom pair over a set
  containing $`b`; over a subsingleton base,
  {forward (full := TauCeti.fiberThomPairMap)}`fiberThomPairMap` is an isomorphism
  ({forward}`TauCeti.isIso_fiberThomPairMap_of_subsingleton`).
* {forward}`TauCeti.thomPairMapOfNeZero`: a continuous map $`f : X \to E` taking nonzero values off
  a set $`S`, as a map of pairs $`(X, X \setminus S) \longrightarrow (E, E_0)`.
* {forward}`TauCeti.thomPairProj`, {forward}`TauCeti.thomPairOverProj`: the projection of the total
  space to the base, and its restriction over $`W \subseteq B`, as morphisms out of the ambient
  spaces of the Thom pairs.
* {forward}`TauCeti.zeroSectionComplProj`: the restriction $`\pi_0 : E_0 \to B` of the projection to
  the complement of the zero section, and {forward}`TauCeti.zeroSectionComplProjHom`, the same map
  as a morphism out of the subspace of the Thom pair.
* {forward}`TauCeti.IsThomClass`: a relative class restricting to a generator on every fibre.
* {forward}`TauCeti.zeroSectionHomotopy`: the straight-line homotopy $`t \cdot s` from the zero
  section to a continuous section $`s`.
* {forward}`TauCeti.eulerClass`: the Euler class $`H^n(E, E_0) \longrightarrow H^n(B)`.
* {forward}`TauCeti.negTotalSpace`, {forward}`TauCeti.negThomPairMap`: fibrewise negation, as a
  self-map of the total space and of the Thom pair; it does not change Euler classes
  ({forward}`TauCeti.singularCohomologyMap_negThomPairMap_comp_eulerClass`). On a fibre it is
  conjugate to negation of $`F` ({forward}`TauCeti.fiberThomPairMap_comp_negThomPairMap`).

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the fundamental class $`u \in H^n(E, E_0; \mathbb{Z})` of an oriented
  bundle, the Euler class, its naturality and its vanishing for a bundle with a nowhere-zero
  section), §10 (the Thom isomorphism) and §12 (the exact sequence of the pair $`(E, E_0)` in the
  proof of the Gysin sequence, Theorem 12.2).
* A. Hatcher, _Vector Bundles and K-Theory_, §4.D (Thom classes).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Module

universe w v u

namespace TauCeti

section Pair

variable {B : Type w} (F : Type*) (E : B → Type w) [∀ b, Zero (E b)]

variable [TopologicalSpace (TotalSpace F E)]

/-- The Thom pair $`(E, E_0)` of a bundle: its total space relative to the complement of the zero
section. -/
abbrev thomPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)

variable {F E} in
/-- The Thom pair of a bundle does not depend on its model fibre: when the topology on the total
space with model fibre {lean}`F'` is induced along the identity of points from the total space with
model fibre {lean}`F`, the identity of points is an isomorphism of Thom pairs $`(E, E_0)`
({name}`TauCeti.totalSpaceModelFiberHomeomorph`). -/
def thomPairModelFiberIso {F' : Type*} [TopologicalSpace (TotalSpace F' E)]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) :
    thomPair F' E ≅ thomPair F E :=
  TopPair.ofSubsetIso (totalSpaceModelFiberHomeomorph F E h_ind) fun _ ↦ by simp

variable {F E} in
@[simp]
theorem thomPairModelFiberIso_hom_fst_apply {F' : Type*} [TopologicalSpace (TotalSpace F' E)]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd)
    (p : TotalSpace F' E) :
    TopPair.Hom.fst (thomPairModelFiberIso h_ind).hom p = TotalSpace.mk' F p.proj p.snd := by
  simp only [thomPairModelFiberIso, TopPair.ofSubsetIso_hom]
  exact (TopPair.ofSubsetMap_fst_apply (X := TopCat.of (TotalSpace F' E))
    (B := zeroSectionCompl F' E) _ _ p).trans (totalSpaceModelFiberHomeomorph_apply h_ind p)

variable {F E} in
@[simp]
theorem thomPairModelFiberIso_inv_fst_apply {F' : Type*} [TopologicalSpace (TotalSpace F' E)]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd)
    (p : TotalSpace F E) :
    TopPair.Hom.fst (thomPairModelFiberIso h_ind).inv p = TotalSpace.mk' F' p.proj p.snd := by
  simp only [thomPairModelFiberIso, TopPair.ofSubsetIso_inv]
  exact (TopPair.ofSubsetMap_fst_apply (X := TopCat.of (TotalSpace F E))
    (B := zeroSectionCompl F E) _ _ p).trans (totalSpaceModelFiberHomeomorph_symm_apply h_ind p)

/-- The Thom pair $`(E|_W, E_0|_W)` of the restriction of a bundle to a subset {lean}`W` of its
base: the vectors over {lean}`W`, relative to the nonzero ones, as subspaces of the total space. -/
abbrev thomPairOver (W : Set B) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of (TotalSpace F E))
    (inter_subset_left : π F E ⁻¹' W ∩ zeroSectionCompl F E ⊆ π F E ⁻¹' W)

/-- Over the whole base, the Thom pair $`(E|_B, E_0|_B)` of the restriction is the Thom pair
$`(E, E_0)`. -/
def thomPairOverUnivIso : thomPairOver F E univ ≅ thomPair F E :=
  have := TopCat.isIso_restrictPreimagePairMap (X := TopCat.of (TotalSpace F E)) (π F E)
    (zeroSectionCompl F E) (S := univ) fun _ ↦ trivial
  asIso (TopCat.restrictPreimagePairMap _ _ univ)

/-- The isomorphism {name}`thomPairOverUnivIso` is the inclusion
{name}`TopCat.restrictPreimagePairMap` of the pair over the whole base into $`(E, E_0)`. -/
theorem thomPairOverUnivIso_hom :
    (thomPairOverUnivIso F E).hom = TopCat.restrictPreimagePairMap (X := TopCat.of (TotalSpace F E))
      (π F E) (zeroSectionCompl F E) univ :=
  (rfl)

@[simp]
theorem thomPairOverUnivIso_hom_fst_apply (v : π F E ⁻¹' univ) :
    TopPair.Hom.fst (thomPairOverUnivIso F E).hom v = v.val :=
  TopCat.restrictPreimagePairMap_fst_apply (X := TopCat.of (TotalSpace F E)) (π F E)
    (zeroSectionCompl F E) univ v

/-- On total spaces, the isomorphism {name}`thomPairOverUnivIso` is the inclusion of the subtype. -/
theorem thomPairOverUnivIso_hom_fst_eq :
    (TopPair.Hom.fst (thomPairOverUnivIso F E).hom).hom =
      ContinuousMap.subtypeVal (π F E ⁻¹' univ) :=
  ContinuousMap.ext fun v ↦ thomPairOverUnivIso_hom_fst_apply F E v

theorem thomPairOverUnivIso_hom_snd_apply (v : ↥(π F E ⁻¹' univ ∩ zeroSectionCompl F E)) :
    TopPair.Hom.snd (thomPairOverUnivIso F E).hom v = ⟨v.val, v.property.2⟩ :=
  TopCat.restrictPreimagePairMap_snd_apply (X := TopCat.of (TotalSpace F E)) (π F E)
    (zeroSectionCompl F E) univ v

@[simp]
theorem thomPairOverUnivIso_inv_fst_apply (v : TotalSpace F E) :
    TopPair.Hom.fst (thomPairOverUnivIso F E).inv v = ⟨v, trivial⟩ :=
  Subtype.ext ((thomPairOverUnivIso_hom_fst_apply F E _).symm.trans
    ((TopPair.proj₁.mapIso (thomPairOverUnivIso F E)).inv_hom_id_apply v))

theorem thomPairOverUnivIso_inv_snd_apply (v : zeroSectionCompl F E) :
    TopPair.Hom.snd (thomPairOverUnivIso F E).inv v = ⟨v.val, trivial, v.property⟩ :=
  Subtype.ext (congrArg Subtype.val ((TopPair.Hom.w_apply (thomPairOverUnivIso F E).inv v).trans
    (thomPairOverUnivIso_inv_fst_apply F E v.val)) :)

/-- For $`W \subseteq W'`, the map of Thom pairs
$`(E|_W, E_0|_W) \longrightarrow (E|_{W'}, E_0|_{W'})` induced by the inclusion. -/
def thomPairOverMap {W W' : Set B} (h : W ⊆ W') : thomPairOver F E W ⟶ thomPairOver F E W' :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.inclusion (preimage_mono h)))
    (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_inter_left _ (preimage_mono h))))
    (by ext; rfl)

@[simp]
theorem thomPairOverMap_fst_apply {W W' : Set B} (h : W ⊆ W') (v : π F E ⁻¹' W) :
    TopPair.Hom.fst (thomPairOverMap F E h) v = ⟨v.val, h v.property⟩ :=
  (rfl)

/-- The map of ambient spaces of {lean}`thomPairOverMap F E h` is the inclusion
$`E|_W \subseteq E|_{W'}`. -/
theorem thomPairOverMap_fst {W W' : Set B} (h : W ⊆ W') :
    TopPair.Hom.fst (thomPairOverMap F E h) =
      TopCat.ofHom (ContinuousMap.inclusion (preimage_mono h)) :=
  (rfl)

@[simp]
theorem thomPairOverMap_snd_apply {W W' : Set B} (h : W ⊆ W')
    (v : (thomPairOver F E W).snd) :
    TopPair.Hom.snd (thomPairOverMap F E h) v = ⟨v.val, h v.property.1, v.property.2⟩ :=
  (rfl)

@[simp]
theorem thomPairOverMap_self {W : Set B} : thomPairOverMap F E (subset_refl W) = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

@[reassoc (attr := simp)]
theorem thomPairOverMap_comp_thomPairOverMap {W W' W'' : Set B} (h : W ⊆ W') (h' : W' ⊆ W'') :
    thomPairOverMap F E h ≫ thomPairOverMap F E h' = thomPairOverMap F E (h.trans h') :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

/-- For $`W \subseteq W'`, the inclusion of Thom pairs
$`(E|_W, E_0|_W) \longrightarrow (E|_{W'}, E_0|_{W'})` followed by the inclusion of
$`(E|_{W'}, E_0|_{W'})` into $`(E, E_0)` is the inclusion of $`(E|_W, E_0|_W)`. -/
@[reassoc (attr := simp)]
theorem thomPairOverMap_comp_restrictPreimagePairMap {W W' : Set B} (h : W ⊆ W') :
    thomPairOverMap F E h ≫ TopCat.restrictPreimagePairMap (X := TopCat.of (TotalSpace F E))
      (π F E) (zeroSectionCompl F E) W' = TopCat.restrictPreimagePairMap _ _ W :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦
    (TopCat.restrictPreimagePairMap_fst_apply _ _ _ _).trans
      (TopCat.restrictPreimagePairMap_fst_apply _ _ _ v).symm)

variable {F E} {X : Type w} [TopologicalSpace X]

/-- The map of pairs $`(X, X \setminus S) \longrightarrow (E, E_0)` into the Thom pair of a bundle
given by a continuous map $`f : X \to E` which takes nonzero values off {lean}`S`. For a section
$`s` and {lean}`S` its zero set, this is $`s` as a map of pairs. -/
def thomPairMapOfNeZero (f : C(X, TotalSpace F E)) {S : Set X} (h : ∀ x ∉ S, (f x).snd ≠ 0) :
    TopPair.ofSubset (Sᶜ : Set (TopCat.of X)) ⟶ thomPair F E :=
  TopPair.ofSubsetMap (TopCat.ofHom f) fun x hx ↦ mem_zeroSectionCompl.2 (h x hx)

@[simp]
theorem thomPairMapOfNeZero_fst_apply (f : C(X, TotalSpace F E)) {S : Set X}
    (h : ∀ x ∉ S, (f x).snd ≠ 0) (x : X) : TopPair.Hom.fst (thomPairMapOfNeZero f h) x = f x :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of X) _ _ x

theorem thomPairMapOfNeZero_fst (f : C(X, TotalSpace F E)) {S : Set X}
    (h : ∀ x ∉ S, (f x).snd ≠ 0) : TopPair.Hom.fst (thomPairMapOfNeZero f h) = TopCat.ofHom f :=
  TopPair.ofSubsetMap_fst _ _

/-- Precomposing {lean}`thomPairMapOfNeZero f` with the map of pairs induced by a continuous map
{lean}`g` gives {name}`thomPairMapOfNeZero` of any map equal to $`f \circ g`. -/
theorem ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq {Y : Type w} [TopologicalSpace Y]
    (f : C(X, TotalSpace F E)) {S : Set X} (h : ∀ x ∉ S, (f x).snd ≠ 0) (g : C(Y, X)) {T : Set Y}
    (hg : MapsTo (TopCat.ofHom g) (Tᶜ : Set (TopCat.of Y)) (Sᶜ : Set (TopCat.of X)))
    {f' : C(Y, TotalSpace F E)} (hf : f.comp g = f') (h' : ∀ y ∉ T, (f' y).snd ≠ 0) :
    TopPair.ofSubsetMap (TopCat.ofHom g) hg ≫ thomPairMapOfNeZero f h =
      thomPairMapOfNeZero f' h' := by
  subst hf
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl

end Pair

section Open

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F) in
include F in
/-- The nonzero vectors of a fibre of a real vector bundle form an open set. -/
theorem isOpen_compl_zero_fiber (b : B) : IsOpen ({0}ᶜ : Set (E b)) := by
  let e := (trivializationAt F E b).continuousLinearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)
  have : ({0}ᶜ : Set (E b)) = e ⁻¹' {0}ᶜ := by
    ext x
    simp only [mem_compl_singleton_iff, mem_preimage]
    exact (map_ne_zero_iff _ e.injective).symm
  rw [this]
  exact isOpen_compl_singleton.preimage e.continuous

end Open

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}

section ThomClass

variable {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F] (E : B → Type w)
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [∀ b, Zero (E b)]

/-- The inclusion $`(E_b, E_b \setminus \{0\}) \longrightarrow (E, E_0)` of the fibre over {lean}`b`
into the Thom pair. -/
def fiberThomPairMap (b : B) :
    TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b)) ⟶ thomPair F E :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨TotalSpace.mk b, FiberBundle.continuous_totalSpaceMk F E b⟩)
    fun _ hx ↦ mem_zeroSectionCompl.2 hx

@[simp]
theorem fiberThomPairMap_fst_apply (b : B) (x : E b) :
    TopPair.Hom.fst (fiberThomPairMap F E b) x = TotalSpace.mk b x := by
  unfold fiberThomPairMap
  exact TopPair.ofSubsetMap_fst_apply _ _ _

/-- The map of ambient spaces of the fibre inclusion over {lean}`b` is $`x \mapsto (b, x)`. -/
theorem fiberThomPairMap_fst (b : B) :
    TopPair.Hom.fst (fiberThomPairMap F E b) =
      TopCat.ofHom ⟨TotalSpace.mk b, FiberBundle.continuous_totalSpaceMk F E b⟩ :=
  TopCat.ext (fiberThomPairMap_fst_apply F E b)

/-- The fibre inclusion of a Thom pair is the map of pairs induced by $`x \mapsto (b, x)`. -/
theorem fiberThomPairMap_eq_ofSubsetMap (b : B) :
    fiberThomPairMap F E b = TopPair.ofSubsetMap
      (TopCat.ofHom ⟨TotalSpace.mk b, FiberBundle.continuous_totalSpaceMk F E b⟩)
      (fun _ hx ↦ mem_zeroSectionCompl.2 hx) :=
  (rfl)

/-- Over a subsingleton base {lean}`B`, the inclusion
$`(E_b, E_b \setminus \{0\}) \longrightarrow (E, E_0)` of the fibre over {lean}`b` into the Thom
pair is an isomorphism in {name}`TopPair`. -/
instance isIso_fiberThomPairMap_of_subsingleton [Subsingleton B] (b : B) :
    IsIso (fiberThomPairMap F E b) := by
  let e : E b ≃ₜ TotalSpace F E :=
    (Equiv.ofBijective (TotalSpace.mk b) ⟨TotalSpace.mk_injective b,
      fun ⟨b', x⟩ ↦ by cases Subsingleton.elim b b'; exact ⟨x, rfl⟩⟩).toHomeomorphOfIsInducing
        (FiberBundle.totalSpaceMk_isInducing F E b)
  have : IsIso (TopPair.Hom.fst (fiberThomPairMap F E b)) := by
    rw [fiberThomPairMap_fst]
    exact (TopCat.isoOfHomeo (X := TopCat.of (E b)) (Y := TopCat.of (TotalSpace F E)) e).isIso_hom
  exact TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun ⟨⟨b', x⟩, hx⟩ ↦ by
    cases Subsingleton.elim b b'
    refine ⟨⟨x, mem_zeroSectionCompl.1 hx⟩, ?_⟩
    rw [fiberThomPairMap_eq_ofSubsetMap]
    exact Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ _)

/-- The projection $`\pi : E \longrightarrow B` of a fibre bundle, as a morphism of topological
spaces out of the ambient space of its Thom pair. -/
def thomPairProj : (thomPair F E).fst ⟶ TopCat.of B :=
  TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩

/-- The projection of a Thom pair is the bundle projection {lean}`π F E`, so the pairs over subsets
$`W` of the base built from it (as in
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback")}`TopCat.pullbackCupRestrict`)
are the Thom pairs {name (full := TauCeti.thomPairOver)}`thomPairOver` of $`F`, $`E` and $`W`. -/
theorem thomPairProj_def :
    thomPairProj F E = TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩ :=
  (rfl)

@[simp]
theorem thomPairProj_apply (v : TotalSpace F E) : thomPairProj F E v = v.proj :=
  (rfl)

/-- The projection $`\pi_0 : E_0 \to B` of the complement of the zero section to the base, the
restriction of the bundle projection. -/
@[expose] def zeroSectionComplProj : C(zeroSectionCompl F E, B) :=
  ⟨fun v ↦ (v : TotalSpace F E).proj, (FiberBundle.continuous_proj F E).comp continuous_subtypeVal⟩

@[simp]
theorem zeroSectionComplProj_apply (v : zeroSectionCompl F E) :
    zeroSectionComplProj F E v = (v : TotalSpace F E).proj :=
  (rfl)

/-- The projection $`\pi_0 : E_0 \to B` ({name}`TauCeti.zeroSectionComplProj`) as a morphism of
topological spaces out of the subspace of the Thom pair. -/
def zeroSectionComplProjHom : (thomPair F E).snd ⟶ TopCat.of B :=
  TopCat.ofHom (zeroSectionComplProj F E)

theorem zeroSectionComplProjHom_def :
    zeroSectionComplProjHom F E = (thomPair F E).map ≫ thomPairProj F E :=
  (rfl)

theorem zeroSectionComplProjHom_apply (v : zeroSectionCompl F E) :
    zeroSectionComplProjHom F E v = (v : TotalSpace F E).proj :=
  thomPairProj_apply F E (v : TotalSpace F E)

/-- The fibre inclusion over {lean}`b` followed by the projection is constant at {lean}`b`. -/
theorem fiberThomPairMap_fst_comp_thomPairProj (b : B) :
    TopPair.Hom.fst (fiberThomPairMap F E b) ≫ thomPairProj F E =
      TopCat.ofHom (ContinuousMap.const _ b) :=
  TopCat.ext fun x ↦ congrArg TotalSpace.proj (fiberThomPairMap_fst_apply F E b x)

variable {F E} in
/-- A change of model fibre is the identity over the base. -/
@[reassoc (attr := simp)]
theorem thomPairModelFiberIso_hom_fst_comp_thomPairProj {F' : Type*} [TopologicalSpace F']
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) :
    TopPair.Hom.fst (thomPairModelFiberIso h_ind).hom ≫ thomPairProj F E = thomPairProj F' E :=
  TopCat.ext fun v ↦ (thomPairProj_apply F E _).trans <|
    (congrArg TotalSpace.proj (thomPairModelFiberIso_hom_fst_apply h_ind v)).trans
      (thomPairProj_apply F' E v).symm

variable {F E} in
/-- The inverse of a change of model fibre is the identity over the base. -/
@[reassoc (attr := simp)]
theorem thomPairModelFiberIso_inv_fst_comp_thomPairProj {F' : Type*} [TopologicalSpace F']
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) :
    TopPair.Hom.fst (thomPairModelFiberIso h_ind).inv ≫ thomPairProj F' E = thomPairProj F E :=
  TopCat.ext fun v ↦ (thomPairProj_apply F' E _).trans <|
    (congrArg TotalSpace.proj (thomPairModelFiberIso_inv_fst_apply h_ind v)).trans
      (thomPairProj_apply F E v).symm

variable {F E} in
/-- A change of model fibre is the identity on every fibre. -/
@[reassoc (attr := simp)]
theorem fiberThomPairMap_comp_thomPairModelFiberIso_hom {F' : Type*} [TopologicalSpace F']
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) (b : B) :
    fiberThomPairMap F' E b ≫ (thomPairModelFiberIso h_ind).hom = fiberThomPairMap F E b :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦
    (congrArg (TopPair.Hom.fst (thomPairModelFiberIso h_ind).hom)
      (fiberThomPairMap_fst_apply F' E b x)).trans
      ((thomPairModelFiberIso_hom_fst_apply h_ind _).trans
        (fiberThomPairMap_fst_apply F E b x).symm))

variable {F E} in
/-- The inverse of a change of model fibre is the identity on every fibre. -/
@[reassoc (attr := simp)]
theorem fiberThomPairMap_comp_thomPairModelFiberIso_inv {F' : Type*} [TopologicalSpace F']
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) (b : B) :
    fiberThomPairMap F E b ≫ (thomPairModelFiberIso h_ind).inv = fiberThomPairMap F' E b := by
  rw [Iso.comp_inv_eq, fiberThomPairMap_comp_thomPairModelFiberIso_hom]

/-- The projection $`E|_W \longrightarrow W` of a fibre bundle restricted to a subset {lean}`W` of
its base, as a morphism of topological spaces out of the ambient space of
{name}`TauCeti.thomPairOver`. -/
def thomPairOverProj (W : Set B) : (thomPairOver F E W).fst ⟶ TopCat.of W :=
  TopCat.ofHom
    ((⟨π F E, FiberBundle.continuous_proj F E⟩ : C(TotalSpace F E, B)).restrictPreimage W)

/-- {name}`TauCeti.thomPairOverProj` is the preimage restriction of the bundle projection
{lean}`π F E`, matching the projection used in
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback")}`TopCat.pullbackCupRestrict`.
-/
theorem thomPairOverProj_def (W : Set B) :
    thomPairOverProj F E W =
      TopCat.ofHom
        ((⟨π F E, FiberBundle.continuous_proj F E⟩ : C(TotalSpace F E, B)).restrictPreimage W) :=
  (rfl)

/-- Evaluating {name}`TauCeti.thomPairOverProj` returns the base projection as a point of {lean}`W`.
-/
@[simp]
theorem thomPairOverProj_apply {W : Set B} (v : (thomPairOver F E W).fst) :
    thomPairOverProj F E W v = ⟨v.val.proj, v.property⟩ :=
  (rfl)

/-- For $`W \subseteq W'`, the restriction map of Thom pairs commutes with
{name}`TauCeti.thomPairOverProj` and the inclusion $`W \hookrightarrow W'`. -/
@[reassoc]
theorem thomPairOverMap_fst_comp_thomPairOverProj {W W' : Set B} (h : W ⊆ W') :
    TopPair.Hom.fst (thomPairOverMap F E h) ≫ thomPairOverProj F E W' =
      thomPairOverProj F E W ≫ TopCat.ofHom (ContinuousMap.inclusion h) :=
  TopCat.ext fun _ ↦ rfl

/-- The inclusion of $`(E|_W, E_0|_W)` into $`(E, E_0)` commutes with
{name}`TauCeti.thomPairOverProj`, {name}`TauCeti.thomPairProj`, and the subtype inclusion
$`W \hookrightarrow B`. -/
@[reassoc]
theorem restrictPreimagePairMap_fst_comp_thomPairProj (W : Set B) :
    TopPair.Hom.fst (TopCat.restrictPreimagePairMap (X := TopCat.of (TotalSpace F E)) (π F E)
      (zeroSectionCompl F E) W) ≫ thomPairProj F E =
      thomPairOverProj F E W ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :=
  TopCat.ext fun v ↦ (TopCat.comp_app _ _ v).trans
    (congrArg (thomPairProj F E) (TopCat.restrictPreimagePairMap_fst_apply _ _ W v))

/-- The inclusion $`(E_b, E_b \setminus \{0\}) \longrightarrow (E|_W, E_0|_W)` of the fibre over a
point $`b \in W` into the Thom pair of the restriction to {lean}`W`. -/
@[expose] def fiberThomPairOverMap {W : Set B} {b : B} (hb : b ∈ W) :
    TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b)) ⟶ thomPairOver F E W :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨TotalSpace.mk b x, hb⟩,
      (FiberBundle.continuous_totalSpaceMk F E b).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨TotalSpace.mk b x.val, hb, mem_zeroSectionCompl.2 x.property⟩,
      ((FiberBundle.continuous_totalSpaceMk F E b).comp continuous_subtypeVal).subtype_mk _⟩)
    (by ext; rfl)

@[simp]
theorem fiberThomPairOverMap_fst_apply {W : Set B} {b : B} (hb : b ∈ W) (x : E b) :
    TopPair.Hom.fst (fiberThomPairOverMap F E hb) x = ⟨TotalSpace.mk b x, hb⟩ :=
  (rfl)

/-- The map of ambient spaces of the fibre inclusion over $`b \in W` is $`x \mapsto (b, x)`. -/
theorem fiberThomPairOverMap_fst {W : Set B} {b : B} (hb : b ∈ W) :
    TopPair.Hom.fst (fiberThomPairOverMap F E hb) =
      TopCat.ofHom ⟨fun x ↦ ⟨TotalSpace.mk b x, hb⟩,
        (FiberBundle.continuous_totalSpaceMk F E b).subtype_mk _⟩ :=
  (rfl)

/-- The fibre inclusion over $`b \in W` into $`(E|_W, E_0|_W)` followed by
{name}`TauCeti.thomPairOverProj` is constant at $`\langle b, hb\rangle`. -/
@[reassoc]
theorem fiberThomPairOverMap_fst_comp_thomPairOverProj {W : Set B} {b : B} (hb : b ∈ W) :
    TopPair.Hom.fst (fiberThomPairOverMap F E hb) ≫ thomPairOverProj F E W =
      TopCat.ofHom (ContinuousMap.const _ ⟨b, hb⟩) :=
  TopCat.ext fun _ ↦ rfl

/-- The fibre inclusion into $`(E|_W, E_0|_W)` followed by the inclusion of $`(E|_W, E_0|_W)` into
$`(E, E_0)` is the fibre inclusion into the Thom pair $`(E, E_0)`. -/
@[reassoc (attr := simp)]
theorem fiberThomPairOverMap_comp_restrictPreimagePairMap {W : Set B} {b : B} (hb : b ∈ W) :
    fiberThomPairOverMap F E hb ≫ TopCat.restrictPreimagePairMap
      (X := TopCat.of (TotalSpace F E)) (π F E) (zeroSectionCompl F E) W = fiberThomPairMap F E b :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦
    (TopCat.restrictPreimagePairMap_fst_apply _ _ _ _).trans
      (fiberThomPairMap_fst_apply F E b x).symm)

/-- The fibre inclusions commute with the restriction maps of Thom pairs. -/
@[reassoc (attr := simp)]
theorem fiberThomPairOverMap_comp_thomPairOverMap {W W' : Set B} (h : W ⊆ W') {b : B}
    (hb : b ∈ W) :
    fiberThomPairOverMap F E hb ≫ thomPairOverMap F E h = fiberThomPairOverMap F E (h hb) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

/-- Over the whole base, the fibre inclusion into $`(E|_B, E_0|_B)` is the fibre inclusion into the
Thom pair $`(E, E_0)`. -/
@[reassoc (attr := simp)]
theorem fiberThomPairOverMap_comp_thomPairOverUnivIso_hom (b : B) :
    fiberThomPairOverMap F E (mem_univ b) ≫ (thomPairOverUnivIso F E).hom =
      fiberThomPairMap F E b :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦
    (thomPairOverUnivIso_hom_fst_apply F E _).trans (fiberThomPairMap_fst_apply F E b x).symm)

/-- The fibre inclusion over {lean}`b` into the Thom pair $`(E, E_0)`, followed by the inclusion of
the pair over the whole base into the pair over a set {lean}`W'` covering the base, is the fibre
inclusion into the pair over any $`W \subseteq W'` containing {lean}`b`, followed by the inclusion
of the pair over {lean}`W` into the pair over {lean}`W'`. -/
theorem fiberThomPairMap_comp_thomPairOverUnivIso_inv_comp_thomPairOverMap {W W' : Set B}
    (h : univ ⊆ W') (h' : W ⊆ W') {b : B} (hb : b ∈ W) :
    fiberThomPairMap F E b ≫ (thomPairOverUnivIso F E).inv ≫ thomPairOverMap F E h =
      fiberThomPairOverMap F E hb ≫ thomPairOverMap F E h' := by
  rw [← fiberThomPairOverMap_comp_thomPairOverUnivIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    fiberThomPairOverMap_comp_thomPairOverMap, fiberThomPairOverMap_comp_thomPairOverMap]

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Thom class of a real vector bundle with finite-dimensional model fibre {lean}`F` of rank
$`r = \operatorname{finrank}(\mathbb{R}, F)`: a relative class $`u \in H^r(E, E_0)` whose
restriction to the fibre pair $`(E_b, E_b \setminus \{0\})` over every point $`b` generates the
{lean}`k`-module $`H^r(E_b, E_b \setminus \{0\})`. With ordinary integral coefficients ($`C :=`
{lean}`ModuleCat ℤ`, $`k := \mathbb{Z}`, $`R = M =` {lean}`ModuleCat.of ℤ ℤ`) this is the notion of
a cohomological orientation of the bundle.

Finite-dimensionality of {lean}`F` is part of the predicate: otherwise {lean}`finrank ℝ F = 0` and
the degree-zero condition would hold vacuously, so a bundle with infinite-dimensional fibres has no
Thom class. -/
def IsThomClass (u : (thomPair F E).singularCohomology R k M (finrank ℝ F)) : Prop :=
  FiniteDimensional ℝ F ∧
    ∀ b, Submodule.span k {TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u} = ⊤

variable {F E} in
theorem isThomClass_iff {u : (thomPair F E).singularCohomology R k M (finrank ℝ F)} :
    IsThomClass F E u ↔ FiniteDimensional ℝ F ∧
      ∀ b, Submodule.span k {TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u} = ⊤ :=
  Iff.rfl

variable {F E} in
/-- Negation preserves the fibrewise generator condition, so the negative of a Thom class is a
Thom class. -/
theorem IsThomClass.neg {u : (thomPair F E).singularCohomology R k M (finrank ℝ F)}
    (hu : IsThomClass F E u) : IsThomClass F E (-u) := by
  refine ⟨hu.1, fun b ↦ ?_⟩
  rw [map_neg, ← Set.neg_singleton, Submodule.span_neg]
  exact hu.2 b

variable {F E} in
/-- *Thom classes pull back along fibrewise isomorphisms.* Let
$`\varphi : (E', E'_0) \longrightarrow (E, E_0)` be a map of Thom pairs which, over a map of bases
$`g : B' \to B`, restricts on the fibre over every $`b'` to an isomorphism $`\psi b'` of fibre pairs
$`(E'_{b'}, E'_{b'} \setminus \{0\}) \cong (E_{g(b')}, E_{g(b')} \setminus \{0\})`. Then {lean}`φ`
pulls Thom classes of {lean}`E` back to Thom classes of {lean}`E'`. -/
theorem IsThomClass.singularCohomologyMap {B' : Type w} [TopologicalSpace B'] {E' : B' → Type w}
    [TopologicalSpace (TotalSpace F E')] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E']
    [∀ b, Zero (E' b)] {u : (thomPair F E).singularCohomology R k M (finrank ℝ F)}
    (hu : IsThomClass F E u) (φ : thomPair F E' ⟶ thomPair F E) (g : B' → B)
    (ψ : ∀ b', TopPair.ofSubset (X := TopCat.of (E' b')) ({0}ᶜ : Set (E' b')) ≅
      TopPair.ofSubset (X := TopCat.of (E (g b'))) ({0}ᶜ : Set (E (g b'))))
    (hψ : ∀ b', fiberThomPairMap F E' b' ≫ φ = (ψ b').hom ≫ fiberThomPairMap F E (g b')) :
    IsThomClass F E' (TopPair.singularCohomologyMap φ _ u) := by
  refine ⟨hu.1, fun b' ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp, hψ,
    TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  -- The isomorphism `ψ b'` induces a linear isomorphism `e` in cohomology, carrying generators to
  -- generators; by definition of the cohomology functor, `e` applies
  -- `TopPair.singularCohomologyMap (ψ b').hom`.
  let e : (TopPair.ofSubset (X := TopCat.of (E (g b'))) ({0}ᶜ : Set (E (g b')))).singularCohomology
      R k M (finrank ℝ F) ≃ₗ[k]
      (TopPair.ofSubset (X := TopCat.of (E' b')) ({0}ᶜ : Set (E' b'))).singularCohomology
        R k M (finrank ℝ F) :=
    ((TopPair.singularCohomologyFunctor R k M (finrank ℝ F)).mapIso (ψ b').op).toLinearEquiv
  have h := (Submodule.map_eq_top_iff (e := e)).2 (hu.2 (g b'))
  rw [← Submodule.span_image_linearEquiv e, Set.image_singleton] at h
  exact h

variable {F E} in
/-- Postcomposition by {lean}`f` sends a Thom class to a Thom class if the induced cohomology map is
surjective in degree {lean}`finrank ℝ F` on each fibre pair. The new fibre generators are the images
of the original ones. This reduces coefficient transport to checking surjectivity on the fibres. -/
theorem IsThomClass.homologyMap_linearYonedaObjMap
    {u : (thomPair F E).singularCohomology R k M (finrank ℝ F)} (hu : IsThomClass F E u)
    {N : C} (f : M ⟶ N)
    (hf : ∀ b : B, Function.Surjective (HomologicalComplex.homologyMap
      (ChainComplex.linearYonedaObjMap k
        ((TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularChainComplex R) f)
      (finrank ℝ F))) :
    IsThomClass F E
      (HomologicalComplex.homologyMap (((thomPair F E).singularChainComplex R).linearYonedaObjMap
        k f) (finrank ℝ F) u) := by
  obtain ⟨hF, hgen⟩ := isThomClass_iff.1 hu
  refine isThomClass_iff.2 ⟨hF, fun b ↦ ?_⟩
  rw [← ModuleCat.comp_apply,
    ← TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap (fiberThomPairMap F E b) f,
    ModuleCat.comp_apply]
  let g := HomologicalComplex.homologyMap
    (ChainComplex.linearYonedaObjMap k
      ((TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularChainComplex R) f)
    (finrank ℝ F)
  have hrange : LinearMap.range g.hom = ⊤ := LinearMap.range_eq_top.2 (hf b)
  simpa only [Submodule.map_span, Set.image_singleton, Submodule.map_top, hrange] using
    congrArg (Submodule.map g.hom) (hgen b)

end ThomClass

section ModelThomClass

variable {B : Type w} [TopologicalSpace B] {E : B → Type w} [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)]

/-- A class {lean}`u` of $`H^n(E, E_0)` for the model fibre {lean}`F₂` restricting to a generator of
the cohomology of every fibre pair pulls back, along a map of Thom pairs {lean}`φ` for a second
model fibre {lean}`F₁` which is the identity on the fibres, to a class with the same property, in
any degree {lean}`n`. -/
theorem span_singularCohomologyMap_fiberThomPairMap_eq_top_of_comp_eq {F₁ F₂ : Type*}
    [TopologicalSpace F₁] [TopologicalSpace F₂] [TopologicalSpace (TotalSpace F₁ E)]
    [TopologicalSpace (TotalSpace F₂ E)] [FiberBundle F₁ E] [FiberBundle F₂ E]
    (φ : thomPair F₁ E ⟶ thomPair F₂ E)
    (hφ : ∀ b, fiberThomPairMap F₁ E b ≫ φ = fiberThomPairMap F₂ E b) {n : ℕ}
    {u : (thomPair F₂ E).singularCohomology R k M n}
    (hu : ∀ b, Submodule.span k {TopPair.singularCohomologyMap (fiberThomPairMap F₂ E b) n u} = ⊤)
    (b : B) :
    Submodule.span k {(TopPair.singularCohomologyMap (fiberThomPairMap F₁ E b) n
      (TopPair.singularCohomologyMap φ n u))} = ⊤ := by
  rw [← TopPair.singularCohomologyMap_comp_apply, hφ]
  exact hu b

/-- A Thom class transported along a map of Thom pairs which is the identity on the fibres, for
two model-fibre parameters of the same rank. -/
private theorem exists_isThomClass_of_fiberThomPairMap_comp {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂]
    [TopologicalSpace (TotalSpace F₁ E)] [TopologicalSpace (TotalSpace F₂ E)] [FiberBundle F₁ E]
    [FiberBundle F₂ E] (φ : thomPair F₁ E ⟶ thomPair F₂ E)
    (hφ : ∀ b, fiberThomPairMap F₁ E b ≫ φ = fiberThomPairMap F₂ E b)
    (hF : finrank ℝ F₂ = finrank ℝ F₁) {u : (thomPair F₂ E).singularCohomology R k M (finrank ℝ F₂)}
    (hu : IsThomClass F₂ E u) :
    ∃ v : (thomPair F₁ E).singularCohomology R k M (finrank ℝ F₁), IsThomClass F₁ E v := by
  -- The pulled-back class lives in degree `finrank ℝ F₂`; move it to degree `finrank ℝ F₁`.
  obtain ⟨v, hv⟩ : ∃ v : (thomPair F₁ E).singularCohomology R k M (finrank ℝ F₁),
      ∀ b, Submodule.span k {TopPair.singularCohomologyMap (fiberThomPairMap F₁ E b) _ v} = ⊤ :=
    hF ▸ ⟨_, span_singularCohomologyMap_fiberThomPairMap_eq_top_of_comp_eq φ hφ hu.2⟩
  exact ⟨v, isThomClass_iff.2 ⟨inferInstance, hv⟩⟩

/-- *Thom classes for two model fibres.* For a topology on {lean}`TotalSpace F' E` making the
identity of points to {lean}`TotalSpace F E` inducing, and model fibres {lean}`F` and {lean}`F'` of
the same finite dimension, the same fibres {lean}`E` have a Thom class for the model fibre {lean}`F`
exactly when they have one for the model fibre {lean}`F'`: the isomorphism of Thom pairs
{name}`TauCeti.thomPairModelFiberIso` is the identity on the fibres. -/
theorem exists_isThomClass_iff_of_isInducing {F F' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] [TopologicalSpace (TotalSpace F E)]
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F E] [FiberBundle F' E]
    (h_ind : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd)
    (hF : finrank ℝ F' = finrank ℝ F) :
    (∃ u : (thomPair F E).singularCohomology R k M (finrank ℝ F), IsThomClass F E u) ↔
      ∃ u : (thomPair F' E).singularCohomology R k M (finrank ℝ F'), IsThomClass F' E u :=
  ⟨fun ⟨_, hu⟩ ↦ exists_isThomClass_of_fiberThomPairMap_comp _
      (fiberThomPairMap_comp_thomPairModelFiberIso_hom h_ind) hF.symm hu,
    fun ⟨_, hu⟩ ↦ exists_isThomClass_of_fiberThomPairMap_comp _
      (fiberThomPairMap_comp_thomPairModelFiberIso_inv h_ind) hF hu⟩

end ModelThomClass

section Pullback

/-- The canonical map from the total space of a pullback bundle {lean}`f *ᵖ E` to the total space of
{lean}`E` keeps each vector, so the nonzero vectors of {lean}`f *ᵖ E` are exactly the points sent to
nonzero vectors of {lean}`E`. -/
theorem preimage_pullbackLift_zeroSectionCompl {B B' : Type w} {F : Type*} {E : B → Type w}
    [∀ b, AddCommMonoid (E b)] (f : B' → B) :
    Pullback.lift f ⁻¹' zeroSectionCompl F E = zeroSectionCompl F (f *ᵖ E) := by
  ext z
  simp only [mem_preimage, mem_zeroSectionCompl, Pullback.lift_snd]
  -- The zero of the fibre of `f *ᵖ E` over `x` is, by definition, the zero of `E (f x)`.
  rfl

variable {B : Type w} [TopologicalSpace B] (F : Type*) (E : B → Type w)
  [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)] {B' : Type w}
  [TopologicalSpace B'] (f : C(B', B))

/-- The zero of a fibre of the pullback $`f\cdot E` is the zero of the corresponding fibre of
{lean}`E`. -/
local instance pullbackFiberZero (b' : B') : Zero (((⇑f) *ᵖ E) b') :=
  inferInstanceAs (Zero (E (f b')))

/-- The map $`(f\cdot E, (f\cdot E)_0) \longrightarrow (E, E_0)` of Thom pairs covering a continuous
map $`f : B' \to B`. -/
def pullbackThomPairMap : thomPair F ((⇑f) *ᵖ E) ⟶ thomPair F E :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Pullback.lift f, Pullback.continuous_lift F E f⟩)
    fun _ hv ↦ mem_zeroSectionCompl.2 (mem_zeroSectionCompl.1 hv :)

@[simp]
theorem pullbackThomPairMap_fst_apply (v : TotalSpace F ((⇑f) *ᵖ E)) :
    TopPair.Hom.fst (pullbackThomPairMap F E f) v = Pullback.lift f v := by
  unfold pullbackThomPairMap
  exact TopPair.ofSubsetMap_fst_apply _ _ _

/-- On nonzero vectors, the map of Thom pairs $`(f\cdot E, (f\cdot E)_0) \longrightarrow (E, E_0)`
is the canonical map of the pull-back. -/
theorem pullbackThomPairMap_snd_apply (v : (thomPair F ((⇑f) *ᵖ E)).snd) :
    (TopPair.Hom.snd (pullbackThomPairMap F E f) v).val = Pullback.lift f v.val := by
  unfold pullbackThomPairMap
  exact TopPair.ofSubsetMap_snd_apply _ _ _

variable [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The fibre of the Thom pair of $`f\cdot E` over {lean}`b'` is included in the Thom pair of
{lean}`E` as the fibre over {lean}`f b'`. -/
theorem fiberThomPairMap_comp_pullbackThomPairMap (b' : B') :
    fiberThomPairMap F ((⇑f) *ᵖ E) b' ≫ pullbackThomPairMap F E f = fiberThomPairMap F E (f b') :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (TopCat.ext fun _ ↦ rfl)

/-- The canonical map from the total space of a pull-back bundle covers the map of bases. -/
theorem pullbackThomPairMap_fst_comp_thomPairProj :
    TopPair.Hom.fst (pullbackThomPairMap F E f) ≫ thomPairProj F E =
      thomPairProj F ((⇑f) *ᵖ E) ≫ TopCat.ofHom f :=
  TopCat.ext fun v ↦ congrArg TotalSpace.proj (pullbackThomPairMap_fst_apply F E f v)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {F E} in
/-- The pullback of a Thom class of {lean}`E` along a continuous map {lean}`f` is a Thom class of
$`f\cdot E`. -/
theorem IsThomClass.pullback {u : (thomPair F E).singularCohomology R k M (finrank ℝ F)}
    (hu : IsThomClass F E u) :
    IsThomClass F ((⇑f) *ᵖ E) (TopPair.singularCohomologyMap (pullbackThomPairMap F E f) _ u) :=
  hu.singularCohomologyMap _ f (fun _ ↦ Iso.refl _) fun b' ↦
    (fiberThomPairMap_comp_pullbackThomPairMap F E f b').trans (Category.id_comp _).symm

end Pullback

section EulerClass

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The zero section $`B \longrightarrow E` of a real vector bundle, as a morphism of topological
spaces into the ambient space of the Thom pair. -/
def zeroSectionHom : TopCat.of B ⟶ (thomPair F E).fst :=
  TopCat.ofHom ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩

@[simp]
theorem zeroSectionHom_apply (b : B) : zeroSectionHom F E b = zeroSection F E b :=
  (rfl)

/-- The zero section followed by the projection is the identity of the base. -/
@[reassoc (attr := simp)]
theorem zeroSectionHom_comp_thomPairProj : zeroSectionHom F E ≫ thomPairProj F E = 𝟙 _ :=
  TopCat.ext fun b ↦ by
    rw [ConcreteCategory.comp_apply, zeroSectionHom_apply, thomPairProj_apply]
    rfl

variable (R k M) in
/-- Pulling a class of the base back to the total space and then along the zero section gives the
class back. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_thomPairProj_comp_singularCohomologyMap_zeroSectionHom (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n ≫
      TopCat.singularCohomologyMap (zeroSectionHom F E) n = 𝟙 _ := by
  rw [← TopCat.singularCohomologyMap_comp, zeroSectionHom_comp_thomPairProj,
    TopCat.singularCohomologyMap_id]

/-- The projection of the homotopy equivalence between the total space and the base is the
projection of the Thom pair. -/
private theorem ofHom_totalSpaceHomotopyEquiv_toFun :
    TopCat.ofHom (VectorBundle.totalSpaceHomotopyEquiv F E).toFun = thomPairProj F E :=
  TopCat.ext fun v ↦ (congrFun (VectorBundle.coe_totalSpaceHomotopyEquiv F E) v).trans
    (thomPairProj_apply F E v).symm

/-- The inverse of the homotopy equivalence between the total space and the base is the zero
section. -/
private theorem ofHom_totalSpaceHomotopyEquiv_invFun :
    TopCat.ofHom (VectorBundle.totalSpaceHomotopyEquiv F E).invFun = zeroSectionHom F E :=
  TopCat.ext fun b ↦ (congrFun (VectorBundle.coe_totalSpaceHomotopyEquiv_symm F E) b).trans
    (zeroSectionHom_apply F E b).symm

variable (R k M) in
/-- *The zero section induces an isomorphism on cohomology*, with inverse the pullback along the
projection ({name}`TauCeti.VectorBundle.totalSpaceHomotopyEquiv`): pulling a class of the total
space back along the zero section and then to the total space gives the class back. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_zeroSectionHom_comp_singularCohomologyMap_thomPairProj (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionHom F E) n ≫
      TopCat.singularCohomologyMap (thomPairProj F E) n = 𝟙 _ := by
  have h := ((VectorBundle.totalSpaceHomotopyEquiv F E).singularCohomologyIso R k M n).inv_hom_id
  rwa [ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom,
    ContinuousMap.HomotopyEquiv.singularCohomologyIso_inv, ofHom_totalSpaceHomotopyEquiv_toFun,
    ofHom_totalSpaceHomotopyEquiv_invFun] at h

/-- *The projection induces an isomorphism on homology*, with inverse the push-forward along the
zero section: the zero section after the projection is homotopic to the identity of the total
space ({name}`TauCeti.VectorBundle.totalSpaceHomotopyEquiv`), so pushing a class of the total space
forward to the base and back along the zero section gives the class back. -/
@[reassoc (attr := simp)]
theorem singularHomologyFunctor_map_thomPairProj_comp_map_zeroSectionHom (N : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj N).map (thomPairProj F E) ≫
      ((AlgebraicTopology.singularHomologyFunctor C n).obj N).map (zeroSectionHom F E) = 𝟙 _ := by
  have h := ((VectorBundle.totalSpaceHomotopyEquiv F E).singularHomologyIso N n).hom_inv_id
  rwa [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
    ContinuousMap.HomotopyEquiv.singularHomologyIso_inv, ofHom_totalSpaceHomotopyEquiv_toFun,
    ofHom_totalSpaceHomotopyEquiv_invFun] at h

variable {F E} in
@[simp]
theorem singularCohomologyMap_zeroSectionHom_singularCohomologyMap_thomPairProj_apply {n : ℕ}
    (x : (TopCat.of B).singularCohomology R k M n) :
    TopCat.singularCohomologyMap (zeroSectionHom F E) n
      (TopCat.singularCohomologyMap (thomPairProj F E) n x) = x := by
  rw [← ConcreteCategory.comp_apply,
    singularCohomologyMap_thomPairProj_comp_singularCohomologyMap_zeroSectionHom,
    ConcreteCategory.id_apply]

variable {F E} in
@[simp]
theorem singularCohomologyMap_thomPairProj_singularCohomologyMap_zeroSectionHom_apply {n : ℕ}
    (x : (thomPair F E).fst.singularCohomology R k M n) :
    TopCat.singularCohomologyMap (thomPairProj F E) n
      (TopCat.singularCohomologyMap (zeroSectionHom F E) n x) = x := by
  rw [← ConcreteCategory.comp_apply,
    singularCohomologyMap_zeroSectionHom_comp_singularCohomologyMap_thomPairProj,
    ConcreteCategory.id_apply]

/-- Pulling back along the projection is an isomorphism $`H^n(B) \cong H^n(E)`, with inverse the
pull-back along the zero section. -/
instance isIso_singularCohomologyMap_thomPairProj (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n) :=
  ⟨_, singularCohomologyMap_thomPairProj_comp_singularCohomologyMap_zeroSectionHom R k M F E n,
    singularCohomologyMap_zeroSectionHom_comp_singularCohomologyMap_thomPairProj R k M F E n⟩

/-- Pulling back along the zero section is an isomorphism $`H^n(E) \cong H^n(B)`, with inverse the
pull-back along the projection. -/
instance isIso_singularCohomologyMap_zeroSectionHom (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionHom F E) n) :=
  ⟨_, singularCohomologyMap_zeroSectionHom_comp_singularCohomologyMap_thomPairProj R k M F E n,
    singularCohomologyMap_thomPairProj_comp_singularCohomologyMap_zeroSectionHom R k M F E n⟩

@[simp]
theorem inv_singularCohomologyMap_thomPairProj (n : ℕ) :
    inv (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n) =
      TopCat.singularCohomologyMap (zeroSectionHom F E) n :=
  IsIso.inv_eq_of_hom_inv_id
    (singularCohomologyMap_thomPairProj_comp_singularCohomologyMap_zeroSectionHom R k M F E n)

@[simp]
theorem inv_singularCohomologyMap_zeroSectionHom (n : ℕ) :
    inv (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionHom F E) n) =
      TopCat.singularCohomologyMap (thomPairProj F E) n :=
  IsIso.inv_eq_of_hom_inv_id
    (singularCohomologyMap_zeroSectionHom_comp_singularCohomologyMap_thomPairProj R k M F E n)

/-- Pulling back along the projection is injective on cohomology: the zero section pulls it back. -/
theorem singularCohomologyMap_thomPairProj_injective (n : ℕ) :
    Function.Injective
      (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (thomPairProj F E) n) :=
  Function.LeftInverse.injective
    singularCohomologyMap_zeroSectionHom_singularCohomologyMap_thomPairProj_apply

/-- Fibrewise negation $`v \mapsto -v` of a real vector bundle, written $`v \mapsto (-1) \cdot v`,
as a self-map of its total space. -/
def negTotalSpace : C(TotalSpace F E, TotalSpace F E) where
  toFun v := TotalSpace.mk' F v.proj ((-1 : ℝ) • v.snd)
  continuous_toFun := continuous_const.smul_totalSpace continuous_id

@[simp]
theorem negTotalSpace_apply (v : TotalSpace F E) :
    negTotalSpace F E v = TotalSpace.mk' F v.proj ((-1 : ℝ) • v.snd) :=
  (rfl)

/-- Fibrewise negation $`v \mapsto -v`, as a self-map of the Thom pair $`(E, E_0)`. -/
def negThomPairMap : thomPair F E ⟶ thomPair F E :=
  TopPair.ofSubsetMap (TopCat.ofHom (negTotalSpace F E)) fun _ hv ↦
    mem_zeroSectionCompl.2 (smul_ne_zero (neg_ne_zero.2 one_ne_zero) (mem_zeroSectionCompl.1 hv))

@[simp]
theorem negThomPairMap_fst_apply (v : TotalSpace F E) :
    TopPair.Hom.fst (negThomPairMap F E) v = TotalSpace.mk' F v.proj ((-1 : ℝ) • v.snd) :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (TotalSpace F E)) _ _ v

/-- Fibrewise negation fixes the zero section. -/
theorem zeroSectionHom_comp_negThomPairMap_fst :
    zeroSectionHom F E ≫ TopPair.Hom.fst (negThomPairMap F E) = zeroSectionHom F E :=
  TopCat.ext fun b ↦ (negThomPairMap_fst_apply F E _).trans
    (congrArg (TotalSpace.mk' F b) (smul_zero (-1 : ℝ)))

variable {F E} in
/-- The straight-line homotopy $`t \cdot s` from the zero section to a continuous section {lean}`s`.
-/
def zeroSectionHomotopy {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) :
    TopCat.Homotopy (zeroSectionHom F E) (TopCat.ofHom ⟨_, hs⟩) where
  toFun p := TotalSpace.mk' F p.2 ((p.1 : ℝ) • s p.2)
  continuous_toFun :=
    (continuous_subtypeVal.comp continuous_fst).smul_totalSpace (hs.comp continuous_snd)
  map_zero_left b := (congrArg (TotalSpace.mk' F b) (zero_smul ℝ (s b))).trans
    (zeroSectionHom_apply F E b).symm
  map_one_left b := congrArg (TotalSpace.mk' F b) (one_smul ℝ (s b))

variable (R k M) in
/-- The Euler class $`e(u) \in H^n(B)` of a relative class $`u \in H^n(E, E_0)` of a real vector
bundle, as a morphism $`H^n(E, E_0) \longrightarrow H^n(B)`: restriction from the Thom pair to the
total space, followed by pullback along the zero section. With ordinary integral coefficients
($`C :=` {lean}`ModuleCat ℤ`, $`k := \mathbb{Z}`, $`R = M =` {lean}`ModuleCat.of ℤ ℤ`), the Euler
class of an oriented bundle is the image of its Thom class ({name}`TauCeti.IsThomClass`). -/
def eulerClass (n : ℕ) :
    (thomPair F E).singularCohomology R k M n ⟶ (TopCat.of B).singularCohomology R k M n :=
  (thomPair F E).singularCohomologyπ R k M n ≫ TopCat.singularCohomologyMap (zeroSectionHom F E) n

theorem eulerClass_def (n : ℕ) :
    eulerClass R k M F E n = (thomPair F E).singularCohomologyπ R k M n ≫
      TopCat.singularCohomologyMap (zeroSectionHom F E) n :=
  (rfl)

/-- *Naturality of the Euler class.* A map of Thom pairs
$`\varphi : (E', E'_0) \longrightarrow (E, E_0)` which carries the zero section over a map of bases
$`f : B' \longrightarrow B` to the zero section intertwines the Euler classes. -/
theorem eulerClass_naturality {B' : Type w} [TopologicalSpace B'] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : B' → Type w}
    [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    (φ : thomPair F' E' ⟶ thomPair F E) (f : TopCat.of B' ⟶ TopCat.of B)
    (h : zeroSectionHom F' E' ≫ TopPair.Hom.fst φ = f ≫ zeroSectionHom F E) (n : ℕ) :
    TopPair.singularCohomologyMap φ n ≫ eulerClass R k M F' E' n =
      eulerClass R k M F E n ≫ TopCat.singularCohomologyMap f n := by
  rw [eulerClass_def, eulerClass_def, Category.assoc, ← TopCat.singularCohomologyMap_comp, ← h,
    TopCat.singularCohomologyMap_comp, TopPair.singularCohomologyπ_naturality_assoc]

/-- *The Euler class through a section.* For a continuous section {lean}`s` of a real vector bundle,
the Euler class of a relative class $`u \in H^n(E, E_0)` is the pull-back along {lean}`s` of its
image in $`H^n(E)`: the zero section is homotopic to {lean}`s` through $`t \cdot s`. -/
theorem eulerClass_eq_singularCohomologyπ_comp_singularCohomologyMap {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (n : ℕ) :
    eulerClass R k M F E n = (thomPair F E).singularCohomologyπ R k M n ≫
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨_, hs⟩) n := by
  rw [eulerClass_def]
  exact congrArg ((thomPair F E).singularCohomologyπ R k M n ≫ ·)
    ((zeroSectionHomotopy hs).congr_singularCohomologyMap R k M n)

/-- *The Euler class through a section nonzero off a set.* If a real vector bundle has a continuous
section {lean}`s` which is nonzero off a set $`S \subseteq B`, then the Euler class of a relative
class $`u \in H^n(E, E_0)` is the image in $`H^n(B)` of its pull-back
$`s^* u \in H^n(B, B \setminus S)` along $`s : (B, B \setminus S) \longrightarrow (E, E_0)`. -/
theorem eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) {S : Set B} (hS : ∀ b ∉ S, s b ≠ 0)
    (n : ℕ) :
    eulerClass R k M F E n =
      TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hS) n ≫
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of B))).singularCohomologyπ R k M n := by
  have h := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M)
    (thomPairMapOfNeZero ⟨_, hs⟩ hS) n
  rw [thomPairMapOfNeZero_fst] at h
  rw [eulerClass_eq_singularCohomologyπ_comp_singularCohomologyMap F E hs]
  exact h

/-- *A nowhere-vanishing section kills the Euler class.* If a real vector bundle has a continuous
section {lean}`s` with $`s b \ne 0` for every $`b`, then its Euler class vanishes in every degree:
the zero section is homotopic through $`t \cdot s` to {lean}`s`, which takes values in $`E_0`, and
every relative class restricts to zero on $`E_0`. -/
theorem eulerClass_eq_zero_of_forall_ne_zero {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) (n : ℕ) :
    eulerClass R k M F E n = 0 := by
  -- The map `Hⁿ(B, B ∖ ∅) ⟶ Hⁿ(B)` vanishes, as `B ∖ ∅` is the whole of `B`.
  have h : ∀ T : Set (TopCat.of B), T = univ →
      (TopPair.ofSubset T).singularCohomologyπ R k M n = 0 := by
    rintro _ rfl
    exact TopPair.singularCohomologyπ_ofSubset_univ _ n
  rw [eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero F E hs (S := ∅) (fun b _ ↦ hs₀ b),
    h _ compl_empty]
  exact comp_zero

/-- *The Euler class is invariant under fibrewise negation*: pulling a relative class back along
$`v \mapsto -v` does not change its Euler class, since negation fixes the zero section. -/
theorem singularCohomologyMap_negThomPairMap_comp_eulerClass (n : ℕ) :
    TopPair.singularCohomologyMap (negThomPairMap F E) n ≫ eulerClass R k M F E n =
      eulerClass R k M F E n := by
  rw [eulerClass_naturality F E (negThomPairMap F E) (𝟙 _)
    ((zeroSectionHom_comp_negThomPairMap_fst F E).trans (Category.id_comp _).symm),
    TopCat.singularCohomologyMap_id, Category.comp_id]

variable {B' : Type w} [TopologicalSpace B'] (f : C(B', B)) in
/-- The Euler class of a pullback bundle $`f\cdot E` is the pullback along {lean}`f` of the Euler
class of {lean}`E`. -/
theorem eulerClass_pullback (n : ℕ) :
    TopPair.singularCohomologyMap (pullbackThomPairMap F E f) n ≫
        eulerClass R k M F ((⇑f) *ᵖ E) n =
      eulerClass R k M F E n ≫ TopCat.singularCohomologyMap (TopCat.ofHom f) n :=
  eulerClass_naturality F E _ _
    (TopCat.ext fun _ ↦ (pullbackThomPairMap_fst_apply F E f _).trans rfl) n

variable (R k M)

/-- *Exactness at the cohomology of the base*:
$`H^m(E, E_0) \longrightarrow H^m(B) \longrightarrow H^m(E_0)`, the Euler class map followed by the
pullback along $`\pi_0 : E_0 \to B`, is exact. -/
theorem exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom (m : ℕ) :
    Function.Exact (eulerClass R k M F E m)
      (TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) m) := by
  have hex : Function.Exact ((thomPair F E).singularCohomologyπ R k M m)
      (TopCat.singularCohomologyMap (thomPair F E).map m) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((thomPair F E).singularCohomology_exact_space R k M m)
  -- Transport exactness of `Hᵐ(E, E₀) ⟶ Hᵐ(E) ⟶ Hᵐ(E₀)` along `π^* : Hᵐ(B) ≅ Hᵐ(E)`.
  intro y
  rw [zeroSectionComplProjHom_def, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
    hex]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
  · rw [eulerClass_def, ConcreteCategory.comp_apply, hx,
      singularCohomologyMap_zeroSectionHom_singularCohomologyMap_thomPairProj_apply]
  · rw [← hx, eulerClass_def, ConcreteCategory.comp_apply,
      singularCohomologyMap_thomPairProj_singularCohomologyMap_zeroSectionHom_apply]

/-- *Exactness at the cohomology of $`E_0`*:
$`H^l(B) \longrightarrow H^l(E_0) \longrightarrow H^m(E, E_0)`, the pullback along
$`\pi_0 : E_0 \to B` followed by the connecting morphism of the pair $`(E, E_0)`, is exact, for
$`l + 1 = m`. -/
theorem exact_singularCohomologyMap_zeroSectionComplProjHom_singularCohomologyδ (l m : ℕ)
    (hl : l + 1 = m) :
    Function.Exact (TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) l)
      ((thomPair F E).singularCohomologyδ R k M l m hl) := by
  have hex : Function.Exact (TopCat.singularCohomologyMap (thomPair F E).map l)
      ((thomPair F E).singularCohomologyδ R k M l m hl) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((thomPair F E).singularCohomology_exact_subspace R k M l m hl)
  -- Transport exactness of `Hˡ(E) ⟶ Hˡ(E₀) ⟶ Hᵐ(E, E₀)` along `π^* : Hˡ(B) ≅ Hˡ(E)`.
  intro y
  rw [hex, zeroSectionComplProjHom_def, TopCat.singularCohomologyMap_comp]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) l x, ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨TopCat.singularCohomologyMap (thomPairProj F E) l x, hx⟩⟩
  rwa [ConcreteCategory.comp_apply,
    singularCohomologyMap_thomPairProj_singularCohomologyMap_zeroSectionHom_apply]

/-- *Exactness at relative cohomology*:
$`H^l(E_0) \longrightarrow H^m(E, E_0) \longrightarrow H^m(B)`, the connecting morphism of the pair
$`(E, E_0)` followed by the Euler class map, is exact, for $`l + 1 = m`. -/
theorem exact_singularCohomologyδ_eulerClass (l m : ℕ) (hl : l + 1 = m) :
    Function.Exact ((thomPair F E).singularCohomologyδ R k M l m hl) (eulerClass R k M F E m) := by
  have hex : Function.Exact ((thomPair F E).singularCohomologyδ R k M l m hl)
      ((thomPair F E).singularCohomologyπ R k M m) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((thomPair F E).singularCohomology_exact_relative R k M l m hl)
  -- The Euler class map is `Hᵐ(E, E₀) ⟶ Hᵐ(E)` followed by the isomorphism `s^*`.
  intro y
  rw [← hex y, eulerClass_def, ConcreteCategory.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← singularCohomologyMap_thomPairProj_singularCohomologyMap_zeroSectionHom_apply
    ((thomPair F E).singularCohomologyπ R k M m y), h, map_zero]

/-- The Euler class map followed by the pullback along $`\pi_0 : E_0 \to B` is zero. -/
@[reassoc (attr := simp)]
theorem eulerClass_comp_singularCohomologyMap_zeroSectionComplProjHom (m : ℕ) :
    eulerClass R k M F E m ≫ TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) m = 0 := by
  ext y
  exact
    (exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom R k M F E
      m).apply_apply_eq_zero y

/-- The pullback along $`\pi_0 : E_0 \to B` followed by the connecting morphism of the pair
$`(E, E_0)` is zero. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_zeroSectionComplProjHom_comp_singularCohomologyδ (l m : ℕ)
    (hl : l + 1 = m) :
    TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) l ≫
      (thomPair F E).singularCohomologyδ R k M l m hl = 0 := by
  ext y
  exact (exact_singularCohomologyMap_zeroSectionComplProjHom_singularCohomologyδ R k M F E l m
    hl).apply_apply_eq_zero y

/-- The connecting morphism of the pair $`(E, E_0)` followed by the Euler class map is zero. -/
@[reassoc (attr := simp)]
theorem singularCohomologyδ_comp_eulerClass (l m : ℕ) (hl : l + 1 = m) :
    (thomPair F E).singularCohomologyδ R k M l m hl ≫ eulerClass R k M F E m = 0 := by
  ext y
  exact (exact_singularCohomologyδ_eulerClass R k M F E l m hl).apply_apply_eq_zero y

/-- *The Euler class map is injective when $`\pi_0^*` is onto.* If the pullback
$`H^l(B) \longrightarrow H^l(E_0)` along $`\pi_0 : E_0 \to B` is surjective, then the Euler class
map $`H^m(E, E_0) \longrightarrow H^m(B)`, $`l + 1 = m`, is injective: by exactness a class with
vanishing Euler class is the coboundary of a class of $`H^l(E_0)`, which comes from $`H^l(B)` and so
has zero coboundary. -/
theorem injective_eulerClass_of_surjective (l m : ℕ) (hl : l + 1 = m)
    (h : Function.Surjective
      (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (zeroSectionComplProjHom F E) l)) :
    Function.Injective (eulerClass R k M F E m) := by
  refine (injective_iff_map_eq_zero (eulerClass R k M F E m).hom).2 fun u hu ↦ ?_
  obtain ⟨y, rfl⟩ := (exact_singularCohomologyδ_eulerClass R k M F E l m hl u).1 hu
  obtain ⟨x, rfl⟩ := h y
  exact (exact_singularCohomologyMap_zeroSectionComplProjHom_singularCohomologyδ R k M F E l m
    hl).apply_apply_eq_zero x

/-- *The Euler class map of a line bundle with path-connected nonzero vectors is injective* in
the degree {lean}`finrank ℝ F = 1` of Thom classes: $`\pi_0^*` is onto $`H^0(E_0)`, since $`E_0` is
path-connected. -/
theorem injective_eulerClass_of_pathConnectedSpace (hF : finrank ℝ F = 1)
    [PathConnectedSpace (zeroSectionCompl F E)] :
    Function.Injective (eulerClass R k M F E (finrank ℝ F)) :=
  have : PathConnectedSpace (thomPair F E).snd :=
    inferInstanceAs (PathConnectedSpace (zeroSectionCompl F E))
  injective_eulerClass_of_surjective R k M F E 0 _ hF.symm
    (TopCat.surjective_singularCohomologyMap_zero_of_pathConnectedSpace _ k)

/-- Pulling the Euler class of a relative class $`u \in H^n(E, E_0)` back along the projection gives
the image of {lean}`u` in $`H^n(E)`. -/
@[simp]
theorem singularCohomologyMap_thomPairProj_eulerClass (n : ℕ)
    (u : (thomPair F E).singularCohomology R k M n) :
    TopCat.singularCohomologyMap (thomPairProj F E) n (eulerClass R k M F E n u) =
      (thomPair F E).singularCohomologyπ R k M n u := by
  rw [eulerClass_def, ConcreteCategory.comp_apply,
    singularCohomologyMap_thomPairProj_singularCohomologyMap_zeroSectionHom_apply]

end EulerClass

section FiberNeg

variable {B : Type w} [TopologicalSpace B] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- *Fibrewise negation is conjugate to negation of {lean}`F`.* On the fibre over {lean}`b`, read
through a continuous linear equivalence {lean}`t : E b ≃L[ℝ] F`, the map {name}`negThomPairMap` is
$`t^{-1} \circ (x \mapsto -x) \circ t`. -/
theorem fiberThomPairMap_comp_negThomPairMap (b : B) (t : E b ≃L[ℝ] F) :
    fiberThomPairMap F E b ≫ negThomPairMap F E =
      t.complZeroPairIso.hom ≫ (ContinuousLinearEquiv.neg ℝ : F ≃L[ℝ] F).complZeroPairIso.hom ≫
        t.complZeroPairIso.inv ≫ fiberThomPairMap F E b := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : E b) ↦ ?_)
  have h₁ : TopPair.Hom.fst t.complZeroPairIso.inv
      (TopPair.Hom.fst (ContinuousLinearEquiv.neg ℝ : F ≃L[ℝ] F).complZeroPairIso.hom
        (TopPair.Hom.fst t.complZeroPairIso.hom x)) = (-1 : ℝ) • x := by
    have h : t.symm (-t x) = (-1 : ℝ) • x := by
      simpa using t.symm_apply_apply ((-1 : ℝ) • x)
    simp only [ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply,
      ContinuousLinearEquiv.complZeroPairIso_inv_fst_apply, ContinuousLinearEquiv.neg_apply]
    exact h
  -- The ambient map of a composite of maps of pairs is the composite of the ambient maps. After
  -- `TopPair.Hom.fst_comp`, `ConcreteCategory.comp_apply` and `ContinuousMap.comp_apply` do not
  -- fire: the intermediate objects are `TopPair.ofSubset` carriers that agree with the types of
  -- the composed maps only after unfolding. So `change` states the iterated applications.
  change TopPair.Hom.fst (negThomPairMap F E) (TopPair.Hom.fst (fiberThomPairMap F E b) x) =
    TopPair.Hom.fst (fiberThomPairMap F E b) (TopPair.Hom.fst t.complZeroPairIso.inv
      (TopPair.Hom.fst (ContinuousLinearEquiv.neg ℝ : F ≃L[ℝ] F).complZeroPairIso.hom
        (TopPair.Hom.fst t.complZeroPairIso.hom x)))
  rw [h₁]
  exact (congrArg _ (fiberThomPairMap_fst_apply F E b x)).trans
    ((negThomPairMap_fst_apply F E _).trans (fiberThomPairMap_fst_apply F E b _).symm)

end FiberNeg

/-- A trivial real vector bundle $`B \times V` of positive rank has zero Euler class in every
degree. -/
theorem eulerClass_trivial_eq_zero (B : Type w) [TopologicalSpace B] (V : Type w)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (n : ℕ) :
    eulerClass R k M V (Trivial B V) n = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact eulerClass_eq_zero_of_forall_ne_zero (s := fun _ ↦ x) V (Trivial B V)
    ((Trivial.homeomorphProd B V).symm.continuous.comp (continuous_id.prodMk continuous_const))
    (fun _ ↦ hx) n

end TauCeti
