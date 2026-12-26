/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Cover.Fiberwise
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.ChainMap
public import TauCeti.Topology.VectorBundle.Thom.Sign.FiberwiseEquiv
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.VectorBundle.EulerClass
import all TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import all TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Basic
import all TauCeti.Topology.VectorBundle.Thom.Sign.LocalSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The lift to the orientation cover along fibrewise isomorphisms

Let $`E \to B` and $`E' \to B'` be real vector bundles, let $`g : B' \to B` be a continuous map, and
let $`\varphi b' : E'_{b'} \simeq E_{g b'}` be a fibrewise isomorphism whose total-space map is
continuous, with map of Thom pairs $`\Phi : (E', E'_0) \longrightarrow (E, E_0)`
({name}`TauCeti.thomPairMapOfFiberwise`). Transporting orientations by $`\varphi` is a map of
orientation double covers over $`g` ({name}`TauCeti.VectorBundleOrientationCover.map`) commuting
with the deck involutions. Let $`P` and $`P'` be the pull-backs of $`E` and $`E'` to their
orientation covers. Applying $`\varphi` on every fibre lifts the map of covers to a map of Thom
pairs $`\Psi : (P', P'_0) \longrightarrow (P, P_0)`
({forward}`TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise`). It lies over $`\Phi`
({forward (full := TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise_comp_coverThomPairMap)}`coverThomPairMapOfFiberwise_comp_coverThomPairMap`)
and commutes with the lifted deck involutions
({forward (full := TauCeti.VectorBundleOrientationCover.deckThomPairMap_comp_coverThomPairMapOfFiberwise)}`deckThomPairMap_comp_coverThomPairMapOfFiberwise`),
so it is equivariant for the actions of $`\mathbb{Z}^x` of which
$`(P, P_0) \longrightarrow (E, E_0)` and $`(P', P'_0) \longrightarrow (E', E'_0)` are the quotients
({forward (full := TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise_fst_smul)}`coverThomPairMapOfFiberwise_fst_smul`).
Unqualified names here are in the namespace {name}`TauCeti.VectorBundleOrientationCover`.

Over the identity of a common base $`B`, for bundles with the same model fibre $`F` of dimension
$`r`, the chain map $`\Lambda : C(P, P_0; R) \to C(E, E_0; \pi^*o(E))` to orientation-twisted chains
({name (full := TauCeti.VectorBundleOrientationCover.thomPairSignChainMap)}`thomPairSignChainMap`),
through which twisted cochains of $`(E, E_0)` lift to cochains of $`(P, P_0)` negated by the deck
involution, is natural along $`\varphi`: $`\Lambda \circ \Psi_* = \Phi_* \circ \Lambda'`, with the
coefficients of $`\Phi_*` read through the isomorphism $`\Phi^*\pi^*o(E) \cong \pi'^*o(E')` of the
pulled-back orientation systems ({name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`)
({forward (full := TauCeti.VectorBundleOrientationCover.singularChainComplexMap_coverThomPairMapOfFiberwise_comp_thomPairSignChainMap)}`singularChainComplexMap_coverThomPairMapOfFiberwise_comp_thomPairSignChainMap`).
Dually, lifting a twisted cochain of $`(E, E_0)` to $`(P, P_0)` and pulling it back along $`\Psi` is
pulling it back along $`\Phi` and lifting it to $`(P', P'_0)`, at the level of cochains
({forward (full := TauCeti.VectorBundleOrientationCover.thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise)}`thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise`)
and of cohomology
({forward (full := TauCeti.VectorBundleOrientationCover.thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise)}`thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise`).
The Thom class with coefficients in the orientation system is natural along $`\Phi`
({name}`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`), so $`\Psi` pulls the
lift of the twisted Thom class of $`E` back to the lift of that of $`E'`
({forward (full := TauCeti.VectorBundleOrientationCover.singularCohomologyMap_coverThomPairMapOfFiberwise_thomPairSignCohomologyMap_twistedThomClass)}`singularCohomologyMap_coverThomPairMapOfFiberwise_thomPairSignCohomologyMap_twistedThomClass`).

The lifts of cocycles representing the twisted Thom classes are the deck-equivariant cocycles from
which the Thom isomorphisms $`H_{p+r}(E, E_0; R) \cong H_p(B; o(E) \otimes R)` with coefficients in
the orientation local systems are descended, over every commutative ring $`R`, $`\mathbb{Z}`
included
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Naturality")}`TauCeti.thomPairSingularHomologyIsoTwistedHomologyOfClass`).
So these statements relate the cocycles used for $`E` and for $`E'` along $`\Psi`, which is how the
two Thom isomorphisms are compared along $`\varphi`
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Naturality")}`TauCeti.thomPairSingularHomologyIsoTwistedHomologyOfClass_thomPairMapOfFiberwise`,
in {module -checked}`TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Naturality`), for instance
for the negative normal bundles of a Morse–Bott critical submanifold built from two choices of data.
Since $`\Psi` is the linear isomorphism $`\varphi b'` on each fibre, it also pulls Thom classes back
to Thom classes ({forward}`TauCeti.IsThomClass.coverThomPairMapOfFiberwise`).

## Main definitions and results

In the namespace {name}`TauCeti.VectorBundleOrientationCover`:

* {forward (full := TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise)}`coverThomPairMapOfFiberwise`:
  the map $`\Psi` of Thom pairs of the pull-backs to the orientation covers.
* {forward (full := TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise_comp_coverThomPairMap)}`coverThomPairMapOfFiberwise_comp_coverThomPairMap`:
  $`\Psi` lies over $`\Phi`, and
  {forward (full := TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise_fst_comp_thomPairProj)}`coverThomPairMapOfFiberwise_fst_comp_thomPairProj`:
  it covers the map of orientation covers.
* {forward (full := TauCeti.VectorBundleOrientationCover.deckThomPairMap_comp_coverThomPairMapOfFiberwise)}`deckThomPairMap_comp_coverThomPairMapOfFiberwise`
  and
  {forward (full := TauCeti.VectorBundleOrientationCover.coverThomPairMapOfFiberwise_fst_smul)}`coverThomPairMapOfFiberwise_fst_smul`:
  $`\Psi` commutes with the lifted deck involutions, and so with the actions of $`\mathbb{Z}^x`.
* {forward (full := TauCeti.VectorBundleOrientationCover.singularChainComplexMap_coverThomPairMapOfFiberwise_comp_thomPairSignChainMap)}`singularChainComplexMap_coverThomPairMapOfFiberwise_comp_thomPairSignChainMap`:
  naturality of the chain map to orientation-twisted chains.
* {forward (full := TauCeti.VectorBundleOrientationCover.thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise)}`thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise`
  and
  {forward (full := TauCeti.VectorBundleOrientationCover.thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise)}`thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise`:
  naturality of the lift of twisted cochains and of twisted cohomology.
* {forward (full := TauCeti.VectorBundleOrientationCover.singularCohomologyMap_coverThomPairMapOfFiberwise_thomPairSignCohomologyMap_twistedThomClass)}`singularCohomologyMap_coverThomPairMapOfFiberwise_thomPairSignCohomologyMap_twistedThomClass`:
  $`\Psi` pulls the lifted twisted Thom class of $`E` back to that of $`E'`.
* {forward}`TauCeti.IsThomClass.coverThomPairMapOfFiberwise`: $`\Psi` pulls Thom classes back to
  Thom classes.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (Thom classes and bundle maps) and §12 (the orientation double cover).
* E. H. Spanier, _Algebraic Topology_, Chapter 5, Section 7 (the Thom class with local
  coefficients).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

universe w

namespace TauCeti.VectorBundleOrientationCover

section Lift

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type w} [TopologicalSpace B'] {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B' → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F') {g : C(B', B)}
  {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))

/-- The map of orientation covers induced by {lean}`φ`, written out on the points of the cover. The
body of {name}`TauCeti.VectorBundleOrientationCover.map` is not exposed outside its module, so only
here is the base point of the image of $`p` definitionally $`g` applied to the base point of $`p`;
this is what lets {lean}`φ` lift it to the pull-back bundles. -/
private def coverMap :
    C(VectorBundleOrientationCover F' E' ι, VectorBundleOrientationCover F E ι) :=
  ⟨fun p ↦ ⟨g p.proj, Orientation.map ι (φ p.proj).toLinearEquiv p.orientation⟩,
    (map hι hφ).continuous.congr fun p ↦ map_mk hι hφ p.proj p.orientation⟩

/-- The map {name}`coverMap` is the map of orientation covers
{name}`TauCeti.VectorBundleOrientationCover.map` of {lean}`φ`. -/
private theorem coverMap_eq : coverMap hι hφ = map hι hφ :=
  ContinuousMap.ext fun p ↦ (map_mk hι hφ p.proj p.orientation).symm

/-- Over a point {lean}`p` of the orientation cover of {lean}`E'`, the lift of {lean}`φ` is
{lean}`φ` on the fibre over the base point of {lean}`p`, which is also the fibre of the pull-back of
{lean}`E` over {lean}`coverMap hι hφ p`. -/
private def coverFiberEquiv (p : VectorBundleOrientationCover F' E' ι) :
    ((projection : C(VectorBundleOrientationCover F' E' ι, B')) *ᵖ E') p ≃L[ℝ]
      ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) (coverMap hι hφ p) :=
  φ p.proj

include hφ in
/-- The lift of {lean}`φ` to the pull-backs is continuous on total spaces. -/
private theorem continuous_totalSpaceMk_coverMap :
    Continuous fun v : TotalSpace F'
        ((projection : C(VectorBundleOrientationCover F' E' ι, B')) *ᵖ E') ↦
      TotalSpace.mk' F (E := (projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
        (coverMap hι hφ v.proj) (coverFiberEquiv hι hφ v.proj v.snd) := by
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2 ?_
  -- Read in `B' × TotalSpace F E`, the map is `v ↦ (coverMap v.proj, φ (Pullback.lift v))`.
  exact ((coverMap hι hφ).continuous.comp (Pullback.continuous_proj F' E' _)).prodMk
    (hφ.comp (Pullback.continuous_lift F' E' _))

variable (F E E' ι) in
/-- *The map of Thom pairs of orientation covers induced by a fibrewise isomorphism.* For a
fibrewise isomorphism $`\varphi b' : E'_{b'} \simeq E_{g b'}` over a continuous map $`g : B' \to B`
with continuous total-space map, the map $`(P', P'_0) \longrightarrow (P, P_0)` between the Thom
pairs of the pull-backs of {lean}`E'` and {lean}`E` to their orientation double covers which sends a
vector $`x` of $`E'_{b'}` over an orientation $`o` of $`E'_{b'}` to the vector $`\varphi b' x` of
$`E_{g b'}` over the orientation $`\varphi b' o`. -/
def coverThomPairMapOfFiberwise :
    thomPair F' ((projection : C(VectorBundleOrientationCover F' E' ι, B')) *ᵖ E') ⟶
      thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) :=
  thomPairMapOfFiberwise (φ := coverFiberEquiv hι hφ) (continuous_totalSpaceMk_coverMap hι hφ)

-- Not a simp lemma: simp rewrites the coercion of the bundled projection in the pull-back on the
-- left-hand side, so it is not in simp normal form.
/-- The map {name}`coverThomPairMapOfFiberwise` sends a vector $`x` of $`E'_{b'}` over an
orientation $`o` of $`E'_{b'}` to the vector $`\varphi b' x` over the orientation $`\varphi b' o`.
-/
theorem coverThomPairMapOfFiberwise_fst_apply
    (v : TotalSpace F' ((projection : C(VectorBundleOrientationCover F' E' ι, B')) *ᵖ E')) :
    TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι hι hφ) v =
      TotalSpace.mk' F (E := (projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)
        ⟨g v.proj.proj, Orientation.map ι (φ v.proj.proj).toLinearEquiv v.proj.orientation⟩
        (φ v.proj.proj v.snd) :=
  thomPairMapOfFiberwise_fst_apply _ v

-- Not a simp lemma, for the same reason as `coverThomPairMapOfFiberwise_fst_apply`.
/-- The map {name}`coverThomPairMapOfFiberwise` lies over the map of orientation covers induced by
{lean}`φ` ({name}`TauCeti.VectorBundleOrientationCover.map`). -/
theorem coverThomPairMapOfFiberwise_fst_proj
    (v : TotalSpace F' ((projection : C(VectorBundleOrientationCover F' E' ι, B')) *ᵖ E')) :
    (TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι hι hφ) v).proj = map hι hφ v.proj :=
  (congrArg TotalSpace.proj (thomPairMapOfFiberwise_fst_apply _ v)).trans
    (DFunLike.congr_fun (coverMap_eq hι hφ) v.proj)

/-- The map {name}`coverThomPairMapOfFiberwise` covers the map of orientation covers induced by
{lean}`φ` ({name}`TauCeti.VectorBundleOrientationCover.map`): followed by the projection to the
orientation cover of {lean}`E`, it is the projection to the orientation cover of {lean}`E'` followed
by that map. -/
theorem coverThomPairMapOfFiberwise_fst_comp_thomPairProj :
    TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι hι hφ) ≫
        thomPairProj F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E) =
      thomPairProj F' ((projection : C(VectorBundleOrientationCover F' E' ι, B')) *ᵖ E') ≫
        TopCat.ofHom (map hι hφ) :=
  ConcreteCategory.hom_ext _ _ (coverThomPairMapOfFiberwise_fst_proj hι hφ)

/-- *The lift of {lean}`φ` covers the map of Thom pairs of {lean}`φ`.* Followed by the projection
$`(P, P_0) \longrightarrow (E, E_0)`, the map {name}`coverThomPairMapOfFiberwise` is the projection
$`(P', P'_0) \longrightarrow (E', E'_0)` followed by the map of Thom pairs
{name}`TauCeti.thomPairMapOfFiberwise` of {lean}`φ`. -/
@[reassoc]
theorem coverThomPairMapOfFiberwise_comp_coverThomPairMap :
    coverThomPairMapOfFiberwise F E E' ι hι hφ ≫ coverThomPairMap F E ι =
      coverThomPairMap F' E' ι ≫ thomPairMapOfFiberwise hφ := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  simp only [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
  -- `erw`: the carriers of the Thom pairs are the total spaces only up to unfolding `thomPair`.
  -- Both sides are then the vector `φ v.2` over `g v.proj.proj`, the right side by the definitions
  -- of `TauCeti.thomPairMapOfFiberwise` and `Bundle.Pullback.lift`, which `erw` closes by `rfl`.
  erw [coverThomPairMap_fst_apply, coverThomPairMapOfFiberwise_fst_apply]

/-- *The lift of {lean}`φ` commutes with the lifted deck involutions*: transporting orientations by
{lean}`φ` commutes with reversing them. -/
@[reassoc]
theorem deckThomPairMap_comp_coverThomPairMapOfFiberwise :
    deckThomPairMap F' E' ι ≫ coverThomPairMapOfFiberwise F E E' ι hι hφ =
      coverThomPairMapOfFiberwise F E E' ι hι hφ ≫ deckThomPairMap F E ι := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  simp only [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
  -- `erw`: the carriers of the Thom pairs are the total spaces only up to unfolding `thomPair`.
  erw [deckThomPairMap_fst_apply, deckThomPairMap_fst_apply, coverThomPairMapOfFiberwise_fst_apply,
    coverThomPairMapOfFiberwise_fst_apply]
  refine TotalSpace.ext ?_ HEq.rfl
  exact congrArg (mk (g v.proj.proj)) (Module.Ray.map_neg _ v.proj.orientation)

section UnitsAction

-- The action `thomPairFstMulAction` of `ℤˣ` on the total space of the Thom pair of the pull-back
-- of a bundle to its orientation cover, through which `isQuotientCoveringMap_coverThomPairMap_fst`
-- is stated.
attribute [local instance] instMulActionUnitsIntThomPairFst

/-- The lift of {lean}`φ` is equivariant for the actions {name}`thomPairFstMulAction` of
$`\mathbb{Z}^x` on the total spaces of the Thom pairs of the pull-backs, in which $`-1` acts by the
lifted deck involution. -/
theorem coverThomPairMapOfFiberwise_fst_smul (u : ℤˣ)
    (v : (thomPair F' ((projection : C(VectorBundleOrientationCover F' E' ι, B')) *ᵖ E')).fst) :
    TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι hι hφ) (u • v) =
      u • TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι hι hφ) v := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · rw [one_smul, one_smul]
  · rw [neg_one_smul_eq_deckThomPairMap_fst_apply, neg_one_smul_eq_deckThomPairMap_fst_apply]
    exact ConcreteCategory.congr_hom (congrArg TopPair.Hom.fst
      (deckThomPairMap_comp_coverThomPairMapOfFiberwise hι hφ)) v

end UnitsAction

end Lift

section ThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type w} [TopologicalSpace B'] {E' : B' → Type w}
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) {g : C(B', B)}
  {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))

/-- *The lift of a fibrewise isomorphism pulls Thom classes back to Thom classes.* The pull-back of
a Thom class of the pull-back of {lean}`E` to its orientation cover along the lift
{name}`coverThomPairMapOfFiberwise` of {lean}`φ` is a Thom class of the pull-back of {lean}`E'` to
its orientation cover: on each fibre the lift is the linear isomorphism $`\varphi b'`. -/
theorem _root_.TauCeti.IsThomClass.coverThomPairMapOfFiberwise {C : Type*} [Category C]
    [Limits.HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    {u : TopPair.singularCohomology
      (thomPair F ((projection : C(VectorBundleOrientationCover F E ι, B)) *ᵖ E)) R k M
      (finrank ℝ F)}
    (hu : IsThomClass F _ u) :
    IsThomClass F ((projection : C(VectorBundleOrientationCover F E' ι, B')) *ᵖ E')
      (TopPair.singularCohomologyMap (coverThomPairMapOfFiberwise F E E' ι hι hφ) _ u) :=
  hu.thomPairMapOfFiberwise (continuous_totalSpaceMk_coverMap hι hφ)

end ThomClass

section ChainMap

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
  (R : Type w) [CommRing R]

/-- The changes of coefficients on the two sides of the naturality square of
{name}`TauCeti.VectorBundleOrientationCover.thomPairSignChainMap` agree: over a vector $`v` of the
pull-back of {lean}`E'`, both send $`r` to the element of the fibre of $`o(E)` whose value at the
transported orientation $`\varphi` at the base point of $`v` is $`r`. -/
private theorem pullbackThomPairSignLocalSystemIso_inv_coverThomPairMapOfFiberwise :
    (LocalCoefficientSystem.pullbackConstantIso
        (TopPair.Hom.fst (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)).hom
        (ModuleCat.of R R)).inv ≫
      (LocalCoefficientSystem.pullback
          (TopPair.Hom.fst
            (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)).hom).map
        ((pullbackThomPairSignLocalSystemIso F E hι R).inv ≫
          (LocalCoefficientSystem.pullback (TopPair.Hom.fst (coverThomPairMap F E ι)).hom).map
            (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E) (R := R) hι).symm)) ≫
      (TopPair.fstPullbackCompIso
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
        (coverThomPairMap F E ι) (thomPairSignLocalSystem F E R hι)).inv ≫
      eqToHom (congrArg (fun h : _ ⟶ thomPair F E ↦ (LocalCoefficientSystem.pullback
        (TopPair.Hom.fst h).hom).obj (thomPairSignLocalSystem F E R hι))
        (coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ)) =
    ((pullbackThomPairSignLocalSystemIso F E' hι R).inv ≫
        (LocalCoefficientSystem.pullback (TopPair.Hom.fst (coverThomPairMap F E' ι)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι).symm)) ≫
      (LocalCoefficientSystem.pullback (TopPair.Hom.fst (coverThomPairMap F E' ι)).hom).map
        (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv ≫
      (TopPair.fstPullbackCompIso (coverThomPairMap F E' ι)
        (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
        (thomPairSignLocalSystem F E R hι)).inv ≫
      eqToHom (congrArg (fun h : _ ⟶ thomPair F E ↦ (LocalCoefficientSystem.pullback
        (TopPair.Hom.fst h).hom).obj (thomPairSignLocalSystem F E R hι))
        (rfl : coverThomPairMap F E' ι ≫ thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ =
          _)) := by
  -- Compare both sides on every fibre, after evaluating at the transported orientation `φ v.proj`.
  ext v : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
  apply (liftFiberEquiv (R := R) hι (x := v.as.proj.proj)
    ⟨v.as.proj.proj, Orientation.map ι (φ v.as.proj.proj).toLinearEquiv v.as.proj.orientation⟩
      rfl).injective
  refine (?_ : _ = r).trans (?_ : r = _)
  · -- The left side is the trivialization of `E` over `Ψ v`, which lies over `φ v.proj`.
    simp only [NatTrans.comp_app, LocalCoefficientSystem.pullbackConstantIso_inv_app,
      LocalCoefficientSystem.pullback_map_app, eqToHom_app]
    -- `erw`: the components are maps between fibres over `TopPair.fst` and over the total spaces,
    -- which agree only after unfolding `TauCeti.thomPair`; the transports between fibres over equal
    -- base points do not change values (`liftFiberEquiv_eqToHom_apply`).
    erw [TopPair.fstPullbackCompIso_inv_app, Category.id_comp, ModuleCat.comp_apply,
      ModuleCat.comp_apply, liftFiberEquiv_eqToHom_apply hι rfl _ rfl rfl, ModuleCat.id_apply,
      ModuleCat.comp_apply, LocalCoefficientSystem.pullback_map_app,
      liftFiberEquiv_eqToHom_apply hι rfl _ rfl rfl]
    exact (liftFiberEquiv_apply (R := R) hι _ _ _).trans
      (signLocalSystemObjEquiv_pullbackThomPairSignLocalSystemIso_inv_app_apply hι R
        (TopPair.Hom.fst
          (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ) v.as) r)
  · -- The right side is the trivialization of `E'` at `v.proj`, transported to `o(E)` by `φ`.
    simp only [NatTrans.comp_app, eqToHom_refl, ModuleCat.hom_comp, LinearMap.comp_apply]
    -- `erw`: as in the first branch.
    erw [TopPair.fstPullbackCompIso_inv_app, ModuleCat.id_apply, ModuleCat.id_apply,
      LocalCoefficientSystem.pullback_map_app, LocalCoefficientSystem.pullback_map_app]
    have h1 := liftFiberEquiv_thomPairSignLocalSystemIsoOfFiberwise_inv_app_apply R hι hφ
      ((FundamentalGroupoid.map (TopPair.Hom.fst (coverThomPairMap F E' ι)).hom).obj v)
      v.as.proj.orientation
      (((LocalCoefficientSystem.pullback (TopPair.Hom.fst (coverThomPairMap F E' ι)).hom).map
        (eqToHom (thomPairSignLocalSystem_def (F := F) (E := E') (R := R) hι).symm)).app v
        ((pullbackThomPairSignLocalSystemIso F E' hι R).inv.app v r))
    erw [pullback_map_eqToHom_thomPairSignLocalSystem_app_apply] at h1
    refine Eq.trans ?_ h1.symm
    erw [eqToHom_app, liftFiberEquiv_eqToHom_apply hι rfl _ rfl rfl]
    exact ((liftFiberEquiv_apply hι _ _ _).trans
      (signLocalSystemObjEquiv_pullbackThomPairSignLocalSystemIso_inv_app_apply hι R v.as
        r)).symm.trans (liftFiberEquiv_eqToHom_apply hι rfl _ rfl _ _ _).symm

/-- *Naturality of the chain map to orientation-twisted chains.* For a fibrewise isomorphism
$`\varphi b : E'_b \simeq E_b` with map of Thom pairs $`\Phi` and lift $`\Psi` to the Thom pairs of
the pull-backs to the orientation covers ({name}`coverThomPairMapOfFiberwise`), pushing chains
forward along $`\Psi` and then applying
{name}`TauCeti.VectorBundleOrientationCover.thomPairSignChainMap` of {lean}`E` is applying that of
{lean}`E'` and then pushing forward along $`\Phi`, with coefficients read through the isomorphism
$`\Phi^*\pi^*o(E) \cong \pi'^*o(E')` of {name}`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`. -/
@[reassoc]
theorem singularChainComplexMap_coverThomPairMapOfFiberwise_comp_thomPairSignChainMap :
    TopPair.singularChainComplexMap
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
        (ModuleCat.of R R) ≫ thomPairSignChainMap F E hι R =
      thomPairSignChainMap F E' hι R ≫
        (thomPair F E').twistedChainComplexCoefficientMap
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv ≫
        TopPair.twistedChainComplexMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) := by
  -- Move every change of coefficients to the front, so that both sides become the comparison with
  -- constant-coefficient chains, a change of coefficients, and the push-forward along the common
  -- composite `Ψ ≫ q = q' ≫ Φ`.
  rw [thomPairSignChainMap_eq_comp, thomPairSignChainMap_eq_comp,
    TopPair.twistedChainComplexConstantIso_inv_pair_naturality_assoc,
    TopPair.twistedChainComplexMap_naturality_assoc]
  simp only [Category.assoc]
  -- `erw`: the coefficient systems of the Thom pairs are those of their total spaces only up to
  -- unfolding `TauCeti.thomPair`.
  erw [TopPair.twistedChainComplexMap_naturality_assoc,
    TopPair.twistedChainComplexMap_comp_of_comp_eq
      (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ)
      (coverThomPairMap F E ι) (thomPairSignLocalSystem F E R hι)
      (coverThomPairMapOfFiberwise_comp_coverThomPairMap (g := ContinuousMap.id B) hι hφ),
    TopPair.twistedChainComplexMap_comp_of_comp_eq (coverThomPairMap F E' ι)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E R hι) rfl]
  simp only [← TopPair.twistedChainComplexCoefficientMap_comp_assoc]
  congr 2
  exact congrArg (TopPair.twistedChainComplexCoefficientMap _)
    (pullbackThomPairSignLocalSystemIso_inv_coverThomPairMapOfFiberwise hι hφ R)

variable (k : Type*) [Ring k] [Linear k (ModuleCat.{w} R)] (M : ModuleCat.{w} R)

/-- *Naturality of the lift of orientation-twisted cochains.* Lifting a cochain of $`(E, E_0)`
twisted by $`\pi^*o(E)` to the Thom pair of the orientation cover of {lean}`E` and pulling it back
along the lift $`\Psi` of {lean}`φ` is pulling it back along the map of Thom pairs $`\Phi` of
{lean}`φ`, reading it with coefficients in $`\pi'^*o(E')`, and lifting it to the Thom pair of the
orientation cover of {lean}`E'`. -/
theorem thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise :
    thomPairSignCochainMap F E hι R k M ≫
        TopPair.singularCochainComplexMap
          (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ) =
      TopPair.twistedCochainComplexMap k M (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) ≫
        (thomPair F E').twistedCochainComplexCoefficientMap k M
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv ≫
        thomPairSignCochainMap F E' hι R k M := by
  rw [thomPairSignCochainMap_def, thomPairSignCochainMap_def, TopPair.singularCochainComplexMap]
  refine ((ChainComplex.linearYonedaFunctor k M).map_comp _ _).symm.trans ?_
  rw [← op_comp, singularChainComplexMap_coverThomPairMapOfFiberwise_comp_thomPairSignChainMap,
    op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  -- The two sides agree up to unfolding the abbreviations `TopPair.twistedCochainComplexMap` and
  -- `TopPair.twistedCochainComplexCoefficientMap`, beyond the reducible unfolding with which `rw`
  -- tries `rfl`.
  rfl

/-- *Naturality of the lift of orientation-twisted cohomology*: the cohomology form of
{name}`thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise`. -/
theorem thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise (n : ℕ) :
    thomPairSignCohomologyMap F E hι R k M n ≫
        TopPair.singularCohomologyMap
          (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ) n =
      TopPair.twistedCohomologyMap k M (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          (thomPairSignLocalSystem F E R hι) n ≫
        (thomPair F E').twistedCohomologyCoefficientMap k M
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n ≫
        thomPairSignCohomologyMap F E' hι R k M n := by
  rw [thomPairSignCohomologyMap_def, thomPairSignCohomologyMap_def, TopPair.singularCohomologyMap,
    ← HomologicalComplex.homologyMap_comp,
    thomPairSignCochainMap_comp_singularCochainComplexMap_coverThomPairMapOfFiberwise,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]

/-- *The lifted twisted Thom classes correspond.* The lift $`\Psi` of a fibrewise isomorphism
$`\varphi b : E'_b \simeq E_b` pulls the lift to the orientation cover of the Thom class
$`U \in H^r(E, E_0; \pi^*o(E), R)` with coefficients in the orientation system back to the lift of
the corresponding class of {lean}`E'`, both normalized by the same orientation {lean}`ω` of the
model fibre. -/
theorem singularCohomologyMap_coverThomPairMapOfFiberwise_thomPairSignCohomologyMap_twistedThomClass
    (ω : Orientation ℝ F ι) :
    TopPair.singularCohomologyMap
        (coverThomPairMapOfFiberwise F E E' ι (g := ContinuousMap.id B) hι hφ) (finrank ℝ F)
        (thomPairSignCohomologyMap F E hι R R (ModuleCat.of R R) (finrank ℝ F)
          (twistedThomClass F E R hι ω)) =
      thomPairSignCohomologyMap F E' hι R R (ModuleCat.of R R) (finrank ℝ F)
        (twistedThomClass F E' R hι ω) := by
  rw [← ConcreteCategory.comp_apply,
    thomPairSignCohomologyMap_comp_singularCohomologyMap_coverThomPairMapOfFiberwise,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass]

end ChainMap

end TauCeti.VectorBundleOrientationCover
