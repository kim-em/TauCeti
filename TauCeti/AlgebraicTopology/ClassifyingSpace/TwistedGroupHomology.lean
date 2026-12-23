/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Monodromy
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology and cohomology of an aspherical space with local coefficients

Let $`X` be a path-connected space, aspherical at a point $`x`, whose fundamental group is
identified with a group $`G` by $`\Psi : \pi_1(X, x) \simeq_{*} G`, and let $`A` be a representation
of $`G` over a commutative ring $`k`. The local system $`L_A` on $`X` of the representation
$`A \circ \Psi` of $`\pi_1(X, x)` ({name}`TauCeti.LocalCoefficientSystem.ofRepresentation`) has
every fibre equal to $`A`, and a loop $`\gamma` at $`x` acts on it by $`A(\Psi(\gamma))`. This file
identifies its homology and cohomology with the group homology and cohomology of $`G`:

* $`H_n(X; L_A) \cong H_n(G, A)` ({forward}`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology`);
* $`H^n(X; L_A, N) \cong H^n(G, \operatorname{Hom}_k(A, N))` for a $`k`-module $`N` with the trivial
  action ({forward}`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology`).

Both are computed through a pointed map $`c : X \to BG` to Milnor's classifying space which induces
$`\Psi` under the identification $`\pi_1(BG) \simeq_{*} G` of
{name}`TauCeti.classifyingSpaceFundamentalGroupMulEquiv`. The pullback along $`c` of the local
system {name}`TauCeti.classifyingSpaceLocalSystem` applied to $`k` and $`A` of $`BG` is $`L_A`
({forward}`TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`): on $`BG` that system is
the local system of $`A` viewed as a representation of $`\pi_1(BG)`
({name}`TauCeti.classifyingSpaceLocalSystemIsoOfRepresentation`), and pulling back the local system
of a representation along a pointed map restricts the representation along the induced homomorphism
of fundamental groups ({name}`TauCeti.LocalCoefficientSystem.ofRepresentationPullbackIso`). Since
$`X` and $`BG` are aspherical and $`c` is bijective on fundamental groups, $`c` is a weak homotopy
equivalence, so it induces isomorphisms on homology and cohomology with local coefficients, and the
identifications of the (co)homology of $`BG` with group (co)homology
({name}`TauCeti.classifyingSpaceTwistedHomologyIsoGroupHomology`,
{name}`TauCeti.classifyingSpaceTwistedCohomologyIsoGroupCohomology`) finish.

Both isomorphisms are natural in the coefficients. A morphism $`f : A \longrightarrow A'` of
representations induces the morphism of local systems $`L_A \longrightarrow L_{A'}` which is $`f` on
every fibre ({name}`TauCeti.LocalCoefficientSystem.ofRepresentationMap`), and the identification
with the pullback carries it to the pullback of
{forward_lean (ns := TauCeti)}`classifyingSpaceLocalSystemMap f`
({forward}`TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality`). Hence
the homology isomorphism carries the induced map to
{forward_lean (ns := TauCeti)}`groupHomology.map (MonoidHom.id G) f`
({forward}`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_hom_naturality`), and the cohomology
isomorphism carries it to the map induced by precomposition with $`f`
({forward}`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_left`). The
cohomology isomorphism is also natural in the module of values $`N`
({forward}`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_right`). A short
exact sequence of representations gives a short exact sequence of the local systems $`L_{S_i}`, and
the homology isomorphisms carry its connecting map to {name}`groupHomology.δ`
({forward}`TauCeti.IsAspherical.twistedHomologyδ_comp_twistedHomologyIsoGroupHomology_hom`), so they
identify the two long exact sequences. When the module of $`A` is projective over $`k`, the fibres
of $`L_A` are projective, a short exact sequence
$`0 \longrightarrow N_1 \longrightarrow N_2 \longrightarrow N_3 \longrightarrow 0` of modules of
values has a Bockstein homomorphism in twisted cohomology, and the cohomology isomorphisms carry it
to the connecting map {name}`groupCohomology.δ` of
$`0 \longrightarrow \operatorname{Hom}_k(A, N_1) \longrightarrow \operatorname{Hom}_k(A, N_2) \longrightarrow \operatorname{Hom}_k(A, N_3) \longrightarrow 0`
({forward}`TauCeti.IsAspherical.twistedCohomologyBockstein_comp_twistedCohomologyIsoGroupCohomology_hom`):
the Bockstein homomorphisms commute with the map induced by $`c` and with the change of
coefficients, and the compatibility on Milnor's model finishes.

No CW structure on $`X` is needed once $`c` is given. A Hausdorff CW complex aspherical at $`x` has
such a map for every $`\Psi`
({name}`TauCeti.IsAspherical.exists_basedHomotopyEquiv_classifyingSpace`), which gives
{forward}`TauCeti.nonempty_twistedHomology_iso_groupHomology` and
{forward}`TauCeti.nonempty_twistedCohomology_iso_groupCohomology`.

Asphericity cannot be dropped: $`S^2 \lor S^1` has fundamental group $`\mathbb{Z}`, and with
constant integral coefficients its second homology is $`\mathbb{Z}`, while
$`H_2(\mathbb{Z}, \mathbb{Z}) = 0`.

## Main definitions

* {forward}`TauCeti.ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`: $`L_A` is the pullback
  along $`c` of the local system of $`A` on $`BG`.
* {forward}`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology`: $`H_n(X; L_A) \cong H_n(G, A)`.
* {forward}`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology`:
  $`H^n(X; L_A, N) \cong H^n(G, \operatorname{Hom}_k(A, N))`.

## Main results

* {forward}`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_hom_naturality`,
  {forward}`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_left`,
  {forward}`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_right`:
  naturality in the representation and in the module of values.
* {forward}`TauCeti.IsAspherical.twistedHomologyδ_comp_twistedHomologyIsoGroupHomology_hom`:
  compatibility with the connecting maps of a short exact sequence of representations.
* {forward}`TauCeti.IsAspherical.twistedCohomologyBockstein_comp_twistedCohomologyIsoGroupCohomology_hom`:
  compatibility with the Bockstein homomorphisms of a short exact sequence of modules of values, for
  a representation on a projective module.
* {forward}`TauCeti.nonempty_twistedHomology_iso_groupHomology`,
  {forward}`TauCeti.nonempty_twistedCohomology_iso_groupCohomology`: the same for every Hausdorff CW
  complex aspherical at $`x`, without a chosen map to $`BG`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H (homology and
  cohomology with local coefficients through the universal cover).
* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Section 1 (the (co)homology of a $`K(G, 1)` with coefficients in a $`G`-module).
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {X : Type u} [TopologicalSpace X]
  [PathConnectedSpace X] {x : X} (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G)
  {c : C(X, classifyingSpace G)}
  (hc : c x = classifyingSpaceBasepoint G)
  (hcΨ : ∀ γ, classifyingSpaceFundamentalGroupMulEquiv G (FundamentalGroup.mapOfEq c hc γ) = Ψ γ)
  (A : Rep.{u} k G)

include hcΨ in
/-- *The local system of $`A \circ \Psi` is pulled back from the classifying space*: for a pointed
map $`c : X \to BG` inducing $`\Psi : \pi_1(X, x) \simeq_{*} G` under
{name}`classifyingSpaceFundamentalGroupMulEquiv`, the local system on {lean}`X` of the
representation $`A \circ \Psi` is the pullback along {lean}`c` of the local system
{lean}`classifyingSpaceLocalSystem k A` of {lean}`A` on Milnor's classifying space. -/
def ofRepresentationIsoPullbackClassifyingSpaceLocalSystem :
    ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom) ≅
      (pullback c).obj (classifyingSpaceLocalSystem k A) :=
  ofRepresentationIso (X := TopCat.of X) x (Representation.Equiv.mk (ρ := A.ρ.comp Ψ.toMonoidHom)
      (σ := (A.ρ.comp (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom).comp
        (FundamentalGroup.mapOfEq (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G)) c hc))
      (LinearEquiv.refl k A) fun γ ↦ by simp [← hcΨ γ]) ≪≫
    ofRepresentationPullbackIso (X := TopCat.of (classifyingSpace G)) (Z := TopCat.of X) _ c hc
      (A.ρ.comp (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom) ≪≫
    (pullback (X := TopCat.of X) c).mapIso (classifyingSpaceLocalSystemIsoOfRepresentation k A).symm

/-- At the point {lean}`x`, {name}`ofRepresentationIsoPullbackClassifyingSpaceLocalSystem` is the
inverse of {name}`classifyingSpaceLocalSystemIsoOfRepresentation` at {lean}`c x`: an element $`a` of
{lean}`A` goes to the element of the fibre over {lean}`c x` corresponding to $`a`. -/
theorem ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk :
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom.app
        (FundamentalGroupoid.mk x) =
      (classifyingSpaceLocalSystemIsoOfRepresentation k A).inv.app
        (FundamentalGroupoid.mk (c x)) := by
  ext a
  simp only [ofRepresentationIsoPullbackClassifyingSpaceLocalSystem, Iso.trans_hom,
    NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, Functor.mapIso_hom,
    pullback_map_app]
  -- The first two factors fix `a`: the first is the identity of `A`, and the second is the
  -- identity at `x` by `ofRepresentationPullbackIso_hom_app_mk_apply`.
  exact congrArg ((classifyingSpaceLocalSystemIsoOfRepresentation k A).inv.app _).hom
    ((ofRepresentationPullbackIso_hom_app_mk_apply (X := TopCat.of (classifyingSpace G))
      (Z := TopCat.of X) _ c hc _ _).trans (ofRepresentationIso_hom_app_apply _ _ _ a))

section Naturality

variable {A} {A' : Rep.{u} k G}

/-- *The identification of $`L_A` with the pullback is natural in {lean}`A`*: for a morphism of
representations $`f : A \longrightarrow A'`, the identifications
{name}`ofRepresentationIsoPullbackClassifyingSpaceLocalSystem` carry the morphism
$`L_A \longrightarrow L_{A'}` which is {lean}`f` on every fibre to the pullback along {lean}`c` of
{lean}`classifyingSpaceLocalSystemMap f`. -/
@[reassoc]
theorem ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality (f : A ⟶ A') :
    ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom ≫
        (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A').hom =
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom ≫
        (pullback (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G)) (R := k) c).map
          (classifyingSpaceLocalSystemMap f) := by
  refine Groupoid.natTrans_ext (C := FundamentalGroupoid (TopCat.of X))
    (FundamentalGroupoid.nonempty_hom (X := TopCat.of X) (FundamentalGroupoid.mk x)) ?_
  rw [NatTrans.comp_app, NatTrans.comp_app,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk, pullback_map_app]
  have h := NatTrans.congr_app (classifyingSpaceLocalSystemIsoOfRepresentation_inv_naturality k f)
    (FundamentalGroupoid.mk (c x))
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  refine Eq.trans ?_ h
  -- Both `ofRepresentation` systems have underlying module `A` (resp. `A'`) at every point, so
  -- the fibre of `L_A` over `x` is definitionally the fibre of the system of `A` on `BG` over
  -- `c x`, and both fibre maps send `a` to `f a` (`ofRepresentationMap_app_apply`).
  ext a
  exact congrArg ((classifyingSpaceLocalSystemIsoOfRepresentation k A').inv.app _).hom
    ((ofRepresentationMap_app_apply (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom _ a).trans
      (ofRepresentationMap_app_apply (X := TopCat.of (classifyingSpace G)) _
        (Rep.resMap (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom f).hom _ a).symm)

end Naturality

namespace IsAspherical

omit [PathConnectedSpace X] in
include hX hcΨ in
/-- A pointed map from an aspherical space to Milnor's classifying space which induces an
isomorphism of fundamental groups is a weak homotopy equivalence. -/
private theorem isWeakHomotopyEquivalence_of_mapOfEq : c.IsWeakHomotopyEquivalence := by
  refine (hX.isWeakHomotopyEquivalence_iff
    (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical hc).2 ?_
  have h : ⇑(FundamentalGroup.mapOfEq c hc) =
      (Ψ.trans (classifyingSpaceFundamentalGroupMulEquiv G).symm) := by
    funext γ
    exact (MulEquiv.eq_symm_apply _).2 (hcΨ γ)
  rw [h]
  exact MulEquiv.bijective _

/-- *The homology of an aspherical space with local coefficients is group homology*: for a
path-connected space {lean}`X` aspherical at {lean}`x`, an identification
$`\Psi : \pi_1(X, x) \simeq_{*} G`, and a representation {lean}`A` of {lean}`G` over {lean}`k`, the
homology of {lean}`X` with coefficients in the local system of the representation $`A \circ \Psi` of
$`\pi_1(X, x)` is the group homology $`H_n(G, A)`. It is computed through a pointed map
$`c : X \to BG` inducing {lean}`Ψ`, a weak homotopy equivalence, as the composite of the
identification of the local system with the pullback along {lean}`c`, the map induced by {lean}`c`,
and {name}`classifyingSpaceTwistedHomologyIsoGroupHomology`. -/
def twistedHomologyIsoGroupHomology (n : ℕ) :
    twistedHomology (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) n ≅
      groupHomology A n :=
  have := (isWeakHomotopyEquivalence_of_mapOfEq hX Ψ hc hcΨ).isIso_twistedHomologyMap
    (classifyingSpaceLocalSystem k A) n
  twistedHomologyCoefficientIso
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A) n ≪≫
    asIso (twistedHomologyMap (TopCat.ofHom c) (classifyingSpaceLocalSystem k A) n) ≪≫
    classifyingSpaceTwistedHomologyIsoGroupHomology k A n

/-- The isomorphism {name}`twistedHomologyIsoGroupHomology` is the change of coefficients along
{name}`ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`, followed by the map induced by
{lean}`c` and {name}`classifyingSpaceTwistedHomologyIsoGroupHomology`. -/
theorem twistedHomologyIsoGroupHomology_hom (n : ℕ) :
    (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A n).hom =
      twistedHomologyCoefficientMap
          (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom n ≫
        twistedHomologyMap (TopCat.ofHom c) (classifyingSpaceLocalSystem k A) n ≫
        (classifyingSpaceTwistedHomologyIsoGroupHomology k A n).hom := by
  rw [twistedHomologyIsoGroupHomology, Iso.trans_hom, Iso.trans_hom, asIso_hom,
    twistedHomologyCoefficientIso_hom]

section Naturality

variable {A} {A' : Rep.{u} k G}

/-- *The homology isomorphism is natural in the representation*: for a morphism of representations
$`f : A \longrightarrow A'`, the isomorphisms $`H_n(X; L_A) \cong H_n(G, A)` and
$`H_n(X; L_{A'}) \cong H_n(G, A')` of {name}`twistedHomologyIsoGroupHomology` carry the map induced
by the morphism of local systems $`L_A \longrightarrow L_{A'}` which is {lean}`f` on every fibre to
Mathlib's {lean}`groupHomology.map (MonoidHom.id G) f`. -/
@[reassoc]
theorem twistedHomologyIsoGroupHomology_hom_naturality (f : A ⟶ A') (n : ℕ) :
    twistedHomologyCoefficientMap
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n ≫
        (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A' n).hom =
      (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A n).hom ≫
        groupHomology.map (MonoidHom.id G) f n := by
  rw [twistedHomologyIsoGroupHomology_hom, twistedHomologyIsoGroupHomology_hom,
    ← twistedHomologyCoefficientMap_comp_assoc,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality,
    twistedHomologyCoefficientMap_comp_assoc, Category.assoc, Category.assoc,
    ← classifyingSpaceTwistedHomologyIsoGroupHomology_hom_naturality]
  -- The map induced by `c` commutes with the morphism of local systems on `BG`.
  exact congrArg (twistedHomologyCoefficientMap _ n ≫ ·)
    ((reassoc_of% (twistedHomologyMap_naturality (TopCat.ofHom c)
      (classifyingSpaceLocalSystemMap f) n)) _).symm

/-- The inverse isomorphisms {name}`twistedHomologyIsoGroupHomology` carry Mathlib's
{lean}`groupHomology.map (MonoidHom.id G) f` to the map induced by the morphism of local systems
$`L_A \longrightarrow L_{A'}` which is {lean}`f` on every fibre. -/
@[reassoc]
theorem twistedHomologyIsoGroupHomology_inv_naturality (f : A ⟶ A') (n : ℕ) :
    groupHomology.map (MonoidHom.id G) f n ≫
        (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A' n).inv =
      (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ A n).inv ≫
        twistedHomologyCoefficientMap
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n := by
  rw [Iso.comp_inv_eq, Category.assoc, twistedHomologyIsoGroupHomology_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- *The homology isomorphism respects the connecting maps*: for a short exact sequence
$`0 \longrightarrow S_1 \longrightarrow S_2 \longrightarrow S_3 \longrightarrow 0` of
representations of {lean}`G`, the local systems $`L_{S_i}` form a short exact sequence, and the
isomorphisms $`H_n(X; L_{S_i}) \cong H_n(G, S_i)` of {name}`twistedHomologyIsoGroupHomology` carry
its connecting map $`H_n(X; L_{S_3}) \longrightarrow H_m(X; L_{S_1})`, $`m + 1 = n`, to Mathlib's
{name}`groupHomology.δ`. Together with {name}`twistedHomologyIsoGroupHomology_hom_naturality`, they
identify the long exact sequence of homology of {lean}`X` with local coefficients with that of group
homology. -/
@[reassoc]
theorem twistedHomologyδ_comp_twistedHomologyIsoGroupHomology_hom {S : ShortComplex (Rep.{u} k G)}
    (hS : S.ShortExact) (n m : ℕ) (h : m + 1 = n) :
    (shortExact_map_ofRepresentationFunctor (X := TopCat.of X) x
        ((Rep.shortExact_res Ψ.toMonoidHom).2 hS)).twistedHomologyδ n m h ≫
        (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ S.X₁ m).hom =
      (twistedHomologyIsoGroupHomology hX Ψ hc hcΨ S.X₃ n).hom ≫ groupHomology.δ hS n m h := by
  -- The identifications of the `L_{Sᵢ}` with pullbacks, followed by the maps induced by `c`,
  -- commute with the connecting maps of the sequences on `X` and on `BG`.
  have hδ := (shortExact_map_ofRepresentationFunctor (X := TopCat.of X) x
    ((Rep.shortExact_res Ψ.toMonoidHom).2 hS)).twistedHomologyδ_comp_twistedHomologyMap
      (TopCat.ofHom c) (shortExact_map_classifyingSpaceLocalSystemFunctor hS) _ _ _
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality Ψ hc hcΨ S.f)
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality Ψ hc hcΨ S.g) n m h
  rw [twistedHomologyIsoGroupHomology_hom, twistedHomologyIsoGroupHomology_hom]
  simp only [Category.assoc]
  exact ((reassoc_of% hδ) _).trans (congrArg (_ ≫ _ ≫ ·)
    (twistedHomologyδ_comp_classifyingSpaceTwistedHomologyIsoGroupHomology_hom hS n m h))

end Naturality

variable (N : Type u) [AddCommGroup N] [Module k N]

/-- *The cohomology of an aspherical space with local coefficients is group cohomology*: for a
path-connected space {lean}`X` aspherical at {lean}`x`, an identification
$`\Psi : \pi_1(X, x) \simeq_{*} G`, a representation {lean}`A` of {lean}`G` over {lean}`k` and a
{lean}`k`-module {lean}`N`, the cohomology of {lean}`X` with coefficients in the local system of the
representation $`A \circ \Psi` of $`\pi_1(X, x)` and values in {lean}`N` is the group cohomology
$`H^n(G, \operatorname{Hom}_k(A, N))`, with {lean}`G` acting trivially on {lean}`N`. It is computed
through a pointed map $`c : X \to BG` inducing {lean}`Ψ`, a weak homotopy equivalence, as the
composite of the identification of the local system with the pullback along {lean}`c`, the inverse
of the map induced by {lean}`c`, and {name}`classifyingSpaceTwistedCohomologyIsoGroupCohomology`. -/
def twistedCohomologyIsoGroupCohomology (n : ℕ) :
    (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedCohomology k
        (ModuleCat.of k N) n ≅
      groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n :=
  have := (isWeakHomotopyEquivalence_of_mapOfEq hX Ψ hc hcΨ).isIso_twistedCohomologyMap k
    (ModuleCat.of k N) (classifyingSpaceLocalSystem k A) n
  (twistedCohomologyCoefficientIso k (ModuleCat.of k N)
      (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A) n).symm ≪≫
    (asIso (twistedCohomologyMap k (ModuleCat.of k N) (TopCat.ofHom c)
      (classifyingSpaceLocalSystem k A) n)).symm ≪≫
    classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N n

/-- The inverse of {name}`twistedCohomologyIsoGroupCohomology` is the inverse of
{name}`classifyingSpaceTwistedCohomologyIsoGroupCohomology`, followed by the map induced by
{lean}`c` and the change of coefficients along
{name}`ofRepresentationIsoPullbackClassifyingSpaceLocalSystem`. -/
theorem twistedCohomologyIsoGroupCohomology_inv (n : ℕ) :
    (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).inv =
      (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N n).inv ≫
        twistedCohomologyMap k (ModuleCat.of k N) (TopCat.ofHom c)
          (classifyingSpaceLocalSystem k A) n ≫
        twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom n := by
  rw [twistedCohomologyIsoGroupCohomology, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
    Iso.symm_inv, asIso_hom, twistedCohomologyCoefficientIso_hom, Category.assoc]

section NaturalityLeft

variable {A} {A' : Rep.{u} k G}

/-- The inverse isomorphisms {name}`twistedCohomologyIsoGroupCohomology` carry Mathlib's map
{name}`groupCohomology.map` for {lean}`MonoidHom.id G` induced by precomposition with a morphism of
representations $`f : A \longrightarrow A'`,
$`\operatorname{Hom}_k(A', N) \longrightarrow \operatorname{Hom}_k(A, N)`, to the map induced on
twisted cohomology by the morphism of local systems $`L_A \longrightarrow L_{A'}` which is {lean}`f`
on every fibre. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_inv_naturality_left (f : A ⟶ A') (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) ((MonoidalClosed.pre f).app (Rep.trivial k G N)) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).inv =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A' N n).inv ≫
        twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n := by
  rw [twistedCohomologyIsoGroupCohomology_inv, twistedCohomologyIsoGroupCohomology_inv,
    classifyingSpaceTwistedCohomologyIsoGroupCohomology_inv_naturality_left_assoc,
    twistedCohomologyMap_naturality_assoc, Category.assoc, Category.assoc,
    ← twistedCohomologyCoefficientMap_comp, ← twistedCohomologyCoefficientMap_comp,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality]
  simp only [TopCat.hom_ofHom]

/-- *The cohomology isomorphism is natural in the representation*: for a morphism of representations
$`f : A \longrightarrow A'`, the isomorphisms
$`H^n(X; L_{A'}, N) \cong H^n(G, \operatorname{Hom}_k(A', N))` and
$`H^n(X; L_A, N) \cong H^n(G, \operatorname{Hom}_k(A, N))` of
{name}`twistedCohomologyIsoGroupCohomology` carry the map induced on twisted cohomology by the
morphism of local systems $`L_A \longrightarrow L_{A'}` which is {lean}`f` on every fibre to
Mathlib's map {name}`groupCohomology.map` for {lean}`MonoidHom.id G` induced by precomposition with
{lean}`f`, $`\operatorname{Hom}_k(A', N) \longrightarrow \operatorname{Hom}_k(A, N)`. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_hom_naturality_left (f : A ⟶ A') (n : ℕ) :
    twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (ofRepresentationMap (X := TopCat.of X) x (Rep.resMap Ψ.toMonoidHom f).hom) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).hom =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A' N n).hom ≫
        groupCohomology.map (MonoidHom.id G)
          ((MonoidalClosed.pre f).app (Rep.trivial k G N)) n := by
  -- Move both isomorphisms to the other side, turning the statement into the inverse form.
  -- `rw [← Iso.inv_comp_eq]` fails here: its motive is not type-correct, since
  -- `groupCohomology.map (MonoidHom.id G)` expects a morphism out of `Rep.res (MonoidHom.id G) _`.
  apply (Iso.inv_comp_eq _).1
  rw [← Category.assoc]
  apply (Iso.eq_comp_inv _).1
  exact (twistedCohomologyIsoGroupCohomology_inv_naturality_left hX Ψ hc hcΨ N f n).symm

end NaturalityLeft

variable {N} {N' : Type u} [AddCommGroup N'] [Module k N']

/-- The inverse isomorphisms {name}`twistedCohomologyIsoGroupCohomology` carry Mathlib's map
{name}`groupCohomology.map` for {lean}`MonoidHom.id G` induced by a {lean}`k`-linear map
{lean}`g : N →ₗ[k] N'` of values,
$`\operatorname{Hom}_k(A, N) \longrightarrow \operatorname{Hom}_k(A, N')`, to the map on twisted
cohomology given by postcomposing cochains with {lean}`g`. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_inv_naturality_right (g : N →ₗ[k] N') (n : ℕ) :
    groupCohomology.map (MonoidHom.id G)
          ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N' n).inv =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).inv ≫
        HomologicalComplex.homologyMap
          ((ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedChainComplex
            |>.linearYonedaObjMap k (ModuleCat.ofHom g)) n := by
  rw [twistedCohomologyIsoGroupCohomology_inv, twistedCohomologyIsoGroupCohomology_inv,
    classifyingSpaceTwistedCohomologyIsoGroupCohomology_inv_naturality_right_assoc, Category.assoc,
    Category.assoc]
  -- Postcomposing cochains with `g` commutes with precomposing them with any chain map, here the
  -- map induced by `c` and the change of coefficients along the identification of local systems.
  exact congrArg (_ ≫ ·)
    ((ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map_assoc
      k (twistedChainComplexMap (TopCat.ofHom c) (classifyingSpaceLocalSystem k A))
      (ModuleCat.ofHom g) n _).trans (congrArg (_ ≫ ·)
        (ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map k
          (twistedChainComplexCoefficientMap
            (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom)
          (ModuleCat.ofHom g) n)))

/-- *The cohomology isomorphism is natural in the module of values*: for a {lean}`k`-linear map
{lean}`g : N →ₗ[k] N'`, the isomorphisms $`H^n(X; L_A, N) \cong H^n(G, \operatorname{Hom}_k(A, N))`
and $`H^n(X; L_A, N') \cong H^n(G, \operatorname{Hom}_k(A, N'))` of
{name}`twistedCohomologyIsoGroupCohomology` carry the map on twisted cohomology given by
postcomposing cochains with {lean}`g` to Mathlib's map {name}`groupCohomology.map` for
{lean}`MonoidHom.id G` induced by the map
$`\operatorname{Hom}_k(A, N) \longrightarrow \operatorname{Hom}_k(A, N')` of internal homs. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_hom_naturality_right (g : N →ₗ[k] N') (n : ℕ) :
    HomologicalComplex.homologyMap
          ((ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedChainComplex
            |>.linearYonedaObjMap k (ModuleCat.ofHom g)) n ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N' n).hom =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A N n).hom ≫
        groupCohomology.map (MonoidHom.id G)
          ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom g))) n := by
  -- Move both isomorphisms to the other side, turning the statement into the inverse form.
  -- `rw [← Iso.inv_comp_eq]` fails here: its motive is not type-correct, since
  -- `groupCohomology.map (MonoidHom.id G)` expects a morphism out of `Rep.res (MonoidHom.id G) _`.
  apply (Iso.inv_comp_eq _).1
  rw [← Category.assoc]
  apply (Iso.eq_comp_inv _).1
  exact (twistedCohomologyIsoGroupCohomology_inv_naturality_right hX Ψ hc hcΨ A g n).symm

section Bockstein

variable [Module.Projective k A] {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact)

/-- The inverse isomorphisms {name}`twistedCohomologyIsoGroupCohomology` carry Mathlib's connecting
map {name}`groupCohomology.δ` of the short exact sequence
$`0 \longrightarrow \operatorname{Hom}_k(A, N_1) \longrightarrow \operatorname{Hom}_k(A, N_2) \longrightarrow \operatorname{Hom}_k(A, N_3) \longrightarrow 0`
to the Bockstein homomorphism $`H^n(X; L_A, N_3) \longrightarrow H^m(X; L_A, N_1)`, $`n + 1 = m`, of
a short exact sequence
$`0 \longrightarrow N_1 \longrightarrow N_2 \longrightarrow N_3 \longrightarrow 0` of
{lean}`k`-modules, when the module of {lean}`A` is projective over {lean}`k`. -/
@[reassoc]
theorem groupCohomology_δ_comp_twistedCohomologyIsoGroupCohomology_inv (n m : ℕ)
    (h : n + 1 = m := by lia) :
    groupCohomology.δ (Rep.shortExact_map_ihom A (Rep.shortExact_map_trivialFunctor hS)) n m h ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₁ m).inv =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₃ n).inv ≫
        twistedCohomologyBockstein.{u, u, u, u} k
          (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) hS n m h := by
  -- The inverse form of the compatibility on Milnor's model.
  have hBG : groupCohomology.δ (Rep.shortExact_map_ihom A (Rep.shortExact_map_trivialFunctor hS))
      n m h ≫ (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A S.X₁ m).inv =
      (classifyingSpaceTwistedCohomologyIsoGroupCohomology k A S.X₃ n).inv ≫
        twistedCohomologyBockstein.{u, u, u, u} k (classifyingSpaceLocalSystem k A) hS n m h := by
    rw [Iso.comp_inv_eq, Category.assoc,
      twistedCohomologyBockstein_comp_classifyingSpaceTwistedCohomologyIsoGroupCohomology_hom
        (A := A) hS n m h, Iso.inv_hom_id_assoc]
  -- Instance search does not find `projective_pullback_obj_obj` under the binder of the fibres of
  -- the pullback along `c` of a space bundled as `TopCat.of`, so it is supplied here.
  have : ∀ z, Projective (((pullback (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G))
      c).obj (classifyingSpaceLocalSystem k A)).obj z) :=
    fun z ↦ projective_pullback_obj_obj _ _ z
  -- The Bockstein homomorphisms commute with the map induced by `c` and with the change of
  -- coefficients along the identification of `L_A` with the pullback of the system on `BG`.
  rw [twistedCohomologyIsoGroupCohomology_inv, twistedCohomologyIsoGroupCohomology_inv,
    reassoc_of% hBG, twistedCohomologyBockstein_naturality_assoc k hS (TopCat.ofHom c) n m h,
    Category.assoc, Category.assoc]
  simp only [TopCat.hom_ofHom]
  rw [twistedCohomologyBockstein_naturality_coefficient k hS
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom n m h]

/-- *The cohomology isomorphism respects the Bockstein homomorphisms*: for a representation
{lean}`A` of {lean}`G` whose module is projective over {lean}`k` and a short exact sequence
$`0 \longrightarrow N_1 \longrightarrow N_2 \longrightarrow N_3 \longrightarrow 0` of
{lean}`k`-modules, the isomorphisms $`H^n(X; L_A, N_i) \cong H^n(G, \operatorname{Hom}_k(A, N_i))`
of {name}`twistedCohomologyIsoGroupCohomology` carry the Bockstein homomorphism
$`H^n(X; L_A, N_3) \longrightarrow H^m(X; L_A, N_1)`, $`n + 1 = m`, of twisted cohomology to
Mathlib's connecting map {name}`groupCohomology.δ` of the short exact sequence of representations
$`0 \longrightarrow \operatorname{Hom}_k(A, N_1) \longrightarrow \operatorname{Hom}_k(A, N_2) \longrightarrow \operatorname{Hom}_k(A, N_3) \longrightarrow 0`.
Together with {name}`twistedCohomologyIsoGroupCohomology_hom_naturality_right`, they identify the
long exact sequence of twisted cohomology in the module of values with that of group cohomology. -/
@[reassoc]
theorem twistedCohomologyBockstein_comp_twistedCohomologyIsoGroupCohomology_hom (n m : ℕ)
    (h : n + 1 = m := by lia) :
    twistedCohomologyBockstein.{u, u, u, u} k
        (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) hS n m h ≫
        (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₁ m).hom =
      (twistedCohomologyIsoGroupCohomology hX Ψ hc hcΨ A S.X₃ n).hom ≫
        groupCohomology.δ (Rep.shortExact_map_ihom A (Rep.shortExact_map_trivialFunctor hS))
          n m h := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact (groupCohomology_δ_comp_twistedCohomologyIsoGroupCohomology_inv hX Ψ hc hcΨ A hS n m h).symm

end Bockstein

end IsAspherical

/-- *The homology of a CW $`K(G, 1)` with local coefficients is group homology* (Hatcher, Section
3.H): for a path-connected Hausdorff CW complex {lean}`X` aspherical at {lean}`x`, an identification
$`\Psi : \pi_1(X, x) \simeq_{*} G` and a representation {lean}`A` of {lean}`G` over {lean}`k`, the
homology of {lean}`X` with coefficients in the local system of $`A \circ \Psi` is isomorphic to
$`H_n(G, A)`. See {name}`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology` for the isomorphism
computed through a chosen pointed map to the classifying space, which needs no CW structure. -/
theorem nonempty_twistedHomology_iso_groupHomology
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [PathConnectedSpace X] {x : X} (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G)
    (A : Rep k G) (n : ℕ) :
    Nonempty (groupHomology A n ≅
      twistedHomology (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)) n) := by
  obtain ⟨e, he, -, -, -, heΨ⟩ := hX.exists_basedHomotopyEquiv_classifyingSpace Ψ
  exact ⟨(hX.twistedHomologyIsoGroupHomology Ψ he heΨ A n).symm⟩

/-- *The cohomology of a CW $`K(G, 1)` with local coefficients is group cohomology* (Hatcher,
Section 3.H): for a path-connected Hausdorff CW complex {lean}`X` aspherical at {lean}`x`, an
identification $`\Psi : \pi_1(X, x) \simeq_{*} G`, a representation {lean}`A` of {lean}`G` over
{lean}`k` and a {lean}`k`-module {lean}`N`, the cohomology of {lean}`X` with coefficients in the
local system of $`A \circ \Psi` and values in {lean}`N` is isomorphic to
$`H^n(G, \operatorname{Hom}_k(A, N))`, with {lean}`G` acting trivially on {lean}`N`. See
{name}`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology` for the isomorphism computed
through a chosen pointed map to the classifying space, which needs no CW structure. -/
theorem nonempty_twistedCohomology_iso_groupCohomology
    (k : Type u) [CommRing k] (G : Type u) [Group G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [PathConnectedSpace X] {x : X} (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G)
    (A : Rep k G) (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ) :
    Nonempty (groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n ≅
      (ofRepresentation (X := TopCat.of X) x (A.ρ.comp Ψ.toMonoidHom)).twistedCohomology k
        (ModuleCat.of k N) n) := by
  obtain ⟨e, he, -, -, -, heΨ⟩ := hX.exists_basedHomotopyEquiv_classifyingSpace Ψ
  exact ⟨(hX.twistedCohomologyIsoGroupCohomology Ψ he heΨ A N n).symm⟩

end TauCeti
