/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomology of a CW $`K(G, 1)` with trivial coefficients

Let $`X` be an aspherical Hausdorff CW complex, based at an arbitrary point $`x`, with fundamental
group identified with $`G` by $`\Psi : \pi_1(X, x) \simeq_{*} G`. This file defines the comparison
$`H^n(X; M) \cong H^n(G, M)` of the singular cohomology of $`X` with coefficients in a $`k`-module
$`M` with Mathlib's group cohomology of the trivial representation $`M`, for every commutative ring
$`k` and every degree $`n` ({forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology`).
Its inverse is {name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology` inverted,
followed by the pullback along the pointed comparison
{name}`TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv` with Milnor's classifying space.

Some isomorphism of this kind follows from the homotopy invariance of singular cohomology alone,
since $`X` is homotopy equivalent to $`\operatorname{classifyingSpace}(G)`. The point of this file
is that the comparison is a definite function of $`(X, x, \Psi)`, with the expected functoriality:
the cohomology of a $`K(G, 1)` with coefficients in $`M` is the cohomology of $`G` with coefficients
in $`M` (Hatcher, Section 3.H, Example 3H.1; Brown, Chapter III, Section 1).

* It is computed by any pointed map $`X \to \operatorname{classifyingSpace}(G)` inducing $`\Psi`,
  since such maps are homotopic relative to the base point
  ({forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology_inv_eq`).
* On Milnor's model with its own identification of the fundamental group it is the isomorphism
  {name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology` on the nose
  ({forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology_classifyingSpace`).
* It is natural along pointed maps compatible with a homomorphism of groups
  ({forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology_hom_naturality`).
* It is natural in the coefficients
  ({forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology_hom_naturality_coefficients`),
  and it carries the Bockstein homomorphism of a short exact sequence of coefficients to Mathlib's
  connecting map {name}`groupCohomology.δ`
  ({forward (full := TauCeti.IsAspherical.singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom)}`singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom`,
  in the namespace {name}`TauCeti.IsAspherical`), so it identifies the coefficient long exact
  sequences.
* Changing $`\Psi` by an isomorphism $`\alpha` of groups changes it by the map
  {name}`groupCohomology.map` along $`\alpha^{-1}`
  ({forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology_trans_hom`). So it depends on
  $`\Psi`, and not only on $`X`, whenever an automorphism of $`G` acts nontrivially on $`H^n(G, M)`.

This is the cohomological counterpart of
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.Homology")}`TauCeti.IsAspherical.singularHomologyIsoGroupHomology`.

## Main definitions and results

* {forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology`: $`H^n(X; M) \cong H^n(G, M)`
  for an aspherical Hausdorff CW complex $`X` with $`\pi_1(X, x)` identified with $`G`.
* {forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology_hom_naturality`: its
  naturality in $`(X, \Psi)`.
* {forward (full := TauCeti.IsAspherical.singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom)}`singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom`,
  in the namespace {name}`TauCeti.IsAspherical`: its compatibility with the Bockstein homomorphisms.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.B and Section 3.H.
* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Section 1.
-/

public section

open CategoryTheory FundamentalGroup

universe u

namespace TauCeti.IsAspherical

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {x : X} (hX : IsAspherical X x)
  (Ψ : FundamentalGroup X x ≃* G) (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M]
  [Module k M] (n : ℕ)

/-- *The cohomology of a CW $`K(G, 1)` is the group cohomology of {lean}`G`.* For an aspherical
Hausdorff CW complex {lean}`X` whose fundamental group at {lean}`x` is identified with {lean}`G` by
{lean}`Ψ`, the singular cohomology $`H^n(X; M)` with coefficients in a {lean}`k`-module {lean}`M` is
Mathlib's group cohomology $`H^n(G, M)` of the trivial representation {lean}`M`: the inverse of the
map induced by the pointed comparison {name}`TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`,
followed by {name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`. It depends only on
$`(X, x, \Psi)` ({forward}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology_inv_eq`). -/
noncomputable def singularCohomologyIsoGroupCohomology :
    (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n ≅
      groupCohomology (Rep.trivial k G M) n :=
  ((hX.classifyingSpaceHomotopyEquiv Ψ).singularCohomologyIso (ModuleCat.of k k) k
      (ModuleCat.of k M) n).symm ≪≫ classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n

/-- *The comparison is computed by any pointed map inducing {lean}`Ψ`.* If
{lean}`c : X → classifyingSpace G` sends {lean}`x` to the base point and induces {lean}`Ψ` on
fundamental groups, then the inverse of
{name}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology` is the inverse of
{name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology` followed by the pullback along
{lean}`c`. -/
theorem singularCohomologyIsoGroupCohomology_inv_eq {c : C(X, classifyingSpace G)}
    (hc : c x = classifyingSpaceBasepoint G)
    (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c hc a) = Ψ a) :
    (hX.singularCohomologyIsoGroupCohomology Ψ k M n).inv =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).inv ≫
        TopCat.singularCohomologyMap (TopCat.ofHom c) n := by
  rw [singularCohomologyIsoGroupCohomology, Iso.trans_inv, Iso.symm_inv,
    ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom]
  exact congrArg _ (TopCat.Homotopy.congr_singularCohomologyMap
    (hX.homotopicRel_classifyingSpaceHomotopyEquiv Ψ hc hcΨ).homotopic.some _ k _ n)

/-- The pullback along a pointed map {lean}`c : X → classifyingSpace G` inducing {lean}`Ψ`, followed
by the comparison {name}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology`, is
{name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`. -/
@[reassoc]
theorem singularCohomologyMap_comp_singularCohomologyIsoGroupCohomology_hom
    {c : C(X, classifyingSpace G)} (hc : c x = classifyingSpaceBasepoint G)
    (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c hc a) = Ψ a) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
        (TopCat.ofHom c) n ≫ (hX.singularCohomologyIsoGroupCohomology Ψ k M n).hom =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).hom := by
  rw [← Iso.eq_comp_inv, hX.singularCohomologyIsoGroupCohomology_inv_eq Ψ k M n hc hcΨ,
    Iso.hom_inv_id_assoc]

/-- *On Milnor's model the comparison is the pinned isomorphism.* For
$`X = \operatorname{classifyingSpace}(G)`, based at its base point, with the identification
{lean}`classifyingSpaceFundamentalGroupMulEquiv G`,
{name}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology` is
{name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`. -/
@[simp]
theorem singularCohomologyIsoGroupCohomology_classifyingSpace
    (h : IsAspherical (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    h.singularCohomologyIsoGroupCohomology (classifyingSpaceFundamentalGroupMulEquiv G) k M n =
      classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n := by
  ext1
  rw [← h.singularCohomologyMap_comp_singularCohomologyIsoGroupCohomology_hom _ k M n
    (c := .id _) (ContinuousMap.id_apply _) fun a ↦ by rw [mapOfEq_id], TopCat.ofHom_id,
    TopCat.singularCohomologyMap_id, Category.id_comp]

/-- *Naturality of the inverse comparison.* Let {lean}`X` and {lean}`Y` be aspherical Hausdorff CW
complexes with fundamental groups identified with {lean}`G` and {lean}`H` by {lean}`Ψ` and
{lean}`Ψ'`, $`f : X \to Y` a pointed map and {lean}`φ : G →* H` a homomorphism with
$`\Psi' \circ \pi_1(f) = \varphi \circ \Psi`. Then the inverse comparisons
{name}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology` carry the change-of-group map
{name}`groupCohomology.map` along {lean}`φ`, with the identity on the trivial coefficients
{lean}`M`, to the pullback along {lean}`f` on singular cohomology. -/
@[reassoc]
theorem singularCohomologyIsoGroupCohomology_inv_naturality {H : Type u} [Group H] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)] {y : Y}
    (hY : IsAspherical Y y) (Ψ' : FundamentalGroup Y y ≃* H) {f : C(X, Y)} (hf : f x = y)
    {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a)) :
    (hY.singularCohomologyIsoGroupCohomology Ψ' k M n).inv ≫
        TopCat.singularCohomologyMap (TopCat.ofHom f) n =
      groupCohomology.map φ (A := Rep.trivial k H M) (B := Rep.trivial k G M)
          (𝟙 (Rep.trivial k G M)) n ≫ (hX.singularCohomologyIsoGroupCohomology Ψ k M n).inv := by
  -- Both `cY ∘ f` and `Bφ ∘ cX` are pointed maps `X → BH` inducing `φ ∘ Ψ`, so pulling back along
  -- `cY` and then `f` is pulling back along `Bφ` and then `cX`, and the naturality of the
  -- comparison for Milnor's model moves `Bφ` across it.
  have hhomotopic :=
    (hX.homotopicRel_classifyingSpaceMap_comp_classifyingSpaceHomotopyEquiv Ψ hY Ψ' hf hφ).homotopic
  set cX := (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
  set cY := (hY.classifyingSpaceHomotopyEquiv Ψ').toFun
  have hcX := hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ
  have hcY := hY.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ'
  have hpull : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom cY) n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom f) n =
        TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) n ≫
          TopCat.singularCohomologyMap (TopCat.ofHom cX) n := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
    exact TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f ≫ TopCat.ofHom cY)
      (g := TopCat.ofHom cX ≫ TopCat.ofHom φ.classifyingSpaceMap) hhomotopic.symm.some _ k _ n
  rw [hY.singularCohomologyIsoGroupCohomology_inv_eq Ψ' k M n hcY
      (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hY Ψ'),
    hX.singularCohomologyIsoGroupCohomology_inv_eq Ψ k M n hcX
      (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ),
    Category.assoc, hpull,
    φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_inv_naturality_assoc]

/-- *Naturality of the comparison.* Let {lean}`X` and {lean}`Y` be aspherical Hausdorff CW complexes
with fundamental groups identified with {lean}`G` and {lean}`H` by {lean}`Ψ` and {lean}`Ψ'`,
$`f : X \to Y` a pointed map and {lean}`φ : G →* H` a homomorphism with
$`\Psi' \circ \pi_1(f) = \varphi \circ \Psi`. Then the comparisons
{name}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology` carry the pullback along {lean}`f`
on singular cohomology to the change-of-group map {name}`groupCohomology.map` along {lean}`φ`, with
the identity on the trivial coefficients {lean}`M`. -/
@[reassoc]
theorem singularCohomologyIsoGroupCohomology_hom_naturality {H : Type u} [Group H] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)] {y : Y}
    (hY : IsAspherical Y y) (Ψ' : FundamentalGroup Y y ≃* H) {f : C(X, Y)} (hf : f x = y)
    {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) n ≫
        (hX.singularCohomologyIsoGroupCohomology Ψ k M n).hom =
      (hY.singularCohomologyIsoGroupCohomology Ψ' k M n).hom ≫
        groupCohomology.map φ (A := Rep.trivial k H M) (B := Rep.trivial k G M)
          (𝟙 (Rep.trivial k G M)) n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    hX.singularCohomologyIsoGroupCohomology_inv_naturality Ψ k M n hY Ψ' hf hφ]

/-- *Changing the identification of the fundamental group.* Composing {lean}`Ψ` with an isomorphism
of groups {lean}`α : G ≃* H` composes the comparison
{name}`TauCeti.IsAspherical.singularCohomologyIsoGroupCohomology` with the change-of-group map
{name}`groupCohomology.map` along $`\alpha^{-1}`. -/
theorem singularCohomologyIsoGroupCohomology_trans_hom {H : Type u} [Group H] (α : G ≃* H) :
    (hX.singularCohomologyIsoGroupCohomology (Ψ.trans α) k M n).hom =
      (hX.singularCohomologyIsoGroupCohomology Ψ k M n).hom ≫
        groupCohomology.map α.symm.toMonoidHom (A := Rep.trivial k G M)
          (B := Rep.trivial k H M) (𝟙 (Rep.trivial k H M)) n := by
  rw [← hX.singularCohomologyIsoGroupCohomology_hom_naturality (Ψ.trans α) k M n hX Ψ
    (ContinuousMap.id_apply x) fun a ↦ by
      rw [mapOfEq_id, MulEquiv.trans_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply],
    TopCat.ofHom_id, TopCat.singularCohomologyMap_id, Category.id_comp]

variable {M} {N : Type u} [AddCommGroup N] [Module k N]

/-- *The comparison is natural in the coefficients*: for a {lean}`k`-linear map
{lean}`f : M →ₗ[k] N`, it carries the map on singular cohomology induced by postcomposing cochains
with {lean}`f` to Mathlib's map {name}`groupCohomology.map` along {lean}`MonoidHom.id G` induced by
{lean}`f` on trivial representations. -/
@[reassoc]
theorem singularCohomologyIsoGroupCohomology_hom_naturality_coefficients (f : M →ₗ[k] N) :
    (TopCat.of X).singularCohomologyValueMap k (ModuleCat.ofHom f) n ≫
        (hX.singularCohomologyIsoGroupCohomology Ψ k N n).hom =
      (hX.singularCohomologyIsoGroupCohomology Ψ k M n).hom ≫
        groupCohomology.map (MonoidHom.id G) ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f))
          n := by
  set c := (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
  have hc := hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ
  have hcΨ := classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ
  -- Pulling back along `c` commutes with the change of coefficients, and on Milnor's model the
  -- comparison is natural in the coefficients.
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    hX.singularCohomologyIsoGroupCohomology_inv_eq Ψ k M n hc hcΨ,
    hX.singularCohomologyIsoGroupCohomology_inv_eq Ψ k N n hc hcΨ, Category.assoc,
    TopCat.singularCohomologyValueMap_naturality,
    classifyingSpaceSingularCohomologyIsoGroupCohomology_inv_naturality_assoc]

/-- *The comparison respects the coefficient long exact sequences*: for a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of
{lean}`k`-modules, it carries the Bockstein homomorphism $`H^n(X; M_3) \longrightarrow H^m(X; M_1)`,
$`n + 1 = m`, of singular cohomology to Mathlib's connecting map
{name}`groupCohomology.δ`, $`H^n(G, M_3) \longrightarrow H^m(G, M_1)`, of the short exact
sequence of trivial representations.
-/
@[reassoc]
theorem singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom
    {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact) (m : ℕ) (h : n + 1 = m := by lia) :
    (TopCat.of X).singularCohomologyBockstein (ModuleCat.of k k) k hS n m h ≫
        (hX.singularCohomologyIsoGroupCohomology Ψ k S.X₁ m).hom =
      (hX.singularCohomologyIsoGroupCohomology Ψ k S.X₃ n).hom ≫
        groupCohomology.δ (Rep.shortExact_map_trivialFunctor hS) n m h := by
  set c := (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
  have hc := hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ
  have hcΨ := classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ
  -- The Bockstein commutes with the pullback along `c`, and on Milnor's model the comparison
  -- carries it to `groupCohomology.δ`.
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    hX.singularCohomologyIsoGroupCohomology_inv_eq Ψ k S.X₁ m hc hcΨ,
    hX.singularCohomologyIsoGroupCohomology_inv_eq Ψ k S.X₃ n hc hcΨ, Category.assoc,
    ← TopCat.singularCohomologyBockstein_naturality (ModuleCat.of k k) k hS (TopCat.ofHom c) n m h,
    classifyingSpaceSingularCohomologyIsoGroupCohomology_inv_comp_singularCohomologyBockstein_assoc
      k G hS n m h]

end TauCeti.IsAspherical
