/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The classifying space of a product of groups

For groups $`G` and $`H`, the two coordinate projections of $`G \times H` induce maps of Milnor
classifying spaces, which together form the comparison map

$`B(G \times H) \to BG \times BH`

({forward}`TauCeti.classifyingSpaceProdMap`). Both sides are Eilenberg--Mac Lane spaces of type
$`K(G \times H, 1)`, and under the identifications of their fundamental groups with $`G \times H`
the comparison map induces the identity
({forward}`TauCeti.classifyingSpaceFundamentalGroupMulEquiv_prodCongr_prodMulEquiv_mapOfEq`). So it
is a weak homotopy equivalence
({forward}`TauCeti.isWeakHomotopyEquivalence_classifyingSpaceProdMap`) and induces isomorphisms on
singular homology with coefficients in any commutative ring.

Over a commutative semisimple ring $`k`, for instance a field, the Künneth theorem then computes the
homology of $`B(G \times H)` from those of $`BG` and $`BH`
({forward}`TauCeti.classifyingSpaceProdSingularHomologyIso`):

$`H_n(B(G \times H); k) \cong \bigoplus_{p + q = n} H_p(BG; k) \otimes H_q(BH; k)`.

In particular, if $`BG` and $`BH` have the $`k`-homology of a point, so does $`B(G \times H)`
({forward}`TauCeti.subsingleton_classifyingSpace_prod_singularHomology`), and the same holds for the
group homology of $`G \times H` with trivial coefficients $`k`
({forward}`TauCeti.subsingleton_groupHomology_prod`). With $`k = \mathbb{F}_2` this is the step from
finitely many mod-two acyclic factors to their product in the proof that
$`K(A, 1) = B(\operatorname{Multiplicative}(A))` is mod-two acyclic for every
$`\mathbb{Z}[1/2]`-module $`A`: a finitely generated $`\mathbb{Z}[1/2]`-module is a finite product
of copies of $`\mathbb{Z}[1/2]` and of finite cyclic groups of odd order.

Over a hereditary commutative ring $`k`, for instance $`\mathbb{Z}`, the Künneth sequence of
$`BG \times BH` splits, so a natural number killing the positive-degree homology of $`BG` and of
$`BH` also kills that of $`B(G \times H)`
({forward}`TauCeti.nsmul_classifyingSpace_prod_singularHomology_eq_zero`), with no growth of the
bound.

## Main declarations

* {forward}`TauCeti.classifyingSpaceProdMap`: the comparison map $`B(G \times H) \to BG \times BH`.
* {forward}`TauCeti.isWeakHomotopyEquivalence_classifyingSpaceProdMap`: it is a weak homotopy
  equivalence.
* {forward}`TauCeti.isIso_singularHomologyMap_classifyingSpaceProdMap`: it induces isomorphisms on
  singular homology.
* {forward}`TauCeti.classifyingSpaceProdSingularHomologyIso`: the Künneth formula for
  $`B(G \times H)` over a commutative semisimple ring.
* {forward}`TauCeti.subsingleton_classifyingSpace_prod_singularHomology` and
  {forward}`TauCeti.subsingleton_groupHomology_prod`: products of acyclic groups are acyclic.
* {forward}`TauCeti.subsingleton_groupHomology_multiplicative_prod`: the same for products of
  abelian groups, written additively.
* {forward}`TauCeti.nsmul_classifyingSpace_prod_singularHomology_eq_zero`: over a hereditary ring, a
  number killing the positive-degree homology of $`BG` and $`BH` kills that of $`B(G \times H)`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.B, and
  Section 3.B, the Künneth formula.
* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258--294.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe u

namespace TauCeti

variable (G H : Type u) [Group G] [Group H]

/-- The comparison map $`B(G \times H) \to BG \times BH` of Milnor classifying spaces, whose
coordinates are the maps induced by the two coordinate projections of $`G \times H`. -/
def classifyingSpaceProdMap :
    C(classifyingSpace (G × H), classifyingSpace G × classifyingSpace H) :=
  (MonoidHom.fst G H).classifyingSpaceMap.prodMk (MonoidHom.snd G H).classifyingSpaceMap

@[simp]
theorem classifyingSpaceProdMap_apply (x : classifyingSpace (G × H)) :
    classifyingSpaceProdMap G H x =
      ((MonoidHom.fst G H).classifyingSpaceMap x, (MonoidHom.snd G H).classifyingSpaceMap x) :=
  (rfl)

/-- The comparison map preserves the chosen base points. -/
theorem classifyingSpaceProdMap_basepoint :
    classifyingSpaceProdMap G H (classifyingSpaceBasepoint (G × H)) =
      (classifyingSpaceBasepoint G, classifyingSpaceBasepoint H) := by
  simp

/-- *The comparison map induces the identity on fundamental groups.* Under the identifications
{name}`classifyingSpaceFundamentalGroupMulEquiv` of the fundamental groups of the classifying spaces
with the groups, and the identification {name}`FundamentalGroup.prodMulEquiv` of the fundamental
group of a product, the map induced by {lean}`classifyingSpaceProdMap G H` is the identity of
$`G \times H`. -/
theorem classifyingSpaceFundamentalGroupMulEquiv_prodCongr_prodMulEquiv_mapOfEq
    (γ : FundamentalGroup (classifyingSpace (G × H)) (classifyingSpaceBasepoint (G × H))) :
    ((classifyingSpaceFundamentalGroupMulEquiv G).prodCongr
        (classifyingSpaceFundamentalGroupMulEquiv H))
      (FundamentalGroup.prodMulEquiv _ _
        (FundamentalGroup.mapOfEq (classifyingSpaceProdMap G H)
          (classifyingSpaceProdMap_basepoint G H) γ)) =
      classifyingSpaceFundamentalGroupMulEquiv (G × H) γ := by
  -- Each coordinate of the comparison map is the map induced by a coordinate projection.
  have hfst : FundamentalGroup.map ContinuousMap.fst _
      (FundamentalGroup.mapOfEq (classifyingSpaceProdMap G H)
        (classifyingSpaceProdMap_basepoint G H) γ) =
      FundamentalGroup.mapOfEq (MonoidHom.fst G H).classifyingSpaceMap
        (MonoidHom.fst G H).classifyingSpaceMap_basepoint γ := by
    rw [← FundamentalGroup.mapOfEq_rfl, FundamentalGroup.mapOfEq_comp]
    exact FundamentalGroup.mapOfEq_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ γ
  have hsnd : FundamentalGroup.map ContinuousMap.snd _
      (FundamentalGroup.mapOfEq (classifyingSpaceProdMap G H)
        (classifyingSpaceProdMap_basepoint G H) γ) =
      FundamentalGroup.mapOfEq (MonoidHom.snd G H).classifyingSpaceMap
        (MonoidHom.snd G H).classifyingSpaceMap_basepoint γ := by
    rw [← FundamentalGroup.mapOfEq_rfl, FundamentalGroup.mapOfEq_comp]
    exact FundamentalGroup.mapOfEq_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ γ
  rw [FundamentalGroup.prodMulEquiv_apply, hfst, hsnd]
  exact Prod.ext ((MonoidHom.fst G H).classifyingSpaceFundamentalGroupMulEquiv_mapOfEq γ)
    ((MonoidHom.snd G H).classifyingSpaceFundamentalGroupMulEquiv_mapOfEq γ)

/-- *$`B(G \times H)` is weakly equivalent to $`BG \times BH`.* Both are aspherical, and the
comparison map induces the identity of $`G \times H` on fundamental groups. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceProdMap :
    (classifyingSpaceProdMap G H).IsWeakHomotopyEquivalence := by
  refine (IsAspherical.isWeakHomotopyEquivalence_iff
    (isEilenbergMacLaneSpaceOne_classifyingSpace (G × H)).isAspherical
    ((isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical.prod
      (isEilenbergMacLaneSpaceOne_classifyingSpace H).isAspherical)
    (classifyingSpaceProdMap_basepoint G H)).mpr ?_
  -- The induced map is the composite of the identifications of both sides with `G × H`.
  have h : ⇑(FundamentalGroup.mapOfEq (classifyingSpaceProdMap G H)
      (classifyingSpaceProdMap_basepoint G H)) =
      ((FundamentalGroup.prodMulEquiv _ _).trans
        ((classifyingSpaceFundamentalGroupMulEquiv G).prodCongr
          (classifyingSpaceFundamentalGroupMulEquiv H))).symm ∘
        classifyingSpaceFundamentalGroupMulEquiv (G × H) := by
    funext γ
    rw [Function.comp_apply, MulEquiv.eq_symm_apply, MulEquiv.trans_apply,
      classifyingSpaceFundamentalGroupMulEquiv_prodCongr_prodMulEquiv_mapOfEq]
  rw [h]
  exact (MulEquiv.bijective _).comp (MulEquiv.bijective _)

/-- The comparison map $`B(G \times H) \to BG \times BH` induces isomorphisms on singular homology
with coefficients in any commutative ring. -/
theorem isIso_singularHomologyMap_classifyingSpaceProdMap (k : Type u) [CommRing k] (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
      (TopCat.ofHom (classifyingSpaceProdMap G H) :
        TopCat.of (classifyingSpace (G × H)) ⟶
          TopCat.of (classifyingSpace G) ⊗ TopCat.of (classifyingSpace H))) :=
  (isWeakHomotopyEquivalence_classifyingSpaceProdMap G H).isIso_singularHomologyMap
    (ModuleCat.of k k) n

section Semisimple

variable (k : Type u) [CommRing k] [IsSemisimpleRing k]

/-- *The Künneth formula for the classifying space of a product.* Over a commutative semisimple ring
{lean}`k`, for instance a field,
$`H_n(B(G \times H); k) \cong \bigoplus_{p + q = n} H_p(BG; k) \otimes H_q(BH; k)`, through the
comparison map {lean}`classifyingSpaceProdMap G H` and the Künneth isomorphism. -/
def classifyingSpaceProdSingularHomologyIso (n : ℕ) :
    ((singularChains k).obj (TopCat.of (classifyingSpace (G × H)))).homology n ≅
      GradedObject.Monoidal.tensorObj
        (fun p ↦ ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology p)
        (fun q ↦ ((singularChains k).obj (TopCat.of (classifyingSpace H))).homology q) n :=
  -- `isIso_singularHomologyMap_classifyingSpaceProdMap` is a theorem rather than an instance,
  -- since its statement uses the monoidal product of `TopCat`, so it is supplied explicitly.
  @asIso _ _ _ _ _ (isIso_singularHomologyMap_classifyingSpaceProdMap G H k n) ≪≫
    (TopCat.singularHomologyKunnethUnitIso (TopCat.of (classifyingSpace G))
      (TopCat.of (classifyingSpace H)) n).symm

/-- The Künneth formula for $`B(G \times H)` is the map induced by the comparison map, followed by
the inverse of the Künneth isomorphism of $`BG \times BH`. -/
theorem classifyingSpaceProdSingularHomologyIso_hom (n : ℕ) :
    (classifyingSpaceProdSingularHomologyIso G H k n).hom =
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
          (TopCat.ofHom (classifyingSpaceProdMap G H) :
            TopCat.of (classifyingSpace (G × H)) ⟶
              TopCat.of (classifyingSpace G) ⊗ TopCat.of (classifyingSpace H)) ≫
        (TopCat.singularHomologyKunnethUnitIso (TopCat.of (classifyingSpace G))
          (TopCat.of (classifyingSpace H)) n).inv :=
  (rfl)

/-- *A product of acyclic groups has an acyclic classifying space.* Over a commutative semisimple
ring {lean}`k`, for instance a field, if $`BG` and $`BH` have the {lean}`k`-homology of a point,
then so does $`B(G \times H)`. -/
theorem subsingleton_classifyingSpace_prod_singularHomology
    (hG : ∀ n, Subsingleton
      (((singularChains k).obj (TopCat.of (classifyingSpace G))).homology (n + 1)))
    (hH : ∀ n, Subsingleton
      (((singularChains k).obj (TopCat.of (classifyingSpace H))).homology (n + 1)))
    (n : ℕ) :
    Subsingleton
      (((singularChains k).obj (TopCat.of (classifyingSpace (G × H)))).homology (n + 1)) := by
  refine ModuleCat.subsingleton_of_isZero (IsZero.of_iso ?_
    (@asIso _ _ _ _ _ (isIso_singularHomologyMap_classifyingSpaceProdMap G H k (n + 1))))
  exact TopCat.isZero_singularHomology_tensor _ _
    (fun p ↦ @ModuleCat.isZero_of_subsingleton _ _ _ (hG p))
    (fun q ↦ @ModuleCat.isZero_of_subsingleton _ _ _ (hH q)) n

/-- *A product of acyclic groups is acyclic.* Over a commutative semisimple ring {lean}`k`, for
instance a field, if the group homology of {lean}`G` and of {lean}`H` with trivial coefficients
{lean}`k` vanishes in every positive degree, then so does that of $`G \times H`. -/
theorem subsingleton_groupHomology_prod
    (hG : ∀ n, Subsingleton (groupHomology (Rep.trivial k G k) (n + 1)))
    (hH : ∀ n, Subsingleton (groupHomology (Rep.trivial k H k) (n + 1))) (n : ℕ) :
    Subsingleton (groupHomology (Rep.trivial k (G × H) k) (n + 1)) :=
  -- Transport along the identifications `Hₙ(BG; k) ≅ Hₙ(G, k)` of all three groups.
  have := subsingleton_classifyingSpace_prod_singularHomology G H k
    (fun n ↦ (classifyingSpaceSingularHomologyIsoGroupHomology k G (n + 1)).toLinearEquiv
      |>.toEquiv.subsingleton_congr.2 (hG n))
    (fun n ↦ (classifyingSpaceSingularHomologyIsoGroupHomology k H (n + 1)).toLinearEquiv
      |>.toEquiv.subsingleton_congr.2 (hH n))
    n
  (classifyingSpaceSingularHomologyIsoGroupHomology k (G × H) (n + 1)).symm.toLinearEquiv
    |>.toEquiv.subsingleton

/-- The additive form of {name}`TauCeti.subsingleton_groupHomology_prod`: over a commutative
semisimple ring {lean}`k`, a product of abelian groups that are acyclic with trivial coefficients
{lean}`k` is acyclic. -/
theorem subsingleton_groupHomology_multiplicative_prod {M N : Type u} [AddCommGroup M]
    [AddCommGroup N]
    (hM : ∀ n, Subsingleton (groupHomology (Rep.trivial k (Multiplicative M) k) (n + 1)))
    (hN : ∀ n, Subsingleton (groupHomology (Rep.trivial k (Multiplicative N) k) (n + 1)))
    (n : ℕ) : Subsingleton (groupHomology (Rep.trivial k (Multiplicative (M × N)) k) (n + 1)) :=
  have := subsingleton_groupHomology_prod (Multiplicative M) (Multiplicative N) k hM hN n
  (MulEquiv.prodMultiplicative M N).subsingleton_groupHomology

end Semisimple

section Hereditary

variable (k : Type u) [CommRing k] [∀ V : ModuleCat.{u} k, HasProjectiveDimensionLE V 1]

/-- *A number killing the homology of two groups kills that of their product.* Over a hereditary
commutative ring {lean}`k`, for instance $`\mathbb{Z}`, if a natural number {lean}`e` kills the
positive-degree homology of $`BG` and of $`BH`, then it kills that of $`B(G \times H)`. -/
theorem nsmul_classifyingSpace_prod_singularHomology_eq_zero {e : ℕ}
    (hG : ∀ n (x : ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology (n + 1)),
      e • x = 0)
    (hH : ∀ n (x : ((singularChains k).obj (TopCat.of (classifyingSpace H))).homology (n + 1)),
      e • x = 0)
    (n : ℕ)
    (x : ((singularChains k).obj (TopCat.of (classifyingSpace (G × H)))).homology (n + 1)) :
    e • x = 0 := by
  -- Transport along the comparison map `B(G × H) ⟶ BG × BH`, a homology isomorphism. The
  -- Künneth statement is phrased with the tensor unit `𝟙_ (ModuleCat k)` and the monoidal product
  -- of `TopCat`, which are by definition `ModuleCat.of k k` and the product space.
  let f := @asIso _ _ _ _ _ (isIso_singularHomologyMap_classifyingSpaceProdMap G H k (n + 1))
  have key : ∀ y : ((singularHomologyFunctor (ModuleCat.{u} k) (n + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.of (classifyingSpace (G × H))), e • y = 0 := fun y ↦ by
    have h : e • f.hom y = 0 := TopCat.nsmul_singularHomology_tensor_eq_zero k
      (TopCat.of (classifyingSpace G)) (TopCat.of (classifyingSpace H)) hG hH n (f.hom y)
    rw [← Iso.hom_inv_id_apply f y, ← map_nsmul, h, map_zero]
  -- the homology of `singularChains k` is by definition the singular homology functor at `k`
  exact key x

end Hereditary

end TauCeti
