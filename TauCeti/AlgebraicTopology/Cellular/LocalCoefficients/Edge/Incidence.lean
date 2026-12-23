/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Boundary
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Chains
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Coproduct
public import TauCeti.AlgebraicTopology.Singular.Twisted.DiskSphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular differential of a $`1`-cell with local coefficients

Let $`C \subseteq X` be a relative CW complex with skeleta $`X^n` and let $`L` be a local
coefficient system on $`C`. For a $`1`-cell $`j`, the characteristic map
$`(D^1, S^0) \longrightarrow (X^1, X^0)` of $`j` ({name}`TauCeti.characteristicCellPairMap`) carries
$`H_1(D^1, S^0; \chi_j^* L) \cong L(\chi_j(0))` into the cellular chain group $`H_1(X^1, X^0; L)`.
The cellular differential $`H_1(X^1, X^0; L) \longrightarrow H_0(X^0, X^{-1}; L)`
({name}`TauCeti.twistedCellularDifferential`) sends the image of a coefficient $`a` over the centre
of $`j` to the class of $`a` transported along the cell to the endpoint $`\chi_j(-e_0)`, minus the
class of $`a` transported to the endpoint $`\chi_j(e_0)`, where the class in $`H_0(X^0, X^{-1}; L)`
of a coefficient over a point of the $`0`-skeleton is {forward}`TauCeti.twistedZeroCellChain`
({forward}`TauCeti.twistedHomologyMap_characteristicCellPairMap_comp_twistedCellularDifferential_zero`).
The endpoints are the values of the attaching map of $`j`
({name}`TauCeti.characteristicCellPairMap_snd`).

This is the local-coefficient form of
{name (scope := "TauCeti.AlgebraicTopology.Cellular.EdgeIncidence")}`TauCeti.cellularIncidence_zero`:
with constant coefficients the transports are identities and the cellular boundary of a $`1`-cell is
the difference of its two endpoints. With coefficients in the local system of fibre homology of a
fibration over a CW complex, it describes the differential into the column $`p = 0` of the cellular
chain complex whose homology is $`H_p(B; H_q(F))`.

## Main definitions

* {forward}`TauCeti.twistedZeroCellChain` applied to $`C`, $`L` and $`y`: the class in
  $`H_0(X^0, X^{-1}; L)` of a coefficient over a point $`y` of the $`0`-skeleton.

## Main results

* {forward}`TauCeti.twistedZeroCellChain_eq_zero`: over a point of $`X^{-1}` this class vanishes.
* {forward}`TauCeti.ι_twistedCellularChainGroupIso_zero_inv`: over the centre of a $`0`-cell this
  class is the summand of the cell in the decomposition
  {name}`TauCeti.twistedCellularChainGroupIso`.
* {forward}`TauCeti.ιTwistedHomology₀_skeletonPair_subspaceSystem_comp_twistedHomologyπ`: the class
  of a coefficient over a point of the $`0`-skeleton, read with coefficients restricted from the
  $`1`-skeleton, is this class.
* {forward}`TauCeti.twistedHomologyMap_characteristicCellPairMap_comp_twistedCellularDifferential_zero`:
  the cellular differential of a $`1`-cell with local coefficients.
* {forward}`TauCeti.map_characteristicCellMapIn_eq_cellPathIn`: the characteristic map of a
  $`1`-cell into $`C` carries every path class in $`D^1` from $`-e_0` to $`e_0` to the class of the
  path {name}`TauCeti.cellPathIn` of the cell, along which the transports are taken.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, the cellular boundary formula in degree one, and
  Section 3.H.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace TauCeti

variable {R : Type u} [Ring R]

section Cellular

open Topology.RelCWComplex LocalCoefficientSystem

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-- *The class of a coefficient over a point {lean}`y` of the $`0`-skeleton* in the cellular chain
group $`H_0(X^0, X^{-1}; L)`: its class in $`H_0(X^0; L)`, projected to the relative homology. -/
def twistedZeroCellChain (y : skeletonObj C 1) :
    L.obj (FundamentalGroupoid.mk
        (⟨y, (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y.property⟩ : C)) ⟶
      twistedCellularChainGroup C L 0 :=
  ιTwistedHomology₀ (skeletonSystem C L 1) y ≫
    (skeletonPair C 0).twistedHomologyπ (skeletonSystem C L (0 + 1)) 0

lemma twistedZeroCellChain_def (y : skeletonObj C 1) :
    twistedZeroCellChain C L y =
      ιTwistedHomology₀ (skeletonSystem C L 1) y ≫
        (skeletonPair C 0).twistedHomologyπ (skeletonSystem C L (0 + 1)) 0 :=
  (rfl)

/-- The class of a coefficient depends only on the point: identifying the fibres over two equal
points does not change its class in $`H_0(X^0, X^{-1}; L)`. -/
@[reassoc]
lemma eqToHom_comp_twistedZeroCellChain {y y' : skeletonObj C 1} (h : y = y') :
    eqToHom (congrArg (fun z : skeletonObj C 1 ↦ L.obj (FundamentalGroupoid.mk
        (⟨z, (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex z.property⟩ : C))) h) ≫
        twistedZeroCellChain C L y' =
      twistedZeroCellChain C L y := by
  subst h
  exact Category.id_comp _

/-- *A coefficient over a point of $`X^{-1}` has class zero* in $`H_0(X^0, X^{-1}; L)`. -/
lemma twistedZeroCellChain_eq_zero (y : skeletonObj C 1)
    (hy : (y : X) ∈ (skeletonLT C (0 : ℕ∞) : Set X)) :
    twistedZeroCellChain C L y = 0 := by
  let y' : (skeletonPair C 0).snd := ⟨y, hy⟩
  have h := ιTwistedHomology₀_homologyMap (skeletonSystem C L (0 + 1)) (skeletonPair C 0).map y'
  rw [twistedZeroCellChain_def]
  -- `skeletonSystem C L 1` and `skeletonSystem C L (0 + 1)` agree only up to unfolding, so the
  -- goal is not type-correct at instance transparency and `rw` cannot reassociate; the composites
  -- are matched by unification.
  refine ((congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((skeletonPair C 0).twistedHomologyMap_comp_twistedHomologyπ _ 0)))).trans ?_
  exact comp_zero

/-- The class of a coefficient over the centre of $`D^0`, carried to $`H_0(X^0, X^{-1}; L)` by the
maps of pairs whose composite is the characteristic map of the $`0`-cell {lean}`k`, is the class of
the coefficient over the image of the centre. -/
private lemma ιTwistedHomology₀_comp_twistedHomologyπ_comp_twistedHomologyMap (k : cell C 0) :
    ιTwistedHomology₀ _ (diskCenter 0) ≫
        (diskBoundaryPair.{w} 0).twistedHomologyπ
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst
            (TopPair.sigmaι (fun _ : cell C 0 ↦ diskBoundaryPair.{w} 0) k)).hom).obj
            ((LocalCoefficientSystem.pullback
              (TopPair.Hom.fst (sigmaDiskBoundaryPairIso (cell C 0) 0).hom).hom).obj
              ((LocalCoefficientSystem.pullback
                (TopPair.Hom.fst (characteristicPairMap C 0)).hom).obj
                (skeletonSystem C L (0 + 1))))) 0 ≫
        TopPair.twistedHomologyMap (TopPair.sigmaι (fun _ ↦ diskBoundaryPair.{w} 0) k) _ 0 ≫
        TopPair.twistedHomologyMap (sigmaDiskBoundaryPairIso (cell C 0) 0).hom _ 0 ≫
        TopPair.twistedHomologyMap (characteristicPairMap C 0) (skeletonSystem C L (0 + 1)) 0 =
      ιTwistedHomology₀ (skeletonSystem C L 1)
          (TopPair.Hom.fst (characteristicPairMap C 0) (TopPair.Hom.fst
            (sigmaDiskBoundaryPairIso (cell C 0) 0).hom (TopPair.Hom.fst
              (TopPair.sigmaι (fun _ : cell C 0 ↦ diskBoundaryPair.{w} 0) k) (diskCenter 0)))) ≫
        (skeletonPair C 0).twistedHomologyπ (skeletonSystem C L (0 + 1)) 0 := by
  -- The pulled-back systems are typed on the ambient spaces of the pairs only up to unfolding, so
  -- the goal is not type-correct at instance transparency and the naturality squares are applied
  -- by `erw`.
  erw [← TopPair.twistedHomologyπ_naturality_assoc,
    ← TopPair.twistedHomologyπ_naturality_assoc, ← TopPair.twistedHomologyπ_naturality]
  erw [ιTwistedHomology₀_homologyMap_assoc,
    ιTwistedHomology₀_homologyMap_assoc,
    ιTwistedHomology₀_homologyMap_assoc]
  rfl

/-- *The cellular chains in degree zero, on the summand of a $`0`-cell.* On the summand of a
$`0`-cell {lean}`k`, the inverse of {name}`TauCeti.twistedCellularChainGroupIso` is the class
{name}`TauCeti.twistedZeroCellChain` of a coefficient over the centre of {lean}`k`. -/
@[reassoc]
lemma ι_twistedCellularChainGroupIso_zero_inv (k : cell C 0) :
    Sigma.ι (fun j : cell C 0 ↦ L.obj (FundamentalGroupoid.mk
        ⟨map 0 j 0, openCell_subset_complex 0 j (map_zero_mem_openCell 0 j)⟩)) k ≫
        (twistedCellularChainGroupIso C L 0).inv =
      twistedZeroCellChain C L (zeroCellCenter C k) := by
  rw [ι_twistedCellularChainGroupIso_inv, twistedHomologyDiskBoundaryPairIso_zero_inv,
    twistedZeroCellChain_def]
  -- The fibre transport of `TauCeti.ι_twistedCellularChainGroupIso_inv` is typed through
  -- `openCell_subset_complex`, which blocks rewriting; the composites are matched by unification.
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (ιTwistedHomology₀_comp_twistedHomologyπ_comp_twistedHomologyMap C L k))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact eqToHom_comp_ιTwistedHomology₀ _ (Subtype.ext
    ((coe_characteristicPairMap_sigmaDiskBoundaryPairIso_diskCenter C 0 k).trans
      (coe_zeroCellCenter k).symm).symm)

/-- The class of a coefficient at a point of the $`0`-skeleton, read with coefficients restricted
from the $`1`-skeleton, is its class with coefficients restricted from the complex. -/
lemma ιTwistedHomology₀_skeletonPair_subspaceSystem_comp_twistedHomologyπ
    (y : skeletonObj C 1) :
    ιTwistedHomology₀ ((skeletonPair C 1).subspaceSystem (skeletonSystem C L (1 + 1))) y ≫
        (skeletonPair C 0).twistedHomologyπ _ 0 ≫
        (skeletonPair C 0).twistedHomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L 1).hom 0 =
      twistedZeroCellChain C L y := by
  -- The ambient space of `skeletonPair C 1` is `skeletonObj C (1 + 1)` only up to unfolding.
  erw [TopPair.twistedHomologyπ_comp_twistedHomologyCoefficientMap,
    ιTwistedHomology₀_coefficientMap_assoc, skeletonPairSubspaceSystemIso_hom_app]
  exact Category.id_comp _

/-- *The cellular differential of a $`1`-cell with local coefficients.* For a $`1`-cell {lean}`j`
with characteristic map $`f : (D^1, S^0) \longrightarrow (X^1, X^0)`, the cellular differential
sends the image under $`f` of a coefficient $`a` over the centre of the disk to the class in
$`H_0(X^0, X^{-1}; L)` of $`a` transported along the image of a path in the disk to the endpoint
$`f(-e_0)`, minus the class of $`a` transported to $`f(e_0)`. The disk is simply connected, so any
paths from its centre may be used; the transport ends with the canonical identification
{name}`TopPair.subspaceSystemPullbackIso` of the fibres over the endpoints, and the endpoints
$`f(\mp e_0)` are the values of the attaching map of {lean}`j`
({name}`TauCeti.characteristicCellPairMap_snd`). -/
theorem twistedHomologyMap_characteristicCellPairMap_comp_twistedCellularDifferential_zero
    (j : cell C 1)
    (pMinus : FundamentalGroupoid.mk (diskCenter.{w} 1) ⟶
      FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map sphereMinus))
    (pPlus : FundamentalGroupoid.mk (diskCenter.{w} 1) ⟶
      FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map spherePlus)) :
    (twistedHomologyDiskBoundaryPairIso 1 ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C L (1 + 1)))).inv ≫
        TopPair.twistedHomologyMap (characteristicCellPairMap C j) (skeletonSystem C L (1 + 1)) 1 ≫
        twistedCellularDifferential C L 0 =
      ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C L (1 + 1))).map pMinus ≫
          (TopPair.subspaceSystemPullbackIso (characteristicCellPairMap C j)
            (skeletonSystem C L (1 + 1))).hom.app
            (FundamentalGroupoid.mk sphereMinus) ≫
          twistedZeroCellChain C L (TopPair.Hom.snd (characteristicCellPairMap C j) sphereMinus) -
        ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C L (1 + 1))).map pPlus ≫
          (TopPair.subspaceSystemPullbackIso (characteristicCellPairMap C j)
            (skeletonSystem C L (1 + 1))).hom.app
            (FundamentalGroupoid.mk spherePlus) ≫
          twistedZeroCellChain C L
            (TopPair.Hom.snd (characteristicCellPairMap C j) spherePlus) := by
  have hd : twistedCellularDifferential C L 0 =
      (skeletonPair C 1).twistedHomologyδ (skeletonSystem C L (1 + 1)) 1 0 rfl ≫
        (skeletonPair C 0).twistedHomologyπ
          ((skeletonPair C 1).subspaceSystem (skeletonSystem C L (1 + 1))) 0 ≫
        (skeletonPair C 0).twistedHomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L 1).hom 0 :=
    twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ C L 0
  -- The skeletal pairs and their coefficient systems agree with the generic statement only up to
  -- unfolding, so the steps are assembled as terms rather than by rewriting.
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t) hd).trans
    ((twistedHomologyDiskBoundaryPairIso_one_inv_comp_twistedHomologyMap_twistedHomologyδ_assoc
        _ _ pMinus pPlus _).trans ((Preadditive.sub_comp _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)))
  all_goals exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·)
      (ιTwistedHomology₀_skeletonPair_subspaceSystem_comp_twistedHomologyπ C L _))))

/-- *Through the characteristic map of a $`1`-cell, a path class in $`D^1` between the poles is the
class of the path of the cell.* Since $`D^1` is simply connected, every class from $`-e_0` to $`e_0`
is the class of the straight path {name}`TauCeti.diskSegment`, which the characteristic map into
{lean}`C` carries to {name}`TauCeti.cellPathIn`. -/
lemma map_characteristicCellMapIn_eq_cellPathIn (j : cell C 1)
    (δ : FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map sphereMinus) ⟶
      FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map spherePlus)) :
    (FundamentalGroupoid.map (characteristicCellMapIn C j)).map δ =
      eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j)) ≫
        (Path.Homotopic.Quotient.mk (cellPathIn C j) : FundamentalGroupoid.mk _ ⟶
          FundamentalGroupoid.mk _) ≫
        eqToHom
          (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_spherePlus C j).symm) := by
  obtain rfl : δ = Path.Homotopic.Quotient.mk diskSegment :=
    Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  have hpath : diskSegment.map (characteristicCellMapIn C j).continuous =
      (cellPathIn C j).cast (characteristicCellMapIn_sphereMinus C j)
        (characteristicCellMapIn_spherePlus C j) := by
    ext t
    exact (coe_characteristicCellMapIn_apply C j _).trans <|
      (characteristicCellMap_one_apply C j _).trans
        ((congrArg (fun a ↦ map 1 j fun _ ↦ a) (diskSegment_coord t)).trans
          ((cellPath_apply j t).symm.trans (coe_cellPathIn_apply j t).symm))
  exact (congrArg Path.Homotopic.Quotient.mk hpath).trans
    (FundamentalGroupoid.conj_eqToHom (p := Path.Homotopic.Quotient.mk (cellPathIn C j)) _ _).symm

end Cellular

end TauCeti
