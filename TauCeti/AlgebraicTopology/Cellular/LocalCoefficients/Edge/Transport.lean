/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Coproduct
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Edge.Incidence
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular differential of a $`1`-cell as a transport difference

Let $`C \subseteq X` be a relative CW complex with skeleta $`X^n` and let $`L` be a local
coefficient system on $`C`. For a $`1`-cell $`j` with end points $`\chi_j(-1)` and $`\chi_j(1)`, the
cell is a path {name}`TauCeti.cellPathIn` applied to $`C` and $`j` in $`C` from $`\chi_j(-1)` to
$`\chi_j(1)`, along which $`L` transports coefficients by
$`\tau_j = L([\operatorname{cellPathIn}(C, j)])`.

Read coefficients over the cell through its end point $`\chi_j(-1)`: the map
$`\operatorname{twistedOneCellChain}(C, L, j) \colon L(\chi_j(-1)) \longrightarrow H_1(X^1, X^0; L)`
transports a coefficient back to the centre of the cell and pushes it forward along the
characteristic map. Then the cellular differential sends it to the difference of its classes at the
two end points,

$`d (a \otimes e_j) = [a at \chi_j(-1)] - [\tau_j a at \chi_j(1)]`

({forward}`TauCeti.twistedOneCellChain_comp_twistedCellularDifferential_zero`), where the class in
$`H_0(X^0, X^{-1}; L)` of a coefficient over a point of the $`0`-skeleton is
{name}`TauCeti.twistedZeroCellChain`. With constant coefficients this is the boundary
$`\chi_j(-1) - \chi_j(1)` of the cell. It restates
{name}`TauCeti.twistedHomologyMap_characteristicCellPairMap_comp_twistedCellularDifferential_zero`,
whose transports are taken in the pulled-back system on the disk, in terms of $`L` and the path of
the cell in $`C`.

The maps {forward}`TauCeti.twistedOneCellChain` applied to $`C`, $`L` and $`j` exhibit
$`H_1(X^1, X^0; L)` as the direct sum of the fibres $`L(\chi_j(-1))` over the $`1`-cells
({forward}`TauCeti.isColimitCofanTwistedOneCellChain`). When the cell is a loop,
$`\chi_j(-1) = \chi_j(1)`, the transport $`\tau_j` is the monodromy of $`L` around it and the
differential is $`𝟙 - \tau_j`
({forward}`TauCeti.eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero`); this
gives the cellular complex of the circle with local coefficients
({module -checked}`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.WedgeCircles`).

## Main definitions

* {forward}`TauCeti.twistedOneCellChain` applied to $`C`, $`L` and $`j`: a coefficient over the end
  point $`\chi_j(-1)`, read as a cellular $`1`-chain on the cell $`j`.
* {forward}`TauCeti.isColimitCofanTwistedOneCellChain`: the cellular $`1`-chains are the direct sum
  of these fibres.

## Main results

* {forward}`TauCeti.twistedOneCellChain_comp_twistedCellularDifferential_zero`: the cellular
  differential of a $`1`-cell is the transport difference along the cell.
* {forward}`TauCeti.eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero`: the
  cellular differential of a loop is $`𝟙` minus the monodromy around it.
* {forward}`TauCeti.isIso_twistedZeroCellChain_zeroCellCenter`,
  {forward}`TauCeti.isIso_twistedOneCellChain`: with a single cell, the chain groups in degrees $`0`
  and $`1` are the fibres of $`L`.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.H (homology with local coefficients).
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {R : Type u} [Ring R]

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-! ### Transport along the characteristic map of a $`1`-cell -/

section CharacteristicMap

/-- Along the characteristic map of a $`1`-cell, the pulled-back local system acts by {lean}`L` on
the image path classes in {lean}`C`. -/
private lemma map_pullback_characteristicCellPairMap (j : cell C 1)
    {x y : FundamentalGroupoid (TopCat.disk.{w} 1)} (δ : x ⟶ y) :
    ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C L (1 + 1))).map δ =
      L.map ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map δ) := by
  -- Both sides are transport along the same path of `C`, once the pullbacks are unfolded.
  induction δ using Path.Homotopic.Quotient.ind with | mk γ => rfl

/-- A path class in $`D^1` from the centre to a point. -/
private def diskPathClass (x : TopCat.disk.{w} 1) :
    FundamentalGroupoid.mk (diskCenter.{w} 1) ⟶ FundamentalGroupoid.mk x :=
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)

/-- In {lean}`C`, transport from the image of the centre of $`D^1` to $`\chi_j(-1)`, followed by the
path of the cell, is transport from the image of the centre to $`\chi_j(1)`. -/
private lemma map_diskPathClass_comp_cellPathIn (j : cell C 1) :
    (FundamentalGroupoid.map (characteristicCellMapIn C j)).map
        (diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus)) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j)) ≫
        (Path.Homotopic.Quotient.mk (cellPathIn C j) : FundamentalGroupoid.mk _ ⟶
          FundamentalGroupoid.mk _) =
      (FundamentalGroupoid.map (characteristicCellMapIn C j)).map
          (diskPathClass ((diskBoundaryPair.{w} 1).map spherePlus)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_spherePlus C j)) := by
  -- In the simply connected `D¹`, the class from the centre to `e₀` passes through `-e₀`.
  have hδ : diskPathClass ((diskBoundaryPair.{w} 1).map spherePlus) =
      diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus) ≫
        Path.Homotopic.Quotient.mk diskSegment :=
    Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  rw [hδ, Functor.map_comp]
  -- The remaining identity is stated at points of `S⁰` read in `D¹`, which instance-level
  -- rewriting does not see through, so it is assembled by unification.
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.symm ?_)
  refine (congrArg (· ≫ eqToHom _) (map_characteristicCellMapIn_eq_cellPathIn C j
    (Path.Homotopic.Quotient.mk diskSegment))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))))

end CharacteristicMap

/-! ### The edge formula -/

section Edge

/-- The identification of the fibre of the pulled-back local system at the centre of $`D^1` with the
fibre of {lean}`L` over the end point $`\chi_j(-1)` of a $`1`-cell, by transport along the cell from
the centre to $`-e_0`. -/
private def cellCenterIso (j : cell C 1) :
    ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C L (1 + 1))).obj (FundamentalGroupoid.mk (diskCenter.{w} 1)) ≅
      L.obj (FundamentalGroupoid.mk
        ⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩) :=
  L.mapIso ((Groupoid.isoEquivHom _ _).symm
    ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map
        (diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus)) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j))))

private lemma cellCenterIso_hom (j : cell C 1) :
    (cellCenterIso C L j).hom =
      L.map ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map
          (diskPathClass ((diskBoundaryPair.{w} 1).map sphereMinus)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (characteristicCellMapIn_sphereMinus C j))) :=
  (rfl)

/-- *A coefficient over the end point $`\chi_j(-1)` of a $`1`-cell {lean}`j`, as a cellular
$`1`-chain.* It is transported back along the cell to its centre and pushed forward along the
characteristic map $`(D^1, S^0) \longrightarrow (X^1, X^0)`, through
$`H_1(D^1, S^0; \chi_j^* L) \cong L(\chi_j(0))`.
-/
def twistedOneCellChain (j : cell C 1) :
    L.obj (FundamentalGroupoid.mk
        ⟨map 1 j fun _ ↦ -1, map_const_mem_complex C j (-1) (by norm_num)⟩) ⟶
      twistedCellularChainGroup C L 1 :=
  (cellCenterIso C L j).inv ≫
    (twistedHomologyDiskBoundaryPairIso 1 ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C L (1 + 1)))).inv ≫
    TopPair.twistedHomologyMap (characteristicCellPairMap C j) (skeletonSystem C L (1 + 1)) 1

private lemma twistedOneCellChain_def (j : cell C 1) :
    twistedOneCellChain C L j =
      (cellCenterIso C L j).inv ≫
        (twistedHomologyDiskBoundaryPairIso 1 ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C L (1 + 1)))).inv ≫
        TopPair.twistedHomologyMap (characteristicCellPairMap C j) (skeletonSystem C L (1 + 1)) 1 :=
  (rfl)

/-- *One end point of the edge formula.* A term of the cellular differential of a $`1`-cell
{lean}`j`, at an end point {lean}`s` of $`D^1` that the characteristic map sends to the point
{lean}`y` of the $`0`-skeleton, is transport in {lean}`C` along the image of the path class from the
centre, followed by the class of the coefficient over {lean}`y`. -/
private lemma pullback_map_comp_twistedZeroCellChain_eq (j : cell C 1)
    (s : TopCat.diskBoundary.{w} 1) (y : skeletonObj C 1)
    (hy : characteristicCellMapIn C j ((diskBoundaryPair.{w} 1).map s) =
      ⟨y, (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y.property⟩)
    (δ : FundamentalGroupoid.mk (diskCenter.{w} 1) ⟶
      FundamentalGroupoid.mk ((diskBoundaryPair.{w} 1).map s)) :
    ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
          (skeletonSystem C L (1 + 1))).map δ ≫
        (TopPair.subspaceSystemPullbackIso (characteristicCellPairMap C j)
          (skeletonSystem C L (1 + 1))).hom.app (FundamentalGroupoid.mk s) ≫
        twistedZeroCellChain C L (TopPair.Hom.snd (characteristicCellPairMap C j) s) =
      L.map ((FundamentalGroupoid.map (characteristicCellMapIn C j)).map δ ≫
          eqToHom (congrArg FundamentalGroupoid.mk hy)) ≫
        twistedZeroCellChain C L y := by
  have hs : TopPair.Hom.snd (characteristicCellPairMap C j) s = y :=
    Subtype.ext ((congrArg Subtype.val
      (TopPair.Hom.w_apply (characteristicCellPairMap C j) s)).trans (congrArg Subtype.val hy))
  rw [map_pullback_characteristicCellPairMap]
  -- The pulled-back systems on `D¹` and `S⁰` are presented on the spaces of the disk pair and the
  -- subspace system on the `0`-skeleton is `skeletonSystem C L 1` only up to unfolding, so the
  -- goal is not type-correct at reducible transparency and the fibrewise lemmas are matched by
  -- `erw`.
  erw [Functor.map_comp_assoc, eqToHom_map, TopPair.subspaceSystemPullbackIso_hom_app,
    ← eqToHom_comp_twistedZeroCellChain C L hs]
  exact congrArg (_ ≫ ·) (eqToHom_trans_assoc _ _ _)

/-- *The cellular differential of a $`1`-cell with local coefficients is the transport difference
along the cell.* A coefficient $`a` over the end point $`\chi_j(-1)` of the $`1`-cell {lean}`j`,
read as a cellular $`1`-chain, has boundary the class of $`a` at $`\chi_j(-1)` minus the class at
$`\chi_j(1)` of its transport $`\tau_j a` along the path of the cell. -/
theorem twistedOneCellChain_comp_twistedCellularDifferential_zero (j : cell C 1) :
    twistedOneCellChain C L j ≫ twistedCellularDifferential C L 0 =
      twistedZeroCellChain C L ⟨map 1 j fun _ ↦ -1, map_mem_skeletonLT_one C j (by norm_num)⟩ -
        L.map (Path.Homotopic.Quotient.mk (cellPathIn C j)) ≫
          twistedZeroCellChain C L
            ⟨map 1 j fun _ ↦ 1, map_mem_skeletonLT_one C j (by norm_num)⟩ := by
  rw [twistedOneCellChain_def, Category.assoc, Category.assoc,
    twistedHomologyMap_characteristicCellPairMap_comp_twistedCellularDifferential_zero C L j
      (diskPathClass _) (diskPathClass _),
    pullback_map_comp_twistedZeroCellChain_eq C L j sphereMinus
      ⟨_, map_mem_skeletonLT_one C j (by norm_num)⟩ (characteristicCellMapIn_sphereMinus C j),
    pullback_map_comp_twistedZeroCellChain_eq C L j spherePlus
      ⟨_, map_mem_skeletonLT_one C j (by norm_num)⟩ (characteristicCellMapIn_spherePlus C j),
    ← map_diskPathClass_comp_cellPathIn, ← Category.assoc, ← cellCenterIso_hom, Functor.map_comp,
    ← cellCenterIso_hom]
  -- The implicit objects of the goal still mention the pulled-back system on the disk pair, which
  -- is not type-correct at instance transparency, so `rw` cannot see the composites; `erw`
  -- rewrites at default transparency.
  erw [Preadditive.comp_sub, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- *The cellular differential of a loop.* If both end points of a $`1`-cell {lean}`j` are the point
{lean}`y` of the $`0`-skeleton, then a coefficient $`a` over {lean}`y`, read as a cellular
$`1`-chain on {lean}`j`, has boundary the class at {lean}`y` of $`a - T(a)`, where $`T` is the
monodromy of {lean}`L` around the loop {lean}`TauCeti.cellPathIn C j`. -/
theorem eqToHom_comp_twistedOneCellChain_comp_twistedCellularDifferential_zero (j : cell C 1)
    (y : skeletonObj C 1) (hm : map 1 j (fun _ ↦ -1) = (y : X))
    (hp : map 1 j (fun _ ↦ 1) = (y : X)) :
    eqToHom (congrArg (fun z : skeletonObj C 1 ↦ L.obj (FundamentalGroupoid.mk
        (⟨z, (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex z.property⟩ : C)))
          (Subtype.ext hm : (⟨_, map_mem_skeletonLT_one C j (by norm_num)⟩ : skeletonObj C 1) =
            y).symm) ≫
        twistedOneCellChain C L j ≫ twistedCellularDifferential C L 0 =
      (𝟙 _ - L.map (Path.Homotopic.Quotient.mk ((cellPathIn C j).cast
          (Subtype.ext hm.symm :
            (⟨y, (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y.property⟩ : C) = _)
          (Subtype.ext hp.symm :
            (⟨y, (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y.property⟩ : C) = _)))) ≫
        twistedZeroCellChain C L y := by
  rw [twistedOneCellChain_comp_twistedCellularDifferential_zero, Preadditive.comp_sub,
    Preadditive.sub_comp, eqToHom_comp_twistedZeroCellChain C L (Subtype.ext hm).symm,
    Category.id_comp, ← eqToHom_comp_twistedZeroCellChain C L
      (Subtype.ext hp : (⟨_, map_mem_skeletonLT_one C j (by norm_num)⟩ : skeletonObj C 1) = y),
    Path.Homotopic.Quotient.mk_cast, ← FundamentalGroupoid.conj_eqToHom, Functor.map_comp,
    Functor.map_comp, eqToHom_map, eqToHom_map, Category.assoc, Category.assoc]

/-! ### Complexes with a single cell -/

/-- With a single $`0`-cell {lean}`k`, the class of a coefficient over its centre is an isomorphism
onto $`H_0(X^0, X^{-1}; L)`. -/
instance isIso_twistedZeroCellChain_zeroCellCenter [Unique (cell C 0)] (k : cell C 0) :
    IsIso (twistedZeroCellChain C L (zeroCellCenter C k)) :=
  twistedZeroCellChain_def C L _ ▸
    (isColimitCofanιTwistedHomology₀ZeroCellCenter C L).isIso_ι_app_of_isTerminal ⟨k⟩
      (IsTerminal.ofUniqueHom (fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _))
        fun _ _ ↦ Subsingleton.elim _ _)

/-- *The cellular $`1`-chains with local coefficients are the coproduct of the fibres over the tails
of the $`1`-cells.* The maps {forward}`TauCeti.twistedOneCellChain` applied to $`C`, $`L` and $`j`
exhibit $`H_1(X^1, X^0; L)` as the coproduct of the fibres $`L(\chi_j(-1))`. -/
def isColimitCofanTwistedOneCellChain :
    IsColimit (Cofan.mk (twistedCellularChainGroup C L 1) (twistedOneCellChain C L)) :=
  ((IsColimit.precomposeHomEquiv (Discrete.natIso fun j ↦ (cellCenterIso C L j.as).symm ≪≫
      (twistedHomologyDiskBoundaryPairIso 1 _).symm) _).symm
    (isColimitCofanTwistedHomologyMapCharacteristicCellPairMap C L 1)).ofIsoColimit
    (Cofan.ext (Iso.refl _) fun _ ↦ (Category.comp_id _).trans (Category.assoc _ _ _))

/-- With a single $`1`-cell {lean}`j`, reading coefficients over $`\chi_j(-1)` as cellular
$`1`-chains is an isomorphism onto $`H_1(X^1, X^0; L)`. -/
instance isIso_twistedOneCellChain [Unique (cell C 1)] (j : cell C 1) :
    IsIso (twistedOneCellChain C L j) :=
  (isColimitCofanTwistedOneCellChain C L).isIso_ι_app_of_isTerminal ⟨j⟩
    (IsTerminal.ofUniqueHom (fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _))
      fun _ _ ↦ Subsingleton.elim _ _)

end Edge

end TauCeti
