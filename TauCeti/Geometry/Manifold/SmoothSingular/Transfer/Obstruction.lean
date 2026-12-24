/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Necessity of the homotopy hypothesis in smooth-chain transfer

In
{name (scope := "TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Basic")}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract`,
a smooth-to-singular chain homotopy equivalence on $`N` transfers to $`M` along smooth maps
$`j : N \to M` and $`r : M \to N` together with a smooth homotopy
$`j \circ r \simeq \operatorname{id}_M`. This file shows that without
$`j \circ r \simeq \operatorname{id}_M` the transferred-inverse formula $`r_* \gg s \gg j_*` can
fail.

For {forward_lean}`N = PUnit`, $`r : M \to \operatorname{PUnit}` constant, and
$`j = \operatorname{const}(c) : \operatorname{PUnit} \to M`, for every chain map $`s` on
{name}`PUnit` the candidate {forward}`TauCeti.pointTransferCandidate` ($`r_* \gg s \gg j_*`) induces
zero on positive-degree homology ({forward}`TauCeti.homologyMap_pointTransferCandidate_eq_zero`), so
whenever $`M` has non-zero positive-degree smooth (respectively continuous) singular homology, no
$`s` makes it a left (respectively right) chain homotopy inverse
({forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv`,
{forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom`). Instantiation on
$`M = \operatorname{Circle}` with integral singular chains (coefficients
{name (scope := "Mathlib.Algebra.Category.ModuleCat.Basic")}`ModuleCat.of` applied to $`\mathbb{Z}`
over $`\mathbb{Z}`) using
{name (scope := "TauCeti.Geometry.Manifold.SmoothSingular.Circle")}`TauCeti.homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero`
is given in {module -checked}`TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Circle`
({name (scope := "TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Circle")}`TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv_circle`,
{name (scope := "TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Circle")}`TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom_circle`).

## Main definitions and results

* {forward}`TauCeti.pointTransferCandidate`, {forward}`TauCeti.pointTransferCandidate_def`: the
  candidate $`r_* \gg s \gg j_*` factoring through {name}`PUnit`, and its defining factorization.
* {forward}`TauCeti.homologyMap_pointTransferCandidate_eq_zero`,
  {forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv`,
  {forward}`TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom`: general obstruction for
  manifolds with nontrivial positive-degree homology.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Manifold ContDiff

universe u

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]

/-- The candidate chain map $`r_* \gg s \gg j_*` from continuous singular chains of {lean}`M` to
smooth singular chains of {lean}`M` associated to the constant map
$`r : M \to \operatorname{PUnit}`, a point inclusion $`j = \operatorname{const}(c)`, and an
arbitrary chain map {lean}`s` on {name}`PUnit`. -/
def pointTransferCandidate (c : M) (R : C)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).chainComplex R) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} : SSet).chainComplex R)) :
    ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) ⟶
      ((smoothSingularSubcomplex I M : SSet).chainComplex R) :=
  SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const M PUnit.unit))) R ≫
    s ≫ SSet.chainComplexMap (smoothSingularSubcomplexMap (fun _ : PUnit.{u + 1} ↦ c)
      contMDiff_const) R

/-- {name}`pointTransferCandidate` factors through the continuous and smooth singular chains of
{name}`PUnit` as $`r_* \gg s \gg j_*`. -/
theorem pointTransferCandidate_def (c : M) (R : C)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).chainComplex R) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} : SSet).chainComplex R)) :
    pointTransferCandidate (I := I) c R s =
      SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const M PUnit.unit))) R ≫
        s ≫ SSet.chainComplexMap (smoothSingularSubcomplexMap (fun _ : PUnit.{u + 1} ↦ c)
          contMDiff_const) R :=
  (rfl)

/-- Because {name}`PUnit` has vanishing positive-degree singular homology,
{name}`pointTransferCandidate` induces the zero map on homology in every positive degree $`n \ne 0`,
for every choice of {lean}`s`. -/
theorem homologyMap_pointTransferCandidate_eq_zero [CategoryWithHomology C] (c : M) (R : C)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).chainComplex R) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} : SSet).chainComplex R))
    {n : ℕ} (hn : n ≠ 0) :
    HomologicalComplex.homologyMap (pointTransferCandidate (I := I) c R s) n = 0 := by
  have hpt : IsZero
      (((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).chainComplex R).homology n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R
      (TopCat.of PUnit.{u + 1}) hn
  have hconst : HomologicalComplex.homologyMap
      (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const M PUnit.unit))) R) n = 0 :=
    hpt.eq_of_tgt _ 0
  simp [pointTransferCandidate, HomologicalComplex.homologyMap_comp, hconst]

/-- Whenever {lean}`M` has non-zero smooth singular homology in positive degree {lean}`n`, no chain
map {lean}`s` on {name}`PUnit` can make {lean}`pointTransferCandidate (I := I) c R s` a left
homotopy inverse of the smooth-chain inclusion on {lean}`M`. -/
theorem isEmpty_homotopy_pointTransferCandidate_hom_inv [CategoryWithHomology C] (c : M) (R : C)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).chainComplex R) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} : SSet).chainComplex R))
    {n : ℕ} (hn : n ≠ 0)
    (hH : ¬ IsZero (((smoothSingularSubcomplex I M : SSet).chainComplex R).homology n)) :
    IsEmpty (Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R ≫
        pointTransferCandidate (I := I) c R s) (𝟙 _)) := by
  refine ⟨fun h ↦ hH ((IsZero.iff_id_eq_zero _).mpr ?_)⟩
  simpa [HomologicalComplex.homologyMap_comp,
    homologyMap_pointTransferCandidate_eq_zero c R s hn] using (h.homologyMap_eq n).symm

/-- Whenever {lean}`M` has non-zero continuous singular homology in positive degree {lean}`n`, no
chain map {lean}`s` on {name}`PUnit` can make {lean}`pointTransferCandidate (I := I) c R s` a right
homotopy inverse of the smooth-chain inclusion on {lean}`M`. -/
theorem isEmpty_homotopy_pointTransferCandidate_inv_hom [CategoryWithHomology C] (c : M) (R : C)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).chainComplex R) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} : SSet).chainComplex R))
    {n : ℕ} (hn : n ≠ 0)
    (hH : ¬ IsZero (((TopCat.toSSet.obj (TopCat.of M)).chainComplex R).homology n)) :
    IsEmpty (Homotopy
      (pointTransferCandidate (I := I) c R s ≫
        SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) (𝟙 _)) := by
  refine ⟨fun h ↦ hH ((IsZero.iff_id_eq_zero _).mpr ?_)⟩
  simpa [HomologicalComplex.homologyMap_comp,
    homologyMap_pointTransferCandidate_eq_zero c R s hn] using (h.homologyMap_eq n).symm

end TauCeti
