/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.HalfLine
public import TauCeti.Geometry.Manifold.SmoothSingular.Contractible
public import TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth-chain transfer on the closed half-line $`[0, \infty)`

This file applies {name}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract` to the inward
domination of the closed half-line {lean}`EuclideanHalfSpace 1` ($`[0, \infty)`) by the open
half-line $`(0, \infty)` ({name}`TauCeti.openHalfLineInclusion` in
{module}`TauCeti.Geometry.Manifold.Instances.HalfLine`), along the inward translation
{forward}`TauCeti.halfLineInwardTranslation` ($`x \mapsto x + 1`) and the global smooth inward
deformation {forward}`TauCeti.halfLineInwardDeformation` ($`(t, x) \mapsto x + (1 - t)^2`) from
$`j \circ r` to {name}`id`. This transfers the star-convex chain homotopy equivalence of
$`(0, \infty)` to $`[0, \infty)` ({forward}`TauCeti.smoothSingularChainHomotopyEquivHalfLine`).

On $`0`-simplices, the transferred homotopy inverse sends every singular $`0`-simplex (and in
particular the boundary vertex $`[0]`) to the interior smooth $`0`-simplex $`[1]`
({lean}`TauCeti.EuclideanHalfSpace.normalRay 1`,
{forward}`TauCeti.ι_smoothSingularChainHomotopyEquivHalfLine_inv_f_zero`), whose difference from
$`[0]` is the boundary of the smooth curve $`t \mapsto t^2` ({forward}`TauCeti.halfLineBridge`,
{forward}`TauCeti.ιChainComplex_halfLineBridge_d`).

## Main definitions and results

* {forward}`TauCeti.halfLineInwardTranslation`,
  {forward}`TauCeti.contMDiff_halfLineInwardTranslation`: the smooth inward translation
  $`x \mapsto x + 1` from {lean}`EuclideanHalfSpace 1` into $`(0, \infty)`.
* {forward}`TauCeti.halfLineInwardDeformation`,
  {forward}`TauCeti.contMDiff_halfLineInwardDeformation`,
  {forward}`TauCeti.halfLineInwardDeformation_zero`,
  {forward}`TauCeti.halfLineInwardDeformation_one`: the global smooth inward deformation
  $`(t, x) \mapsto x + (1 - t)^2` on $`\mathbb{R} \times [0, \infty)` from $`j \circ r` to
  {name}`id`.
* {forward}`TauCeti.starConvex_openHalfLine`: the open positive half-line $`(0, \infty)` is
  star-convex about $`1`.
* {forward}`TauCeti.smoothSingularChainHomotopyEquivHalfLine`,
  {forward}`TauCeti.smoothSingularChainHomotopyEquivHalfLine_hom`,
  {forward}`TauCeti.smoothSingularChainHomotopyEquivHalfLine_inv`: concrete inward-translation
  transfer from $`(0, \infty)` to $`[0, \infty)` and its forward and inverse maps.
* {forward}`TauCeti.ι_smoothSingularChainHomotopyEquivHalfLine_inv_f_zero`: the inverse sends every
  singular $`0`-simplex to $`[1]`.
* {forward}`TauCeti.halfLineBridge`, {forward}`TauCeti.ιChainComplex_halfLineBridge_d`: the smooth
  $`1`-simplex $`t \mapsto t^2` bridging $`[0]` to $`[1]`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Simplicial Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- Smooth inward translation $`r(x) = x + 1` from the closed half-line $`[0, \infty)` into its open
interior $`(0, \infty)`. -/
def halfLineInwardTranslation (x : EuclideanHalfSpace 1) :
    (⟨Ioi 0, isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ) :=
  ⟨x.val 0 + 1, Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos x.property zero_lt_one)⟩

/-- The underlying real value of {lean}`halfLineInwardTranslation x` is {lean}`x.val 0 + 1`. -/
@[simp]
theorem coe_halfLineInwardTranslation (x : EuclideanHalfSpace 1) :
    (halfLineInwardTranslation x : ℝ) = x.val 0 + 1 :=
  (rfl)

/-- The inward translation $`r(x) = x + 1` is smooth from {lean}`EuclideanHalfSpace 1` to
$`(0, \infty)`. -/
theorem contMDiff_halfLineInwardTranslation :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ halfLineInwardTranslation := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact ((contDiff_id.add contDiff_const).contMDiff.comp
    EuclideanHalfSpace.contMDiff_val_zero).congr fun x ↦
      (coe_halfLineInwardTranslation x).symm

/-- The inward deformation $`\Phi(t, x) = x + (1 - t)^2` on $`\mathbb{R} \times [0, \infty)`:
because $`(1 - t)^2 \ge 0` for all $`t \in \mathbb{R}`, it stays in $`[0, \infty)` globally in $`t`,
starts at $`j(r(x)) = x + 1` at $`t = 0`, and reaches $`x` at $`t = 1`. -/
def halfLineInwardDeformation (p : ℝ × EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  EuclideanHalfSpace.normalRay (p.2.val 0 + (1 - p.1) ^ 2)

/-- The $`0`-th coordinate of {forward_lean}`halfLineInwardDeformation (t, x)` is $`x + (1 - t)^2`.
-/
@[simp]
theorem coe_halfLineInwardDeformation_apply (p : ℝ × EuclideanHalfSpace 1) :
    (halfLineInwardDeformation p).val 0 = p.2.val 0 + (1 - p.1) ^ 2 := by
  rw [halfLineInwardDeformation, EuclideanHalfSpace.normalRay_coe_apply,
    max_eq_left (add_nonneg p.2.property (sq_nonneg (1 - p.1)))]

/-- The inward deformation $`\Phi(t, x) = x + (1 - t)^2` preserves the open interior $`(0, \infty)`
at every time $`t \in \mathbb{R}`. -/
theorem halfLineInwardDeformation_pos {t : ℝ} {x : EuclideanHalfSpace 1} (hx : 0 < x.val 0) :
    0 < (halfLineInwardDeformation (t, x)).val 0 := by
  rw [coe_halfLineInwardDeformation_apply]
  nlinarith [sq_nonneg (1 - t)]

/-- The inward deformation $`\Phi(t, x) = x + (1 - t)^2` is jointly smooth on
$`\mathbb{R} \times [0, \infty)`. -/
theorem contMDiff_halfLineInwardDeformation :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ halfLineInwardDeformation := by
  have hx : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × EuclideanHalfSpace 1 ↦ p.2.val 0) :=
    EuclideanHalfSpace.contMDiff_val_zero.comp contMDiff_snd
  have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.2 + (1 - q.1) ^ 2) := by fun_prop
  exact (hg.contMDiff.comp (contMDiff_fst.prodMk_space hx)).normalRay
    fun p ↦ add_nonneg p.2.property (sq_nonneg (1 - p.1))

/-- At $`t = 0`, {name}`halfLineInwardDeformation` agrees with $`j \circ r`. -/
@[simp]
theorem halfLineInwardDeformation_zero (x : EuclideanHalfSpace 1) :
    halfLineInwardDeformation (0, x) = openHalfLineInclusion (halfLineInwardTranslation x) := by
  ext i
  rw [Subsingleton.elim i 0, coe_halfLineInwardDeformation_apply, coe_openHalfLineInclusion_apply,
    coe_halfLineInwardTranslation]
  ring

/-- At $`t = 1`, {name}`halfLineInwardDeformation` is the identity on $`[0, \infty)`. -/
@[simp]
theorem halfLineInwardDeformation_one (x : EuclideanHalfSpace 1) :
    halfLineInwardDeformation (1, x) = x := by
  ext i
  rw [Subsingleton.elim i 0, coe_halfLineInwardDeformation_apply]
  ring

/-- The open positive half-line $`(0, \infty)` is star-convex about $`1`. -/
theorem starConvex_openHalfLine :
    StarConvex ℝ (1 : ℝ)
      (𝓘(ℝ) '' ((⟨Ioi 0, isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := by
  simpa using (convex_Ioi (0 : ℝ)).starConvex (zero_lt_one : (1 : ℝ) ∈ Ioi 0)

/-- *Smooth-chain homotopy equivalence on $`[0, \infty)` transferred from $`(0, \infty)`.* Combining
the star-convex equivalence on $`(0, \infty)` (centred at $`1`) with
{name}`ContMDiff.smoothSingularChainHomotopyEquivOfRetract` along $`r(x) = x + 1` and
$`\Phi(t, x) = x + (1 - t)^2` yields a chain homotopy equivalence on {lean}`EuclideanHalfSpace 1`.
-/
def smoothSingularChainHomotopyEquivHalfLine
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] (R : C) :
    HomotopyEquiv
      ((smoothSingularSubcomplex (𝓡∂ 1) (EuclideanHalfSpace 1) : SSet).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1))).chainComplex R) :=
  contMDiff_openHalfLineInclusion.smoothSingularChainHomotopyEquivOfRetract
    contMDiff_halfLineInwardTranslation
    contMDiff_halfLineInwardDeformation
    halfLineInwardDeformation_zero
    halfLineInwardDeformation_one R
    (smoothSingularChainHomotopyEquivOfStarConvex R starConvex_openHalfLine)
    (smoothSingularChainHomotopyEquivOfStarConvex_hom R starConvex_openHalfLine)

/-- The forward map of {name}`smoothSingularChainHomotopyEquivHalfLine` is the inclusion of smooth
singular chains into continuous singular chains on $`[0, \infty)`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivHalfLine_hom
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] (R : C) :
    (smoothSingularChainHomotopyEquivHalfLine R).hom =
      SSet.chainComplexMap (smoothSingularSubcomplex (𝓡∂ 1) (EuclideanHalfSpace 1)).ι R := by
  rw [smoothSingularChainHomotopyEquivHalfLine,
    ContMDiff.smoothSingularChainHomotopyEquivOfRetract_hom]

/-- The homotopy inverse of {name}`smoothSingularChainHomotopyEquivHalfLine` pushes continuous
singular chains of $`[0, \infty)` into $`(0, \infty)` by {name}`halfLineInwardTranslation`, applies
the star-convex homotopy inverse on $`(0, \infty)`, and pushes smooth chains back along
{name}`openHalfLineInclusion`. -/
@[simp]
theorem smoothSingularChainHomotopyEquivHalfLine_inv
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] (R : C) :
    (smoothSingularChainHomotopyEquivHalfLine R).inv =
      SSet.chainComplexMap
          (TopCat.toSSet.map
            (TopCat.ofHom ⟨halfLineInwardTranslation,
              contMDiff_halfLineInwardTranslation.continuous⟩)) R ≫
        (smoothSingularChainHomotopyEquivOfStarConvex R starConvex_openHalfLine).inv ≫
          SSet.chainComplexMap
            (smoothSingularSubcomplexMap openHalfLineInclusion
              contMDiff_openHalfLineInclusion) R := by
  rw [smoothSingularChainHomotopyEquivHalfLine,
    ContMDiff.smoothSingularChainHomotopyEquivOfRetract_inv]

/-- On $`[0, \infty)`, the transferred inverse sends every singular $`0`-simplex (and in particular
the boundary vertex $`[0]`) via $`(0, \infty)` to the interior smooth $`0`-simplex $`[1]`. -/
@[reassoc]
theorem ι_smoothSingularChainHomotopyEquivHalfLine_inv_f_zero
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] (R : C)
    (σ : (TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1))) _⦋0⦌) :
    (TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1))).ιChainComplex σ ≫
        (smoothSingularChainHomotopyEquivHalfLine R).inv.f 0 =
      (smoothSingularSubcomplex (𝓡∂ 1) (EuclideanHalfSpace 1) : SSet).ιChainComplex
        ((SmoothSimplex.equiv₀ (𝓡∂ 1) (EuclideanHalfSpace 1)).symm
          (EuclideanHalfSpace.normalRay 1)) := by
  have hy : openHalfLineInclusion
      (⟨𝓘(ℝ, ℝ).symm (1 : ℝ), by simp⟩ :
        (⟨Ioi 0, isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ)) =
      EuclideanHalfSpace.normalRay 1 := by
    rw [← EuclideanHalfSpace.normalRay_normalCoord (openHalfLineInclusion _),
      coe_openHalfLineInclusion_apply]
    simp
  have hinv :
      (smoothSingularChainHomotopyEquivHalfLine R).inv =
        SSet.chainComplexMap
          (constToSmoothSingularSubcomplex (𝓡∂ 1) (TopCat.of (EuclideanHalfSpace 1))
            (EuclideanHalfSpace.normalRay 1)) R := by
    simp only [smoothSingularChainHomotopyEquivHalfLine_inv,
      smoothSingularChainHomotopyEquivOfStarConvex_inv R starConvex_openHalfLine (by simp),
      ← Functor.map_comp, constToSmoothSingularSubcomplex_comp_map,
      map_comp_constToSmoothSingularSubcomplex, hy]
  rw [hinv, SSet.ι_chainComplexMap_f, constToSmoothSingularSubcomplex_app_zero]

/-- The smooth curve $`t \mapsto t^2` in $`[0, \infty)`, which stays in $`[0, \infty)` for every
real $`t` because $`t^2 \ge 0`, bundled as a smooth $`1`-simplex from $`0` to $`1`. -/
def halfLineBridge : SmoothSimplex (𝓡∂ 1) (EuclideanHalfSpace 1) 1 :=
  SmoothSimplex.ofCurve ((contDiff_id.pow 2).contMDiff.normalRay sq_nonneg)

/-- Read on $`\Delta^1`, {name}`halfLineBridge` evaluates $`t \mapsto t^2`. -/
@[simp]
theorem toContinuousMap_halfLineBridge_apply (x : fullSimplex 1) :
    halfLineBridge.toContinuousMap x = EuclideanHalfSpace.normalRay (x.val 0 ^ 2) :=
  SmoothSimplex.toContinuousMap_ofCurve_apply _ x

/-- In the smooth singular chain complex of $`[0, \infty)`, the boundary of {name}`halfLineBridge`
is $`[1] - [0]`, witnessing that the transferred image $`[1]` of the boundary vertex $`[0]` is
smoothly homologous to $`[0]`. -/
theorem ιChainComplex_halfLineBridge_d
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{0} C] (R : C) :
    (smoothSingularSubcomplex (𝓡∂ 1) (EuclideanHalfSpace 1) : SSet).ιChainComplex halfLineBridge ≫
        ((smoothSingularSubcomplex (𝓡∂ 1) (EuclideanHalfSpace 1) : SSet).chainComplex R).d 1 0 =
      (smoothSingularSubcomplex (𝓡∂ 1) (EuclideanHalfSpace 1) : SSet).ιChainComplex
          ((SmoothSimplex.equiv₀ (𝓡∂ 1) (EuclideanHalfSpace 1)).symm
            (EuclideanHalfSpace.normalRay 1)) -
        (smoothSingularSubcomplex (𝓡∂ 1) (EuclideanHalfSpace 1) : SSet).ιChainComplex
          ((SmoothSimplex.equiv₀ (𝓡∂ 1) (EuclideanHalfSpace 1)).symm 0) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp [halfLineBridge, SmoothSimplex.δ_zero_ofCurve, SmoothSimplex.δ_one_ofCurve,
    sub_eq_add_neg]

end TauCeti
