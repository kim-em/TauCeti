/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Circle.FreeLoop
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
public import TauCeti.Topology.PathComponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The path components of the distance cuts of the flat circle are circles

The free loop space $`\mathcal{L}S^1` of the flat circle $`S^1 = \mathbb{R} / \mathbb{Z}`
({lean}`TauCeti.FlatTorus 1`) is approximated by the closed broken geodesics
$`\operatorname{geo}^n : \mathcal{L}^n S^1 \to \mathcal{L}S^1` through the tuples of Abouzaid's
distance cuts $`\mathcal{L}^n S^1 = \{q \in (S^1)^{n+1} \mid d(q_i, q_{i-1}) \le \delta_i\}`
({name}`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic`). When every cut-off is less than
$`1 / 2`, the path components of a cut are indexed by the winding numbers of their tuples
({name}`TauCeti.FlatTorus.cyclicDistanceCutZerothHomotopyEquiv`), and those of $`\mathcal{L}S^1` by
the integers, each homotopy equivalent to $`S^1` through evaluation at the base point
({name}`TauCeti.FlatTorus.mooreFreeLoopPathComponentHomotopyEquiv`). This file determines the
homotopy type of the components of the cuts, and shows that $`\operatorname{geo}^n` is a homotopy
equivalence on each of them.

* *Each path component of a cut is homotopy equivalent to the circle*, through evaluation at the
  first vertex ({forward}`TauCeti.FlatTorus.cyclicDistanceCutPathComponentHomotopyEquiv`). Write
  $`\pi : \mathbb{R} \to S^1` for the projection ({name}`TauCeti.FlatTorus.circleMk`). The tuples of
  the component of $`q`, of winding number $`k`
  ({name}`TauCeti.FlatTorus.mem_pathComponent_iff_cyclicDistanceCutWinding_eq`), are the images
  under $`\pi` of the lifts of winding number $`k`
  ({name}`TauCeti.FlatTorus.cyclicDistanceCutLifts`), and two lifts of one tuple differ by a
  constant integer ({name}`TauCeti.FlatTorus.exists_eq_add_intCast_of_mem_cyclicDistanceCutLifts`).
  Fix a lift $`y` of $`q`. The homotopy inverse sends $`\pi t` to the translate
  $`\pi \circ (y - y_0 + t)` of $`q`, and the homotopy from the identity to its composite with
  evaluation moves a lift $`z` along the segment to $`y - y_0 + z_0`, inside the convex set of lifts
  of winding number $`k`. Both are continuous because they factor through the lifts whose first
  vertex lies in $`[0, 1]`, a compact set
  ({name}`TauCeti.FlatTorus.isCompact_cyclicDistanceCutLifts_inter`) mapping onto the component, so
  that its projection is a quotient map.
* *The broken geodesics are homotopy equivalences on path components*
  ({forward}`TauCeti.FlatTorus.cyclicDistanceCutBrokenGeodesicPathComponentHomotopyEquiv`):
  $`\operatorname{geo}^n` maps the component of $`q` into the component of
  $`\operatorname{geo}^n(q)`, and the base point of $`\operatorname{geo}^n(z)` is the first vertex
  of $`z`, so $`\operatorname{geo}^n` commutes with the two homotopy equivalences onto $`S^1`.

With the indexing of the components ({name}`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv_mk`),
this is the computation of the free loop space of the circle from its finite-dimensional
approximation: every component of a cut is a circle, and $`\operatorname{geo}^n` carries it, by a
homotopy equivalence, onto the component of $`\mathcal{L}S^1` of the same winding number.

## Main results

* {forward}`TauCeti.FlatTorus.cyclicDistanceCutPathComponentHomotopyEquiv`: every path component of
  the distance cut of the flat circle is homotopy equivalent to the circle, through evaluation at
  the first vertex.
* {forward}`TauCeti.FlatTorus.cyclicDistanceCutBrokenGeodesicPathComponentHomotopyEquiv`: the closed
  broken geodesics restrict to a homotopy equivalence from the path component of $`q` in the cut
  onto the path component of $`\operatorname{geo}^n(q)` in the free loop space.

## References

* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

noncomputable section

open Bundle Function Metric Set Topology TauCeti.Manifold
open scoped Manifold ContinuousMap unitInterval

namespace TauCeti.FlatTorus

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

variable {m : ℕ} {δ : Fin (m + 1) → ℝ}

/-! ### The path components of a cut -/

section Cut

variable (hδ : ∀ i, δ i < 1 / 2) (q : cyclicDistanceCut (X := FlatTorus 1) δ)

/-- The tuple $`\pi \circ y` of the path component of {lean}`q`, for a lift {lean}`y` with the
winding number of {lean}`q`. -/
private def liftPoint {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q)) : pathComponent q :=
  ⟨⟨circleMk ∘ y, circleMk_comp_mem_cyclicDistanceCut hy⟩,
    (mem_pathComponent_iff_cyclicDistanceCutWinding_eq hδ).2
      ((cyclicDistanceCutWinding_eq_iff hδ).2 ⟨y, hy, rfl⟩)⟩

private theorem coe_liftPoint {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q)) :
    ((liftPoint hδ q hy : cyclicDistanceCut (X := FlatTorus 1) δ) : Fin (m + 1) → FlatTorus 1) =
      circleMk ∘ y :=
  (rfl)

private theorem liftPoint_eq_liftPoint {y y' : Fin (m + 1) → ℝ}
    {hy : y ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q)}
    {hy' : y' ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q)}
    (h : circleMk ∘ y = circleMk ∘ y') : liftPoint hδ q hy = liftPoint hδ q hy' :=
  Subtype.ext (Subtype.ext h)

private theorem continuous_liftPoint {Z : Type*} [TopologicalSpace Z] {f : Z → Fin (m + 1) → ℝ}
    (hf : Continuous f) (h : ∀ z, f z ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q)) :
    Continuous fun z ↦ liftPoint hδ q (h z) := by
  unfold liftPoint
  fun_prop

/-- The lifts of winding number that of {lean}`q` whose first vertex lies in $`[0, 1]`: a compact
set mapping onto the path component of {lean}`q`. -/
private abbrev compactLifts : Set (Fin (m + 1) → ℝ) :=
  cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q) ∩ {y | y 0 ∈ Icc (0 : ℝ) 1}

/-- The projection of the compact set of lifts onto the path component of {lean}`q`. -/
private def compactLiftsProj : C(compactLifts q, pathComponent q) :=
  ⟨fun y ↦ liftPoint hδ q y.property.1, continuous_liftPoint hδ q continuous_subtypeVal _⟩

private theorem compactLiftsProj_apply (y : compactLifts q) :
    compactLiftsProj hδ q y = liftPoint hδ q y.property.1 :=
  (rfl)

private theorem surjective_compactLiftsProj : Surjective (compactLiftsProj hδ q) := by
  intro x
  obtain ⟨y, hy, hyx⟩ := (cyclicDistanceCutWinding_eq_iff hδ).1
    ((mem_pathComponent_iff_cyclicDistanceCutWinding_eq hδ).1 x.property)
  obtain ⟨y', hy', hy'y⟩ := (image_cyclicDistanceCutLifts_inter δ _).symm ▸ mem_image_of_mem _ hy
  exact ⟨⟨y', hy'⟩, Subtype.ext (Subtype.ext (hy'y.trans hyx))⟩

/-- The interval times the projection of the compact set of lifts. -/
private def prodCompactLiftsProj : C(I × compactLifts q, I × pathComponent q) :=
  (ContinuousMap.id I).prodMap (compactLiftsProj hδ q)

private theorem prodCompactLiftsProj_apply (p : I × compactLifts q) :
    prodCompactLiftsProj hδ q p = (p.1, compactLiftsProj hδ q p.2) :=
  (rfl)

/-- The interval times the compact set of lifts maps onto the interval times the path component of
{lean}`q` by a quotient map, as a continuous surjection from a compact space to a Hausdorff space.
-/
private theorem isQuotientMap_prodCompactLiftsProj :
    IsQuotientMap (prodCompactLiftsProj hδ q) :=
  haveI : CompactSpace (compactLifts q) := isCompact_iff_compactSpace.1
    (isCompact_cyclicDistanceCutLifts_inter δ _)
  IsQuotientMap.of_surjective_continuous
    (surjective_id.prodMap (surjective_compactLiftsProj hδ q))
    (prodCompactLiftsProj hδ q).continuous

/-- A lift of {lean}`q` with first vertex $`0`: its translates by $`t` lift the tuples of the path
component of {lean}`q` starting at $`\pi t`. -/
private def baseLift : Fin (m + 1) → ℝ :=
  fun i ↦ (exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q).choose i +
    -(exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q).choose 0

private theorem baseLift_add_mem (t : ℝ) :
    (fun i ↦ baseLift q i + t) ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q) :=
  add_const_mem_cyclicDistanceCutLifts (add_const_mem_cyclicDistanceCutLifts
    (exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q).choose_spec.1 _) t

private theorem baseLift_zero : baseLift q 0 = 0 :=
  add_neg_cancel _

/-- The translates of {lean}`q`: the tuple $`\pi \circ (y - y_0 + t)` for a lift $`y` of {lean}`q`,
as a function of $`t`. -/
private def translateLift : C(ℝ, pathComponent q) :=
  ⟨fun t ↦ liftPoint hδ q (baseLift_add_mem q t),
    continuous_liftPoint hδ q (f := fun t i ↦ baseLift q i + t) (by fun_prop) (baseLift_add_mem q)⟩

private theorem translateLift_apply (t : ℝ) :
    translateLift hδ q t = liftPoint hδ q (baseLift_add_mem q t) :=
  (rfl)

private theorem factorsThrough_translateLift :
    FactorsThrough (translateLift hδ q) circleMkMap := fun s t h ↦ by
  rw [coe_circleMkMap] at h
  obtain ⟨n, rfl⟩ := circleMk_eq_circleMk_iff.1 h
  rw [translateLift_apply, translateLift_apply]
  refine liftPoint_eq_liftPoint hδ q (funext fun i ↦ ?_)
  simp only [comp_apply, ← add_assoc, circleMk_add_intCast]

/-- The homotopy inverse of evaluation at the first vertex:
$`\pi t \mapsto \pi \circ (y - y_0 + t)`. -/
private def cutSection : C(FlatTorus 1, pathComponent q) :=
  IsQuotientMap.lift isQuotientMap_circleMkMap (translateLift hδ q)
    (factorsThrough_translateLift hδ q)

private theorem cutSection_circleMk (t : ℝ) :
    cutSection hδ q (circleMk t) = liftPoint hδ q (baseLift_add_mem q t) := by
  have h := ContinuousMap.congr_fun (IsQuotientMap.lift_comp
    isQuotientMap_circleMkMap (translateLift hδ q)
    (factorsThrough_translateLift hδ q)) t
  simpa only [cutSection, ContinuousMap.comp_apply, coe_circleMkMap, translateLift_apply] using h

/-- Evaluation at the first vertex on the path component of {lean}`q`. -/
private def cutEval : C(pathComponent q, FlatTorus 1) :=
  ⟨fun x ↦ (x : cyclicDistanceCut (X := FlatTorus 1) δ).val 0,
    (continuous_apply 0).comp (continuous_subtypeVal.comp continuous_subtypeVal)⟩

private theorem cutEval_liftPoint {y : Fin (m + 1) → ℝ}
    (hy : y ∈ cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q)) :
    cutEval q (liftPoint hδ q hy) = circleMk (y 0) :=
  (rfl)

private theorem cutEval_comp_cutSection : (cutEval q).comp (cutSection hδ q) = .id _ := by
  ext x
  obtain ⟨t, rfl⟩ := circleMk_surjective x
  simp [cutEval, cutSection_circleMk, coe_liftPoint, baseLift_zero]

/-- The segment from a lift $`z` to $`y - y_0 + z_0`, inside the convex set of lifts. -/
private theorem segment_mem (u : I) (y : compactLifts q) :
    (1 - (u : ℝ)) • (y : Fin (m + 1) → ℝ) +
        (u : ℝ) • (fun i ↦ baseLift q i + (y : Fin (m + 1) → ℝ) 0) ∈
      cyclicDistanceCutLifts δ (cyclicDistanceCutWinding q) :=
  convex_cyclicDistanceCutLifts δ _ y.property.1 (baseLift_add_mem q _)
    (sub_nonneg.2 u.property.2) u.property.1 (sub_add_cancel 1 (u : ℝ))

/-- The straight-line homotopy on the compact set of lifts. -/
private def segmentLift : C(I × compactLifts q, pathComponent q) :=
  ⟨fun p ↦ liftPoint hδ q (segment_mem q p.1 p.2),
    continuous_liftPoint hδ q (f := fun p : I × compactLifts q ↦
      (1 - (p.1 : ℝ)) • (p.2 : Fin (m + 1) → ℝ) +
        (p.1 : ℝ) • (fun i ↦ baseLift q i + (p.2 : Fin (m + 1) → ℝ) 0))
      (by
        -- `fun_prop` does not see through a subtype of functions coerced and applied at `0`.
        have h : Continuous fun p : I × compactLifts q ↦ (p.2 : Fin (m + 1) → ℝ) 0 :=
          (continuous_apply 0).comp (by fun_prop)
        fun_prop)
      fun p ↦ segment_mem q p.1 p.2⟩

private theorem segmentLift_apply (p : I × compactLifts q) :
    segmentLift hδ q p = liftPoint hδ q (segment_mem q p.1 p.2) :=
  (rfl)

private theorem factorsThrough_segmentLift :
    FactorsThrough (segmentLift hδ q) (prodCompactLiftsProj hδ q) := by
  rintro ⟨u, y⟩ ⟨u', y'⟩ h
  rw [prodCompactLiftsProj_apply, prodCompactLiftsProj_apply, Prod.mk.injEq,
    compactLiftsProj_apply, compactLiftsProj_apply] at h
  obtain ⟨rfl, h⟩ := h
  have h' := congrArg
    (fun x : pathComponent q ↦ ((x : cyclicDistanceCut (X := FlatTorus 1) δ) :
      Fin (m + 1) → FlatTorus 1)) h
  simp only [coe_liftPoint] at h'
  -- Two lifts of one tuple differ by a constant integer `n`, and so do the two segments.
  obtain ⟨n, hn⟩ := exists_eq_add_intCast_of_mem_cyclicDistanceCutLifts hδ y.property.1
    y'.property.1 h'
  rw [segmentLift_apply, segmentLift_apply]
  refine liftPoint_eq_liftPoint hδ q (funext fun i ↦ ?_)
  have hi : (1 - (u : ℝ)) * (y' : Fin (m + 1) → ℝ) i +
        u * (baseLift q i + (y' : Fin (m + 1) → ℝ) 0) =
      (1 - (u : ℝ)) * (y : Fin (m + 1) → ℝ) i +
        u * (baseLift q i + (y : Fin (m + 1) → ℝ) 0) + n := by
    rw [hn i, hn 0]
    ring
  simp only [comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hi, circleMk_add_intCast]

/-- The straight-line homotopy, descended to the interval times the path component of {lean}`q`. -/
private def cutHomotopyMap : C(I × pathComponent q, pathComponent q) :=
  (isQuotientMap_prodCompactLiftsProj hδ q).lift (segmentLift hδ q)
    (factorsThrough_segmentLift hδ q)

private theorem cutHomotopyMap_compactLiftsProj (u : I) (y : compactLifts q) :
    cutHomotopyMap hδ q (u, compactLiftsProj hδ q y) = segmentLift hδ q (u, y) := by
  have h := ContinuousMap.congr_fun ((isQuotientMap_prodCompactLiftsProj hδ q).lift_comp
    (segmentLift hδ q) (factorsThrough_segmentLift hδ q)) (u, y)
  rw [ContinuousMap.comp_apply, prodCompactLiftsProj_apply] at h
  rw [cutHomotopyMap, h]

/-- The homotopy from the identity of the path component of {lean}`q` to the composite of evaluation
at the first vertex with its homotopy inverse. -/
private def cutHomotopy :
    ContinuousMap.Homotopy (.id (pathComponent q)) ((cutSection hδ q).comp (cutEval q)) where
  toContinuousMap := cutHomotopyMap hδ q
  map_zero_left x := by
    obtain ⟨y, rfl⟩ := surjective_compactLiftsProj hδ q x
    rw [ContinuousMap.toFun_eq_coe, cutHomotopyMap_compactLiftsProj]
    simp only [segmentLift_apply, ContinuousMap.id_apply, compactLiftsProj_apply]
    refine liftPoint_eq_liftPoint hδ q (funext fun i ↦ ?_)
    simp
  map_one_left x := by
    obtain ⟨y, rfl⟩ := surjective_compactLiftsProj hδ q x
    rw [ContinuousMap.toFun_eq_coe, cutHomotopyMap_compactLiftsProj]
    simp only [ContinuousMap.comp_apply, compactLiftsProj_apply, cutEval_liftPoint,
      cutSection_circleMk, segmentLift_apply]
    refine liftPoint_eq_liftPoint hδ q (funext fun i ↦ ?_)
    simp

/-- *Every path component of the distance cut of the flat circle is homotopy equivalent to the
circle*, through evaluation at the first vertex, when every cut-off is less than $`1 / 2`. The
homotopy inverse sends $`\pi t` to the translate $`\pi \circ (y - y_0 + t)` of {lean}`q`, for a lift
$`y` of {lean}`q`
({forward}`TauCeti.FlatTorus.coe_cyclicDistanceCutPathComponentHomotopyEquiv_symm_circleMk`). -/
def cyclicDistanceCutPathComponentHomotopyEquiv : pathComponent q ≃ₕ FlatTorus 1 where
  toFun := cutEval q
  invFun := cutSection hδ q
  left_inv := ⟨(cutHomotopy hδ q).symm⟩
  right_inv := cutEval_comp_cutSection hδ q ▸ .refl _

private theorem cyclicDistanceCutPathComponentHomotopyEquiv_invFun :
    (cyclicDistanceCutPathComponentHomotopyEquiv hδ q).invFun = cutSection hδ q :=
  (rfl)

/-- {name}`TauCeti.FlatTorus.cyclicDistanceCutPathComponentHomotopyEquiv` is evaluation at the first
vertex. -/
@[simp]
theorem cyclicDistanceCutPathComponentHomotopyEquiv_apply (x : pathComponent q) :
    cyclicDistanceCutPathComponentHomotopyEquiv hδ q x =
      (x : cyclicDistanceCut (X := FlatTorus 1) δ).val 0 :=
  (rfl)

/-- The homotopy inverse of {name}`TauCeti.FlatTorus.cyclicDistanceCutPathComponentHomotopyEquiv`
sends $`\pi t` to the translate $`\pi \circ (y - y_0 + t)` of {lean}`q`, for any lift {lean}`y` of
{lean}`q`. -/
theorem coe_cyclicDistanceCutPathComponentHomotopyEquiv_symm_circleMk {k : ℤ}
    {y : Fin (m + 1) → ℝ} (hy : y ∈ cyclicDistanceCutLifts δ k) (hyq : circleMk ∘ y = q.val)
    (t : ℝ) :
    (((cyclicDistanceCutPathComponentHomotopyEquiv hδ q).symm (circleMk t) :
        cyclicDistanceCut (X := FlatTorus 1) δ) : Fin (m + 1) → FlatTorus 1) =
      fun i ↦ circleMk (y i - y 0 + t) := by
  obtain ⟨hy₀, hy₀q⟩ := (exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q).choose_spec
  obtain ⟨n, hn⟩ := exists_eq_add_intCast_of_mem_cyclicDistanceCutLifts hδ hy₀ hy
    (hy₀q.trans hyq.symm)
  rw [← ContinuousMap.HomotopyEquiv.coe_invFun, cyclicDistanceCutPathComponentHomotopyEquiv_invFun,
    cutSection_circleMk, coe_liftPoint]
  funext i
  simp only [comp_apply, baseLift, hn]
  congr 1
  ring

end Cut

/-! ### The broken geodesics on path components -/

section BrokenGeodesic

variable {r : ℝ} (hr : ∀ q : FlatTorus 1, IsNormalDomain 𝓘(ℝ, ℝ¹) (FlatTorus 1) q (ball 0 r))
  (hδr : ∀ i, δ i < r) (hδ : ∀ i, δ i < 1 / 2) (q : cyclicDistanceCut (X := FlatTorus 1) δ)

/-- The closed broken geodesics on the path component of {lean}`q`, with values in the path
component of $`\operatorname{geo}^n(q)`. -/
private def brokenGeodesicPathComponent :
    C(pathComponent q, pathComponent (cyclicDistanceCutBrokenGeodesic hr hδr q)) :=
  ((cyclicDistanceCutBrokenGeodesic hr hδr).comp (.subtypeVal _)).codRestrictPathComponent
    (x₀ := pathComponentSelf q) rfl

private theorem coe_brokenGeodesicPathComponent_apply (x : pathComponent q) :
    (brokenGeodesicPathComponent hr hδr q x : MooreFreeLoopSpace (FlatTorus 1)) =
      cyclicDistanceCutBrokenGeodesic hr hδr x :=
  (ContinuousMap.coe_codRestrictPathComponent_apply _ _ x).trans (ContinuousMap.comp_apply _ _ x)

/-- The broken geodesics commute with evaluation at the base point and at the first vertex. -/
private theorem comp_brokenGeodesicPathComponent :
    (mooreFreeLoopPathComponentHomotopyEquiv
        (cyclicDistanceCutBrokenGeodesic hr hδr q)).toFun.comp
      (brokenGeodesicPathComponent hr hδr q) =
      (cyclicDistanceCutPathComponentHomotopyEquiv hδ q).toFun := by
  ext x
  simp only [ContinuousMap.comp_apply, mooreFreeLoopPathComponentHomotopyEquiv_apply,
    coe_brokenGeodesicPathComponent_apply, cyclicDistanceCutBrokenGeodesic_apply,
    basepoint_brokenGeodesicLoop, cyclicDistanceCutPathComponentHomotopyEquiv_apply]

/-- $`\operatorname{geo}^n \simeq e^{-1} \circ e \circ \operatorname{geo}^n = e^{-1} \circ ev_0` for
the evaluations $`e` at the base point and $`ev_0` at the first vertex. -/
private theorem brokenGeodesicPathComponent_homotopic :
    (brokenGeodesicPathComponent hr hδr q).Homotopic
      ((cyclicDistanceCutPathComponentHomotopyEquiv hδ q).trans
        (mooreFreeLoopPathComponentHomotopyEquiv
          (cyclicDistanceCutBrokenGeodesic hr hδr q)).symm).toFun := by
  have h := ((mooreFreeLoopPathComponentHomotopyEquiv
    (cyclicDistanceCutBrokenGeodesic hr hδr q)).left_inv.symm.comp
      (.refl (brokenGeodesicPathComponent hr hδr q)))
  rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc,
    comp_brokenGeodesicPathComponent hr hδr hδ q] at h
  convert h using 1
  refine ContinuousMap.ext fun x ↦ ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.HomotopyEquiv.coe_invFun]
  exact ContinuousMap.HomotopyEquiv.trans_apply _ _ x

/-- *The closed broken geodesics are a homotopy equivalence on each path component* of the distance
cut of the flat circle, when every cut-off is less than $`1 / 2` and than a radius {lean}`r` at
which every tangent ball is a normal domain: $`\operatorname{geo}^n` restricts to a homotopy
equivalence from the path component of {lean}`q` onto the path component of
$`\operatorname{geo}^n(q)` in the free loop space. Both are homotopy equivalent to the circle by
evaluation, at the first vertex and at the base point
({name}`TauCeti.FlatTorus.cyclicDistanceCutPathComponentHomotopyEquiv`,
{name}`TauCeti.FlatTorus.mooreFreeLoopPathComponentHomotopyEquiv`), and $`\operatorname{geo}^n`
commutes with them.
-/
def cyclicDistanceCutBrokenGeodesicPathComponentHomotopyEquiv :
    pathComponent q ≃ₕ pathComponent (cyclicDistanceCutBrokenGeodesic hr hδr q) :=
  ((cyclicDistanceCutPathComponentHomotopyEquiv hδ q).trans
      (mooreFreeLoopPathComponentHomotopyEquiv _).symm).ofHomotopic
    (brokenGeodesicPathComponent hr hδr q) (brokenGeodesicPathComponent_homotopic hr hδr hδ q)

/-- {name}`TauCeti.FlatTorus.cyclicDistanceCutBrokenGeodesicPathComponentHomotopyEquiv` is the
closed broken geodesic $`\operatorname{geo}^n`. -/
@[simp]
theorem coe_cyclicDistanceCutBrokenGeodesicPathComponentHomotopyEquiv_apply
    (x : pathComponent q) :
    (cyclicDistanceCutBrokenGeodesicPathComponentHomotopyEquiv hr hδr hδ q x :
        MooreFreeLoopSpace (FlatTorus 1)) =
      cyclicDistanceCutBrokenGeodesic hr hδr x := by
  rw [cyclicDistanceCutBrokenGeodesicPathComponentHomotopyEquiv,
    ContinuousMap.HomotopyEquiv.coe_ofHomotopic, coe_brokenGeodesicPathComponent_apply]

end BrokenGeodesic

end TauCeti.FlatTorus
