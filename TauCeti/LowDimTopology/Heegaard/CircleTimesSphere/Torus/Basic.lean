/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
import TauCeti.Topology.Circle.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus-one diagram of $`S^1 \times S^2` drawn on the torus

On the torus $`T^2 = \mathbb{R}^2 / \mathbb{Z}^2` let $`\alpha` be the straight circle $`y = 0` of
direction $`(1, 0)`, and for a real $`\varepsilon` let $`\beta` be the graph of
$`y = \varepsilon \sin(2\pi x)` ({forward}`TauCeti.circleTimesSphereHeight`), both oriented by
increasing $`x`. This is the genus-one Heegaard diagram of $`S^1 \times S^2` recorded
combinatorially by {name}`TauCeti.HeegaardRegionSystem.circleTimesSphere`. This file draws it.

* *Two generators.* For $`0 < |\varepsilon| < 1` the circles meet in exactly the two points
  $`p_0 = (0, 0)` and $`p_1 = (1/2, 0)` ({forward}`TauCeti.circleTimesSphereTorusPoint`,
  {forward}`TauCeti.range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle`,
  {forward}`TauCeti.ncard_range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle`). They
  meet transversally: at $`p_a` the curve $`\beta` has slope $`2\pi \varepsilon (-1)^a \ne 0`
  ({forward}`TauCeti.hasDerivAt_circleTimesSphereHeight_coe_div_two`), so it crosses $`\alpha`
  upwards at one point and downwards at the other.
* *No generators before the isotopy.* The parallel copy of $`\alpha` at height $`1/2` does not meet
  $`\alpha` ({forward}`TauCeti.range_graphCircleMap_half_inter_straightCircle`), and the graphs of
  $`(1 - s) / 2 + s \varepsilon \sin(2\pi x)` form an isotopy of embedded circles from it to
  $`\beta` ({forward}`TauCeti.continuous_circleTimesSphereIsotopy`,
  {forward}`TauCeti.isClosedEmbedding_circleTimesSphereIsotopy`). So the diagram presents the same
  manifold with no generator and with two: the set of generators is not an invariant of the
  three-manifold.
* *First homology.* The circles $`\alpha` and $`\beta` both have class $`(1, 0)` in
  $`H_1(T^2; \mathbb{Z}) = \mathbb{Z}^2` ({name}`TauCeti.torusFirstHomologyEquiv_loopClass`,
  {name}`TauCeti.torusFirstHomologyEquiv_graphCircleLoop`), so they span the subgroup
  $`\langle(1, 0)\rangle` ({forward}`TauCeti.span_classes_circleTimesSphere`), and
  $`H_1(T^2) / \langle[\alpha], [\beta]\rangle = \mathbb{Z}^2 / \langle(1, 0)\rangle \cong \mathbb{Z}`
  through the second coordinate
  ({name (scope := "TauCeti.LowDimTopology.Heegaard.StraightDiagram")}`TauCeti.lensQuotientEquiv`
  for $`p = 0`, $`q = 1`; $`L(0, 1) = S^1 \times S^2`). This is the first homology of
  $`S^1 \times S^2`, by the Mayer–Vietoris sequence of the splitting
  ({name (scope := "TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram")}`TauCeti.circleTimesSphereDiagramQuotientEquiv`).
* *The class $`\varepsilon(p_0, p_1)`.* The loop from $`p_0` to $`p_1` along $`\alpha` and back
  along $`\beta` is null-homologous in the torus
  ({forward}`TauCeti.torusFirstHomologyEquiv_circleTimesSphereLoop`), so the two generators have the
  same class $`\varepsilon(p_0, p_1) = 0`: they lie in the same spin^c structure, the torsion one,
  in agreement with $`\widehat{HF}(S^1 \times S^2) \cong \mathbb{F}_2^2` being supported there.

The comparison with the incidence data
{forward_lean}`TauCeti.HeegaardRegionSystem.circleTimesSphere r` reads its generators and successor
maps off the drawing. The generator at the intersection point $`a` is the point $`p_a`
({forward}`TauCeti.circleTimesSphereGeneratorEquiv`,
{forward}`TauCeti.coe_circleTimesSphereGeneratorEquiv`). Moving from $`p_a` by $`1/2` along
$`\alpha`, or along $`\beta`, reaches $`p_{1-a}`, the successor $`\operatorname{alphaNext}(a)` or
$`\operatorname{betaNext}(a)` ({forward}`TauCeti.circleTimesSphereTorusPoint_add_alphaNext`,
{forward}`TauCeti.graphCircleMap_circleTimesSphereHeight_betaNext`), and the arcs in between contain
no other intersection point ({forward}`TauCeti.circleTimesSphereTorusPoint_add_notMem`,
{forward}`TauCeti.graphCircleMap_circleTimesSphereHeight_add_notMem`). The regions are compared in
{module -checked}`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Region`; the domain
comparison is not treated here.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (Heegaard diagrams), §2.4
  (Definition 2.11 of $`\varepsilon(x, y)`) and §3.1 (the genus-one diagram of $`S^1 \times S^2`).
-/

public section

noncomputable section

open Real Set

namespace TauCeti

/-! ### The attaching circle $`\beta` -/

/-- The function $`\theta \mapsto \varepsilon \sin(2\pi \theta)` on the circle
$`\mathbb{R} / \mathbb{Z}`, whose graph in the torus is the attaching circle $`\beta` of the
genus-one diagram of $`S^1 \times S^2`: {lean}`ε` times the imaginary part of
{forward_lean}`AddCircle.toCircle θ`. -/
def circleTimesSphereHeight (ε : ℝ) : C(UnitAddCircle, ℝ) where
  toFun θ := ε * (AddCircle.toCircle θ : ℂ).im
  continuous_toFun :=
    continuous_const.mul (Complex.continuous_im.comp
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle))

theorem circleTimesSphereHeight_apply (ε : ℝ) (θ : UnitAddCircle) :
    circleTimesSphereHeight ε θ = ε * (AddCircle.toCircle θ : ℂ).im :=
  (rfl)

@[simp]
theorem circleTimesSphereHeight_coe (ε t : ℝ) :
    circleTimesSphereHeight ε (t : UnitAddCircle) = ε * sin (2 * π * t) := by
  rw [circleTimesSphereHeight_apply, AddCircle.im_toCircle_coe, div_one]

/-- The height $`\varepsilon \sin(2\pi t)` is antisymmetric about $`1/2`. -/
theorem circleTimesSphereHeight_coe_one_sub (ε t : ℝ) :
    circleTimesSphereHeight ε ((1 - t : ℝ) : UnitAddCircle) = -circleTimesSphereHeight ε t := by
  rw [circleTimesSphereHeight_coe, circleTimesSphereHeight_coe,
    mul_one_sub, sin_two_pi_sub, mul_neg]

@[simp]
theorem circleTimesSphereHeight_zero (ε : ℝ) : circleTimesSphereHeight ε 0 = 0 := by
  simpa using circleTimesSphereHeight_coe ε 0

theorem abs_circleTimesSphereHeight_le (ε : ℝ) (θ : UnitAddCircle) :
    |circleTimesSphereHeight ε θ| ≤ |ε| := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [circleTimesSphereHeight_coe, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg ε) (abs_sin_le_one _)

/-- *The zeros of the height.* For $`\varepsilon \ne 0`, the function
$`\varepsilon \sin(2\pi \theta)` vanishes exactly at the points $`0` and $`1/2` of the circle. -/
theorem circleTimesSphereHeight_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) {θ : UnitAddCircle} :
    circleTimesSphereHeight ε θ = 0 ↔ θ = 0 ∨ θ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [circleTimesSphereHeight_apply, mul_eq_zero, or_iff_right hε,
    AddCircle.im_toCircle_eq_zero_iff one_ne_zero]

/-- For $`\varepsilon > 0` the height $`\varepsilon \sin(2\pi t)` is positive for $`0 < t < 1/2`:
there $`\beta` lies above $`\alpha`. -/
theorem circleTimesSphereHeight_coe_pos {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < circleTimesSphereHeight ε t := by
  rw [circleTimesSphereHeight_coe]
  exact mul_pos hε (sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, ht.1])
    (by nlinarith [pi_pos, ht.2]))

/-- For $`\varepsilon > 0` the height $`\varepsilon \sin(2\pi t)` is negative for $`1/2 < t < 1`:
there $`\beta` lies below $`\alpha`. -/
theorem circleTimesSphereHeight_coe_neg {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (ht : t ∈ Ioo (1 / 2 : ℝ) 1) : circleTimesSphereHeight ε t < 0 := by
  rw [circleTimesSphereHeight_coe, show 2 * π * t = 2 * π * (t - 1 / 2) + π by ring, sin_add_pi]
  exact mul_neg_of_pos_of_neg hε (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi
    (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])))

/-! ### The two intersection points -/

/-- The intersection points $`p_0 = (0, 0)` and $`p_1 = (1/2, 0)` of the attaching circles of the
genus-one diagram of $`S^1 \times S^2`: the point $`(a / 2, 0)` of the torus. -/
def circleTimesSphereTorusPoint (a : Fin 2) : UnitAddTorus (Fin 2) :=
  ![(((a : ℕ) / 2 : ℝ) : UnitAddCircle), 0]

@[simp]
theorem circleTimesSphereTorusPoint_apply_zero (a : Fin 2) :
    circleTimesSphereTorusPoint a 0 = (((a : ℕ) / 2 : ℝ) : UnitAddCircle) :=
  (rfl)

@[simp]
theorem circleTimesSphereTorusPoint_apply_one (a : Fin 2) : circleTimesSphereTorusPoint a 1 = 0 :=
  (rfl)

@[simp]
theorem circleTimesSphereTorusPoint_zero : circleTimesSphereTorusPoint 0 = 0 := by
  ext i
  fin_cases i <;> simp [circleTimesSphereTorusPoint]

@[simp]
theorem circleTimesSphereTorusPoint_one :
    circleTimesSphereTorusPoint 1 = ![((1 / 2 : ℝ) : UnitAddCircle), 0] := by
  simp [circleTimesSphereTorusPoint]

theorem circleTimesSphereTorusPoint_injective : Function.Injective circleTimesSphereTorusPoint := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact (AddCircle.coe_half_period_ne_zero one_ne_zero
      (by simpa using (congrFun h 0).symm)).elim
  · exact (AddCircle.coe_half_period_ne_zero one_ne_zero (by simpa using congrFun h 0)).elim
  · rfl

/-- The height $`\varepsilon \sin(2\pi \theta)` vanishes over $`a / 2`. -/
theorem circleTimesSphereHeight_coe_div_two (ε : ℝ) (a : Fin 2) :
    circleTimesSphereHeight ε (((a : ℕ) / 2 : ℝ) : UnitAddCircle) = 0 := by
  rw [circleTimesSphereHeight_coe, show 2 * π * ((a : ℕ) / 2 : ℝ) = (a : ℕ) * π by ring,
    sin_nat_mul_pi, mul_zero]

/-- The point $`p_a` is the point of $`\beta` over $`a / 2`. -/
theorem graphCircleMap_circleTimesSphereHeight_coe_div_two (ε : ℝ) (a : Fin 2) :
    graphCircleMap (circleTimesSphereHeight ε) (((a : ℕ) / 2 : ℝ) : UnitAddCircle) =
      circleTimesSphereTorusPoint a := by
  have h := circleTimesSphereHeight_coe_div_two ε a
  ext i
  fin_cases i <;> simp [circleTimesSphereTorusPoint, h, -circleTimesSphereHeight_coe]

/-- *The generators of the diagram of $`S^1 \times S^2`.* For $`0 < |\varepsilon| < 1`, the graph
$`\beta` of $`\varepsilon \sin(2\pi x)` meets the straight circle $`\alpha = \{y = 0\}` exactly in
the two points $`(0, 0)` and $`(1/2, 0)`. -/
theorem range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle {ε : ℝ} (hε : ε ≠ 0)
    (hε₁ : |ε| < 1) :
    range (graphCircleMap (circleTimesSphereHeight ε)) ∩ straightCircle UnitAddCircle ![1, 0] =
      range circleTimesSphereTorusPoint := by
  have h₀ : graphCircleMap (circleTimesSphereHeight ε) 0 = circleTimesSphereTorusPoint 0 := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 0
  have h₁ : graphCircleMap (circleTimesSphereHeight ε) ((1 / 2 : ℝ) : UnitAddCircle) =
      circleTimesSphereTorusPoint 1 := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 1
  have hzero : {θ | circleTimesSphereHeight ε θ = 0} = {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
    ext θ
    exact circleTimesSphereHeight_eq_zero_iff hε
  rw [range_graphCircleMap_inter_straightCircle_of_abs_lt_one
      fun θ ↦ (abs_circleTimesSphereHeight_le ε θ).trans_lt hε₁,
    hzero, image_pair, h₀, h₁]
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- For $`0 < |\varepsilon| < 1`, the attaching circles of the diagram of $`S^1 \times S^2` meet in
two points. -/
theorem ncard_range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle {ε : ℝ}
    (hε : ε ≠ 0) (hε₁ : |ε| < 1) :
    (range (graphCircleMap (circleTimesSphereHeight ε)) ∩
      straightCircle UnitAddCircle ![1, 0]).ncard = 2 := by
  rw [range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle hε hε₁,
    ncard_range_of_injective circleTimesSphereTorusPoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- *Transversality.* Over $`a / 2` the curve $`\beta` has slope $`2\pi \varepsilon (-1)^a`, so for
$`\varepsilon \ne 0` it crosses the horizontal circle $`\alpha` transversally at $`p_a`, upwards at
one of the two points and downwards at the other. -/
theorem hasDerivAt_circleTimesSphereHeight_coe_div_two (ε : ℝ) (a : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ circleTimesSphereHeight ε t) (2 * π * ε * (-1) ^ (a : ℕ))
      ((a : ℕ) / 2) := by
  have h := (((hasDerivAt_id' ((a : ℕ) / 2 : ℝ)).const_mul (2 * π)).sin).const_mul ε
  simp only [circleTimesSphereHeight_coe]
  convert h using 1
  rw [show 2 * π * ((a : ℕ) / 2 : ℝ) = (a : ℕ) * π by ring, cos_nat_mul_pi]
  ring

/-! ### The isotopy from a parallel copy of $`\alpha` -/

/-- *Before the isotopy there are no generators.* The parallel copy of $`\alpha` at height $`1/2`
does not meet $`\alpha`. -/
theorem range_graphCircleMap_half_inter_straightCircle :
    range (graphCircleMap fun _ ↦ (1 / 2 : ℝ)) ∩ straightCircle UnitAddCircle ![1, 0] = ∅ :=
  range_graphCircleMap_const_inter_straightCircle (AddCircle.coe_half_period_ne_zero one_ne_zero)

/-- The isotopy from the parallel copy of $`\alpha` at height $`1/2` to the attaching circle
$`\beta`: at the time {lean}`s` it is the graph of $`(1 - s) / 2 + s \varepsilon \sin(2\pi x)`. -/
def circleTimesSphereIsotopy (ε s : ℝ) : UnitAddCircle → UnitAddTorus (Fin 2) :=
  graphCircleMap fun θ ↦ AffineMap.lineMap (1 / 2) (circleTimesSphereHeight ε θ) s

/-- At the time {lean}`s` the isotopy is the graph of
$`\operatorname{lineMap}(1/2, \varepsilon \sin(2\pi x), s)`. -/
theorem circleTimesSphereIsotopy_apply (ε s : ℝ) (θ : UnitAddCircle) :
    circleTimesSphereIsotopy ε s θ =
      graphCircleMap (fun θ ↦ AffineMap.lineMap (1 / 2) (circleTimesSphereHeight ε θ) s) θ :=
  (rfl)

/-- The stages of the isotopy depend jointly continuously on the time $`s` and the point $`\theta`.
-/
theorem continuous_circleTimesSphereIsotopy (ε : ℝ) :
    Continuous fun p : ℝ × UnitAddCircle ↦ circleTimesSphereIsotopy ε p.1 p.2 :=
  continuous_graphCircleMap_lineMap continuous_const (circleTimesSphereHeight ε).continuous

/-- Every stage of the isotopy is an embedded circle. -/
theorem isClosedEmbedding_circleTimesSphereIsotopy (ε s : ℝ) :
    Topology.IsClosedEmbedding (circleTimesSphereIsotopy ε s) :=
  isClosedEmbedding_graphCircleMap (by fun_prop)

/-- The isotopy starts at the parallel copy of $`\alpha` at height $`1/2`. -/
@[simp]
theorem circleTimesSphereIsotopy_zero (ε : ℝ) :
    circleTimesSphereIsotopy ε 0 = graphCircleMap fun _ ↦ (1 / 2 : ℝ) := by
  simp [circleTimesSphereIsotopy]

/-- The isotopy ends at the attaching circle $`\beta`. -/
@[simp]
theorem circleTimesSphereIsotopy_one (ε : ℝ) :
    circleTimesSphereIsotopy ε 1 = graphCircleMap (circleTimesSphereHeight ε) := by
  simp [circleTimesSphereIsotopy]

/-! ### First homology and the class $`\varepsilon(p_0, p_1)` -/

/-- *The classes of the attaching circles.* The circles $`\alpha` and $`\beta` both have class
$`(1, 0)` in $`H_1(T^2; \mathbb{Z}) = \mathbb{Z}^2`, so they span the subgroup
$`\langle(1, 0)\rangle`, and $`H_1(T^2) / \langle[\alpha], [\beta]\rangle` is
$`\mathbb{Z}^2 / \langle(1, 0)\rangle \cong \mathbb{Z}`
({name (scope := "TauCeti.LowDimTopology.Heegaard.StraightDiagram")}`TauCeti.lensQuotientEquiv` with
$`p = 0`, $`q = 1`). -/
theorem span_classes_circleTimesSphere (ε : ℝ) :
    Submodule.span ℤ
        {torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
          (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
            (X := TopCat.of (UnitAddTorus (Fin 2))) (torusLoop (fun _ ↦ (1 : ℝ)) ![1, 0]))),
        torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
          (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
            (X := TopCat.of (UnitAddTorus (Fin 2)))
            (graphCircleLoop (circleTimesSphereHeight ε) (circleTimesSphereHeight_zero ε))))} =
      Submodule.span ℤ {![1, 0]} := by
  rw [torusFirstHomologyEquiv_loopClass, torusFirstHomologyEquiv_graphCircleLoop, pair_eq_singleton]

/-- The arc of $`\alpha` from $`p_0 = (0, 0)` to $`p_1 = (1/2, 0)`, in the direction of increasing
$`x`. -/
def circleTimesSphereAlphaArc :
    Path (0 : UnitAddTorus (Fin 2)) (circleTimesSphereTorusPoint 1) where
  toFun t := ![(((t : ℝ) / 2 : ℝ) : UnitAddCircle), 0]
  continuous_toFun := by fun_prop
  source' := by
    ext i
    fin_cases i <;> simp
  target' := by simp

@[simp]
theorem circleTimesSphereAlphaArc_apply (t : unitInterval) :
    circleTimesSphereAlphaArc t = ![(((t : ℝ) / 2 : ℝ) : UnitAddCircle), 0] :=
  (rfl)

/-- The arc of $`\beta` from $`p_0 = (0, 0)` to $`p_1 = (1/2, 0)`, in the direction of increasing
$`x`. -/
def circleTimesSphereBetaArc (ε : ℝ) :
    Path (0 : UnitAddTorus (Fin 2)) (circleTimesSphereTorusPoint 1) where
  toFun t := graphCircleMap (circleTimesSphereHeight ε) (((t : ℝ) / 2 : ℝ) : UnitAddCircle)
  continuous_toFun :=
    (continuous_graphCircleMap (circleTimesSphereHeight ε).continuous).comp (by fun_prop)
  source' := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 0
  target' := by
    simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 1

@[simp]
theorem circleTimesSphereBetaArc_apply (ε : ℝ) (t : unitInterval) :
    circleTimesSphereBetaArc ε t =
      graphCircleMap (circleTimesSphereHeight ε) (((t : ℝ) / 2 : ℝ) : UnitAddCircle) :=
  (rfl)

/-- The loop from $`p_0` to $`p_1` along $`\alpha` and back to $`p_0` along $`\beta`, whose class
modulo the classes of $`\alpha` and $`\beta` is $`\varepsilon(p_0, p_1)`. -/
def circleTimesSphereLoop (ε : ℝ) : Path (0 : UnitAddTorus (Fin 2)) 0 :=
  circleTimesSphereAlphaArc.trans (circleTimesSphereBetaArc ε).symm

/-- The loop {name}`TauCeti.circleTimesSphereLoop` is the arc of $`\alpha` followed by the arc of
$`\beta` run backwards. -/
theorem circleTimesSphereLoop_def (ε : ℝ) :
    circleTimesSphereLoop ε = circleTimesSphereAlphaArc.trans (circleTimesSphereBetaArc ε).symm :=
  (rfl)

/-- The lift to $`\mathbb{R}^2` of the loop {name}`TauCeti.circleTimesSphereLoop`: the segment from
$`0` to $`(1/2, 0)` followed by the arc $`t \mapsto (t / 2, \varepsilon \sin(\pi t))` run backwards.
-/
private def circleTimesSphereLoopLift (ε : ℝ) :
    Path (0 : Fin 2 → ℝ) fun i ↦ ((0 : Fin 2 → ℤ) i : ℝ) * 1 :=
  let L₁ : Path (0 : Fin 2 → ℝ) ![1 / 2, 0] :=
    { toFun t := ![(t : ℝ) / 2, 0]
      continuous_toFun := by fun_prop
      source' := by
        ext i
        fin_cases i <;> simp
      target' := by simp }
  let L₂ : Path (0 : Fin 2 → ℝ) ![1 / 2, 0] :=
    { toFun t := ![(t : ℝ) / 2, ε * sin (2 * π * ((t : ℝ) / 2))]
      continuous_toFun := by fun_prop
      source' := by
        ext i
        fin_cases i <;> simp
      target' := by
        ext i
        fin_cases i
        · simp
        · simp [show (2 : ℝ) * π * 2⁻¹ = π by ring] }
  (L₁.trans L₂.symm).cast rfl (by ext; simp)

/-- *The two generators have the same class.* The loop from $`p_0` to $`p_1` along $`\alpha` and
back along $`\beta` is null-homologous in the torus. So $`\varepsilon(p_0, p_1) = 0`: the two
generators of the diagram of $`S^1 \times S^2` lie in the same spin^c structure. -/
theorem torusFirstHomologyEquiv_circleTimesSphereLoop (ε : ℝ) :
    torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
          (X := TopCat.of (UnitAddTorus (Fin 2))) (circleTimesSphereLoop ε))) = 0 := by
  rw [loopClass_eq_loopClass_torusLoop_of_lift (p := fun _ ↦ 1) ℤ (circleTimesSphereLoopLift ε),
    torusFirstHomologyEquiv_loopClass]
  intro s
  ext i
  simp only [circleTimesSphereLoop, circleTimesSphereLoopLift, Path.cast_coe, Path.trans_apply,
    Path.symm_apply]
  split_ifs <;> fin_cases i <;> simp [circleTimesSphereAlphaArc, circleTimesSphereBetaArc]

/-! ### Comparison with the incidence data -/

/-- *The generators of the incidence data are the intersection points.* The generator of
{lean}`TauCeti.HeegaardRegionSystem.circleTimesSphere r` at the intersection point $`a` corresponds
to the point $`p_a` of the drawn diagram with $`0 < |\varepsilon| < 1`. -/
def circleTimesSphereGeneratorEquiv (r : Fin 3) {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1) :
    (HeegaardRegionSystem.circleTimesSphere r).Generator ≃
      ↥(range (graphCircleMap (circleTimesSphereHeight ε)) ∩
        straightCircle UnitAddCircle ![1, 0]) :=
  (Equiv.ofBijective _ (HeegaardRegionSystem.circleTimesSphereGenerator_bijective r)).symm.trans
    ((Equiv.ofInjective _ circleTimesSphereTorusPoint_injective).trans
      (Set.equivOfEq
        (range_graphCircleMap_circleTimesSphereHeight_inter_straightCircle hε hε₁).symm))

/-- The equivalence {name}`TauCeti.circleTimesSphereGeneratorEquiv` sends the generator
$`\operatorname{circleTimesSphereGenerator}(r, a)` at the intersection point {lean}`a` to the point
$`p_a = (a / 2, 0)`. -/
theorem coe_circleTimesSphereGeneratorEquiv (r : Fin 3) {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1)
    (a : Fin 2) :
    (circleTimesSphereGeneratorEquiv r hε hε₁
        (HeegaardRegionSystem.circleTimesSphereGenerator r a) : UnitAddTorus (Fin 2)) =
      circleTimesSphereTorusPoint a := by
  simp only [circleTimesSphereGeneratorEquiv, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply,
    Set.equivOfEq_apply, Equiv.ofInjective_apply]

/-- *The successor along $`\alpha`.* Moving from $`p_a` by $`1/2` along $`\alpha` reaches the
successor $`\operatorname{alphaNext}(a)` of {lean}`a` in the incidence data. -/
theorem circleTimesSphereTorusPoint_add_alphaNext (r : Fin 3) (a : Fin 2) :
    circleTimesSphereTorusPoint a + ![((1 / 2 : ℝ) : UnitAddCircle), 0] =
      circleTimesSphereTorusPoint ((HeegaardRegionSystem.circleTimesSphere r).alphaNext a) := by
  rw [HeegaardRegionSystem.circleTimesSphere_alphaNext]
  fin_cases a
  · simp
  · ext i
    -- The point `1/2` of `ℝ / ℤ` has order two.
    have h : ((2⁻¹ : ℝ) : UnitAddCircle) + ((2⁻¹ : ℝ) : UnitAddCircle) = 0 := by
      rw [← AddCircle.coe_add]
      norm_num [AddCircle.coe_period]
    fin_cases i <;> simp [h]

/-- *The successor along $`\beta`.* Moving from $`p_a` by $`1/2` along $`\beta`, the graph of
$`\varepsilon \sin(2\pi x)`, reaches the successor $`\operatorname{betaNext}(a)` of {lean}`a` in the
incidence data. -/
theorem graphCircleMap_circleTimesSphereHeight_betaNext (r : Fin 3) (ε : ℝ) (a : Fin 2) :
    graphCircleMap (circleTimesSphereHeight ε)
        ((((a : ℕ) / 2 + 1 / 2 : ℝ)) : UnitAddCircle) =
      circleTimesSphereTorusPoint ((HeegaardRegionSystem.circleTimesSphere r).betaNext a) := by
  rw [HeegaardRegionSystem.circleTimesSphere_betaNext]
  fin_cases a
  · simpa using graphCircleMap_circleTimesSphereHeight_coe_div_two ε 1
  · simp only [Fin.mk_one, Equiv.swap_apply_right]
    rw [← graphCircleMap_circleTimesSphereHeight_coe_div_two ε 0]
    congr 1
    norm_num [AddCircle.coe_period]

/-- For $`\varepsilon \ne 0` and $`0 < t < 1/2`, the height of $`\beta` over $`a / 2 + t` does not
vanish. -/
theorem circleTimesSphereHeight_add_ne_zero {ε : ℝ} (hε : ε ≠ 0) (a : Fin 2) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    circleTimesSphereHeight ε ((((a : ℕ) / 2 + t : ℝ)) : UnitAddCircle) ≠ 0 := by
  rw [circleTimesSphereHeight_coe, show 2 * π * ((a : ℕ) / 2 + t) = 2 * π * t + (a : ℕ) * π by ring,
    sin_add_nat_mul_pi]
  have hsin : 0 < sin (2 * π * t) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
  exact mul_ne_zero hε (mul_ne_zero (pow_ne_zero _ (by norm_num)) hsin.ne')

/-- *No intersection point inside the arcs of $`\beta`.* For $`0 < |\varepsilon| < 1` and
$`0 < t < 1/2`, the point of $`\beta` over $`a / 2 + t`, strictly between $`p_a` and its successor,
is not on $`\alpha`. -/
theorem graphCircleMap_circleTimesSphereHeight_add_notMem {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1)
    (a : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    graphCircleMap (circleTimesSphereHeight ε) ((((a : ℕ) / 2 + t : ℝ)) : UnitAddCircle) ∉
      straightCircle UnitAddCircle ![1, 0] := by
  rw [graphCircleMap_mem_straightCircle_iff_of_abs_lt_one
    ((abs_circleTimesSphereHeight_le ε _).trans_lt hε₁)]
  exact circleTimesSphereHeight_add_ne_zero hε a ht

/-- *No intersection point inside the arcs of $`\alpha`.* For $`0 < |\varepsilon| < 1` and
$`0 < t < 1/2`, the point $`p_a + (t, 0)` of $`\alpha`, strictly between $`p_a` and its successor,
is not on $`\beta`. -/
theorem circleTimesSphereTorusPoint_add_notMem {ε : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| < 1) (a : Fin 2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    circleTimesSphereTorusPoint a + ![(t : UnitAddCircle), 0] ∉
      range (graphCircleMap (circleTimesSphereHeight ε)) := by
  rintro ⟨θ, hθ⟩
  have h₀ : θ = ((((a : ℕ) / 2 + t : ℝ)) : UnitAddCircle) := by
    simpa [circleTimesSphereTorusPoint] using congrFun hθ 0
  refine graphCircleMap_circleTimesSphereHeight_add_notMem hε hε₁ a ht ?_
  rw [← h₀, hθ, mem_straightCircle_one_zero_iff]
  simp [circleTimesSphereTorusPoint]

end TauCeti
