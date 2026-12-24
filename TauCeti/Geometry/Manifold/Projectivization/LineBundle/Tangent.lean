/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.CoordLine
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Canonical
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The tangent bundle of projective space along a line is $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`

Let $`\mathbb{k}` be a complete nontrivially normed field and
$`\mathcal{l} : \mathbb{P}^1 \to \mathbb{P}^{m+1}` the coordinate line
$`[v_0 : v_1] \mapsto [v_0 : v_1 : 0 : \cdots : 0]` ({name}`Projectivization.coordLine`). This file
proves that the pullback $`\mathcal{l}^* T\mathbb{P}^{m+1}` of the tangent bundle is the split
bundle $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` on $`\mathbb{P}^1`
({name}`Projectivization.twistSumCore` of {forward}`Projectivization.lineTwist` at $`m`, the summand
$`0` being $`\mathcal{O}(2)` and the others $`\mathcal{O}(1)`), as analytic vector bundles
({forward}`Projectivization.coordLineTangentDiffeomorph`). For $`\mathbb{k} = \mathbb{C}` this is
the holomorphic splitting
$`\mathcal{l}^* T\mathbb{CP}^n \cong \mathcal{O}(2) \oplus \mathcal{O}(1)^{n-1}`. In every chart,
the summand $`\mathcal{O}(2)` is the coordinate along the line and the summands $`\mathcal{O}(1)`
are the coordinates normal to it. For $`m = 0` the line is the identity of $`\mathbb{P}^1`, and the
statement is $`T\mathbb{P}^1 \cong \mathcal{O}(2)`. The same splitting then holds along every line
of $`\mathbb{P}^{m+1}`.

*Coordinates along the line.* For $`a \in \{0, 1\}`, the standard affine chart $`a` of
$`\mathbb{P}^{m+1}` has the coordinates $`v_j / v_a` for $`j \ne a`. On the line its first
coordinate is $`v_b / v_a`, for the other index $`b` of the line, and its normal coordinates vanish
({name}`Projectivization.affineChart_castLE_coordLine`). At a point of the line, the derivative of
the change from the chart $`a` to the chart $`b \ne a` is the diagonal matrix
$`(-t^2, t, \ldots, t)` with $`t = v_a / v_b`
({name}`Projectivization.hasFDerivAt_affineChart_castLE_symm_trans`,
{forward}`Projectivization.tangentCoordChange_coordLineCenter`). Up to the sign $`-1` on the tangent
coordinate, these are the transitions $`t^2` of $`\mathcal{O}(2)` and $`t` of $`\mathcal{O}(1)`.

*The isomorphism.* As for the canonical bundle of $`\mathbb{P}^1`
({name}`Projectivization.twistEquivCanonicalBundle`), the sign is absorbed by the signs
$`\varepsilon_a` of the Euler form ({name}`Projectivization.eulerFormSign`): reading a tangent
vector of $`\mathbb{P}^{m+1}` at a point of the line in the chart $`a`, and multiplying its tangent
coordinate by $`\varepsilon_a`, gives a vector of $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` in the
frame of the chart $`a`, and this does not depend on $`a`
({forward}`Projectivization.twistSumCore_coordChange_lineFrameSign_mul`). These fibrewise
isomorphisms ({forward}`Projectivization.coordLineTangentEquiv`) are analytic in the trivializations
({forward}`Projectivization.contMDiff_coordLineTangentEquiv`), so they form an analytic
diffeomorphism of total spaces over $`\mathbb{P}^1`.

*Every line.* A line of $`\mathbb{P}^{m+1}` is a map $`\mathcal{l}' : [v] \mapsto [f v]` for an
injective linear map $`f : \mathbb{k}^2 \to \mathbb{k}^{m+2}`. It is the image
$`A \circ \mathcal{l}` of the coordinate line under the projective transformation of a linear
automorphism $`A` of $`\mathbb{k}^{m+2}` with $`A \circ \iota = f`, for the inclusion $`\iota` of
the first two coordinates ({name}`TauCeti.exists_linearEquiv_comp_eq_of_injective`). The
differential of that transformation identifies $`\mathcal{l}^* T\mathbb{P}^{m+1}` with
$`\mathcal{l}'^* T\mathbb{P}^{m+1}` ({name}`Diffeomorph.pullbackTangentDiffeomorph`), so
$`\mathcal{l}'^* T\mathbb{P}^{m+1}` is $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` as well
({forward}`Projectivization.lineTangentDiffeomorph`,
{forward}`Projectivization.exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist`).

Combined with the vanishing $`H^1(\mathbb{CP}^1, \mathcal{O}(k)) = 0` for $`k \ge -1`, the splitting
$`\mathcal{l}'^* T\mathbb{CP}^n \cong \mathcal{O}(2) \oplus \mathcal{O}(1)^{n-1}` gives
$`H^1(\mathbb{CP}^1, \mathcal{l}'^* T\mathbb{CP}^n) = 0` along every line $`\mathcal{l}'`
({name (scope := "TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Tangent")}`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_map_tangentSpace`,
in {module -checked}`TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Tangent`). For
the coordinate line this is
{name (scope := "TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Tangent")}`Projectivization.isZero_holomorphicSectionCechCohomology_one_coordLineTangentSpace`.
This group is the cokernel of the linearized Cauchy–Riemann operator along $`\mathcal{l}'`, so its
vanishing makes every line regular as a holomorphic sphere in $`\mathbb{CP}^n`.

## Main declarations

* {forward_lean}`Projectivization.lineTwist m`: the twists $`(2, 1, \ldots, 1)` of
  $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`.
* {forward}`Projectivization.tangentCoordChange_coordLineCenter`: the tangent coordinate changes of
  $`\mathbb{P}^{m+1}` between the charts of the line, at the points of the line.
* {forward}`Projectivization.coordLineTangentEquiv`: the fibrewise isomorphisms
  $`T_{\mathcal{l} x}\mathbb{P}^{m+1} \simeq (\mathcal{O}(2) \oplus \mathcal{O}(1)^m)_x`.
* {forward}`Projectivization.coordLineTangentDiffeomorph`: the analytic diffeomorphism of total
  spaces $`\mathcal{l}^* T\mathbb{P}^{m+1} \simeq \mathcal{O}(2) \oplus \mathcal{O}(1)^m` over
  $`\mathbb{P}^1`.
* {forward}`Projectivization.lineTangentDiffeomorph`: the analytic diffeomorphism of total spaces
  $`\mathcal{l}'^* T\mathbb{P}^{m+1} \simeq \mathcal{O}(2) \oplus \mathcal{O}(1)^m` over
  $`\mathbb{P}^1` along the image $`\mathcal{l}'` of the coordinate line under a projective linear
  transformation.
* {forward}`Projectivization.exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist`:
  along every line $`\mathcal{l}'` of $`\mathbb{P}^{m+1}`, the bundles
  $`\mathcal{l}'^* T\mathbb{P}^{m+1}` and $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` are isomorphic
  analytic vector bundles.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0, §5 and
  Chapter 1, §1 (the tangent bundle of projective space).
* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS, 1997, Lemma 10 (the
  vanishing of $`H^1(C, \mu^* T_X)` for genus-zero maps to convex targets such as $`\mathbb{P}^r`).
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℕ)

/-! ### The tangent coordinate changes along the coordinate line -/

section TangentCoordChange

variable {m}

/-- *The tangent coordinate changes along the line.* At a point {lean}`x` of the line in the affine
opens $`a \ne b` of $`\mathbb{P}^1`, the derivative of the change from the chart {lean}`a` to the
chart {lean}`b` of $`\mathbb{P}^{m+1}` is the diagonal matrix $`(-t^2, t, \ldots, t)`, for the
transition $`t = x_a / x_b` of $`\mathcal{O}(1)`. -/
theorem tangentCoordChange_coordLineCenter {a b : Fin 2} (hab : a ≠ b) {x : ℙ 𝕜 (Fin 2 → 𝕜)}
    (ha : x ∈ affineOpen a) (hb : x ∈ affineOpen b) :
    tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineCenter a) (coordLineCenter b)
        (coordLine m x) =
      ContinuousLinearMap.mul 𝕜 (Fin (m + 1) → 𝕜)
        (Fin.cons (-(twistTransition 1 a b x ^ 2)) fun _ ↦ twistTransition 1 a b x) := by
  have hz : x.rep b / x.rep a ≠ 0 :=
    div_ne_zero ((mem_affineOpen_iff b x).1 hb) ((mem_affineOpen_iff a x).1 ha)
  have hd := (hasFDerivAt_affineChart_castLE_symm_trans (m := m) hab hz).fderiv
  rw [PartialEquiv.coe_trans] at hd
  have hchart : tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineCenter a) (coordLineCenter b)
      (coordLine m x) = fderiv 𝕜 (affineChart (Fin.castLE (Nat.le_add_left 2 m) b) ∘
        (affineChart (Fin.castLE (Nat.le_add_left 2 m) a)).symm)
        (affineChart (Fin.castLE (Nat.le_add_left 2 m) a) (coordLine m x)) := by
    simp [chartAt_coordLineCenter]
  rw [hchart, affineChart_castLE_coordLine hab, hd, twistTransition_def, zpow_one, inv_div]

end TangentCoordChange

/-! ### The frames of $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` -/

section Frame

variable {m}

variable (m) in
/-- The twists $`(2, 1, \ldots, 1)` of the split bundle $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` on
$`\mathbb{P}^1`. -/
def lineTwist : Fin (m + 1) → ℤ :=
  Fin.cons 2 fun _ ↦ 1

@[simp]
theorem lineTwist_zero : lineTwist m 0 = 2 :=
  (rfl)

@[simp]
theorem lineTwist_succ (l : Fin m) : lineTwist m l.succ = 1 :=
  (rfl)

/-- The sign $`(\varepsilon_a, 1, \ldots, 1)` relating the coordinates of a tangent vector in the
chart {lean}`a` of $`\mathbb{P}^{m+1}` to those of the corresponding vector of
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` in the frame of the chart {lean}`a`: the tangent
coordinate carries the sign $`\varepsilon_a = \operatorname{eulerFormSign}(a)` of the Euler form, as
in the isomorphism $`\mathcal{O}(-2) \simeq K_{\mathbb{P}}^1`. -/
def lineFrameSign (a : Fin 2) : Fin (m + 1) → 𝕜 :=
  Fin.cons (eulerFormSign a) 1

@[simp]
theorem lineFrameSign_zero (a : Fin 2) : lineFrameSign (𝕜 := 𝕜) (m := m) a 0 = eulerFormSign a :=
  (rfl)

@[simp]
theorem lineFrameSign_succ (a : Fin 2) (l : Fin m) : lineFrameSign (𝕜 := 𝕜) a l.succ = 1 :=
  (rfl)

/-- The sign of a frame is an involution. -/
theorem lineFrameSign_mul_self (a : Fin 2) :
    lineFrameSign (𝕜 := 𝕜) (m := m) a * lineFrameSign a = 1 := by
  funext l
  refine Fin.cases ?_ (fun l ↦ ?_) l <;> simp [eulerFormSign_mul_self]

/-- *The frames agree.* At a point {lean}`x` of the line in the affine opens {lean}`a` and {lean}`b`
of $`\mathbb{P}^1`, reading a tangent vector of $`\mathbb{P}^{m+1}` in the chart {lean}`a` and
multiplying it by the sign of the frame {lean}`a` gives the vector of
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` whose coordinates in the frame {lean}`b` are those of the
tangent vector in the chart {lean}`b`, multiplied by the sign of the frame {lean}`b`. -/
theorem twistSumCore_coordChange_lineFrameSign_mul {a b : Fin 2} {x : ℙ 𝕜 (Fin 2 → 𝕜)}
    (ha : x ∈ affineOpen a) (hb : x ∈ affineOpen b) (w : Fin (m + 1) → 𝕜) :
    (twistSumCore (lineTwist m)).coordChange a b x (lineFrameSign a * w) =
      lineFrameSign b *
        tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineCenter a) (coordLineCenter b)
          (coordLine m x) w := by
  rcases eq_or_ne a b with rfl | hab
  · rw [tangentCoordChange_self (by rw [extChartAt_source]; exact
        coordLine_mem_chartAt_coordLineCenter_source ha),
      (twistSumCore (lineTwist m)).coordChange_self _ _ (by rwa [twistSumCore_baseSet])]
  rw [tangentCoordChange_coordLineCenter hab ha hb]
  funext l
  have hab' := eulerFormSign_mul_of_ne (𝕜 := 𝕜) hab
  have hb' := eulerFormSign_mul_self (𝕜 := 𝕜) b
  refine Fin.cases ?_ (fun l ↦ ?_) l
  · simp only [twistSumCore_coordChange_apply, lineTwist_zero, Pi.mul_apply, lineFrameSign_zero,
      Fin.cons_zero, ContinuousLinearMap.mul_apply']
    rw [show (2 : ℤ) = 1 + 1 from rfl, twistTransition_add 1 1 ha hb]
    linear_combination (twistTransition 1 a b x * twistTransition 1 a b x * w 0) *
      (eulerFormSign b * hab' - eulerFormSign a * hb')
  · simp

end Frame

/-! ### The isomorphism -/

section Equiv

variable {m}

/-- The bundled analytic coordinate line, along which the tangent bundle of $`\mathbb{P}^{m+1}` is
pulled back. -/
def coordLineContMDiffMap :
    C^ω⟮𝓘(𝕜, Fin 1 → 𝕜), ℙ 𝕜 (Fin 2 → 𝕜); 𝓘(𝕜, Fin (m + 1) → 𝕜), ℙ 𝕜 (Fin (m + 2) → 𝕜)⟯ :=
  ⟨coordLine m, contMDiff_coordLine m ω⟩

/-- The bundled coordinate line is the coordinate line. -/
@[simp]
theorem coe_coordLineContMDiffMap : ⇑(coordLineContMDiffMap (𝕜 := 𝕜) (m := m)) = coordLine m :=
  (rfl)

variable (𝕜 m) in
/-- The pullback $`\mathcal{l}^* T\mathbb{P}^{m+1}` of the tangent bundle of $`\mathbb{P}^{m+1}`
along the coordinate line $`\mathcal{l}`: its fibre at $`x \in \mathbb{P}^1` is the tangent space of
$`\mathbb{P}^{m+1}` at $`\mathcal{l} x`. -/
abbrev CoordLineTangentSpace : ℙ 𝕜 (Fin 2 → 𝕜) → Type _ :=
  (coordLineContMDiffMap (𝕜 := 𝕜) (m := m) : ℙ 𝕜 (Fin 2 → 𝕜) → ℙ 𝕜 (Fin (m + 2) → 𝕜)) *ᵖ
    (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜))

/-- The tangent vector of $`\mathbb{P}^{m+1}` at $`\mathcal{l} x` read in the frame of the preferred
chart $`a` of {lean}`x`: its coordinates in the chart $`a` of $`\mathbb{P}^{m+1}`, with the tangent
coordinate multiplied by $`\varepsilon_a`. -/
private def coordLineTangentMap (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    (Fin (m + 1) → 𝕜) →L[𝕜] (Fin (m + 1) → 𝕜) :=
  (ContinuousLinearMap.mul 𝕜 (Fin (m + 1) → 𝕜)
    (lineFrameSign ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x))).comp
    (tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)
      (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x)) (coordLine m x))

/-- The inverse of {lean}`coordLineTangentMap x`. -/
private def coordLineTangentMapInv (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    (Fin (m + 1) → 𝕜) →L[𝕜] (Fin (m + 1) → 𝕜) :=
  (tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜)
      (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x)) (coordLine m x)
      (coordLine m x)).comp
    (ContinuousLinearMap.mul 𝕜 (Fin (m + 1) → 𝕜)
      (lineFrameSign ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x)))

private theorem coordLine_mem_inter (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    coordLine m x ∈ (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜)
        (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x))).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)).source := by
  have hc := coordLine_mem_chartAt_coordLineCenter_source (𝕜 := 𝕜) (m := m)
    (mem_affineOpen_twistSumCore_indexAt (lineTwist m) x)
  simp only [extChartAt_source]
  exact ⟨⟨mem_chart_source _ _, hc⟩, mem_chart_source _ _⟩

private theorem coordLine_mem_inter' (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    coordLine m x ∈ (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜)
        (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x))).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜)
        (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x))).source := by
  have h := coordLine_mem_inter (𝕜 := 𝕜) (m := m) x
  exact ⟨⟨h.1.2, h.2⟩, h.1.2⟩

private theorem coordLineTangentMap_coordLineTangentMapInv (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : Fin (m + 1) → 𝕜) :
    coordLineTangentMap x (coordLineTangentMapInv x v) = v := by
  simp only [coordLineTangentMap, coordLineTangentMapInv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply']
  rw [tangentCoordChange_comp (coordLine_mem_inter' x), tangentCoordChange_self, ← mul_assoc,
    lineFrameSign_mul_self, one_mul]
  rw [extChartAt_source]
  exact coordLine_mem_chartAt_coordLineCenter_source
    (mem_affineOpen_twistSumCore_indexAt (lineTwist m) x)

private theorem coordLineTangentMapInv_coordLineTangentMap (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : Fin (m + 1) → 𝕜) :
    coordLineTangentMapInv x (coordLineTangentMap x v) = v := by
  simp only [coordLineTangentMap, coordLineTangentMapInv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', ← mul_assoc, lineFrameSign_mul_self, one_mul]
  rw [tangentCoordChange_comp (coordLine_mem_inter x), tangentCoordChange_self]
  rw [extChartAt_source]
  exact mem_chart_source _ _

/-- *The fibres of $`\mathcal{l}^* T\mathbb{P}^{m+1} \cong \mathcal{O}(2) \oplus \mathcal{O}(1)^m`.*
At $`x \in \mathbb{P}^1`, with preferred chart $`a`, a tangent vector of $`\mathbb{P}^{m+1}` at
$`\mathcal{l} x` goes to the vector of $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` whose coordinates
in the frame of the chart $`a` are its coordinates in the chart $`a` of $`\mathbb{P}^{m+1}`, the
tangent coordinate multiplied by the sign $`\varepsilon_a` of the Euler form
({forward}`Projectivization.coordLineTangentEquiv_apply`). -/
def coordLineTangentEquiv (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    CoordLineTangentSpace 𝕜 m x ≃L[𝕜]
      (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber x :=
  -- Both fibres are the model space `Fin (m + 1) → 𝕜`, by definition.
  ContinuousLinearEquiv.ofContinuousLinearMap (coordLineTangentMap x) (coordLineTangentMapInv x)
    (ContinuousLinearMap.ext (coordLineTangentMap_coordLineTangentMapInv x))
    (ContinuousLinearMap.ext (coordLineTangentMapInv_coordLineTangentMap x))

/-- At {lean}`x`, with preferred chart $`a`, the image of a tangent vector {lean}`v` of
$`\mathbb{P}^{m+1}` at $`\mathcal{l} x` has the coordinates of {lean}`v` in the chart $`a` of
$`\mathbb{P}^{m+1}`, the tangent coordinate multiplied by $`\varepsilon_a`. -/
@[simp]
theorem coordLineTangentEquiv_apply (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (v : CoordLineTangentSpace 𝕜 m x) :
    (coordLineTangentEquiv x v : Fin (m + 1) → 𝕜) =
      lineFrameSign ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x) *
        tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)
          (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x))
          (coordLine m x) v :=
  (rfl)

/-- At {lean}`x`, with preferred chart $`a`, the tangent vector of $`\mathbb{P}^{m+1}` at
$`\mathcal{l} x` corresponding to a vector of $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` with
coordinates {lean}`c` in the frame of the chart $`a` has the coordinates {lean}`c` in the chart $`a`
of $`\mathbb{P}^{m+1}`, the tangent coordinate multiplied by $`\varepsilon_a`. -/
@[simp]
theorem coordLineTangentEquiv_symm_apply (x : ℙ 𝕜 (Fin 2 → 𝕜)) (c : Fin (m + 1) → 𝕜) :
    ((coordLineTangentEquiv x).symm c : Fin (m + 1) → 𝕜) =
      tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜)
        (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x)) (coordLine m x)
        (coordLine m x)
        (lineFrameSign ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x) * c) :=
  (rfl)

/-- *The isomorphism in the trivializations of a chart.* Read in the trivialization of
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` at {lean}`x₀`, with preferred chart $`a_0`, the image of a
tangent vector {lean}`v` of $`\mathbb{P}^{m+1}` at $`\mathcal{l} x` is its reading in the chart
$`a_0` of $`\mathbb{P}^{m+1}`, multiplied by the sign of the frame $`a_0`. -/
theorem trivializationAt_coordLineTangentEquiv (x₀ : ℙ 𝕜 (Fin 2 → 𝕜)) {x : ℙ 𝕜 (Fin 2 → 𝕜)}
    (hx : x ∈ affineOpen ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x₀))
    (v : CoordLineTangentSpace 𝕜 m x) :
    (trivializationAt (Fin (m + 1) → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber x₀
        ⟨x, coordLineTangentEquiv x v⟩).2 =
      lineFrameSign ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x₀) *
        tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)
          (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x₀))
          (coordLine m x) v := by
  have ha := mem_affineOpen_twistSumCore_indexAt (𝕜 := 𝕜) (lineTwist m) x
  rw [twistSumCore_trivializationAt_snd (lineTwist m) x₀ x (coordLineTangentEquiv x v),
    coordLineTangentEquiv_apply]
  refine (twistSumCore_coordChange_lineFrameSign_mul ha hx _).trans ?_
  have hsrc : coordLine m x ∈ (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x)).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜)
        (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x))).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜)
        (coordLineCenter ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt x₀))).source := by
    simp only [extChartAt_source]
    exact ⟨⟨mem_chart_source _ _, coordLine_mem_chartAt_coordLineCenter_source ha⟩,
      coordLine_mem_chartAt_coordLineCenter_source hx⟩
  -- The tangent space at `ℓ x` is the model space `Fin (m + 1) → 𝕜`, by definition.
  let v' : Fin (m + 1) → 𝕜 := v
  exact congrArg (lineFrameSign _ * ·) (tangentCoordChange_comp (v := v') hsrc)

/-- The change from the chart of $`\mathcal{l} x_0` to the chart {lean}`a` of $`\mathbb{P}^{m+1}`,
read along the line, is analytic near {lean}`x₀` when {lean}`x₀` lies in the affine open {lean}`a`
of $`\mathbb{P}^1`. -/
private theorem contMDiffAt_tangentCoordChange_coordLine {x₀ : ℙ 𝕜 (Fin 2 → 𝕜)} {a : Fin 2}
    (ha : x₀ ∈ affineOpen a) :
    ContMDiffAt 𝓘(𝕜, Fin 1 → 𝕜) 𝓘(𝕜, (Fin (m + 1) → 𝕜) →L[𝕜] Fin (m + 1) → 𝕜) ω
      (fun x ↦ tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m x₀) (coordLineCenter a)
        (coordLine m x))
      x₀ :=
  (TauCeti.Manifold.contMDiffAt_tangentCoordChange (by
    rw [extChartAt_source]; exact coordLine_mem_chartAt_coordLineCenter_source ha)).comp x₀
    (contMDiff_coordLine m ω x₀)

/-- *The isomorphism
$`\mathcal{l}^* T\mathbb{P}^{m+1} \simeq \mathcal{O}(2) \oplus \mathcal{O}(1)^m` is analytic.* The
map of total spaces given by the fibrewise isomorphisms
{name}`Projectivization.coordLineTangentEquiv` is analytic; for $`\mathbb{k} = \mathbb{C}` it is
holomorphic. -/
theorem contMDiff_coordLineTangentEquiv :
    ContMDiff (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜))
      (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜)) ω
      (fun q : TotalSpace (Fin (m + 1) → 𝕜) (CoordLineTangentSpace 𝕜 m) ↦
        TotalSpace.mk' (Fin (m + 1) → 𝕜)
          (E := (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber) q.proj
          (coordLineTangentEquiv q.proj q.snd)) := by
  intro q₀
  have ha₀ := mem_affineOpen_twistSumCore_indexAt (𝕜 := 𝕜) (lineTwist m) q₀.proj
  -- The tangent vector read in the chart of `ℓ x₀` is analytic on the total space.
  have hT := (Bundle.contMDiffAt_totalSpace_iff.1
    (Bundle.Pullback.contMDiff_lift (E := TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜))
      (coordLineContMDiffMap (𝕜 := 𝕜) (m := m))
      (coordLineContMDiffMap (𝕜 := 𝕜) (m := m)).contMDiff q₀)).2
  -- In the trivializations at `x₀`, the isomorphism is this reading followed by the analytic change
  -- to the chart `a₀` and the sign of the frame `a₀`.
  have hfib := (ContinuousLinearMap.mul 𝕜 (Fin (m + 1) → 𝕜)
      (lineFrameSign ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt
        q₀.proj))).contMDiff.contMDiffAt.comp q₀
      (((contMDiffAt_tangentCoordChange_coordLine (m := m) ha₀).comp q₀
        (contMDiffAt_proj _)).clm_apply hT)
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_proj _, ?_⟩
  have hline : Continuous (coordLine (𝕜 := 𝕜) m) :=
    (coordLineContMDiffMap (𝕜 := 𝕜) (m := m)).contMDiff.continuous
  have hnhds : ∀ᶠ q : TotalSpace (Fin (m + 1) → 𝕜) (CoordLineTangentSpace 𝕜 m) in nhds q₀,
      q.proj ∈ affineOpen ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt q₀.proj) ∩
        coordLine m ⁻¹' (chartAt (Fin (m + 1) → 𝕜) (coordLine (𝕜 := 𝕜) m q₀.proj)).source :=
    (FiberBundle.continuous_proj (Fin (m + 1) → 𝕜)
      (CoordLineTangentSpace 𝕜 m)).continuousAt.preimage_mem_nhds
        (((isOpen_affineOpen _).inter ((chartAt _ _).open_source.preimage hline)).mem_nhds
          ⟨ha₀, mem_chart_source _ _⟩)
  refine hfib.congr_of_eventuallyEq (hnhds.mono fun ⟨p, v⟩ hq ↦ ?_)
  refine (trivializationAt_coordLineTangentEquiv q₀.proj hq.1 v).trans ?_
  have hsrc : coordLine m p ∈ (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m p)).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m q₀.proj)).source ∩
      (extChartAt 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLineCenter
        ((twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).indexAt q₀.proj))).source := by
    simp only [extChartAt_source]
    exact ⟨⟨mem_chart_source _ _, hq.2⟩, coordLine_mem_chartAt_coordLineCenter_source hq.1⟩
  -- The tangent space at `ℓ p` is the model space `Fin (m + 1) → 𝕜`, by definition, and the
  -- trivialization of the tangent bundle at `ℓ x₀` reads a vector at `ℓ p` by the change from the
  -- chart of `ℓ p` to the chart of `ℓ x₀`.
  let v' : Fin (m + 1) → 𝕜 := v
  have htriv : (trivializationAt (Fin (m + 1) → 𝕜) (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜))
      (Pullback.lift (⇑(coordLineContMDiffMap (𝕜 := 𝕜) (m := m))) q₀).proj
      (Pullback.lift (⇑(coordLineContMDiffMap (𝕜 := 𝕜) (m := m))) ⟨p, v⟩)).2 =
        tangentCoordChange 𝓘(𝕜, Fin (m + 1) → 𝕜) (coordLine m p) (coordLine m q₀.proj)
          (coordLine m p) v' :=
    TangentBundle.trivializationAt_snd_eq_tangentCoordChange (x := coordLine m q₀.proj)
      (y := coordLine m p) v'
  simp only [Function.comp_apply, ContinuousLinearMap.mul_apply']
  rw [htriv]
  exact congrArg (lineFrameSign _ * ·) (tangentCoordChange_comp (v := v') hsrc).symm

variable [CompleteSpace 𝕜]

/-- *The tangent bundle of $`\mathbb{P}^{m+1}` along the coordinate line is
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`.* The fibrewise isomorphisms
{name}`Projectivization.coordLineTangentEquiv` form a $`C^n` diffeomorphism, for every {lean}`n` and
hence analytic at $`n = \omega`, from the total space of the pullback
$`\mathcal{l}^* T\mathbb{P}^{m+1}` of the tangent bundle along the coordinate line $`\mathcal{l}` to
the total space of the split bundle $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`, over the identity of
$`\mathbb{P}^1`. For $`\mathbb{k} = \mathbb{C}` it is a biholomorphism of total spaces. -/
def coordLineTangentDiffeomorph (n : ℕ∞ω) :
    TotalSpace (Fin (m + 1) → 𝕜)
        (CoordLineTangentSpace 𝕜 m) ≃ₘ^n⟮𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜),
        𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜)⟯
      TotalSpace (Fin (m + 1) → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber :=
  TauCeti.bundleDiffeomorph coordLineTangentEquiv (contMDiff_coordLineTangentEquiv.of_le le_top)

@[simp]
theorem coordLineTangentDiffeomorph_apply (n : ℕ∞ω)
    (q : TotalSpace (Fin (m + 1) → 𝕜)
      (CoordLineTangentSpace 𝕜 m)) :
    coordLineTangentDiffeomorph n q = ⟨q.proj, coordLineTangentEquiv q.proj q.snd⟩ :=
  TauCeti.bundleDiffeomorph_apply _ _ q

@[simp]
theorem coordLineTangentDiffeomorph_symm_apply (n : ℕ∞ω)
    (q : TotalSpace (Fin (m + 1) → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber) :
    (coordLineTangentDiffeomorph n).symm q = ⟨q.proj, (coordLineTangentEquiv q.proj).symm q.snd⟩ :=
  TauCeti.bundleDiffeomorph_symm_apply _ _ q

/-- The isomorphism $`\mathcal{l}^* T\mathbb{P}^{m+1} \simeq \mathcal{O}(2) \oplus \mathcal{O}(1)^m`
lies over the identity of $`\mathbb{P}^1`. -/
theorem proj_coordLineTangentDiffeomorph (n : ℕ∞ω)
    (q : TotalSpace (Fin (m + 1) → 𝕜)
      (CoordLineTangentSpace 𝕜 m)) :
    (coordLineTangentDiffeomorph n q).proj = q.proj := by
  simp

end Equiv

/-! ### Every line -/

section Line

variable {m} [CompleteSpace 𝕜]

/-- *The tangent bundle of $`\mathbb{P}^{m+1}` along a translate of the coordinate line.* Let
{lean}`A` be a linear automorphism of $`\mathbb{k}^{m+2}` and {lean}`ℓ'` an analytic map
$`\mathbb{P}^1 \to \mathbb{P}^{m+1}` equal to $`A \circ \mathcal{l}`, the image of the coordinate
line under the projective transformation of {lean}`A`. The differential of that transformation
identifies $`\mathcal{l}^* T\mathbb{P}^{m+1}` with $`\mathcal{l}'^* T\mathbb{P}^{m+1}`
({name}`Diffeomorph.pullbackTangentDiffeomorph`), so $`\mathcal{l}'^* T\mathbb{P}^{m+1}` is
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` as well: this is a $`C^n` diffeomorphism of total spaces
over the identity of $`\mathbb{P}^1`, fibrewise linear, for every {lean}`n` and hence analytic at
$`n = \omega`. For $`\mathbb{k} = \mathbb{C}` it is a biholomorphism of total spaces. -/
noncomputable def lineTangentDiffeomorph (A : (Fin (m + 2) → 𝕜) ≃ₗ[𝕜] Fin (m + 2) → 𝕜)
    (ℓ' : C^ω⟮𝓘(𝕜, Fin 1 → 𝕜), ℙ 𝕜 (Fin 2 → 𝕜); 𝓘(𝕜, Fin (m + 1) → 𝕜),
      ℙ 𝕜 (Fin (m + 2) → 𝕜)⟯)
    (hℓ' : ∀ x, ℓ' x = mapDiffeomorph A ω (coordLine m x)) (n : ℕ∞ω) :
    TotalSpace (Fin (m + 1) → 𝕜)
        ((ℓ' : ℙ 𝕜 (Fin 2 → 𝕜) → ℙ 𝕜 (Fin (m + 2) → 𝕜)) *ᵖ
          (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜))) ≃ₘ^n⟮𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜),
        𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜)⟯
      TotalSpace (Fin (m + 1) → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber :=
  ((mapDiffeomorph A ω).pullbackTangentDiffeomorph le_top coordLineContMDiffMap
    (contMDiff_coordLine m n) ℓ' hℓ').symm.trans
    (coordLineTangentDiffeomorph n)

/-- *The isomorphism
$`\mathcal{l}'^* T\mathbb{P}^{m+1} \simeq \mathcal{O}(2) \oplus \mathcal{O}(1)^m`.* A tangent vector
of $`\mathbb{P}^{m+1}` at $`\mathcal{l}' x` goes to {name}`Projectivization.coordLineTangentEquiv`
of its preimage, under the differential of the projective transformation of {lean}`A`, at the point
$`\mathcal{l} x` of the coordinate line. -/
@[simp]
theorem lineTangentDiffeomorph_apply (A : (Fin (m + 2) → 𝕜) ≃ₗ[𝕜] Fin (m + 2) → 𝕜)
    (ℓ' : C^ω⟮𝓘(𝕜, Fin 1 → 𝕜), ℙ 𝕜 (Fin 2 → 𝕜); 𝓘(𝕜, Fin (m + 1) → 𝕜),
      ℙ 𝕜 (Fin (m + 2) → 𝕜)⟯)
    (hℓ' : ∀ x, ℓ' x = mapDiffeomorph A ω (coordLine m x)) (n : ℕ∞ω)
    (q : TotalSpace (Fin (m + 1) → 𝕜)
      ((ℓ' : ℙ 𝕜 (Fin 2 → 𝕜) → ℙ 𝕜 (Fin (m + 2) → 𝕜)) *ᵖ
        (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜)))) :
    lineTangentDiffeomorph A ℓ' hℓ' n q =
      ⟨q.proj, coordLineTangentEquiv q.proj
        (((mapDiffeomorph A ω).mfderivToContinuousLinearEquiv (by simp)
          (coordLine m q.proj)).symm q.snd)⟩ := by
  rw [lineTangentDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply]
  rw [Diffeomorph.pullbackTangentDiffeomorph_symm_apply (mapDiffeomorph A ω) le_top
    coordLineContMDiffMap (contMDiff_coordLine m n) ℓ' hℓ' q, coordLineTangentDiffeomorph_apply]
  -- Both sides apply `(dΦ)⁻¹` and then `coordLineTangentEquiv` at the point `coordLine m q.proj`,
  -- which is the bundled coordinate line at `q.proj`.
  rw [coe_coordLineContMDiffMap]

/-- The isomorphism
$`\mathcal{l}'^* T\mathbb{P}^{m+1} \simeq \mathcal{O}(2) \oplus \mathcal{O}(1)^m` lies over the
identity of $`\mathbb{P}^1`. -/
theorem proj_lineTangentDiffeomorph (A : (Fin (m + 2) → 𝕜) ≃ₗ[𝕜] Fin (m + 2) → 𝕜)
    (ℓ' : C^ω⟮𝓘(𝕜, Fin 1 → 𝕜), ℙ 𝕜 (Fin 2 → 𝕜); 𝓘(𝕜, Fin (m + 1) → 𝕜),
      ℙ 𝕜 (Fin (m + 2) → 𝕜)⟯)
    (hℓ' : ∀ x, ℓ' x = mapDiffeomorph A ω (coordLine m x)) (n : ℕ∞ω)
    (q : TotalSpace (Fin (m + 1) → 𝕜)
      ((ℓ' : ℙ 𝕜 (Fin 2 → 𝕜) → ℙ 𝕜 (Fin (m + 2) → 𝕜)) *ᵖ
        (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜)))) :
    (lineTangentDiffeomorph A ℓ' hℓ' n q).proj = q.proj := by
  simp

/-- *The inverse isomorphism
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m \simeq \mathcal{l}'^* T\mathbb{P}^{m+1}`.* A vector of
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` over $`x` goes to the image, under the differential of the
projective transformation of {lean}`A`, of the corresponding tangent vector of $`\mathbb{P}^{m+1}`
along the coordinate line ({name}`Projectivization.coordLineTangentEquiv`). -/
@[simp]
theorem lineTangentDiffeomorph_symm_apply (A : (Fin (m + 2) → 𝕜) ≃ₗ[𝕜] Fin (m + 2) → 𝕜)
    (ℓ' : C^ω⟮𝓘(𝕜, Fin 1 → 𝕜), ℙ 𝕜 (Fin 2 → 𝕜); 𝓘(𝕜, Fin (m + 1) → 𝕜),
      ℙ 𝕜 (Fin (m + 2) → 𝕜)⟯)
    (hℓ' : ∀ x, ℓ' x = mapDiffeomorph A ω (coordLine m x)) (n : ℕ∞ω)
    (q : TotalSpace (Fin (m + 1) → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber) :
    (lineTangentDiffeomorph A ℓ' hℓ' n).symm q =
      ⟨q.proj, mfderiv 𝓘(𝕜, Fin (m + 1) → 𝕜) 𝓘(𝕜, Fin (m + 1) → 𝕜) (mapDiffeomorph A ω)
        (coordLine m q.proj) ((coordLineTangentEquiv q.proj).symm q.snd)⟩ := by
  rw [lineTangentDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.symm_symm,
    Diffeomorph.coe_trans, Function.comp_apply, coordLineTangentDiffeomorph_symm_apply]
  rw [Diffeomorph.pullbackTangentDiffeomorph_apply (mapDiffeomorph A ω) le_top
    coordLineContMDiffMap (contMDiff_coordLine m n) ℓ' hℓ']
  -- The bundled coordinate line is `coordLine m`.
  rw [coe_coordLineContMDiffMap]

/-- *The tangent bundle of $`\mathbb{P}^{m+1}` along every line is
$`\mathcal{O}(2) \oplus \mathcal{O}(1)^m`.* Let {lean}`ℓ'` be an analytic map
$`\mathbb{P}^1 \to \mathbb{P}^{m+1}` sending $`[v]` to $`[f(v)]` for an injective linear map
$`f : \mathbb{k}^2 \to \mathbb{k}^{m+2}`, a line of $`\mathbb{P}^{m+1}`. Then
$`\mathcal{l}'^* T\mathbb{P}^{m+1}` and $`\mathcal{O}(2) \oplus \mathcal{O}(1)^m` are isomorphic
analytic vector bundles over $`\mathbb{P}^1`: there are linear isomorphisms of their fibres which
form an analytic map of total spaces, and hence an analytic diffeomorphism of total spaces
({name}`TauCeti.bundleDiffeomorph`). For $`\mathbb{k} = \mathbb{C}` this is the holomorphic
splitting $`\mathcal{l}'^* T\mathbb{CP}^n \cong \mathcal{O}(2) \oplus \mathcal{O}(1)^{n-1}` along
every line of $`\mathbb{CP}^n`. The line is the image of the coordinate line under a projective
linear transformation ({name}`TauCeti.exists_linearEquiv_comp_eq_of_injective`), and the isomorphism
is {name}`Projectivization.lineTangentDiffeomorph` for it. -/
theorem exists_continuousLinearEquiv_pullback_map_tangentSpace_twistSumCore_lineTwist
    (f : (Fin 2 → 𝕜) →ₗ[𝕜] Fin (m + 2) → 𝕜) (hf : Function.Injective f)
    (ℓ' : C^ω⟮𝓘(𝕜, Fin 1 → 𝕜), ℙ 𝕜 (Fin 2 → 𝕜); 𝓘(𝕜, Fin (m + 1) → 𝕜),
      ℙ 𝕜 (Fin (m + 2) → 𝕜)⟯)
    (hℓ' : ∀ x, ℓ' x = map f hf x) :
    ∃ e : ∀ x, ((ℓ' : ℙ 𝕜 (Fin 2 → 𝕜) → ℙ 𝕜 (Fin (m + 2) → 𝕜)) *ᵖ
        (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜))) x ≃L[𝕜]
          (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber x,
      ContMDiff (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜))
        (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, Fin (m + 1) → 𝕜)) ω
        (fun q : TotalSpace (Fin (m + 1) → 𝕜)
            ((ℓ' : ℙ 𝕜 (Fin 2 → 𝕜) → ℙ 𝕜 (Fin (m + 2) → 𝕜)) *ᵖ
              (TangentSpace 𝓘(𝕜, Fin (m + 1) → 𝕜))) ↦
          TotalSpace.mk' (Fin (m + 1) → 𝕜)
            (E := (twistSumCore (𝕜 := 𝕜) (n := 1) (lineTwist m)).Fiber) q.proj
            (e q.proj q.snd)) := by
  obtain ⟨A, hA⟩ :=
    TauCeti.exists_linearEquiv_comp_eq_of_injective (coordLineEmbedding_injective m) hf
  have hℓA : ∀ x, ℓ' x = mapDiffeomorph A ω (coordLine m x) := fun x ↦ by
    induction x using Projectivization.ind with | h v hv => ?_
    rw [hℓ', coordLine_mk, coe_mapDiffeomorph, map_mk, map_mk]
    simp only [← hA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let Φ := mapDiffeomorph A ω
  refine ⟨fun x ↦ (Φ.mfderivToContinuousLinearEquiv (by simp) (coordLine m x)).symm.trans
    (coordLineTangentEquiv x), (lineTangentDiffeomorph A ℓ' hℓA ω).contMDiff.congr fun q ↦
      (lineTangentDiffeomorph_apply A ℓ' hℓA ω q).symm⟩

end Line

end Projectivization
