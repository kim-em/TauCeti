/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maurer–Cartan equation

The left Maurer–Cartan form $`\theta` of a Lie group $`G` ({name}`TauCeti.leftMaurerCartanForm`),
with values in the Lie algebra $`\mathfrak{g} = T_1G`, satisfies the *Maurer–Cartan equation*

$`d\theta + \tfrac{1}{2} [\theta \wedge \theta] = 0`, that is
$`d\theta(v, w) = -[\theta(v), \theta(w)]`

({forward}`TauCeti.mextDeriv_leftMaurerCartanForm_apply`). Here
$`[\theta \wedge \theta](v, w) = [\theta(v), \theta(w)] - [\theta(w), \theta(v)] = 2 [\theta(v), \theta(w)]`,
the determinant-style normalization of the wedge product used by {name}`TauCeti.gaugeCurvature`. In
that language the equation says that $`\theta`, the connection form of $`G` regarded as a principal
bundle over a point, is flat: its curvature
$`F_\theta = d\theta + \tfrac{1}{2} [\theta \wedge \theta]` vanishes
({forward}`TauCeti.gaugeCurvature_leftMaurerCartanForm`).

The equation is the degree-one case of the formula $`d(\alpha^L) = (d_{CE} \alpha)^L` for
left-invariant forms ({name}`TauCeti.mextDeriv_leftInvariantForm`). The form $`\theta` is the
left-invariant extension of the identity of $`\mathfrak{g}`
({name}`TauCeti.leftMaurerCartanForm_def`), and the Chevalley–Eilenberg differential of a one-form
$`\alpha` with trivial coefficients is $`(d_{CE} \alpha)(\xi, \eta) = -\alpha([\xi, \eta])`. So on
left-invariant vector fields $`d\theta(\xi^L, \eta^L) = -[\xi, \eta]`
({forward}`TauCeti.mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField`), and the values of
left-invariant vector fields at a point exhaust its tangent space.

Pullback commutes with the curvature, so the pullback $`u^* \theta` of the Maurer–Cartan form by any
smooth map $`u : M \to G` is flat as well
({forward}`TauCeti.gaugeCurvature_mpullback_leftMaurerCartanForm`). On the trivial bundle
$`M \times G` this makes the connection form $`\operatorname{pr}_2^* \theta` flat, and it shows that
a gauge transformation $`u`, which carries the trivial potential $`0` to $`u^* \theta = u^{-1} du`,
produces again a flat potential.

## Main results

* {forward}`TauCeti.mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField`:
  $`d\theta(\xi^L, \eta^L) = -[\xi, \eta]` on left-invariant vector fields.
* {forward}`TauCeti.mextDeriv_leftMaurerCartanForm_apply`: the Maurer–Cartan equation
  $`d\theta(v, w) = -[\theta(v), \theta(w)]`.
* {forward}`TauCeti.gaugeCurvature_leftMaurerCartanForm`: the curvature
  $`d\theta + \tfrac{1}{2} [\theta \wedge \theta]` of the Maurer–Cartan form vanishes.
* {forward}`TauCeti.gaugeCurvature_mpullback_leftMaurerCartanForm`: the pullback $`u^* \theta` by a
  smooth map into $`G` is flat.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter I, §4 (the equation of Maurer–Cartan).
* D. S. Freed, _Classical Chern–Simons theory, Part 1_, Adv. Math. 113 (1995), equation (1.5).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- *The Maurer–Cartan equation on left-invariant vector fields.* The exterior derivative of the
left Maurer–Cartan form on the left-invariant vector fields of {lean}`ξ` and {lean}`η` is
$`-[\xi, \eta]`. The negation is taken in the model space {lean}`E`, where the form takes its
values, so the right-hand side combines with other {lean}`E`-valued expressions. -/
@[simp]
theorem mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField (ξ η : GroupLieAlgebra I G)
    (g : G) :
    mextDeriv (leftMaurerCartanForm I G).val g
        ![mulInvariantVectorField ξ g, mulInvariantVectorField η g] =
      Neg.neg (α := E) (⁅ξ, η⁆ : GroupLieAlgebra I G) := by
  have hX : ![mulInvariantVectorField ξ g, mulInvariantVectorField η g] =
      fun i ↦ mulInvariantVectorField (![ξ, η] i) g := by
    ext i
    fin_cases i <;> rfl
  rw [leftMaurerCartanForm_def, leftInvariantSmoothForm_val, mextDeriv_leftInvariantForm, hX,
    leftInvariantForm_apply_mulInvariantVectorField, LieModule.Cohomology.trivialD_succ_apply]
  -- The Chevalley–Eilenberg sum has the single term `(-1) • id (![⁅ξ, η⁆])`, and the identity of
  -- the Lie algebra returns its argument (`TauCeti.ofSubsingleton_id_apply`).
  simpa [-lie_skew] using congrArg Neg.neg (ofSubsingleton_id_apply I G ![⁅ξ, η⁆])

variable {β : E →L[ℝ] E →L[ℝ] E}

/-- *The Maurer–Cartan equation* $`d\theta + \tfrac{1}{2} [\theta \wedge \theta] = 0`: for the
bracket {lean}`β` of the Lie algebra, the exterior derivative of the left Maurer–Cartan form is
$`d\theta(v, w) = -[\theta(v), \theta(w)]`. -/
theorem mextDeriv_leftMaurerCartanForm_apply (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (g : G) (v w : TangentSpace I g) :
    mextDeriv (leftMaurerCartanForm I G).val g ![v, w] =
      -β ((leftMaurerCartanForm I G).val g ![v]) ((leftMaurerCartanForm I G).val g ![w]) := by
  obtain ⟨ξ, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) (G := G) (g := g) v
  obtain ⟨η, rfl⟩ := exists_mulInvariantVectorField_eq (I := I) (G := G) (g := g) w
  rw [mextDeriv_leftMaurerCartanForm_apply_mulInvariantVectorField,
    leftMaurerCartanForm_apply_mulInvariantVectorField,
    leftMaurerCartanForm_apply_mulInvariantVectorField, hβ]

/-- *The Maurer–Cartan form is flat.* For the bracket {lean}`β` of the Lie algebra, the curvature
$`F_\theta = d\theta + \tfrac{1}{2} [\theta \wedge \theta]` of the left Maurer–Cartan form vanishes.
-/
theorem gaugeCurvature_leftMaurerCartanForm (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) :
    gaugeCurvature β (leftMaurerCartanForm I G) = 0 := by
  refine SmoothBundleForm.ext_eval₂ fun g v w ↦ ?_
  have hskew (a b : GroupLieAlgebra I G) : β a b = -β b a := by
    rw [hβ a b, hβ b a]
    exact (lie_skew a b).symm
  rw [SmoothBundleForm.eval₂_zero, SmoothBundleForm.eval₂_apply, gaugeCurvature_val β hskew,
    mextDeriv_leftMaurerCartanForm_apply hβ, neg_add_cancel]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 2 M]

/-- *Pure gauge potentials are flat.* For a smooth map $`u : M \to G`, the pullback $`u^* \theta` of
the left Maurer–Cartan form, which is $`u^{-1} du` for a matrix group, has vanishing curvature
$`d(u^* \theta) + \tfrac{1}{2} [u^* \theta \wedge u^* \theta] = 0`. -/
theorem gaugeCurvature_mpullback_leftMaurerCartanForm
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {u : M → G} (hu : ContMDiff IM I ∞ u) :
    gaugeCurvature β (SmoothForm.mpullback u hu (leftMaurerCartanForm I G)) = 0 := by
  rw [← mpullback_gaugeCurvature, gaugeCurvature_leftMaurerCartanForm hβ, map_zero]

end TauCeti
