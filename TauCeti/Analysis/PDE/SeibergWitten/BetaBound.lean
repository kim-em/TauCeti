/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's pointwise bound on the spinor component $`\beta` at large parameter

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta`, with $`\alpha` a
section of the twisting line $`E` and $`\beta` the component orthogonal to the canonical spinor
$`u_0`. Write $`w_+ = \max(1 - |\alpha|^2, 0)` for the vacuum defect and
$`\Delta = \operatorname{div} \circ \operatorname{grad}` ({name}`TauCeti.Manifold.laplaceBeltrami`).
Taubes's coarse estimates include the pointwise bound

$`|\beta|^2 \le (C / r) w_+ + C / r^2`,

with $`C` independent of $`r`: the component $`\beta` is of size $`r^{-1/2}` at most, and of size
$`r^{-1}` wherever $`\alpha` is close to the vacuum $`|\alpha| = 1`. This is the form in which the
bound on $`\beta` is used by the cone-defect, mass and defect-energy estimates
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ConeDefect")}`TauCeti.SeibergWitten.integral_infDist_positiveCone_le`,
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.CurrentMass")}`TauCeti.SeibergWitten.exists_mass_integral_wedge_le_of_add_hodgeStar_eq`).
This file derives it by the maximum principle on a compact boundaryless Riemannian manifold from
three inputs.

* The projected Weitzenböck inequality for $`|\alpha|^2`, in the form used for the gradient bound
  {name (scope := "TauCeti.Analysis.PDE.SeibergWitten.GradientBound")}`TauCeti.SeibergWitten.norm_sq_le_mul_max_one_sub_add`:

  $`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 - (r / 4)(1 - |\alpha|^2)|\alpha|^2 \le K_1`.
* The projected Weitzenböck inequality for $`|\beta|^2`, obtained by pairing
  $`\nabla^*\nabla\beta + (r / 4)(|\alpha|^2 + |\beta|^2 + 1) \beta = \mathfrak{b}` with $`\beta`
  and dropping the nonnegative terms $`|\nabla\beta|^2` and $`(r / 4)|\beta|^4`; the error satisfies
  $`|\mathfrak{b}| \le c (|\nabla_a \alpha| + |\alpha| + |\beta|)`, as in the $`L^2` bound
  {name (scope := "TauCeti.Analysis.PDE.SeibergWitten.L2Bounds")}`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_laplaceBeltrami`:

  $`-\Delta|\beta|^2 / 2 + (r / 4)(|\alpha|^2 + 1)|\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`.
* The coarse bound $`|\alpha|^2 + |\beta|^2 \le 1 + K_3 / r`
  ({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple")}`CovariantDerivative.IsMetricCompatible.norm_sq_le_max_of_roughLaplacian_add_eq_zero`).

The potential $`(r / 4)(|\alpha|^2 + 1)` of the second inequality controls $`|\beta|^2` up to the
cross term $`c |\beta| |\nabla_a \alpha|`, which is of size $`|\nabla_a \alpha|^2 / r` after
splitting. The first inequality bounds $`|\nabla_a \alpha|^2` by $`(1 / 2) d^* d (1 - |\alpha|^2)`
plus $`(r / 4)(1 - |\alpha|^2)|\alpha|^2` up to a constant. So, with $`\kappa = 4 c^2`, the function
$`y = |\beta|^2 - (\kappa / r)(1 - |\alpha|^2)` satisfies, wherever it is positive,

$`(1 / 2)(d)\cdot d(y) + (r / 8)(y) \le C_0 / r`,  $`C_0 = 4 c^2 (K_1 + K_3 / 8 + 2 (1 + K_3 / r))`,

where $`d\cdot d = -\Delta`. At a maximum of $`y`, where $`\Delta y \le 0`, this gives
$`y \le 8 C_0 / r^2`
({forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq_of_isLocalMax_of_le_const`),
and hence everywhere, for $`r \ge 1`,

$`|\beta|^2 \le (C / r) w_+ + C / r^2`,  $`C = 32 c^2 (K_1 + 3 K_3 + 2)`

({forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_one_sub_add_div_sq`). The constants
depend only on $`c`, $`K_1` and $`K_3`, not on $`r`, the manifold or the solution.

If the $`\beta` inequality keeps the term $`(r / 4)|\beta|^4`, that is if it reads
$`-\Delta|\beta|^2 / 2 + (r / 4)(|\alpha|^2 + |\beta|^2 + 1)|\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`,
the cross term $`c |\beta|^2` is absorbed by it, and at a maximum of
$`|\beta|^2 + (4 c^2 / r)|\alpha|^2` one gets
$`(r / 16)(2 |\alpha|^2 + 3)|\beta|^2 \le c^2 (1 - |\alpha|^2)|\alpha|^2 + c^2 (3 + 4 K_1) / r`
without the coarse bound
({forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_one_sub_add_div_of_isLocalMax`). The coarse
bound $`|\alpha|^2 \le 1 + K_3 / r` on $`\alpha` alone then gives, for every $`r > 0`,

$`|\beta|^2 \le (4 c^2 / r) (w_+ + (4 + 8 K_1 + K_3) / r)`

({forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_one_sub_add_div`). In particular
$`\beta = 0` when $`c = 0`. The $`\alpha` inequality alone supplies this coarse bound with
$`K_3 = 4 K_1`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.PointwiseBounds")}`TauCeti.SeibergWitten.norm_sq_le_one_add_mul_div`
in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.PointwiseBounds`).

The sections and their covariant derivatives are arbitrary dependent functions with values in
seminormed groups, such as the fibres of vector bundles. Only $`|\alpha|^2` and $`|\beta|^2` need to
be $`C^2`.

## Main results

* {forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq_of_isLocalMax_of_le_const`:
  the bound on $`|\beta|^2 - (4 c^2 / r)(1 - |\alpha|^2)` at a local maximum of
  $`|\beta|^2 + (4 c^2 / r)|\alpha|^2`, on any boundaryless Riemannian manifold.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_one_sub_add_div_sq`: the bound
  $`|\beta|^2 \le (C / r) w_+ + C / r^2` on a compact boundaryless Riemannian manifold, for
  $`r \ge 1`.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_one_sub_add_div_of_isLocalMax`: the bound
  on $`|\beta|^2` at a local maximum of $`|\beta|^2 + (4 c^2 / r) |\alpha|^2` when the $`\beta`
  inequality keeps its full potential $`(r / 4)(|\alpha|^2 + |\beta|^2 + 1)`, without a coarse bound
  at that point.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_one_sub_add_div`: then
  $`|\beta|^2 \le (4 c^2 / r) (w_+ + (4 + 8 K_1 + K_3) / r)` on a compact boundaryless Riemannian
  manifold, for every $`r > 0`, from the coarse bound $`|\alpha|^2 \le 1 + K_3 / r` on $`\alpha`
  alone.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten equations and the Weinstein conjecture_, Geom. Topol. 11
  (2007), 2117–2202, Section 2.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

/-- The algebra at a maximum point. Here {lean}`a`, {lean}`b`, {lean}`d` stand for the values of
$`|\alpha|`, $`|\beta|` and $`|\nabla_a \alpha|`, and {lean}`Lu`, {lean}`Lb` for those of the
Laplacians of $`|\alpha|^2` and $`|\beta|^2`, at a point where the Laplacian
$`\mathit{Lb} + (4 c^2 / r) \mathit{Lu}` of $`|\beta|^2 + (4 c^2 / r) |\alpha|^2` is nonpositive. -/
private theorem sq_le_of_add_mul_nonpos {a b d r c K₁ K₃ Lu Lb : ℝ} (hr : 0 < r) (hK₁ : 0 ≤ K₁)
    (hK₃ : 0 ≤ K₃)
    (hu : -(Lu / 2) + d ^ 2 - r / 4 * (1 - a ^ 2) * a ^ 2 ≤ K₁)
    (hb : -(Lb / 2) + r / 4 * (a ^ 2 + 1) * b ^ 2 ≤ c * b * (d + a + b))
    (hmax : Lb + 4 * c ^ 2 / r * Lu ≤ 0) (hC : a ^ 2 + b ^ 2 ≤ 1 + K₃ / r) :
    b ^ 2 ≤ 4 * c ^ 2 / r * (1 - a ^ 2) +
      32 * c ^ 2 * (K₁ + K₃ / 8 + 2 * (1 + K₃ / r)) / r ^ 2 := by
  have hmax' : r * Lb + 4 * c ^ 2 * Lu ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hmax hr.le
    have e : r * (Lb + 4 * c ^ 2 / r * Lu) = r * Lb + 4 * c ^ 2 * Lu := by field_simp
    linarith
  -- The cross terms `c b d` and `c b (a + b)` are split between `r² b²` and `c²`.
  have h₁ : 16 * r * (c * b * d) ≤ r ^ 2 * b ^ 2 + 64 * c ^ 2 * d ^ 2 := by
    nlinarith [sq_nonneg (r * b - 8 * c * d)]
  have h₂ : 16 * r * (c * b * (a + b)) ≤ r ^ 2 * b ^ 2 + 64 * c ^ 2 * (a + b) ^ 2 := by
    nlinarith [sq_nonneg (r * b - 8 * c * (a + b))]
  have hrC : r * (a ^ 2 + b ^ 2) ≤ r + K₃ := by
    have h := mul_le_mul_of_nonneg_left hC hr.le
    have e : r * (1 + K₃ / r) = r + K₃ := by field_simp
    linarith
  have hab : (a + b) ^ 2 ≤ 2 * (1 + K₃ / r) := by nlinarith [sq_nonneg (a - b)]
  have e₁ := mul_le_mul_of_nonneg_left hb hr.le
  have e₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg c)
  have e₃ := mul_le_mul_of_nonneg_left hrC (sq_nonneg c)
  have e₄ := mul_le_mul_of_nonneg_left hab (sq_nonneg c)
  have e₅ : 0 ≤ c ^ 2 * r * b ^ 2 := by positivity
  -- With `Y = r² y`, combining the two inequalities with `hmax'` gives
  -- `(|α|² + 1 / 2) Y ≤ 16 c² ((|α| + |β|)² + K₁) + 2 c² K₃`.
  set Y := r ^ 2 * b ^ 2 - 4 * c ^ 2 * r * (1 - a ^ 2) with hY
  have key : (a ^ 2 + 1 / 2) * Y ≤ 16 * c ^ 2 * ((a + b) ^ 2 + K₁) + 2 * c ^ 2 * K₃ := by
    rw [hY]
    nlinarith
  have hYle : Y ≤ 32 * c ^ 2 * (K₁ + K₃ / 8 + 2 * (1 + K₃ / r)) := by
    rcases le_or_gt Y 0 with h | h
    · exact h.trans (by positivity)
    · nlinarith [key, e₄, mul_nonneg (sq_nonneg a) h.le]
  have hb₂ : b ^ 2 = 4 * c ^ 2 / r * (1 - a ^ 2) + Y / r ^ 2 := by
    rw [hY]
    field_simp
    ring
  rw [hb₂]
  gcongr

/-- The cross term of the $`\beta` inequality, split between the potential and the derivative of
$`\alpha`. Here {lean}`x`, {lean}`y`, {lean}`z` stand for $`|\alpha|`, $`|\beta|`,
$`|\nabla_a \alpha|`, and {lean}`Lb` for $`\Delta|\beta|^2`. -/
private theorem neg_div_two_add_mul_sq_mul_sq_add_mul_sq_le {x y z Lb c r : ℝ} (hr : 0 < r)
    (hW : -(Lb / 2) + r / 4 * (x ^ 2 + y ^ 2 + 1) * y ^ 2 ≤ c * y * (z + x + y)) :
    -(Lb / 2) + r / 8 * x ^ 2 * y ^ 2 + 3 * r / 16 * y ^ 2 ≤
      4 * c ^ 2 / r * z ^ 2 + 3 * c ^ 2 / r := by
  -- Each piece of `c y (z + x + y)` is absorbed by completing a square.
  have hz : c * y * z ≤ r / 16 * y ^ 2 + 4 * c ^ 2 / r * z ^ 2 := by
    have : r / 16 * y ^ 2 + 4 * c ^ 2 / r * z ^ 2 - c * y * z =
        (r * y / 4 - 2 * c * z) ^ 2 / r := by
      field_simp
      ring
    linarith [div_nonneg (sq_nonneg (r * y / 4 - 2 * c * z)) hr.le]
  have hx : c * y * x ≤ r / 8 * x ^ 2 * y ^ 2 + 2 * c ^ 2 / r := by
    have : r / 8 * x ^ 2 * y ^ 2 + 2 * c ^ 2 / r - c * y * x = r / 8 * (x * y - 4 * c / r) ^ 2 := by
      field_simp
      ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ r / 8) (sq_nonneg (x * y - 4 * c / r))]
  have hyy : c * y * y ≤ r / 4 * y ^ 4 + c ^ 2 / r := by
    have : r / 4 * y ^ 4 + c ^ 2 / r - c * y * y = r / 4 * (y ^ 2 - 2 * c / r) ^ 2 := by
      field_simp
      ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ r / 4) (sq_nonneg (y ^ 2 - 2 * c / r))]
  linear_combination hW + hz + hx + hyy

/-- The algebra at a maximum point. Here {lean}`x`, {lean}`y`, {lean}`z` stand for $`|\alpha|`,
$`|\beta|`, $`|\nabla_a \alpha|`, and {lean}`La`, {lean}`Lb` for the Laplacians of $`|\alpha|^2` and
$`|\beta|^2` at a point where the Laplacian $`\mathit{Lb} + (4 c^2 / r) \mathit{La}` of
$`|\beta|^2 + (4 c^2 / r) |\alpha|^2` is nonpositive. -/
private theorem sq_le_of_add_div_mul_nonpos {x y z La Lb c r K₁ : ℝ} (hr : 0 < r)
    (hK₁ : 0 ≤ K₁)
    (hWβ : -(Lb / 2) + r / 4 * (x ^ 2 + y ^ 2 + 1) * y ^ 2 ≤ c * y * (z + x + y))
    (hWα : -(La / 2) + z ^ 2 - r / 4 * (1 - x ^ 2) * x ^ 2 ≤ K₁)
    (hmax : Lb + 4 * c ^ 2 / r * La ≤ 0) :
    y ^ 2 ≤ 4 * c ^ 2 / r * (max (1 - x ^ 2) 0 + 4 * (1 + 2 * K₁) / r) := by
  have hβ := neg_div_two_add_mul_sq_mul_sq_add_mul_sq_le hr hWβ
  have hA : 0 ≤ 4 * c ^ 2 / r := by positivity
  -- Adding `4 c² / r` times the `α` inequality cancels the gradient terms.
  have hα : 4 * c ^ 2 / r * (-(La / 2) + z ^ 2 - r / 4 * (1 - x ^ 2) * x ^ 2) ≤
      4 * c ^ 2 / r * K₁ :=
    mul_le_mul_of_nonneg_left hWα hA
  have hkey : r / 16 * (2 * x ^ 2 + 3) * y ^ 2 ≤
      c ^ 2 * (1 - x ^ 2) * x ^ 2 + c ^ 2 * (3 + 4 * K₁) / r := by
    have e₁ : 4 * c ^ 2 / r * (-(La / 2) + z ^ 2 - r / 4 * (1 - x ^ 2) * x ^ 2) =
        -(4 * c ^ 2 / r * La / 2) + 4 * c ^ 2 / r * z ^ 2 - c ^ 2 * (1 - x ^ 2) * x ^ 2 := by
      field_simp
    rw [e₁] at hα
    linear_combination hβ + hα + hmax / 2
  -- Dividing by `(r / 16) (2 x² + 3)` gives the bound.
  set w := max (1 - x ^ 2) 0
  have hw₀ : 0 ≤ w := le_max_right _ _
  have hw₁ : 1 - x ^ 2 ≤ w := le_max_left _ _
  have hpos : 0 < r / 16 * (2 * x ^ 2 + 3) := by positivity
  have hwx : (1 - x ^ 2) * x ^ 2 ≤ (2 * x ^ 2 + 3) / 4 * w := by
    rcases le_or_gt (x ^ 2) 1 with h | h
    · nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  have hrhs : c ^ 2 * (1 - x ^ 2) * x ^ 2 + c ^ 2 * (3 + 4 * K₁) / r ≤
      r / 16 * (2 * x ^ 2 + 3) * (4 * c ^ 2 / r * (w + 4 * (1 + 2 * K₁) / r)) := by
    have e : r / 16 * (2 * x ^ 2 + 3) * (4 * c ^ 2 / r * (w + 4 * (1 + 2 * K₁) / r)) =
        c ^ 2 * ((2 * x ^ 2 + 3) / 4 * w) + c ^ 2 * ((2 * x ^ 2 + 3) * (1 + 2 * K₁)) / r := by
      field_simp
      ring
    rw [e]
    have h₁ : c ^ 2 * ((1 - x ^ 2) * x ^ 2) ≤ c ^ 2 * ((2 * x ^ 2 + 3) / 4 * w) :=
      mul_le_mul_of_nonneg_left hwx (sq_nonneg c)
    have h₂ : c ^ 2 * (3 + 4 * K₁) / r ≤ c ^ 2 * ((2 * x ^ 2 + 3) * (1 + 2 * K₁)) / r := by
      gcongr
      nlinarith [sq_nonneg x]
    linear_combination h₁ + h₂
  exact le_of_mul_le_mul_left (hkey.trans hrhs) hpos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {A B F : M → Type*} [∀ x, SeminormedAddCommGroup (A x)] [∀ x, SeminormedAddCommGroup (B x)]
  [∀ x, SeminormedAddCommGroup (F x)]
  {α : (x : M) → A x} {β : (x : M) → B x} {Dα : (x : M) → F x} {r c K₁ K₃ : ℝ}

/-- *Taubes's bound on {lean}`β` at a maximum point.* Suppose that at a point {lean}`x₀` the
functions $`|\alpha|^2` and $`|\beta|^2` are $`C^2` and satisfy the projected Weitzenböck
inequalities
$`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 - (r / 4)(1 - |\alpha|^2)|\alpha|^2 \le K_1` and
$`-\Delta|\beta|^2 / 2 + (r / 4)(|\alpha|^2 + 1)|\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`,
and the coarse bound $`|\alpha|^2 + |\beta|^2 \le 1 + K_3 / r`. If {lean}`x₀` is a local maximum of
$`|\beta|^2 + (4 c^2 / r)|\alpha|^2`, then

$`|\beta(x_0)|^2 \le (4 c^2 / r)(1 - |\alpha(x_0)|^2) + 32 c^2 (K_1 + K_3 / 8 + 2 (1 + K_3 / r)) / r^2`.
-/
theorem norm_sq_le_div_mul_one_sub_add_div_sq_of_isLocalMax_of_le_const (hr : 0 < r)
    (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃) {x₀ : M}
    (hα : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖α y‖ ^ 2) x₀)
    (hβ : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖β y‖ ^ 2) x₀)
    (hWα : -(Manifold.laplaceBeltrami I (fun y ↦ ‖α y‖ ^ 2) x₀ / 2) + ‖Dα x₀‖ ^ 2 -
      r / 4 * (1 - ‖α x₀‖ ^ 2) * ‖α x₀‖ ^ 2 ≤ K₁)
    (hWβ : -(Manifold.laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x₀ / 2) +
      r / 4 * (‖α x₀‖ ^ 2 + 1) * ‖β x₀‖ ^ 2 ≤ c * ‖β x₀‖ * (‖Dα x₀‖ + ‖α x₀‖ + ‖β x₀‖))
    (hC : ‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 ≤ 1 + K₃ / r)
    (hmax : IsLocalMax (fun y ↦ ‖β y‖ ^ 2 + 4 * c ^ 2 / r * ‖α y‖ ^ 2) x₀) :
    ‖β x₀‖ ^ 2 ≤ 4 * c ^ 2 / r * (1 - ‖α x₀‖ ^ 2) +
      32 * c ^ 2 * (K₁ + K₃ / 8 + 2 * (1 + K₃ / r)) / r ^ 2 := by
  exact sq_le_of_add_mul_nonpos hr hK₁ hK₃ hWα hWβ
    (Manifold.laplaceBeltrami_add_mul_nonpos_of_isLocalMax hβ hα
      BoundarylessManifold.isInteriorPoint hmax) hC

/-- *Taubes's pointwise bound* $`|\beta|^2 \le (C / r) w_+ + C / r^2`, with
$`w_+ = \max(1 - |\alpha|^2, 0)` and $`C = 32 c^2 (K_1 + 3 K_3 + 2)`. On a compact boundaryless
Riemannian manifold, suppose $`|\alpha|^2` and $`|\beta|^2` are $`C^2` and satisfy the projected
Weitzenböck inequalities
$`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 - (r / 4)(1 - |\alpha|^2)|\alpha|^2 \le K_1` and
$`-\Delta|\beta|^2 / 2 + (r / 4)(|\alpha|^2 + 1)|\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`,
and the coarse bound $`|\alpha|^2 + |\beta|^2 \le 1 + K_3 / r`, with $`r \ge 1`. Then the bound
holds everywhere. -/
theorem norm_sq_le_div_mul_max_one_sub_add_div_sq [CompactSpace M] (hr : 1 ≤ r) (hK₁ : 0 ≤ K₁)
    (hK₃ : 0 ≤ K₃)
    (hα : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖α y‖ ^ 2) (hβ : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖β y‖ ^ 2)
    (hWα : ∀ y, -(Manifold.laplaceBeltrami I (fun y ↦ ‖α y‖ ^ 2) y / 2) + ‖Dα y‖ ^ 2 -
      r / 4 * (1 - ‖α y‖ ^ 2) * ‖α y‖ ^ 2 ≤ K₁)
    (hWβ : ∀ y, -(Manifold.laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) y / 2) +
      r / 4 * (‖α y‖ ^ 2 + 1) * ‖β y‖ ^ 2 ≤ c * ‖β y‖ * (‖Dα y‖ + ‖α y‖ + ‖β y‖))
    (hC : ∀ y, ‖α y‖ ^ 2 + ‖β y‖ ^ 2 ≤ 1 + K₃ / r) (y : M) :
    ‖β y‖ ^ 2 ≤ 32 * c ^ 2 * (K₁ + 3 * K₃ + 2) / r * max (1 - ‖α y‖ ^ 2) 0 +
      32 * c ^ 2 * (K₁ + 3 * K₃ + 2) / r ^ 2 := by
  have hr₀ : 0 < r := one_pos.trans_le hr
  -- `|β|² + (4 c² / r) |α|²` attains its maximum at some `x₀`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨y, Set.mem_univ y⟩
    (hβ.continuous.add (continuous_const.mul hα.continuous)).continuousOn
  have hgy : ‖β y‖ ^ 2 + 4 * c ^ 2 / r * ‖α y‖ ^ 2 ≤
      ‖β x₀‖ ^ 2 + 4 * c ^ 2 / r * ‖α x₀‖ ^ 2 :=
    hx₀ (Set.mem_univ y)
  have hx := norm_sq_le_div_mul_one_sub_add_div_sq_of_isLocalMax_of_le_const hr₀ hK₁ hK₃ (hα x₀)
    (hβ x₀) (hWα x₀) (hWβ x₀) (hC x₀) (hx₀.isLocalMax Filter.univ_mem)
  -- Compare the two terms with those of the claimed bound, using `K₃ / r ≤ K₃`.
  have hw : 4 * c ^ 2 / r * (1 - ‖α y‖ ^ 2) ≤
      32 * c ^ 2 * (K₁ + 3 * K₃ + 2) / r * max (1 - ‖α y‖ ^ 2) 0 := by
    have hc : 4 * c ^ 2 / r ≤ 32 * c ^ 2 * (K₁ + 3 * K₃ + 2) / r := by
      refine div_le_div_of_nonneg_right ?_ hr₀.le
      nlinarith [mul_nonneg (sq_nonneg c) (by positivity : 0 ≤ 32 * K₁ + 96 * K₃ + 60)]
    calc 4 * c ^ 2 / r * (1 - ‖α y‖ ^ 2) ≤ 4 * c ^ 2 / r * max (1 - ‖α y‖ ^ 2) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (le_max_right _ _)
  have hK : 32 * c ^ 2 * (K₁ + K₃ / 8 + 2 * (1 + K₃ / r)) / r ^ 2 ≤
      32 * c ^ 2 * (K₁ + 3 * K₃ + 2) / r ^ 2 := by
    have : K₃ / r ≤ K₃ := div_le_self hK₃ hr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  linarith

/-! ### The bound with the full potential of the $`\beta` inequality

Keeping the term $`(r / 4)|\beta|^4` of the $`\beta` inequality, the coarse bound is only needed for
$`|\alpha|^2`, and it enters only away from the maximum point. -/

/-- *Taubes's {lean}`β` bound at a maximum point.* Suppose that at a point {lean}`x₀` the functions
$`|\alpha|^2` and $`|\beta|^2` are $`C^2` and satisfy the projected Weitzenböck inequalities
$`-\Delta|\beta|^2 / 2 + (r / 4)(|\alpha|^2 + |\beta|^2 + 1)|\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`
and $`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 - (r / 4)(1 - |\alpha|^2)|\alpha|^2 \le K_1`, with
$`0 < r` and $`0 \le K_1`. If {lean}`x₀` is a local maximum of
$`|\beta|^2 + (4 c^2 / r) |\alpha|^2`, then
$`|\beta(x_0)|^2 \le (4 c^2 / r) (\max(1 - |\alpha(x_0)|^2, 0) + 4 (1 + 2 K_1) / r)`. -/
theorem norm_sq_le_div_mul_max_one_sub_add_div_of_isLocalMax (hr : 0 < r) (hK₁ : 0 ≤ K₁)
    {x₀ : M} (hα : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖α y‖ ^ 2) x₀)
    (hβ : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖β y‖ ^ 2) x₀)
    (hWβ : -(Manifold.laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x₀ / 2) +
        r / 4 * (‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 + 1) * ‖β x₀‖ ^ 2 ≤
      c * ‖β x₀‖ * (‖Dα x₀‖ + ‖α x₀‖ + ‖β x₀‖))
    (hWα : -(Manifold.laplaceBeltrami I (fun y ↦ ‖α y‖ ^ 2) x₀ / 2) + ‖Dα x₀‖ ^ 2 -
      r / 4 * (1 - ‖α x₀‖ ^ 2) * ‖α x₀‖ ^ 2 ≤ K₁)
    (hmax : IsLocalMax (fun y ↦ ‖β y‖ ^ 2 + 4 * c ^ 2 / r * ‖α y‖ ^ 2) x₀) :
    ‖β x₀‖ ^ 2 ≤ 4 * c ^ 2 / r * (max (1 - ‖α x₀‖ ^ 2) 0 + 4 * (1 + 2 * K₁) / r) := by
  exact sq_le_of_add_div_mul_nonpos hr hK₁ hWβ hWα
    (Manifold.laplaceBeltrami_add_mul_nonpos_of_isLocalMax hβ hα
      BoundarylessManifold.isInteriorPoint hmax)

/-- *Taubes's pointwise bound* $`|\beta|^2 \le (C / r) w_+ + C / r^2`, with
$`w_+ = \max(1 - |\alpha|^2, 0)`. On a compact boundaryless Riemannian manifold, suppose
$`|\alpha|^2` and $`|\beta|^2` are $`C^2` and satisfy the projected Weitzenböck inequalities
$`-\Delta|\beta|^2 / 2 + (r / 4)(|\alpha|^2 + |\beta|^2 + 1)|\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`
and $`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 - (r / 4)(1 - |\alpha|^2)|\alpha|^2 \le K_1`, and
the coarse bound $`|\alpha|^2 \le 1 + K_3 / r`, with $`0 < r`, $`0 \le K_1` and $`0 \le K_3`. Then
everywhere

$`|\beta|^2 \le (4 c^2 / r) (w_+ + (4 + 8 K_1 + K_3) / r)`. -/
theorem norm_sq_le_div_mul_max_one_sub_add_div [CompactSpace M] (hr : 0 < r)
    (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃)
    (hα : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖α y‖ ^ 2) (hβ : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖β y‖ ^ 2)
    (hWβ : ∀ y, -(Manifold.laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) y / 2) +
        r / 4 * (‖α y‖ ^ 2 + ‖β y‖ ^ 2 + 1) * ‖β y‖ ^ 2 ≤
      c * ‖β y‖ * (‖Dα y‖ + ‖α y‖ + ‖β y‖))
    (hWα : ∀ y, -(Manifold.laplaceBeltrami I (fun y ↦ ‖α y‖ ^ 2) y / 2) + ‖Dα y‖ ^ 2 -
      r / 4 * (1 - ‖α y‖ ^ 2) * ‖α y‖ ^ 2 ≤ K₁)
    (hC : ∀ y, ‖α y‖ ^ 2 ≤ 1 + K₃ / r) (y : M) :
    ‖β y‖ ^ 2 ≤ 4 * c ^ 2 / r * (max (1 - ‖α y‖ ^ 2) 0 + (4 + 8 * K₁ + K₃) / r) := by
  -- `|β|² + (4 c² / r) |α|²` attains its maximum at some `x₀`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨y, Set.mem_univ y⟩
    (hβ.continuous.add (continuous_const.mul hα.continuous)).continuousOn
  have hfy : ‖β y‖ ^ 2 + 4 * c ^ 2 / r * ‖α y‖ ^ 2 ≤
      ‖β x₀‖ ^ 2 + 4 * c ^ 2 / r * ‖α x₀‖ ^ 2 :=
    hx₀ (Set.mem_univ y)
  have hx := norm_sq_le_div_mul_max_one_sub_add_div_of_isLocalMax hr hK₁ (hα x₀) (hβ x₀)
    (hWβ x₀) (hWα x₀) (hx₀.isLocalMax Filter.univ_mem)
  have hA : 0 ≤ 4 * c ^ 2 / r := by positivity
  -- At the maximum, `w₊ + |α|² = max 1 |α|² ≤ 1 + K₃ / r`.
  have hmax₀ : max (1 - ‖α x₀‖ ^ 2) 0 + ‖α x₀‖ ^ 2 ≤ 1 + K₃ / r := by
    rcases le_total (1 - ‖α x₀‖ ^ 2) 0 with h | h
    · rw [max_eq_right h]; linarith [hC x₀]
    · rw [max_eq_left h]; linarith [div_nonneg hK₃ hr.le]
  have hw : 1 - ‖α y‖ ^ 2 ≤ max (1 - ‖α y‖ ^ 2) 0 := le_max_left _ _
  -- Bounding `|β(y)|² + (4 c² / r) |α(y)|²` by its value at `x₀`.
  have h₁ : 4 * c ^ 2 / r * (max (1 - ‖α x₀‖ ^ 2) 0 + ‖α x₀‖ ^ 2) ≤
      4 * c ^ 2 / r * (1 + K₃ / r) :=
    mul_le_mul_of_nonneg_left hmax₀ hA
  have h₂ : 4 * c ^ 2 / r * (1 - ‖α y‖ ^ 2) ≤ 4 * c ^ 2 / r * max (1 - ‖α y‖ ^ 2) 0 :=
    mul_le_mul_of_nonneg_left hw hA
  linear_combination hfy + hx + h₁ + h₂

end TauCeti.SeibergWitten
