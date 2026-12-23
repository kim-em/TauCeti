/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Inner-product half-spaces

A translation orthogonal to the normal vector preserves a strict half-space, and the open and closed
half-spaces are convex ({forward}`TauCeti.convex_of_halfSpace`,
{forward}`TauCeti.convex_setOf_le_inner`). The ball of radius $`r` about a unit vector $`x` lies in
the half-space $`\{z \mid 1 - r \le \langle x, z \rangle\}`, and more generally a closed ball
$`\operatorname{closedBall}(w, r)` lies in $`\{y \mid \langle y, \nu \rangle < c\}` whenever
$`\langle w, \nu \rangle + r \|\nu\| < c` ({forward}`TauCeti.closedBall_subset_setOf_inner_lt`) and
in $`\{y \mid c < \langle y, \nu \rangle\}` whenever $`c + r \|\nu\| < \langle w, \nu \rangle`
({forward}`TauCeti.closedBall_subset_setOf_lt_inner`); for $`\nu \ne 0`, an open ball
$`\operatorname{ball}(w, r)` lies in $`\{y \mid c < \langle y, \nu \rangle\}` already when
$`c + r \|\nu\| \le \langle w, \nu \rangle` ({forward}`TauCeti.ball_subset_setOf_lt_inner`). For
$`\nu \ne 0` and $`x` in the closed half-space $`\{z \mid c \le \langle z, \nu \rangle\}`, the open
ball of radius $`\rho` about $`x + (\rho / \|\nu\|) \nu` lies in the open half-space
$`\{z \mid c < \langle z, \nu \rangle\}` ({forward}`TauCeti.ball_add_smul_subset_setOf_lt_inner`).
For $`\nu \ne 0`, the foot $`x - ((\langle x, \nu \rangle - c) / \|\nu\|^2) \nu` of the
perpendicular from $`x` lies on the hyperplane $`\{y \mid \langle y, \nu \rangle = c\}`, at distance
$`|\langle x, \nu \rangle - c| / \|\nu\|` from $`x`
({forward}`TauCeti.exists_inner_eq_and_dist_eq`), and every point of that hyperplane lies at
distance at least $`(\langle x, \nu \rangle - c) / \|\nu\|` from $`x`. For $`\nu \ne 0`, the
half-space $`\{x \mid \langle x, \nu \rangle < c\}` is the half-space
$`\{x \mid \langle x, \|\nu\|^{-1} \nu \rangle < c / \|\nu\|\}` of a unit vector
({forward}`TauCeti.setOf_inner_lt_eq_smul_inv_norm`), and likewise for the hyperplane
$`\{x \mid \langle x, \nu \rangle = c\}` ({forward}`TauCeti.setOf_inner_eq_eq_smul_inv_norm`).
Moving by $`c \nu` along a unit normal $`\nu` raises the height $`\langle \cdot, \nu \rangle` by
$`c` ({forward}`TauCeti.real_inner_add_smul_self_of_norm_eq_one`). The half-space
$`\{z \mid \langle z - x, \nu \rangle < b\}` is open ({forward}`TauCeti.isOpen_setOf_inner_sub_lt`),
and translating $`\{x \mid \langle x, \nu \rangle < s\}` by any $`v` gives
$`\{x \mid \langle x, \nu \rangle < s + \langle v, \nu \rangle\}`
({forward}`TauCeti.vadd_setOf_inner_lt`). Being strictly closer to $`p` than to $`q` is the strict
half-space $`\{x \mid \langle x - c, q - p \rangle < (\|q - c\|^2 - \|p - c\|^2) / 2\}` for any
basepoint $`c` ({forward}`TauCeti.norm_sub_lt_norm_sub_iff_inner_sub_lt`), with right-hand side $`0`
when $`c` is equidistant from $`p` and $`q`
({forward}`TauCeti.norm_sub_lt_norm_sub_iff_inner_sub_neg`). If a set $`\Omega` agrees with the
half-space $`\{x \mid c < \langle x, \nu \rangle\}` on a ball and $`\nu \ne 0`, every point of the
hyperplane $`\{x \mid \langle x, \nu \rangle = c\}` in that ball is a limit of points outside
$`\operatorname{closure}(\Omega)` ({forward}`TauCeti.mem_closure_compl_closure_of_inter_ball_eq`).
In rigid coordinates $`e \colon F \simeq^{ai} \mathbb{R} \times E`, the normal coordinate $`e(x)_1`
(the first component of $`e(x)`) is $`\langle x, \nu \rangle` plus a constant, so the region where
it is positive is a half-space.
-/

public section

namespace TauCeti

open scoped InnerProductSpace Pointwise

/-- Every translation parallel to the boundary of the half-space
$`\{x \mid c < \langle x, \nu \rangle\}` maps it into itself. -/
theorem mapsTo_add_smul_of_halfSpace {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {ν τ : E} {c : ℝ}
    (hΩ : ∀ x, x ∈ s ↔ c < ⟪x, ν⟫_ℝ) (hτ : ⟪τ, ν⟫_ℝ = 0) (t : ℝ) :
    Set.MapsTo (· + t • τ) s s := fun x hx =>
  (hΩ _).2 (by simpa [inner_add_left, real_inner_smul_left, hτ] using (hΩ x).1 hx)

/-- The half-space $`\{x \mid c < \langle x, \nu \rangle\}` is convex. -/
theorem convex_of_halfSpace {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {ν : E} {c : ℝ} (hΩ : ∀ x, x ∈ s ↔ c < ⟪x, ν⟫_ℝ) : Convex ℝ s := by
  obtain rfl : s = {x | c < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using
    convex_halfSpace_gt ((innerₗ E).flip ν).isLinear c

/-- The closed half-space {lean}`{x : E | c ≤ ⟪x, ν⟫_ℝ}` is convex. -/
theorem convex_setOf_le_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : E) (c : ℝ) : Convex ℝ {x : E | c ≤ ⟪x, ν⟫_ℝ} :=
  convex_halfSpace_ge ⟨fun x y => inner_add_left x y ν, fun a x => real_inner_smul_left x ν a⟩ c

/-- The inner product of a unit vector {lean}`x` with {lean}`z` is at least $`1 - \|z - x\|`. -/
theorem one_sub_norm_sub_le_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) (z : E) : 1 - ‖z - x‖ ≤ ⟪x, z⟫_ℝ := by
  have h := real_inner_le_norm x (x - z)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hx, norm_sub_rev] at h
  linarith

/-- A closed ball {lean}`Metric.closedBall w r` lies in the open half-space
$`\{y \mid \langle y, \nu \rangle < c\}` whenever $`\langle w, \nu \rangle + r \|\nu\| < c`. -/
theorem closedBall_subset_setOf_inner_lt {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w ν : E} {r c : ℝ} (h : ⟪w, ν⟫_ℝ + r * ‖ν‖ < c) :
    Metric.closedBall w r ⊆ {y | ⟪y, ν⟫_ℝ < c} := fun y hy => by
  have hyw := (real_inner_le_norm (y - w) ν).trans
    (mul_le_mul_of_nonneg_right (mem_closedBall_iff_norm.1 hy) (norm_nonneg ν))
  rw [inner_sub_left] at hyw
  exact Set.mem_ofPred.2 (by linarith)

/-- A closed ball {lean}`Metric.closedBall w r` lies in the open half-space
$`\{y \mid c < \langle y, \nu \rangle\}` whenever $`c + r \|\nu\| < \langle w, \nu \rangle`. -/
theorem closedBall_subset_setOf_lt_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w ν : E} {r c : ℝ} (h : c + r * ‖ν‖ < ⟪w, ν⟫_ℝ) :
    Metric.closedBall w r ⊆ {y | c < ⟪y, ν⟫_ℝ} := fun y hy => by
  have h' : ⟪w, -ν⟫_ℝ + r * ‖-ν‖ < -c := by
    rw [inner_neg_right, norm_neg]
    linarith
  simpa [inner_neg_right] using closedBall_subset_setOf_inner_lt h' hy

/-- An open ball {lean}`Metric.ball w r` lies in the open half-space
$`\{y \mid c < \langle y, \nu \rangle\}` whenever $`\nu \ne 0` and
$`c + r \|\nu\| \le \langle w, \nu \rangle`. -/
theorem ball_subset_setOf_lt_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w ν : E} {r c : ℝ} (hν : ν ≠ 0) (h : c + r * ‖ν‖ ≤ ⟪w, ν⟫_ℝ) :
    Metric.ball w r ⊆ {y | c < ⟪y, ν⟫_ℝ} := by
  intro y hy
  have hyw : ‖w - y‖ < r := by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
  have hcs : ⟪w - y, ν⟫_ℝ < r * ‖ν‖ :=
    (real_inner_le_norm (w - y) ν).trans_lt
      (mul_lt_mul_of_pos_right hyw (norm_pos_iff.2 hν))
  rw [inner_sub_left] at hcs
  exact Set.mem_ofPred.2 (by linarith)

/-- For a point {lean}`x` of the closed half-space $`\{z \mid c \le \langle z, \nu \rangle\}`,
$`\nu \ne 0`, the open ball of radius {lean}`ρ` about $`x + (\rho / \|\nu\|) \nu` lies in the open
half-space $`\{z \mid c < \langle z, \nu \rangle\}`. -/
theorem ball_add_smul_subset_setOf_lt_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν x : E} {c ρ : ℝ} (hν : ν ≠ 0) (hx : c ≤ ⟪x, ν⟫_ℝ) :
    Metric.ball (x + (ρ / ‖ν‖) • ν) ρ ⊆ {z | c < ⟪z, ν⟫_ℝ} :=
  ball_subset_setOf_lt_inner hν (by
    have h : ρ / ‖ν‖ * ‖ν‖ ^ 2 = ρ * ‖ν‖ := by
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hν)]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h]
    linarith)

/-- The vector $`(t / \|\nu\|^2) \nu` has norm $`|t| / \|\nu\|`. -/
theorem norm_div_norm_sq_smul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (ν : E) : ‖(t / ‖ν‖ ^ 2) • ν‖ = |t| / ‖ν‖ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖ν‖ ^ 2)]
  field_simp

/-- The foot $`x - ((\langle x, \nu \rangle - c) / \|\nu\|^2) \nu` of the perpendicular from
{lean}`x` to the hyperplane $`\{y \mid \langle y, \nu \rangle = c\}` lies on that hyperplane. -/
theorem real_inner_sub_div_norm_sq_smul_self_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (x : E) (c : ℝ) :
    ⟪x - ((⟪x, ν⟫_ℝ - c) / ‖ν‖ ^ 2) • ν, ν⟫_ℝ = c := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_pos (norm_pos_iff.2 hν) 2).ne', sub_sub_cancel]

/-- For a unit vector {lean}`ν`, the height $`\langle \cdot, \nu \rangle` of $`y + c \nu` is that of
{lean}`y` plus {lean}`c`. -/
theorem real_inner_add_smul_self_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ‖ν‖ = 1) (y : E) (c : ℝ) :
    ⟪y + c • ν, ν⟫_ℝ = ⟪y, ν⟫_ℝ + c := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
  ring

/-- The half-space $`\{z \mid \langle z - x, \nu \rangle < b\}` below a level of
$`z \mapsto \langle z - x, \nu \rangle` is open. -/
theorem isOpen_setOf_inner_sub_lt {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x ν : E) (b : ℝ) : IsOpen {z : E | ⟪z - x, ν⟫_ℝ < b} :=
  isOpen_lt (by fun_prop) continuous_const

/-- Translating the half-space $`\{x \mid \langle x, \nu \rangle < s\}` by {lean}`v` gives
$`\{x \mid \langle x, \nu \rangle < s + \langle v, \nu \rangle\}`. -/
theorem vadd_setOf_inner_lt {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v ν : E) (s : ℝ) :
    v +ᵥ {x : E | ⟪x, ν⟫_ℝ < s} = {x | ⟪x, ν⟫_ℝ < s + ⟪v, ν⟫_ℝ} := by
  ext x
  simp [Set.mem_vadd_set_iff_neg_vadd_mem, ← sub_eq_neg_add, inner_sub_left, sub_lt_iff_lt_add]

/-- Every point {lean}`w` of the hyperplane $`\{y \mid \langle y, \nu \rangle = c\}` lies at
distance at least $`(\langle x, \nu \rangle - c) / \|\nu\|` from {lean}`x`. -/
theorem div_norm_le_dist_of_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x w ν : E} {c : ℝ} (hw : ⟪w, ν⟫_ℝ = c) : (⟪x, ν⟫_ℝ - c) / ‖ν‖ ≤ dist x w := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  rw [div_le_iff₀ (norm_pos_iff.2 hν), dist_eq_norm, ← hw, ← inner_sub_left]
  exact real_inner_le_norm _ _

/-- *The foot of the perpendicular.* For $`\nu \ne 0`, some point of the hyperplane
$`\{y \mid \langle y, \nu \rangle = c\}` lies at distance exactly {lean}`|⟪w, ν⟫_ℝ - c| / ‖ν‖` from
{lean}`w`, namely $`w - ((\langle w, \nu \rangle - c) / \|\nu\|^2) \nu`. -/
theorem exists_inner_eq_and_dist_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ν ≠ 0) (w : E) (c : ℝ) :
    ∃ z, ⟪z, ν⟫_ℝ = c ∧ dist w z = |⟪w, ν⟫_ℝ - c| / ‖ν‖ :=
  ⟨w - ((⟪w, ν⟫_ℝ - c) / ‖ν‖ ^ 2) • ν, real_inner_sub_div_norm_sq_smul_self_eq hν w c, by
    rw [dist_eq_norm, sub_sub_cancel, norm_div_norm_sq_smul_self]⟩

/-- For a nonzero {lean}`ν`, $`\{x \mid \langle x, \nu \rangle < c\}` is the half-space of the unit
vector {lean}`‖ν‖⁻¹ • ν` at level $`c / \|\nu\|`. -/
theorem setOf_inner_lt_eq_smul_inv_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (c : ℝ) :
    {x : E | ⟪x, ν⟫_ℝ < c} = {x | ⟪x, ‖ν‖⁻¹ • ν⟫_ℝ < c / ‖ν‖} := by
  have hn : 0 < ‖ν‖ := norm_pos_iff.2 hν
  ext x
  simp only [Set.mem_ofPred_eq, real_inner_smul_right, lt_div_iff₀ hn]
  field_simp

/-- For a nonzero {lean}`ν`, the hyperplane $`\{x \mid \langle x, \nu \rangle = c\}` is the
hyperplane of the unit vector {lean}`‖ν‖⁻¹ • ν` at level $`c / \|\nu\|`. -/
theorem setOf_inner_eq_eq_smul_inv_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ν ≠ 0) (c : ℝ) :
    {x : E | ⟪x, ν⟫_ℝ = c} = {x | ⟪x, ‖ν‖⁻¹ • ν⟫_ℝ = c / ‖ν‖} := by
  ext x
  simp only [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_eq_div]
  exact (div_left_inj₀ (norm_ne_zero_iff.2 hν)).symm

/-- Comparing distances from two points is equivalent to a strict affine bisector inequality,
written relative to an arbitrary basepoint. -/
theorem norm_sub_lt_norm_sub_iff_inner_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x p q c : E} :
    ‖x - p‖ < ‖x - q‖ ↔ ⟪x - c, q - p⟫_ℝ < (‖q - c‖ ^ 2 - ‖p - c‖ ^ 2) / 2 := by
  have hp : x - p = (x - c) - (p - c) := by abel
  have hq : x - q = (x - c) - (q - c) := by abel
  have hqp : q - p = (q - c) - (p - c) := by abel
  rw [hp, hq, hqp, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real (x - c),
    norm_sub_sq_real (x - c), inner_sub_right (x - c) (q - c)]
  constructor <;> intro h <;> linarith

/-- Relative to a point {lean}`c` equidistant from {lean}`p` and {lean}`q`, being strictly closer to
{lean}`p` than to {lean}`q` is the strict half-space $`\{x \mid \langle x - c, q - p \rangle < 0\}`.
-/
theorem norm_sub_lt_norm_sub_iff_inner_sub_neg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x p q c : E} (h : ‖p - c‖ = ‖q - c‖) :
    ‖x - p‖ < ‖x - q‖ ↔ ⟪x - c, q - p⟫_ℝ < 0 := by
  rw [norm_sub_lt_norm_sub_iff_inner_sub_lt (c := c), h, sub_self, zero_div]

open Filter Topology in
/-- A point {lean}`z` of the hyperplane $`\langle z, \nu \rangle = c_0` inside
$`\operatorname{ball}(y_0, r)` is a limit of points outside {lean}`closure Ω`, when $`\nu \ne 0` and
$`\Omega \cap \operatorname{ball}(y_0, r)` is the half-ball
$`\{c_0 < \langle x, \nu \rangle\} \cap \operatorname{ball}(y_0, r)`: the points $`z - t\nu`,
$`t > 0` small, lie below the hyperplane in a region disjoint from {lean}`Ω`. -/
theorem mem_closure_compl_closure_of_inter_ball_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H Ω : Set E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {y₀ : E} {r : ℝ}
    (hΩ : Ω ∩ Metric.ball y₀ r = H ∩ Metric.ball y₀ r) {z : E} (hzr : z ∈ Metric.ball y₀ r)
    (hzν : ⟪z, ν⟫_ℝ = c₀) : z ∈ closure (closure Ω)ᶜ := by
  have hW : {x | ⟪x, ν⟫_ℝ < c₀} ∩ Metric.ball y₀ r ⊆ (closure Ω)ᶜ := fun x hx =>
    Set.disjoint_left.1 (Disjoint.closure_right (Set.disjoint_left.2 fun y hy hyΩ => by
      have h1 : y ∈ Ω ∩ Metric.ball y₀ r := ⟨hyΩ, hy.2⟩
      rw [hΩ] at h1
      exact lt_asymm hy.1 ((hH y).1 h1.1))
      ((isOpen_lt (by fun_prop) continuous_const).inter Metric.isOpen_ball)) hx
  have hline : Tendsto (fun t : ℝ => z - t • ν) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ => z - t • ν).tendsto 0).mono_left
      nhdsWithin_le_nhds
  exact closure_mono hW <| mem_closure_of_tendsto hline
    (by
      filter_upwards [hline.eventually (Metric.isOpen_ball.mem_nhds hzr), self_mem_nhdsWithin]
        with t ht ht0
      refine ⟨(?_ : ⟪z - t • ν, ν⟫_ℝ < c₀), ht⟩
      have hν2 : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.2 hν) 2
      rw [inner_sub_left, real_inner_smul_left, hzν, real_inner_self_eq_norm_sq]
      nlinarith [Set.mem_Ioi.1 ht0])

end TauCeti

namespace AffineIsometryEquiv

open scoped InnerProductSpace

/-- *The normal coordinate of rigid coordinates is affine.* For an affine isometry equivalence
$`e \colon F \simeq^{ai} \mathbb{R} \times E`, the first coordinate {lean}`(e x).fst` is
$`\langle x, \nu \rangle` plus the first component of {lean}`e 0`, where $`\nu` is the preimage of
the unit normal $`(1, 0)` under the linear part of {lean}`e`. -/
theorem fst_apply_eq_inner_add {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (x : F) :
    (e x).fst = ⟪x, e.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))⟫_ℝ + (e 0).fst := by
  have hx : e.linearIsometryEquiv x = e x - e 0 := by
    simpa only [vsub_eq_sub, sub_zero] using e.map_vsub x 0
  rw [← e.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    WithLp.prod_inner_apply, hx]
  simp

end AffineIsometryEquiv
