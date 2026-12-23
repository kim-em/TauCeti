/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise bounds on large-parameter Seiberg–Witten solutions from the maximum principle

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\psi = \alpha u_0 + \beta`, where $`\alpha` is a
section of the twisting line and $`\beta` the component orthogonal to the canonical spinor $`u_0`.
The two components satisfy projected Weitzenböck equations

$`\nabla^*\nabla\alpha = (r / 4) (1 - |\alpha|^2 - |\beta|^2) \alpha + \mathfrak{a}`,
$`\nabla^*\nabla\beta + (r / 4) (1 + |\alpha|^2 + |\beta|^2) \beta = \mathfrak{b}`,

whose errors are bounded by $`|\mathfrak{a}| \le c (|\nabla\beta| + |\alpha| + |\beta|)` and
$`|\mathfrak{b}| \le c (|\nabla_a \alpha| + |\alpha| + |\beta|)`, with a constant $`c` independent
of $`r` that absorbs the torsion of $`J`, the curvature of the canonical connection and the forcing.
Pairing with $`\alpha` and $`\beta` and writing
$`\Delta = \operatorname{div} \circ \operatorname{grad}` ({name}`TauCeti.Manifold.laplaceBeltrami`),
so that
$`\langle \nabla^*\nabla\alpha, \alpha \rangle = |\nabla_a \alpha|^2 - \Delta|\alpha|^2 / 2`, gives
the scalar inequalities

$`-\Delta|\alpha|^2 / 2 + |\nabla_a \alpha|^2 + (r / 4) (|\alpha|^2 + |\beta|^2 - 1) |\alpha|^2 \le c |\alpha| (|\nabla\beta| + |\alpha| + |\beta|)`,
$`-\Delta|\beta|^2 / 2 + |\nabla\beta|^2 + (r / 4) (|\alpha|^2 + |\beta|^2 + 1) |\beta|^2 \le c |\beta| (|\nabla_a \alpha| + |\alpha| + |\beta|)`.

This file derives, by the maximum principle on a closed manifold, three of Taubes's coarse
pointwise bounds. Two come from the inequalities above, with constants depending only on $`c`:

* $`|\alpha|^2 + |\beta|^2 \le 1 + (c^2 + 8 c) / r` everywhere
  ({forward}`TauCeti.SeibergWitten.norm_sq_add_norm_sq_le_one_add_div`). At a maximum of
  $`|\alpha|^2 + |\beta|^2` the Laplacian is nonpositive, and the sum of the two inequalities
  becomes $`(r / 4) (|\psi|^2 - 1) |\psi|^2 \le (c^2 / 4 + 2 c) |\psi|^2` once the derivative terms
  of the right-hand side are absorbed into $`|\nabla_a \alpha|^2 + |\nabla\beta|^2`.
* $`|\beta|^2 \le (4 c^2 / r) (1 - |\alpha|^2) + K / r^2` everywhere, for
  $`r \ge \max 1 (\max (32 c) (c^2 + 8 c))` and $`K = 128 c^2 + 128 c^3 + 4 c^4 + 64 c^6`
  ({forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq`). This is Taubes's
  comparison argument: one evaluates the inequalities at a maximum of
  $`|\beta|^2 + (\kappa / r) |\alpha|^2` with $`\kappa = 4 c^2`. This choice lets the cross term
  $`c |\beta| |\nabla_a \alpha|` of the $`\beta` inequality be absorbed into
  $`(\kappa / r) |\nabla_a \alpha|^2 + (r / 16) |\beta|^2`, the first term coming from the $`\alpha`
  inequality. Substituting $`|\beta|^2 = v + (\kappa / r) (1 - |\alpha|^2)`, the terms
  $`c^2 |\alpha|^2 (1 - |\alpha|^2)` of the two potentials cancel, leaving
  $`-(c^2 / 2) (1 - |\alpha|^2)` on the right-hand side, which is $`O(r^{-1})` because
  $`|\alpha|^2 - 1 \le (c^2 + 8 c) / r`. Hence $`v` is bounded with the error $`O(r^{-2})` rather
  than $`O(r^{-1})`. In particular $`|\beta|^2 \le (K / r) w_+ + K / r^2` with
  $`w_+ = \max(1 - |\alpha|^2, 0)`
  ({forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_add_div_sq`), the form in which the coarse
  bounds of {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds`, such as
  {name (scope := "TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds")}`TauCeti.SeibergWitten.integral_norm_sq_le_div_sq`,
  take it as a hypothesis.

The third comes from the $`\alpha` inequality in its $`K_1` form. Once $`|\alpha|`, $`|\beta|` and
$`|\nabla\beta|` are bounded, dropping $`|\nabla_a \alpha|^2` and $`(r / 4)|\beta|^2|\alpha|^2` from
the $`\alpha` inequality leaves $`-\Delta|\alpha|^2 / 2 - (r / 4)(1 - |\alpha|^2)|\alpha|^2 \le K_1`
with $`K_1` independent of $`r`. At a maximum of $`|\alpha|^2`, where $`\Delta|\alpha|^2 \le 0`,
this gives $`(r / 4)(|\alpha|^2 - 1)|\alpha|^2 \le K_1`, hence the coarse bound
$`|\alpha|^2 \le 1 + 4 K_1 / r` everywhere
({forward}`TauCeti.SeibergWitten.norm_sq_le_one_add_mul_div`). With $`K_3 = 4 K_1` it supplies the
hypothesis $`|\alpha|^2 \le 1 + K_3 / r` of the $`\beta` bound
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.BetaBound")}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_one_sub_add_div`
and of the gradient bound
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.GradientBound")}`TauCeti.SeibergWitten.norm_sq_le_mul_max_one_sub_add`.

The same statements hold at a local maximum on any boundaryless Riemannian manifold
({forward}`TauCeti.SeibergWitten.norm_sq_add_norm_sq_le_one_add_div_of_isLocalMax`,
{forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq_of_isLocalMax`,
{forward}`TauCeti.SeibergWitten.le_one_add_mul_div_of_isLocalMax`, the last for any scalar function
$`u` satisfying $`-\Delta u / 2 - (r / 4)(1 - u) u \le K_1` at the maximum). The sections $`\alpha`,
$`\beta` and their covariant derivatives $`\nabla_a \alpha`, $`\nabla\beta` are arbitrary families
of elements of seminormed groups over the manifold satisfying the displayed inequalities; only the
squared norms $`|\alpha|^2` and $`|\beta|^2` need to be $`C^2`, and for the local statements only at
the maximum. Deriving the scalar inequalities from the Seiberg–Witten equations is not done here.

## Main results

* {forward}`TauCeti.SeibergWitten.norm_sq_add_norm_sq_le_one_add_div`:
  $`|\alpha|^2 + |\beta|^2 \le 1 + (c^2 + 8 c) / r`.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq`:
  $`|\beta|^2 \le (4 c^2 / r) (1 - |\alpha|^2) + K / r^2`.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_max_add_div_sq`:
  $`|\beta|^2 \le (C / r) \max(1 - |\alpha|^2, 0) + C / r^2`.
* {forward}`TauCeti.SeibergWitten.le_one_add_mul_div_of_isLocalMax`: the bound
  $`u \le 1 + 4 K_1 / r` at a local maximum of a function $`u` satisfying
  $`-\Delta u / 2 - (r / 4)(1 - u) u \le K_1` there.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_one_add_mul_div`: $`|\alpha|^2 \le 1 + 4 K_1 / r`, from
  the $`\alpha` inequality alone.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _The Seiberg–Witten equations and the Weinstein conjecture_, Geom. Topol. 11
  (2007), 2117–2202, Section 2.
-/

public section

open scoped Manifold

namespace TauCeti.SeibergWitten

/-! ### The pointwise algebra at a maximum -/

/-- At a point where the Laplacian of $`|\alpha|^2 + |\beta|^2` is nonpositive, the sum of the
projected Weitzenböck inequalities gives $`|\alpha|^2 + |\beta|^2 \le 1 + (c^2 + 8 c) / r`. Here
{lean}`a`, {lean}`b`, {lean}`da`, {lean}`db` stand for $`|\alpha|`, $`|\beta|`,
$`|\nabla_a \alpha|`, $`|\nabla\beta|`, and {lean}`ga`, {lean}`gb` for $`\Delta|\alpha|^2`,
$`\Delta|\beta|^2`. -/
private theorem sq_add_sq_le_of_weitzenbock {a b da db ga gb c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hα : -ga / 2 + da ^ 2 + r / 4 * (a ^ 2 + b ^ 2 - 1) * a ^ 2 ≤ c * a * (db + a + b))
    (hβ : -gb / 2 + db ^ 2 + r / 4 * (a ^ 2 + b ^ 2 + 1) * b ^ 2 ≤ c * b * (da + a + b))
    (hg : ga + gb ≤ 0) :
    a ^ 2 + b ^ 2 ≤ 1 + (c ^ 2 + 8 * c) / r := by
  set s := a ^ 2 + b ^ 2
  -- Absorb the derivative cross terms and bound the remaining ones by `2 c s`.
  have hda : c * b * da ≤ da ^ 2 + c ^ 2 * b ^ 2 / 4 := by nlinarith [sq_nonneg (da - c * b / 2)]
  have hdb : c * a * db ≤ db ^ 2 + c ^ 2 * a ^ 2 / 4 := by nlinarith [sq_nonneg (db - c * a / 2)]
  have hab : c * (a * (a + b) + b * (a + b)) ≤ 2 * c * s := by
    nlinarith [mul_nonneg hc (sq_nonneg (a - b))]
  -- Hence `(r / 4) (s - 1) s ≤ (c² / 4 + 2 c) s`.
  have hkey : r * (s - 1) * s ≤ (c ^ 2 + 8 * c) * s := by
    have hpot : r / 4 * (s - 1) * s ≤ r / 4 * (s - 1) * a ^ 2 + r / 4 * (s + 1) * b ^ 2 := by
      nlinarith [mul_nonneg hr.le (sq_nonneg b)]
    nlinarith
  rcases (show 0 ≤ s by positivity).eq_or_lt with hs0 | hs0
  · rw [← hs0]
    linarith [show 0 ≤ (c ^ 2 + 8 * c) / r by positivity]
  · -- If `s > 0`, divide by `s`.
    have hrs : r * (s - 1) ≤ c ^ 2 + 8 * c := le_of_mul_le_mul_right (by linarith) hs0
    have : s - 1 ≤ (c ^ 2 + 8 * c) / r := by rw [le_div_iff₀ hr]; linarith
    linarith

/-- The comparison step of the $`\beta` bound. With $`k = 4 c^2 / r`, $`r \ge 32 c` and
$`v = |\beta|^2 - k (1 - |\alpha|^2)`, at a point where
$`\Delta|\beta|^2 + k \Delta|\alpha|^2 \le 0` the projected Weitzenböck inequalities bound
$`(r / 8 + (r / 4) |\alpha|^2) v` by
$`(8 c^2 / r) |\alpha|^2 + (k c)^2 |\alpha|^2 / 4 + k c (|\alpha|^2 + |\alpha| |\beta|) - (c^2 / 2) (1 - |\alpha|^2)`.
The notation is that of {name}`sq_add_sq_le_of_weitzenbock`. -/
private theorem comparison_of_weitzenbock {a b da db ga gb c r k : ℝ} (hr : 0 < r)
    (hr32 : 32 * c ≤ r) (hk_def : k = 4 * c ^ 2 / r)
    (hα : -ga / 2 + da ^ 2 + r / 4 * (a ^ 2 + b ^ 2 - 1) * a ^ 2 ≤ c * a * (db + a + b))
    (hβ : -gb / 2 + db ^ 2 + r / 4 * (a ^ 2 + b ^ 2 + 1) * b ^ 2 ≤ c * b * (da + a + b))
    (hg : gb + k * ga ≤ 0) :
    r / 8 * (b ^ 2 - k * (1 - a ^ 2)) + r / 4 * a ^ 2 * (b ^ 2 - k * (1 - a ^ 2)) ≤
      8 * c ^ 2 / r * a ^ 2 + (k * c) ^ 2 * a ^ 2 / 4 + k * c * (a ^ 2 + a * b) -
        c ^ 2 / 2 * (1 - a ^ 2) := by
  have hk : 0 ≤ k := by rw [hk_def]; positivity
  have hkr : k * r = 4 * c ^ 2 := by rw [hk_def]; field_simp
  -- Add `k` times the `α` inequality to the `β` inequality; the Laplacian terms are `≥ 0`.
  have h1 : db ^ 2 + k * da ^ 2 + r / 4 * (a ^ 2 + b ^ 2 + 1) * b ^ 2 +
      c ^ 2 * (a ^ 2 + b ^ 2 - 1) * a ^ 2 ≤
        c * b * da + c * b * a + c * b * b + k * c * a * db + k * c * (a ^ 2 + a * b) := by
    have hkα := mul_le_mul_of_nonneg_left hα hk
    have e : k * (-ga / 2 + da ^ 2 + r / 4 * (a ^ 2 + b ^ 2 - 1) * a ^ 2) =
        k * (-ga / 2) + k * da ^ 2 + c ^ 2 * (a ^ 2 + b ^ 2 - 1) * a ^ 2 := by
      linear_combination (a ^ 2 + b ^ 2 - 1) * a ^ 2 / 4 * hkr
    linarith
  -- Absorb the cross terms.
  have h2 : c * b * da ≤ k * da ^ 2 + r / 16 * b ^ 2 := by
    have e : k * da ^ 2 + r / 16 * b ^ 2 - c * b * da = (8 * c * da - r * b) ^ 2 / (16 * r) := by
      rw [hk_def]; field_simp; ring
    have : 0 ≤ (8 * c * da - r * b) ^ 2 / (16 * r) := by positivity
    linarith
  have h3 : c * b * a ≤ r / 32 * b ^ 2 + 8 * c ^ 2 / r * a ^ 2 := by
    have e : r / 32 * b ^ 2 + 8 * c ^ 2 / r * a ^ 2 - c * b * a =
        (r * b - 16 * c * a) ^ 2 / (32 * r) := by
      field_simp; ring
    have : 0 ≤ (r * b - 16 * c * a) ^ 2 / (32 * r) := by positivity
    linarith
  have h4 : c * b * b ≤ r / 32 * b ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hr32 (sq_nonneg b)]
  have h5 : k * c * a * db ≤ db ^ 2 + (k * c) ^ 2 * a ^ 2 / 4 := by
    nlinarith [sq_nonneg (db - k * c * a / 2)]
  -- Rewrite the potential terms through `v = |β|² - k (1 - |α|²)`.
  have e : r / 4 * (a ^ 2 + b ^ 2 + 1) * b ^ 2 + c ^ 2 * (a ^ 2 + b ^ 2 - 1) * a ^ 2 -
      r / 8 * b ^ 2 = r / 8 * (b ^ 2 - k * (1 - a ^ 2)) + c ^ 2 / 2 * (1 - a ^ 2) +
        r / 4 * a ^ 2 * (b ^ 2 - k * (1 - a ^ 2)) + r / 4 * b ^ 4 + c ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination ((1 - a ^ 2) * (1 / 8 + a ^ 2 / 4)) * hkr
  have : 0 ≤ r / 4 * b ^ 4 := by positivity
  have : 0 ≤ c ^ 2 * a ^ 2 * b ^ 2 := by positivity
  linarith

/-- The right-hand side of {name}`comparison_of_weitzenbock` is $`O(1 / r)` once
$`|\alpha|^2 + |\beta|^2 \le 2` and $`|\alpha|^2 \le 1 + (c^2 + 8 c) / r`. -/
private theorem comparison_rhs_le {a b c r k : ℝ} (hc : 0 ≤ c) (hr1 : 1 ≤ r)
    (hk_def : k = 4 * c ^ 2 / r) (ha2 : a ^ 2 ≤ 2) (hab1 : a * b ≤ 1)
    (hw : -(1 - a ^ 2) ≤ (c ^ 2 + 8 * c) / r) :
    8 * c ^ 2 / r * a ^ 2 + (k * c) ^ 2 * a ^ 2 / 4 + k * c * (a ^ 2 + a * b) -
      c ^ 2 / 2 * (1 - a ^ 2) ≤ (16 * c ^ 2 + 16 * c ^ 3 + c ^ 4 / 2 + 8 * c ^ 6) / r := by
  have hr : 0 < r := by linarith
  have hkc : k * c = 4 * c ^ 3 / r := by rw [hk_def]; ring
  have t1 : 8 * c ^ 2 / r * a ^ 2 ≤ 16 * c ^ 2 / r := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
    linarith [mul_le_mul_of_nonneg_left ha2 (sq_nonneg c)]
  have t2 : (k * c) ^ 2 * a ^ 2 / 4 ≤ 8 * c ^ 6 / r := by
    have h6 : 0 ≤ c ^ 6 := by positivity
    rw [hkc]
    calc (4 * c ^ 3 / r) ^ 2 * a ^ 2 / 4 = 4 * c ^ 6 * a ^ 2 / r ^ 2 := by ring
      _ ≤ 4 * c ^ 6 * 2 / r ^ 2 := by gcongr
      _ ≤ 8 * c ^ 6 / r := by
        rw [div_le_div_iff₀ (by positivity) hr]
        linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 two_ne_zero) h6]
  have t3 : k * c * (a ^ 2 + a * b) ≤ 12 * c ^ 3 / r := by
    rw [hkc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
    linarith [mul_le_mul_of_nonneg_left (show a ^ 2 + a * b ≤ 3 by linarith) (pow_nonneg hc 3)]
  have t4 : -(c ^ 2 / 2 * (1 - a ^ 2)) ≤ c ^ 2 * (c ^ 2 + 8 * c) / (2 * r) := by
    calc -(c ^ 2 / 2 * (1 - a ^ 2)) = c ^ 2 / 2 * -(1 - a ^ 2) := by ring
      _ ≤ c ^ 2 / 2 * ((c ^ 2 + 8 * c) / r) := by gcongr
      _ = c ^ 2 * (c ^ 2 + 8 * c) / (2 * r) := by field_simp
  have e : (16 * c ^ 2 + 16 * c ^ 3 + c ^ 4 / 2 + 8 * c ^ 6) / r =
      16 * c ^ 2 / r + 8 * c ^ 6 / r + 12 * c ^ 3 / r + c ^ 2 * (c ^ 2 + 8 * c) / (2 * r) := by
    field_simp; ring
  linarith

/-- At a point where the Laplacian of $`|\beta|^2 + (4 c^2 / r) |\alpha|^2` is nonpositive, the
projected Weitzenböck inequalities and the bound $`|\alpha|^2 + |\beta|^2 \le 1 + (c^2 + 8 c) / r`
give $`|\beta|^2 \le (4 c^2 / r) (1 - |\alpha|^2) + K / r^2`. The notation is that of
{name}`sq_add_sq_le_of_weitzenbock`. -/
private theorem sq_le_of_weitzenbock {a b da db ga gb c r : ℝ} (hc : 0 ≤ c) (hr1 : 1 ≤ r)
    (hr32 : 32 * c ≤ r) (hrK : c ^ 2 + 8 * c ≤ r)
    (hs : a ^ 2 + b ^ 2 ≤ 1 + (c ^ 2 + 8 * c) / r)
    (hα : -ga / 2 + da ^ 2 + r / 4 * (a ^ 2 + b ^ 2 - 1) * a ^ 2 ≤ c * a * (db + a + b))
    (hβ : -gb / 2 + db ^ 2 + r / 4 * (a ^ 2 + b ^ 2 + 1) * b ^ 2 ≤ c * b * (da + a + b))
    (hg : gb + 4 * c ^ 2 / r * ga ≤ 0) :
    b ^ 2 ≤ 4 * c ^ 2 / r * (1 - a ^ 2) +
      (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r ^ 2 := by
  have hr : 0 < r := by linarith
  -- `|α|²` and `|β|²` are at most `2`, so `|α| |β| ≤ 1`.
  have hK1 : (c ^ 2 + 8 * c) / r ≤ 1 := by rw [div_le_one hr]; exact hrK
  have ha2 : a ^ 2 ≤ 2 := by linarith [sq_nonneg b]
  have hab1 : a * b ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  have hw : -(1 - a ^ 2) ≤ (c ^ 2 + 8 * c) / r := by linarith [sq_nonneg b]
  have hmain := (comparison_of_weitzenbock hr hr32 rfl hα hβ hg).trans
    (comparison_rhs_le hc hr1 rfl ha2 hab1 hw)
  set v := b ^ 2 - 4 * c ^ 2 / r * (1 - a ^ 2)
  suffices v ≤ (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r ^ 2 by
    simp only [v] at this; linarith
  rcases le_or_gt v 0 with hv0 | hv0
  · exact hv0.trans (by positivity)
  · -- For `v > 0` the term `(r / 4) |α|² v` is nonnegative and may be dropped.
    have hv8 : r / 8 * v ≤ (16 * c ^ 2 + 16 * c ^ 3 + c ^ 4 / 2 + 8 * c ^ 6) / r := by
      have : 0 ≤ r / 4 * a ^ 2 * v := by positivity
      linarith
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hr] at hv8
    linarith

/-! ### The maximum principle on a Riemannian manifold -/

open Bundle TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {A B : M → Type*} [∀ x, SeminormedAddCommGroup (A x)] [∀ x, SeminormedAddCommGroup (B x)]
  {α : (x : M) → A x} {β : (x : M) → B x} {c r K₁ : ℝ}

section LocalMax

variable {G₁ G₂ : Type*} [SeminormedAddCommGroup G₁] [SeminormedAddCommGroup G₂]
  {Dα₀ : G₁} {Dβ₀ : G₂}

/-- *The bound $`|\psi|^2 \le 1 + O(1 / r)` at a local maximum.* At a local maximum {lean}`x₀` of
$`|\alpha|^2 + |\beta|^2`, the projected Weitzenböck inequalities at {lean}`x₀` give
$`|\alpha(x_0)|^2 + |\beta(x_0)|^2 \le 1 + (c^2 + 8 c) / r`. Here {lean}`Dα₀` and {lean}`Dβ₀` stand
for the values of $`\nabla_a \alpha` and $`\nabla\beta` at {lean}`x₀`. -/
theorem norm_sq_add_norm_sq_le_one_add_div_of_isLocalMax {x₀ : M} (hc : 0 ≤ c) (hr : 0 < r)
    (hα₂ : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ ‖α x‖ ^ 2) x₀)
    (hβ₂ : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ ‖β x‖ ^ 2) x₀)
    (hmax : IsLocalMax (fun x ↦ ‖α x‖ ^ 2 + ‖β x‖ ^ 2) x₀)
    (hWα : -laplaceBeltrami I (fun x ↦ ‖α x‖ ^ 2) x₀ / 2 + ‖Dα₀‖ ^ 2 +
      r / 4 * (‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 - 1) * ‖α x₀‖ ^ 2 ≤
        c * ‖α x₀‖ * (‖Dβ₀‖ + ‖α x₀‖ + ‖β x₀‖))
    (hWβ : -laplaceBeltrami I (fun x ↦ ‖β x‖ ^ 2) x₀ / 2 + ‖Dβ₀‖ ^ 2 +
      r / 4 * (‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 + 1) * ‖β x₀‖ ^ 2 ≤
        c * ‖β x₀‖ * (‖Dα₀‖ + ‖α x₀‖ + ‖β x₀‖)) :
    ‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 ≤ 1 + (c ^ 2 + 8 * c) / r := by
  -- The function `fun x ↦ ‖α x‖ ^ 2 + ‖β x‖ ^ 2` is the pointwise sum of the two squared norms.
  have hlap : laplaceBeltrami I ((fun x ↦ ‖α x‖ ^ 2) + fun x ↦ ‖β x‖ ^ 2) x₀ ≤ 0 :=
    laplaceBeltrami_nonpos_of_isLocalMax (hα₂.add hβ₂) BoundarylessManifold.isInteriorPoint hmax
  rw [laplaceBeltrami_add_of_contMDiffAt I hα₂ hβ₂] at hlap
  exact sq_add_sq_le_of_weitzenbock hc hr hWα hWβ hlap

/-- *Taubes's bound $`|\beta|^2 \le (4 c^2 / r) (1 - |\alpha|^2) + O(r^{-2})` at a local maximum.*
At a local maximum {lean}`x₀` of $`|\beta|^2 + (4 c^2 / r) |\alpha|^2` where
$`|\alpha|^2 + |\beta|^2 \le 1 + (c^2 + 8 c) / r`, the projected Weitzenböck inequalities at
{lean}`x₀` give
$`|\beta(x_0)|^2 \le (4 c^2 / r) (1 - |\alpha(x_0)|^2) + (128 c^2 + 128 c^3 + 4 c^4 + 64 c^6) / r^2`,
provided $`r \ge 1`, $`r \ge 32 c` and $`r \ge c^2 + 8 c`. The notation is that of
{name}`norm_sq_add_norm_sq_le_one_add_div_of_isLocalMax`. -/
theorem norm_sq_le_div_mul_one_sub_add_div_sq_of_isLocalMax {x₀ : M} (hc : 0 ≤ c) (hr1 : 1 ≤ r)
    (hr32 : 32 * c ≤ r) (hrK : c ^ 2 + 8 * c ≤ r)
    (hα₂ : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ ‖α x‖ ^ 2) x₀)
    (hβ₂ : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ ‖β x‖ ^ 2) x₀)
    (hmax : IsLocalMax (fun x ↦ ‖β x‖ ^ 2 + 4 * c ^ 2 / r * ‖α x‖ ^ 2) x₀)
    (hs : ‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 ≤ 1 + (c ^ 2 + 8 * c) / r)
    (hWα : -laplaceBeltrami I (fun x ↦ ‖α x‖ ^ 2) x₀ / 2 + ‖Dα₀‖ ^ 2 +
      r / 4 * (‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 - 1) * ‖α x₀‖ ^ 2 ≤
        c * ‖α x₀‖ * (‖Dβ₀‖ + ‖α x₀‖ + ‖β x₀‖))
    (hWβ : -laplaceBeltrami I (fun x ↦ ‖β x‖ ^ 2) x₀ / 2 + ‖Dβ₀‖ ^ 2 +
      r / 4 * (‖α x₀‖ ^ 2 + ‖β x₀‖ ^ 2 + 1) * ‖β x₀‖ ^ 2 ≤
        c * ‖β x₀‖ * (‖Dα₀‖ + ‖α x₀‖ + ‖β x₀‖)) :
    ‖β x₀‖ ^ 2 ≤ 4 * c ^ 2 / r * (1 - ‖α x₀‖ ^ 2) +
      (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r ^ 2 := by
  -- The comparison function is `fun x ↦ ‖β x‖ ^ 2 + k * ‖α x‖ ^ 2`, that is `g + k • f`.
  have hkα : ContMDiffAt I 𝓘(ℝ) 2 ((4 * c ^ 2 / r) • fun x ↦ ‖α x‖ ^ 2) x₀ :=
    contMDiffAt_const.mul hα₂
  have hlap : laplaceBeltrami I
      ((fun x ↦ ‖β x‖ ^ 2) + (4 * c ^ 2 / r) • fun x ↦ ‖α x‖ ^ 2) x₀ ≤ 0 :=
    laplaceBeltrami_nonpos_of_isLocalMax (hβ₂.add hkα) BoundarylessManifold.isInteriorPoint hmax
  rw [laplaceBeltrami_add_of_contMDiffAt I hβ₂ hkα,
    laplaceBeltrami_smul_of_contMDiffAt I _ hα₂] at hlap
  exact sq_le_of_weitzenbock hc hr1 hr32 hrK hs hWα hWβ hlap

/-- *Taubes's coarse bound at a maximum point.* If a function {lean}`u` that is $`C^2` at {lean}`x₀`
has a local maximum there and satisfies $`-\Delta u / 2 - (r / 4)(1 - u) u \le K_1` at {lean}`x₀`,
with $`0 < r`, then $`u(x_0) \le 1 + 4 K_1 / r`. For $`u = |\alpha|^2` this is the projected
Weitzenböck inequality for $`\alpha` after dropping $`|\nabla_a \alpha|^2`. -/
theorem le_one_add_mul_div_of_isLocalMax (hr : 0 < r) {u : M → ℝ} {x₀ : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x₀) (hmax : IsLocalMax u x₀)
    (hW : -(laplaceBeltrami I u x₀ / 2) - r / 4 * (1 - u x₀) * u x₀ ≤ K₁) :
    u x₀ ≤ 1 + 4 * K₁ / r := by
  -- The Laplacian is nonpositive at `x₀`, so `(r / 4)(u - 1) u ≤ K₁` there.
  have hΔ := laplaceBeltrami_nonpos_of_isLocalMax hu BoundarylessManifold.isInteriorPoint hmax
  -- Since `r (u - 1) ≤ r (u - 1) u`, this gives `r (u - 1) ≤ 4 K₁`.
  rw [← sub_le_iff_le_add', le_div_iff₀ hr]
  nlinarith [mul_nonneg hr.le (sq_nonneg (u x₀ - 1))]

end LocalMax

/-! ### The global bounds on a closed manifold -/

variable [CompactSpace M] {F₁ F₂ : M → Type*} [∀ x, SeminormedAddCommGroup (F₁ x)]
  [∀ x, SeminormedAddCommGroup (F₂ x)] {Dα : (x : M) → F₁ x} {Dβ : (x : M) → F₂ x}

/-- *Taubes's bound $`|\alpha|^2 + |\beta|^2 \le 1 + O(1 / r)`.* On a closed Riemannian manifold, if
the projected Weitzenböck inequalities hold everywhere, then
$`|\alpha|^2 + |\beta|^2 \le 1 + (c^2 + 8 c) / r` everywhere. -/
theorem norm_sq_add_norm_sq_le_one_add_div (hc : 0 ≤ c) (hr : 0 < r)
    (hα₂ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖α x‖ ^ 2) (hβ₂ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2)
    (hWα : ∀ x, -laplaceBeltrami I (fun x ↦ ‖α x‖ ^ 2) x / 2 + ‖Dα x‖ ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 - 1) * ‖α x‖ ^ 2 ≤ c * ‖α x‖ * (‖Dβ x‖ + ‖α x‖ + ‖β x‖))
    (hWβ : ∀ x, -laplaceBeltrami I (fun x ↦ ‖β x‖ ^ 2) x / 2 + ‖Dβ x‖ ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤ c * ‖β x‖ * (‖Dα x‖ + ‖α x‖ + ‖β x‖))
    (x : M) : ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + (c ^ 2 + 8 * c) / r := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩
    (hα₂.continuous.add hβ₂.continuous).continuousOn
  exact (hx₀ (Set.mem_univ x)).trans <| norm_sq_add_norm_sq_le_one_add_div_of_isLocalMax hc hr
    (hα₂ x₀) (hβ₂ x₀) (hx₀.isLocalMax Filter.univ_mem) (hWα x₀) (hWβ x₀)

/-- *Taubes's bound $`|\beta|^2 \le (4 c^2 / r) (1 - |\alpha|^2) + O(r^{-2})`.* On a closed
Riemannian manifold, if the projected Weitzenböck inequalities hold everywhere, then
$`|\beta|^2 \le (4 c^2 / r) (1 - |\alpha|^2) + (128 c^2 + 128 c^3 + 4 c^4 + 64 c^6) / r^2`
everywhere, provided $`r \ge 1`, $`r \ge 32 c` and $`r \ge c^2 + 8 c`. -/
theorem norm_sq_le_div_mul_one_sub_add_div_sq (hc : 0 ≤ c) (hr1 : 1 ≤ r) (hr32 : 32 * c ≤ r)
    (hrK : c ^ 2 + 8 * c ≤ r)
    (hα₂ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖α x‖ ^ 2) (hβ₂ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2)
    (hWα : ∀ x, -laplaceBeltrami I (fun x ↦ ‖α x‖ ^ 2) x / 2 + ‖Dα x‖ ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 - 1) * ‖α x‖ ^ 2 ≤ c * ‖α x‖ * (‖Dβ x‖ + ‖α x‖ + ‖β x‖))
    (hWβ : ∀ x, -laplaceBeltrami I (fun x ↦ ‖β x‖ ^ 2) x / 2 + ‖Dβ x‖ ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤ c * ‖β x‖ * (‖Dα x‖ + ‖α x‖ + ‖β x‖))
    (x : M) : ‖β x‖ ^ 2 ≤ 4 * c ^ 2 / r * (1 - ‖α x‖ ^ 2) +
      (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r ^ 2 := by
  have hr : 0 < r := by linarith
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩
    (hβ₂.continuous.add (continuous_const.mul hα₂.continuous)).continuousOn
  have h₀ := norm_sq_le_div_mul_one_sub_add_div_sq_of_isLocalMax hc hr1 hr32 hrK (hα₂ x₀) (hβ₂ x₀)
    (hx₀.isLocalMax Filter.univ_mem) (norm_sq_add_norm_sq_le_one_add_div hc hr hα₂ hβ₂ hWα hWβ x₀)
    (hWα x₀) (hWβ x₀)
  have hx : ‖β x‖ ^ 2 + 4 * c ^ 2 / r * ‖α x‖ ^ 2 ≤ ‖β x₀‖ ^ 2 + 4 * c ^ 2 / r * ‖α x₀‖ ^ 2 :=
    hx₀ (Set.mem_univ x)
  linarith

/-- *Taubes's bound $`|\beta|^2 \le (C / r) w_+ + C / r^2`.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq`, with
$`w_+ = \max(1 - |\alpha|^2, 0)` the vacuum defect and $`C = 128 c^2 + 128 c^3 + 4 c^4 + 64 c^6`,
$`|\beta|^2 \le (C / r) w_+ + C / r^2` everywhere. -/
theorem norm_sq_le_div_mul_max_add_div_sq (hc : 0 ≤ c) (hr1 : 1 ≤ r) (hr32 : 32 * c ≤ r)
    (hrK : c ^ 2 + 8 * c ≤ r)
    (hα₂ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖α x‖ ^ 2) (hβ₂ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2)
    (hWα : ∀ x, -laplaceBeltrami I (fun x ↦ ‖α x‖ ^ 2) x / 2 + ‖Dα x‖ ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 - 1) * ‖α x‖ ^ 2 ≤ c * ‖α x‖ * (‖Dβ x‖ + ‖α x‖ + ‖β x‖))
    (hWβ : ∀ x, -laplaceBeltrami I (fun x ↦ ‖β x‖ ^ 2) x / 2 + ‖Dβ x‖ ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤ c * ‖β x‖ * (‖Dα x‖ + ‖α x‖ + ‖β x‖))
    (x : M) :
    ‖β x‖ ^ 2 ≤ (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r *
        max (1 - ‖α x‖ ^ 2) 0 + (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r ^ 2 := by
  refine (norm_sq_le_div_mul_one_sub_add_div_sq hc hr1 hr32 hrK hα₂ hβ₂ hWα hWβ x).trans
    (add_le_add_left ?_ _)
  calc 4 * c ^ 2 / r * (1 - ‖α x‖ ^ 2) ≤ 4 * c ^ 2 / r * max (1 - ‖α x‖ ^ 2) 0 := by
        gcongr; exact le_max_left _ _
    _ ≤ (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r * max (1 - ‖α x‖ ^ 2) 0 := by
        gcongr
        nlinarith [pow_nonneg hc 3, pow_nonneg hc 4, pow_nonneg hc 6, sq_nonneg c]

/-- *Taubes's coarse bound* $`|\alpha|^2 \le 1 + C / r`. On a closed Riemannian manifold, suppose
$`|\alpha|^2` is $`C^2` and satisfies
$`-\Delta|\alpha|^2 / 2 - (r / 4)(1 - |\alpha|^2)|\alpha|^2 \le K_1` everywhere, as the projected
Weitzenböck inequality for {lean}`α` gives after dropping $`|\nabla_a \alpha|^2`, with $`0 < r`.
Then $`|\alpha|^2 \le 1 + 4 K_1 / r` everywhere. -/
theorem norm_sq_le_one_add_mul_div (hr : 0 < r) (hα₂ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖α x‖ ^ 2)
    (hWα : ∀ x, -(laplaceBeltrami I (fun x ↦ ‖α x‖ ^ 2) x / 2) -
      r / 4 * (1 - ‖α x‖ ^ 2) * ‖α x‖ ^ 2 ≤ K₁) (x : M) :
    ‖α x‖ ^ 2 ≤ 1 + 4 * K₁ / r := by
  -- Apply the bound at a maximum `x₀` of `|α|²`.
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ hα₂.continuous.continuousOn
  exact (hx₀ (Set.mem_univ x)).trans
    (le_one_add_mul_div_of_isLocalMax (u := fun x ↦ ‖α x‖ ^ 2) hr (hα₂ x₀)
      (hx₀.isLocalMax Filter.univ_mem) (hWα x₀))

end TauCeti.SeibergWitten
