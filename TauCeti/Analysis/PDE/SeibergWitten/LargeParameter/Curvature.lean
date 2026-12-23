/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.PositiveCone
public import TauCeti.Analysis.PDE.SeibergWitten.SelfDualSplitting
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise curvature bounds for the large-parameter Seiberg–Witten equations

On a symplectic four-manifold Taubes perturbs the Seiberg–Witten curvature equation by a large
multiple $`r` of the symplectic form $`\omega`, normalized so that $`|\omega| = \sqrt{2}`:

$`F_A^+ = q(\Psi) + F_{A_0}^+ - i r \omega / 4 + \eta`, $`\Psi = \sqrt{r} (\alpha u_0 + \beta)`,
$`A = A_0 + 2 a`.

Here $`u_0` is a unit spinor in the $`-2i`-eigenline of Clifford multiplication by $`\omega`,
$`\beta` lies in the complementary line, and $`\eta` is a self-dual perturbation. This file draws
the pointwise consequences of this equation for the curvature $`F_a = (F_A - F_{A_0}) / 2` of the
connection $`a` on the line $`E`, at one point of the manifold. Everything is phrased in terms of
the real two-form $`F = i F_a`. As in {name}`TauCeti.SeibergWitten.quadraticTwoForm`, an imaginary
form $`i x` is indexed by the real form $`x`, so the perturbation is indexed by a real form $`\eta`
and the curvature equation says exactly

$`F + \star F = (r / 4) \omega - q(\Psi) - \eta`,

where $`q(\Psi)` is the real self-dual form {name}`TauCeti.SeibergWitten.quadraticTwoForm` of
$`\Psi`. We write $`\varphi = \alpha u_0`, so $`\|\varphi\| = |\alpha|`, and
$`w_+ = \max (1 - |\alpha|^2) 0` for the vacuum defect. The results are:

* *The $`\omega`-component.*
  $`c = \langle \omega, F \rangle / 2 = (r / 8) (1 - |\alpha|^2 + |\beta|^2) - \langle \omega, \eta \rangle / 4`
  ({forward (full := TauCeti.SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq)}`inner_div_two_eq_of_add_hodgeStar_eq`).
  This is the coefficient $`c` of the metric in the Hermitian part
  $`B(v, w) = (F(v, J w) + F(w, J v)) / 2` of $`F`
  ({name}`TauCeti.AlmostComplexStructure.hermitianForm_apply_eq`). Under Taubes's bounds
  $`|\alpha|^2 + |\beta|^2 \le 1 + K / r` and $`|\beta|^2 \le (K / r) w_+ + K / r^2` it satisfies
  $`c = r w_+ / 8 + O(1)`
  ({forward (full := TauCeti.SeibergWitten.abs_inner_div_two_sub_le)}`abs_inner_div_two_sub_le`).
* *The $`\omega`-component for any two-form $`q`.* Only $`\langle \omega, q(\Psi) \rangle` involves
  the spinors: for any self-dual $`\omega` with $`\|\omega\|^2 = 2`, any real $`\kappa` and any
  two-forms $`G` and $`q`, the equation $`G + \star G = \kappa \omega - q - \eta` gives
  $`\langle \omega, G \rangle / 2 = \kappa / 2 - \langle \omega, q \rangle / 4 - \langle \omega, \eta \rangle / 4`
  ({forward (full := TauCeti.SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub)}`inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub`),
  so the projection of $`2 G + \eta` onto $`\mathbb{R} \omega` is
  $`(\kappa - \langle \omega, q \rangle / 2) \omega`
  ({forward (full := TauCeti.SeibergWitten.starProjection_two_smul_add_eq_of_add_hodgeStar_eq_smul_sub_sub)}`starProjection_two_smul_add_eq_of_add_hodgeStar_eq_smul_sub_sub`),
  and $`\langle \omega, G \rangle / 2` is $`\kappa / 2 - \langle \omega, q \rangle / 4` up to
  $`\sqrt{2} \|\eta\| / 4`
  ({forward (full := TauCeti.SeibergWitten.abs_inner_div_two_sub_le_of_add_hodgeStar_eq_smul_sub_sub)}`abs_inner_div_two_sub_le_of_add_hodgeStar_eq_smul_sub_sub`).
* *The self-dual part.*
  $`\|2 F^+ + \eta\|^2 \le (r^2 / 8) ((1 - |\alpha|^2 + |\beta|^2)^2 + 4 |\alpha|^2 |\beta|^2)`
  ({forward (full := TauCeti.SeibergWitten.norm_add_hodgeStar_add_sq_le)}`norm_add_hodgeStar_add_sq_le`),
  because the cross term $`q'(\alpha u_0, \beta)` of $`q(\Psi)` is orthogonal to $`\omega`. Under
  the same two bounds this gives
  $`|F^+| \le (r / (4 \sqrt{2})) w_+ + (K + 1) / (2 \sqrt{2}) + |\eta| / 2`
  ({forward (full := TauCeti.SeibergWitten.norm_smul_add_hodgeStar_le)}`norm_smul_add_hodgeStar_le`).
  The coefficient $`r / (4 \sqrt{2})` of $`w_+` cannot be lowered: at $`\alpha = \beta = 0` and
  $`\eta = 0` the self-dual part is exactly $`(r / 8) \omega`, of norm $`r / (4 \sqrt{2})`.
* *The anti-self-dual part.* If the Hermitian part of $`F` is bounded below, $`B \ge -C g`, then
  $`|F^-| \le \sqrt{2} (c + C)`
  ({name}`TauCeti.AlmostComplexStructure.forall_le_hermitianForm_apply_self_iff`), and the formula
  for $`c` turns this into
  $`|F^-| \le (r / (4 \sqrt{2})) (1 - |\alpha|^2 + |\beta|^2) - \langle \omega, \eta \rangle / (2 \sqrt{2}) + \sqrt{2} C`
  ({forward (full := TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_forall_le_hermitianForm)}`norm_smul_sub_hodgeStar_le_of_forall_le_hermitianForm`),
  hence, for every $`r \ge 0`, into
  $`|F^-| \le (r / (4 \sqrt{2})) (w_+ + |\beta|^2) + |\eta| / 2 + \sqrt{2} C`
  ({forward (full := TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_mul_max_add)}`norm_smul_sub_hodgeStar_le_mul_max_add`)
  and into the refined bound
  $`|F^-| \le (r / (4 \sqrt{2})) w_+ + K / (2 \sqrt{2}) + |\eta| / 2 + \sqrt{2} C`
  ({forward (full := TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le)}`norm_smul_sub_hodgeStar_le`).
* *The full curvature.* Adding the two bounds, $`F = F^+ + F^-` satisfies
  $`|F| \le (r / (2 \sqrt{2})) w_+ + (2 K + 1) / (2 \sqrt{2}) + |\eta| + \sqrt{2} C`
  ({forward (full := TauCeti.SeibergWitten.norm_le_of_add_hodgeStar_eq)}`norm_le_of_add_hodgeStar_eq`),
  so $`F` is bounded independently of $`r` where $`w_+ = O(1 / r)`, provided $`K`, $`C` and $`\eta`
  are bounded. Under the coarse anti-self-dual bound instead, the curvature is bounded by the defect
  density $`\delta = (r / 4) |1 - |\alpha|^2 - |\beta|^2|`:
  $`|F| \le (2 + C) \delta + (2 + C) (K + 1) + |\eta|`
  ({forward (full := TauCeti.SeibergWitten.norm_le_of_add_hodgeStar_eq_of_norm_smul_sub_hodgeStar_le)}`norm_le_of_add_hodgeStar_eq_of_norm_smul_sub_hodgeStar_le`).
* *The anti-$`J`-invariant part.* The anti-self-dual part of $`F` and $`\omega` are $`J`-invariant,
  so the anti-$`J`-invariant part of $`F` comes from the cross term $`q'(\varphi, \beta)` and from
  $`\eta`: $`D_J^2 F = 2 r q'(\varphi, \beta) - D_J^2 \eta / 2`, where $`-D_J^2 / 4` is the
  projection onto the anti-$`J`-invariant forms
  ({forward (full := TauCeti.SeibergWitten.lieMap_lieMap_eq_of_add_hodgeStar_eq)}`lieMap_lieMap_eq_of_add_hodgeStar_eq`),
  and $`\|D_J^2 F\| \le \sqrt{2} r |\alpha| |\beta| + 2 |\eta|`
  ({forward (full := TauCeti.SeibergWitten.norm_lieMap_lieMap_le_of_add_hodgeStar_eq)}`norm_lieMap_lieMap_le_of_add_hodgeStar_eq`).
  For the form $`G = \langle F, \cdot \wedge \cdot \rangle` of $`F` this reads
  $`\|G - J^* G\| \le r |\alpha| |\beta| / \sqrt{2} + |\eta|` in comass
  ({forward (full := TauCeti.SeibergWitten.norm_alternatingFormEquiv_sub_compContinuousLinearMap_le_of_add_hodgeStar_eq)}`norm_alternatingFormEquiv_sub_compContinuousLinearMap_le_of_add_hodgeStar_eq`),
  and under the coarse bounds $`|\alpha|^2 \le 1 + K / r` and $`|\beta|^2 \le (K / r) w_+ + K / r^2`
  it is $`O(\sqrt{r w_+} + 1)`:
  $`\|G - J^* G\| \le \sqrt{K r w_+ / 2} + \sqrt{(K + 2 K^2) / 2} + |\eta|`
  ({forward (full := TauCeti.SeibergWitten.norm_alternatingFormEquiv_sub_compContinuousLinearMap_le_sqrt)}`norm_alternatingFormEquiv_sub_compContinuousLinearMap_le_sqrt`).
  This is the anti-$`J`-invariant curvature $`\|F_a - J^* F_a\|` through which the Newton defects of
  the slices of the cutoff current are bounded
  ({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.NewtonDefect")}`TauCeti.SeibergWitten.norm_cutoffCurrent_sub_compContinuousLinearMap_le_of_norm_sub_le`).
* *The distance to the positive cone.* Under the coarse anti-self-dual bound
  $`|F^-| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C`, the Hermitian part of $`F` is only
  bounded below by $`-(C \sqrt{r} w_+ / 8 + O(1)) g`, and $`F` is at distance at most
  $`r |\alpha| |\beta| / (2 \sqrt{2}) + C \sqrt{r} w_+ / (4 \sqrt{2}) + C + K / (2 \sqrt{2}) + |\eta|`
  from the cone of positive $`(1,1)`-forms
  ({forward (full := TauCeti.SeibergWitten.infDist_positiveCone_le_of_add_hodgeStar_eq)}`infDist_positiveCone_le_of_add_hodgeStar_eq`).
* *The defect density.* The density $`\delta = (r / 4) |1 - |\alpha|^2 - |\beta|^2|` of Taubes's
  defect energy is bounded by the $`\omega`-component,
  $`\delta \le \langle \omega, F \rangle + K / 2 + \sqrt{2} |\eta| / 2`
  ({forward (full := TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_inner_add)}`div_mul_abs_one_sub_sub_le_inner_add`,
  from the real inequality $`r |1 - s - t| \le r (1 - s + t) + 2 K` of
  {forward (full := TauCeti.SeibergWitten.mul_abs_one_sub_sub_le)}`mul_abs_one_sub_sub_le`), and,
  under the coarse anti-self-dual bound, it bounds the Hermitian part from above,
  $`F(v, J v) \le ((1 + C / \sqrt{r}) \delta + (1 + C) K + \sqrt{2} |\eta| / 2 + C) |v|^2`
  ({forward (full := TauCeti.SeibergWitten.hermitianForm_apply_self_le_of_add_hodgeStar_eq)}`hermitianForm_apply_self_le_of_add_hodgeStar_eq`).
  These are the two pointwise inputs of Taubes's monotonicity inequality for the defect energy, with
  its factor $`1 + C r^{-1/2}`. Of the curvature equation, both use only its projected
  $`\omega`-component
  $`|\langle \omega, F \rangle / 2 - (r / 8) (1 - |\alpha|^2 + |\beta|^2)| \le \sqrt{2} |\eta| / 4`
  ({forward (full := TauCeti.SeibergWitten.abs_inner_div_two_sub_le_of_add_hodgeStar_eq)}`abs_inner_div_two_sub_le_of_add_hodgeStar_eq`),
  and they are the special cases of the same bounds for any two-vector whose $`\omega`-component
  satisfies the projected equation up to an error $`P`. Besides it, the bound on $`\delta` by the
  $`\omega`-component uses only $`|\alpha|^2 + |\beta|^2 \le 1 + K / r`
  ({forward (full := TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_add_of_abs_sub_le)}`div_mul_abs_one_sub_sub_le_add_of_abs_sub_le`),
  while the bound on the Hermitian part uses only the coarse anti-self-dual bound and a bound
  $`r |\beta|^2 \le B`
  ({forward (full := TauCeti.SeibergWitten.hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le)}`hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le`),
  here with $`B = 2 K`
  ({forward (full := TauCeti.SeibergWitten.mul_le_two_mul_of_le_div_mul_add_div)}`mul_le_two_mul_of_le_div_mul_add_div`).

The analytic inputs (the bounds on $`|\alpha|^2 + |\beta|^2` and on $`|\beta|^2`, and the lower
bound on the Hermitian part or the coarse anti-self-dual bound) are hypotheses here; they come from
the maximum principle and the coupled curvature estimates for the large-parameter equations. The
constants in the conclusions depend only on the constants in these hypotheses and on the
perturbation $`\eta`, so they are uniform in $`r` and in the solution.

The anti-self-dual statements take a positively oriented orthonormal basis $`e` with $`J e_0 = e_1`
and $`J e_2 = e_3` as a witness that the orientation is the complex orientation of $`J`, and use the
Kähler two-vector $`\omega = J.\mathrm{kahlerForm}`
({name (full := TauCeti.AlmostComplexStructure.kahlerForm)}`kahlerForm`), which is then self-dual
of norm $`\sqrt{2}`.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Metric
open scoped RealInnerProductSpace InnerProductSpace

/-- A bound $`b \le (K / r) m + K / r^2` with $`0 \le b`, $`0 < r` and $`0 \le m` forces $`0 \le K`,
since the right side is {lean}`K` times a positive number. -/
private theorem nonneg_of_le_div_mul_add_div {b r K m : ℝ} (hb : 0 ≤ b) (hr : 0 < r) (hm : 0 ≤ m)
    (h : b ≤ K / r * m + K / r ^ 2) : 0 ≤ K := by
  have hpos : 0 < m / r + 1 / r ^ 2 := by positivity
  refine (mul_nonneg_iff_of_pos_right hpos).1 ?_
  calc (0 : ℝ) ≤ b := hb
    _ ≤ K / r * m + K / r ^ 2 := h
    _ = K * (m / r + 1 / r ^ 2) := by ring

/-- With $`s = |\varphi|^2` and $`b = |\beta|^2`, the bound
$`b \le (K / r) \max (1 - s) 0 + K / r^2` with $`r \ge 1` gives $`r b \le 2 K`, since
{lean}`max (1 - s) 0 ≤ 1` and $`K / r \le K`. -/
theorem mul_le_two_mul_of_le_div_mul_add_div {s b r K : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hr : 1 ≤ r) (h : b ≤ K / r * max (1 - s) 0 + K / r ^ 2) : r * b ≤ 2 * K := by
  have hr0 : 0 < r := by linarith
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div hb hr0 (le_max_right _ _) h
  have hm : max (1 - s) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h1 : r * b ≤ r * (K / r * max (1 - s) 0 + K / r ^ 2) := by gcongr
  have h2 : r * (K / r * max (1 - s) 0 + K / r ^ 2) = K * max (1 - s) 0 + K / r := by
    field_simp
  have h3 : K / r ≤ K := div_le_self hK hr
  nlinarith

/-- The coarse anti-self-dual bound $`x \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w + K`, divided by
$`\sqrt{2}`, reads $`x / \sqrt{2} \le r w / 8 + C \sqrt{r} w / 8 + K / \sqrt{2}`. -/
private theorem div_sqrt_two_le_of_le_mul_add {x r C K w : ℝ} (hr : 0 < r)
    (h : x ≤ r / (4 * √2) * (1 + C / √r) * w + K) :
    x / √2 ≤ r / 8 * w + C * √r * w / 8 + K / √2 := by
  have hs2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hs2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsr : √r * √r = r := Real.mul_self_sqrt hr.le
  have hsr0 : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  rw [div_le_iff₀ hs2]
  have hexp : r / (4 * √2) * (1 + C / √r) * w + K =
      (r / 8 * w + C * √r * w / 8 + K / √2) * √2 := by
    clear h
    grind
  exact hexp ▸ h

/-- With $`s = |\varphi|^2` and $`t = |\beta|^2`, the vacuum defect is controlled by the spinor
defect: $`(r / 4) \max (1 - s) 0 \le (r / 4) |1 - s - t| + r t / 4`. -/
private theorem div_mul_max_le_div_mul_abs_add {s t r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r / 4 * max (1 - s) 0 ≤ r / 4 * |1 - s - t| + r * t / 4 := by
  have h1 := le_abs_self (1 - s - t)
  have h0 := abs_nonneg (1 - s - t)
  rcases le_total (1 - s) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    nlinarith [mul_nonneg hr ht, mul_nonneg hr h0]
  · rw [max_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr]

/-- A vector {lean}`ω` with $`\|\omega\|^2 = 2`, such as a Kähler two-vector, pairs with {lean}`η`
to at most $`\sqrt{2} \|\eta\|`: {lean}`|⟪ω, η⟫| ≤ √2 * ‖η‖`. -/
private theorem abs_inner_le_sqrt_two_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω : E} (hω₂ : ‖ω‖ ^ 2 = 2) (η : E) : |⟪ω, η⟫| ≤ √2 * ‖η‖ := by
  rw [← hω₂, Real.sqrt_sq (norm_nonneg ω)]
  exact abs_real_inner_le_norm ω η

/-- The real inequality behind the self-dual curvature bound. With $`s = |\alpha|^2`,
$`b = |\beta|^2` and $`u = 1 / r`, the bounds $`b \le K u \max (1 - s) 0 + K u^2` and
$`s + b \le 1 + K u` give $`(1 - s + b)^2 + 4 s b \le (\max (1 - s) 0 + 2 (K + 1) u)^2`. -/
private theorem sq_add_mul_le_sq_max_add {s b r K : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hbK : b ≤ K / r * max (1 - s) 0 + K / r ^ 2) (hsb : s + b ≤ 1 + K / r) :
    (1 - s + b) ^ 2 + 4 * s * b ≤ (max (1 - s) 0 + 2 * (K + 1) / r) ^ 2 := by
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div hb (by linarith) (le_max_right _ _) hbK
  set u := r⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 (by linarith)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hr
  rw [div_eq_mul_inv] at hsb ⊢
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow] at hbK
  rw [← hu] at hbK hsb ⊢
  -- In both cases the left side is `(w - b)² + 4 b` with `w = 1 - s`.
  rcases le_total s 1 with h | h
  · rw [max_eq_left (by linarith)] at hbK ⊢
    -- Here `b ≤ K u (w + u) ≤ 2 K u`, so `b² ≤ 4 K² u²` and `4 b ≤ 4 K u w + 4 K u²`.
    have hb2 : b ≤ 2 * K * u := by nlinarith
    have hbb : b ^ 2 ≤ (2 * K * u) ^ 2 := pow_le_pow_left₀ hb hb2 2
    nlinarith [mul_nonneg (sub_nonneg.2 h) hb]
  · rw [max_eq_right (by linarith)] at hbK ⊢
    -- Here `0 ≤ s - 1 + b ≤ K u` and `b ≤ K u²`.
    have h1 : (s - 1 + b) ^ 2 ≤ (K * u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith

/-- *The spinor defect is controlled by the $`\omega`-component.* If $`0 \le t`, $`0 \le C` and
$`s + t \le 1 + C / r` with $`r > 0`, then $`r |1 - s - t| \le r (1 - s + t) + 2 C`. With
$`s = |\alpha|^2` and $`t = |\beta|^2`, the right side is the $`\omega`-component of the
large-parameter curvature equation up to the constant {lean}`2 * C`. -/
theorem mul_abs_one_sub_sub_le {s t r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hst : s + t ≤ 1 + C / r) :
    r * |1 - s - t| ≤ r * (1 - s + t) + 2 * C := by
  have h : r * (s + t) ≤ r + C := by
    calc r * (s + t) ≤ r * (1 + C / r) := mul_le_mul_of_nonneg_left hst hr.le
      _ = r + C := by field_simp
  rcases abs_cases (1 - s - t) with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> rw [h₁] <;> nlinarith

/-- *The spinor defect is controlled by the projected curvature equation.* If $`k / 2` is
{lean}`r / 8 * (1 - s + t)` up to {lean}`P`, with $`r > 0`, $`0 \le C`, $`0 \le t` and
$`s + t \le 1 + C / r`, then $`(r / 4) |1 - s - t| \le k + C / 2 + 2 P`. With $`s = |\alpha|^2`,
$`t = |\beta|^2` and $`k = \langle \omega, F \rangle`, this bounds the defect density by the
$`\omega`-component of the curvature. -/
theorem div_mul_abs_one_sub_sub_le_add_of_abs_sub_le {k s t r C P : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hst : s + t ≤ 1 + C / r) (hk : |k / 2 - r / 8 * (1 - s + t)| ≤ P) :
    r / 4 * |1 - s - t| ≤ k + C / 2 + 2 * P := by
  linarith [mul_abs_one_sub_sub_le hr hC ht hst, (abs_le.1 hk).1]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The $`\omega`-component of a curvature equation $`G + \star G = \kappa \omega - q - \eta` -/

section Component

variable {ω : ⋀[ℝ]^2 V} (hkl : 2 + 2 = finrank ℝ V) (hω : o.hodgeStar hkl ω = ω)
  (hω₂ : ‖ω‖ ^ 2 = 2) {κ : ℝ} {G q η : ⋀[ℝ]^2 V}

include hω hω₂

/-- *The {lean}`ω`-component of a curvature equation*: for a self-dual {lean}`ω` with
$`\|\omega\|^2 = 2`, if $`G + \star G = \kappa \omega - q - \eta`, then
{lean}`⟪ω, G⟫ / 2 = κ / 2 - ⟪ω, q⟫ / 4 - ⟪ω, η⟫ / 4`. -/
theorem inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub
    (hG : G + o.hodgeStar hkl G = κ • ω - q - η) :
    ⟪ω, G⟫ / 2 = κ / 2 - ⟪ω, q⟫ / 4 - ⟪ω, η⟫ / 4 := by
  have h := congrArg (⟪ω, ·⟫) hG
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
    o.inner_hodgeStar_right_of_hodgeStar_eq_self even_two hkl hω, real_inner_self_eq_norm_sq,
    hω₂] at h
  linarith

/-- *The projection of a curvature equation onto $`\mathbb{R} \omega`*: for a self-dual {lean}`ω`
with $`\|\omega\|^2 = 2`, if $`G + \star G = \kappa \omega - q - \eta`, then the orthogonal
projection of $`2 G + \eta` onto $`\mathbb{R} \omega` is
$`(\kappa - \langle \omega, q \rangle / 2) \omega`. -/
theorem starProjection_two_smul_add_eq_of_add_hodgeStar_eq_smul_sub_sub
    (hG : G + o.hodgeStar hkl G = κ • ω - q - η) :
    (ℝ ∙ ω).starProjection ((2 : ℝ) • G + η) = (κ - ⟪ω, q⟫ / 2) • ω := by
  have h := inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub hkl hω hω₂ hG
  rw [Submodule.starProjection_singleton, inner_add_right, real_inner_smul_right, hω₂]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  linear_combination 2 * h

/-- *The {lean}`ω`-component of a curvature equation, up to the forcing*: for a self-dual {lean}`ω`
with $`\|\omega\|^2 = 2`, if $`G + \star G = \kappa \omega - q - \eta`, then {lean}`⟪ω, G⟫ / 2` is
{lean}`κ / 2 - ⟪ω, q⟫ / 4` up to $`\sqrt{2} \|\eta\| / 4`. -/
theorem abs_inner_div_two_sub_le_of_add_hodgeStar_eq_smul_sub_sub
    (hG : G + o.hodgeStar hkl G = κ • ω - q - η) :
    |⟪ω, G⟫ / 2 - (κ / 2 - ⟪ω, q⟫ / 4)| ≤ √2 * ‖η‖ / 4 := by
  rw [inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub hkl hω hω₂ hG, sub_sub_cancel_left,
    abs_neg, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
  linarith [abs_inner_le_sqrt_two_mul_norm hω₂ η]

end Component

/-! ### The $`\omega`-component and the self-dual part -/

section SelfDual

variable {ω : ⋀[ℝ]^2 V} (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (hω : o.hodgeStar hkl ω = ω) (hω₂ : ‖ω‖ ^ 2 = 2) {φ β : positiveHalfSpinors o ρ}
  (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
  {F η : ⋀[ℝ]^2 V}

include hQ hω hω₂ hφ hβ

/-- *The {lean}`ω`-component of the curvature*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta`, the large-parameter
curvature equation for $`F = i F_a`, then
$`\langle \omega, F \rangle / 2 = (r / 8) (1 - \|\varphi\|^2 + \|\beta\|^2) - \langle \omega, \eta \rangle / 4`.
-/
theorem inner_div_two_eq_of_add_hodgeStar_eq (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F =
      (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    ⟪ω, F⟫ / 2 = r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - ⟪ω, η⟫ / 4 := by
  rw [inner_div_two_eq_of_add_hodgeStar_eq_smul_sub_sub hkl hω hω₂ hF, ← real_inner_comm ω,
    inner_quadraticTwoForm_sqrt_smul_add o hQ hkl hφ hβ hr]
  ring

/-- *The projected curvature equation*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta`, then the {lean}`ω`-component
{lean}`⟪ω, F⟫ / 2` is $`(r / 8) (1 - \|\varphi\|^2 + \|\beta\|^2)` up to $`\sqrt{2} \|\eta\| / 4`.
-/
theorem abs_inner_div_two_sub_le_of_add_hodgeStar_eq (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F =
      (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    |⟪ω, F⟫ / 2 - r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2)| ≤ √2 * ‖η‖ / 4 := by
  convert abs_inner_div_two_sub_le_of_add_hodgeStar_eq_smul_sub_sub hkl hω hω₂ hF using 3
  rw [← real_inner_comm ω, inner_quadraticTwoForm_sqrt_smul_add o hQ hkl hφ hβ hr]
  ring

/-- *The self-dual curvature, squared*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta`, then
$`\|F + \star F + \eta\|^2 \le (r^2 / 8) ((1 - \|\varphi\|^2 + \|\beta\|^2)^2 + 4 \|\varphi\|^2 \|\beta\|^2)`.
The first term is the square of the {lean}`ω`-component and the second bounds the cross term
$`r q'(\varphi, \beta)`, which is orthogonal to {lean}`ω`. -/
theorem norm_add_hodgeStar_add_sq_le (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F =
      (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    ‖F + o.hodgeStar hkl F + η‖ ^ 2 ≤
      r ^ 2 / 8 * ((1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) ^ 2 + 4 * ‖φ‖ ^ 2 * ‖β‖ ^ 2) := by
  set X : ⋀[ℝ]^2 V := (quadraticTwoFormPolar o ρ hkl φ β : ⋀[ℝ]^2 V)
  have hX : ⟪(r / 4 * (‖φ‖ ^ 2 - ‖β‖ ^ 2 - 1)) • ω, r • X⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      inner_quadraticTwoFormPolar_of_cliffordProjection o hQ hkl hω hρ hφ hβ, mul_zero, mul_zero]
  have hsum : F + o.hodgeStar hkl F + η =
      -((r / 4 * (‖φ‖ ^ 2 - ‖β‖ ^ 2 - 1)) • ω + r • X) := by
    rw [hF, ← coe_quadraticTwoForm_sqrt_smul_add_sub_smul o hQ hkl hω hρ h₂ hφ hβ hr]
    abel
  have hXle : ‖r • X‖ ^ 2 ≤ r ^ 2 * (‖φ‖ ^ 2 * ‖β‖ ^ 2 / 2) := by
    have h := norm_quadraticTwoFormPolar_le o hQ hkl hρ φ β
    rw [norm_smul, Real.norm_of_nonneg hr, mul_pow]
    gcongr
    calc ‖X‖ ^ 2 ≤ (‖φ‖ * ‖β‖ / √2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖φ‖ ^ 2 * ‖β‖ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two, mul_pow]
  rw [hsum, norm_neg, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hX, ← sq, ← sq, norm_smul,
    mul_pow, hω₂, Real.norm_eq_abs, sq_abs]
  nlinarith

/-- *The self-dual curvature bound*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` with $`r \ge 1`,
$`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r` and $`\|\beta\|^2 \le (K / r) w_+ + K / r^2`, where
$`w_+ = \max (1 - \|\varphi\|^2) 0`, then the self-dual part $`F^+ = (F + \star F) / 2` satisfies
$`\|F^+\| \le (r / (4 \sqrt{2})) w_+ + (K + 1) / (2 \sqrt{2}) + \|\eta\| / 2`. -/
theorem norm_smul_add_hodgeStar_le (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F =
      (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    ‖(2⁻¹ : ℝ) • (F + o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * max (1 - ‖φ‖ ^ 2) 0 + (K + 1) / (2 * √2) + ‖η‖ / 2 := by
  have hr0 : 0 ≤ r := by linarith
  set m := max (1 - ‖φ‖ ^ 2) 0
  have hm : 0 ≤ m := le_max_right _ _
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div (sq_nonneg _) (by linarith) hm hβK
  -- `‖2 F⁺ + η‖ ≤ (r / (2 √2)) (w₊ + 2 (K + 1) / r)`, from the squared estimate.
  have hmain : ‖F + o.hodgeStar hkl F + η‖ ≤ r / (2 * √2) * (m + 2 * (K + 1) / r) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    refine (norm_add_hodgeStar_add_sq_le hQ hkl hω hω₂ hφ hβ hρ h₂ hr0 hF).trans ?_
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have h := sq_add_mul_le_sq_max_add (sq_nonneg ‖φ‖) (sq_nonneg ‖β‖) hr hβK hφβ
    calc r ^ 2 / 8 * ((1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) ^ 2 + 4 * ‖φ‖ ^ 2 * ‖β‖ ^ 2)
        ≤ r ^ 2 / 8 * (m + 2 * (K + 1) / r) ^ 2 := by gcongr
      _ = r ^ 2 / (2 ^ 2 * 2) * (m + 2 * (K + 1) / r) ^ 2 := by norm_num
  have heq : r / (2 * √2) * (m + 2 * (K + 1) / r) = r / (2 * √2) * m + (K + 1) / √2 := by
    field_simp
  have htri : ‖F + o.hodgeStar hkl F‖ ≤ ‖F + o.hodgeStar hkl F + η‖ + ‖η‖ := by
    simpa using norm_sub_le (F + o.hodgeStar hkl F + η) η
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc 2⁻¹ * ‖F + o.hodgeStar hkl F‖
      ≤ 2⁻¹ * (r / (2 * √2) * m + (K + 1) / √2 + ‖η‖) := by
        gcongr
        linarith
    _ = r / (4 * √2) * m + (K + 1) / (2 * √2) + ‖η‖ / 2 := by ring

/-- *The {lean}`ω`-component is $`r w_+ / 8` up to a bounded error*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` with $`r \ge 1`,
$`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r` and $`\|\beta\|^2 \le (K / r) w_+ + K / r^2`, where
$`w_+ = \max (1 - \|\varphi\|^2) 0`, then
$`|\langle \omega, F \rangle / 2 - r w_+ / 8| \le K / 4 + \sqrt{2} \|\eta\| / 4`. -/
theorem abs_inner_div_two_sub_le (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F =
      (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    |⟪ω, F⟫ / 2 - r / 8 * max (1 - ‖φ‖ ^ 2) 0| ≤ K / 4 + √2 * ‖η‖ / 4 := by
  have hr0 : 0 < r := by linarith
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div (sq_nonneg _) hr0 (le_max_right _ _) hβK
  rw [inner_div_two_eq_of_add_hodgeStar_eq hQ hkl hω hω₂ hφ hβ hr0.le hF]
  have hωη := abs_inner_le_sqrt_two_mul_norm hω₂ η
  -- The defect part `r (1 - ‖φ‖² + ‖β‖² - w₊) / 8` lies in `[-K / 4, K / 4]`.
  have hdef : |r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - r / 8 * max (1 - ‖φ‖ ^ 2) 0| ≤ K / 4 := by
    have hKr : K / r ≤ K := div_le_self hK hr
    have hKr2 : K / r ^ 2 ≤ K / r := div_le_div_of_nonneg_left hK hr0 (by nlinarith)
    have hb := sq_nonneg ‖β‖
    have hrb : r * (K / r) = K := mul_div_cancel₀ K hr0.ne'
    have h1 : r * ‖β‖ ^ 2 ≤ 2 * K :=
      mul_le_two_mul_of_le_div_mul_add_div (sq_nonneg _) (sq_nonneg _) hr hβK
    rw [abs_le]
    rcases le_total (‖φ‖ ^ 2) 1 with h | h
    · rw [max_eq_left (by linarith)] at hβK ⊢
      constructor <;> nlinarith
    · rw [max_eq_right (by linarith)] at hβK ⊢
      have h2 : r * (‖φ‖ ^ 2 - 1 - ‖β‖ ^ 2) ≤ K := by nlinarith
      constructor <;> nlinarith
  calc |r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - ⟪ω, η⟫ / 4 - r / 8 * max (1 - ‖φ‖ ^ 2) 0|
      ≤ |r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - r / 8 * max (1 - ‖φ‖ ^ 2) 0| + |⟪ω, η⟫| / 4 := by
        rw [show r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - ⟪ω, η⟫ / 4 - r / 8 * max (1 - ‖φ‖ ^ 2) 0 =
          (r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - r / 8 * max (1 - ‖φ‖ ^ 2) 0) + -(⟪ω, η⟫ / 4) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ K / 4 + √2 * ‖η‖ / 4 := by linarith

/-- *The defect density is bounded by the {lean}`ω`-component*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` with $`r > 0`, $`K \ge 0` and
$`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r`, then the defect density
$`\delta = (r / 4) |1 - \|\varphi\|^2 - \|\beta\|^2|` satisfies
$`\delta \le \langle \omega, F \rangle + K / 2 + \sqrt{2} \|\eta\| / 2`. Where
$`\|\varphi\|^2 + \|\beta\|^2 \le 1` this is the formula for {lean}`⟪ω, F⟫` with the nonnegative
term $`(r / 2) \|\beta\|^2` dropped; elsewhere $`\delta \le K / 4` and
{lean}`⟪ω, F⟫ ≥ -K / 4 - √2 * ‖η‖ / 2`. This bounds the defect density by the Kähler component of
{lean}`F`, as Taubes's monotonicity inequality for the defect energy requires. -/
theorem div_mul_abs_one_sub_sub_le_inner_add (hr : 0 < r) {K : ℝ} (hK : 0 ≤ K)
    (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F =
      (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    r / 4 * |1 - ‖φ‖ ^ 2 - ‖β‖ ^ 2| ≤ ⟪ω, F⟫ + K / 2 + √2 * ‖η‖ / 2 := by
  linarith [div_mul_abs_one_sub_sub_le_add_of_abs_sub_le hr hK (sq_nonneg ‖β‖) hφβ
    (abs_inner_div_two_sub_le_of_add_hodgeStar_eq hQ hkl hω hω₂ hφ hβ hr.le hF)]

end SelfDual

/-! ### The anti-self-dual part -/

section AntiSelfDual

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) {φ β : positiveHalfSpinors o ρ}
  (hφ : cliffordProjection o ρ J.kahlerForm φ = φ)
  (hβ : cliffordProjection o ρ J.kahlerForm β = 0) {r : ℝ} {F η : ⋀[ℝ]^2 V}

include h₀ h₂₃ hQ he hφ hβ

/-- *The refined anti-self-dual curvature bound, exact form*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, and the Hermitian part $`B(v, w) = (F(v, J w) + F(w, J v)) / 2` of {lean}`F`
satisfies $`B \ge -C g`, then the anti-self-dual part $`F^- = (F - \star F) / 2` satisfies
$`\|F^-\| \le (r / (4 \sqrt{2})) (1 - \|\varphi\|^2 + \|\beta\|^2) - \langle \omega, \eta \rangle / (2 \sqrt{2}) + \sqrt{2} C`.
-/
theorem norm_smul_sub_hodgeStar_le_of_forall_le_hermitianForm (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hC : ∀ v, -C * ‖v‖ ^ 2 ≤ J.hermitianForm F v v) :
    ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - ⟪J.kahlerForm, η⟫ / (2 * √2) + √2 * C := by
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  have hω₂ : ‖J.kahlerForm‖ ^ 2 = 2 := AlmostComplexStructure.norm_kahlerForm_sq_eq_two
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)
  have h := AlmostComplexStructure.norm_smul_sub_hodgeStar_le_of_forall_le_hermitianForm_apply_self
    h₀ h₂₃ hkl he F hC
  rw [inner_div_two_eq_of_add_hodgeStar_eq hQ hkl hω hω₂ hφ hβ hr hF] at h
  calc ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖
      ≤ √2 * (r / 8 * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - ⟪J.kahlerForm, η⟫ / 4 + C) := h
    _ = r / (4 * √2) * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) - ⟪J.kahlerForm, η⟫ / (2 * √2) + √2 * C := by
        field_simp
        rw [Real.sq_sqrt zero_le_two]
        ring

/-- *The anti-self-dual curvature bound for every nonnegative parameter*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 0`, and the Hermitian part of {lean}`F` satisfies
$`B \ge -C g`, then the anti-self-dual part $`F^- = (F - \star F) / 2` satisfies
$`\|F^-\| \le (r / (4 \sqrt{2})) (w_+ + \|\beta\|^2) + \|\eta\| / 2 + \sqrt{2} C`, where
$`w_+ = \max (1 - \|\varphi\|^2) 0`. -/
theorem norm_smul_sub_hodgeStar_le_mul_max_add (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hC : ∀ v, -C * ‖v‖ ^ 2 ≤ J.hermitianForm F v v) :
    ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (max (1 - ‖φ‖ ^ 2) 0 + ‖β‖ ^ 2) + ‖η‖ / 2 + √2 * C := by
  have h := norm_smul_sub_hodgeStar_le_of_forall_le_hermitianForm h₀ h₂₃ hQ hkl he hφ hβ hr hF hC
  -- `1 - ‖φ‖² ≤ w₊`.
  have hA : r / (4 * √2) * (1 - ‖φ‖ ^ 2 + ‖β‖ ^ 2) ≤
      r / (4 * √2) * (max (1 - ‖φ‖ ^ 2) 0 + ‖β‖ ^ 2) := by
    gcongr
    exact le_max_left _ _
  -- `-⟪ω, η⟫ ≤ ‖ω‖ ‖η‖ = √2 ‖η‖`.
  have hωη : -⟪J.kahlerForm, η⟫ ≤ √2 * ‖η‖ :=
    (neg_le_abs _).trans <| abs_inner_le_sqrt_two_mul_norm
      (AlmostComplexStructure.norm_kahlerForm_sq_eq_two
        (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)) η
  have hB : -⟪J.kahlerForm, η⟫ / (2 * √2) ≤ ‖η‖ / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  linarith [neg_div (2 * √2) ⟪J.kahlerForm, η⟫]

/-- *The refined anti-self-dual curvature bound*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 1` and $`\|\beta\|^2 \le (K / r) w_+ + K / r^2`, where
$`w_+ = \max (1 - \|\varphi\|^2) 0`, and the Hermitian part of {lean}`F` satisfies $`B \ge -C g`,
then the anti-self-dual part $`F^- = (F - \star F) / 2` satisfies
$`\|F^-\| \le (r / (4 \sqrt{2})) w_+ + K / (2 \sqrt{2}) + \|\eta\| / 2 + \sqrt{2} C`. -/
theorem norm_smul_sub_hodgeStar_le (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hC : ∀ v, -C * ‖v‖ ^ 2 ≤ J.hermitianForm F v v) :
    ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * max (1 - ‖φ‖ ^ 2) 0 + K / (2 * √2) + ‖η‖ / 2 + √2 * C := by
  have h := norm_smul_sub_hodgeStar_le_mul_max_add h₀ h₂₃ hQ hkl he hφ hβ (by linarith) hF hC
  -- `r ‖β‖² ≤ K w₊ + K / r ≤ 2 K`.
  have hrb : r * ‖β‖ ^ 2 ≤ 2 * K :=
    mul_le_two_mul_of_le_div_mul_add_div (sq_nonneg _) (sq_nonneg _) hr hβK
  have h4 : r * ‖β‖ ^ 2 / (4 * √2) ≤ 2 * K / (4 * √2) := by gcongr
  have h5 : 2 * K / (4 * √2) = K / (2 * √2) := by field_simp; ring
  have h6 : r / (4 * √2) * (max (1 - ‖φ‖ ^ 2) 0 + ‖β‖ ^ 2) =
      r / (4 * √2) * max (1 - ‖φ‖ ^ 2) 0 + r * ‖β‖ ^ 2 / (4 * √2) := by ring
  linarith

omit hQ hφ hβ in
/-- *The Hermitian part is bounded above by the defect density, from the projected equation*: let
{lean}`F` be a two-vector whose $`\omega`-component $`c = \langle \omega, F \rangle / 2` is
{lean}`r / 8 * (1 - a + b)` up to {lean}`P`, for the Kähler two-vector $`\omega` of {lean}`J`, with
$`r \ge 1`, $`0 \le b` and $`r b \le B`, and whose anti-self-dual part $`F^- = (F - \star F) / 2`
satisfies $`\|F^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + K_0` with $`C \ge 0`, where
$`w_+ = \max (1 - a) 0`. Then the Hermitian part $`h_F(v, v) = F(v, J v)` of {lean}`F` satisfies

$`h_F(v, v) \le ((1 + C / \sqrt{r}) \delta + (1 + C) B / 4 + B / 8 + P + K_0 / \sqrt{2}) \|v\|^2`,
$`\delta = (r / 4) |1 - a - b|`.

The largest value of $`h_F` on the unit sphere is $`c + \|F^-\| / \sqrt{2}`
({name}`TauCeti.AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le`), the bound on
$`\|F^-\|` bounds $`\|F^-\| / \sqrt{2}` by $`(1 + C / \sqrt{r}) r w_+ / 8 + K_0 / \sqrt{2}`, and
$`r w_+ / 4 \le \delta + r b / 4`. With $`a = |\alpha|^2` and $`b = |\beta|^2` this is the bound on
the Hermitian part in Taubes's monotonicity inequality for the defect energy; it uses only the
$`\omega`-component of the curvature equation. -/
theorem hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le {a b B P K₀ C : ℝ} (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hc : |⟪J.kahlerForm, F⟫ / 2 - r / 8 * (1 - a + b)| ≤ P)
    (hrb : r * b ≤ B)
    (hFm : ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - a) 0 + K₀) (v : V) :
    J.hermitianForm F v v ≤
      ((1 + C / √r) * (r / 4 * |1 - a - b|) + ((1 + C) * B / 4 + B / 8 + P + K₀ / √2)) *
        ‖v‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  -- The largest value of `h_F` on vectors of length `‖v‖` is `(c + ‖F⁻‖ / √2) ‖v‖²`.
  have hB : J.hermitianForm F v v ≤
      (⟪J.kahlerForm, F⟫ / 2 + ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ / √2) * ‖v‖ ^ 2 := by
    have h := (abs_le.1 (AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le
      h₀ h₂₃ hkl he F v)).2
    linarith
  have hc' := (abs_le.1 hc).2
  have hFm' := div_sqrt_two_le_of_le_mul_add hr0 hFm
  have hB0 : 0 ≤ B := (mul_nonneg hr0.le hb).trans hrb
  -- `1 - a ≤ w₊` and `r w₊ / 4 ≤ δ + r b / 4`.
  have hm1 : r / 8 * (1 - a) ≤ r / 8 * max (1 - a) 0 := by
    gcongr
    exact le_max_left _ _
  have hw : r / 4 * max (1 - a) 0 ≤ r / 4 * |1 - a - b| + r * b / 4 :=
    div_mul_max_le_div_mul_abs_add hr0.le hb
  -- The excess `C √r w₊ / 8 = (C / √r) (r w₊ / 4) / 2` of the coarse bound is `O(C / √r) δ`.
  have hCr : 0 ≤ C / √r := by positivity
  have hCr1 : C / √r ≤ C := div_le_self hC (Real.one_le_sqrt.2 hr)
  have hCw : C * √r * max (1 - a) 0 / 8 ≤ C / √r * (r / 4 * |1 - a - b|) / 2 + C * B / 8 := by
    have hsr : C * √r = C / √r * r := by rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
    rw [hsr]
    have h1 := mul_le_mul_of_nonneg_left hw hCr
    have h2 : C / √r * (r * b / 4) ≤ C * (B / 4) :=
      mul_le_mul hCr1 (by linarith) (by positivity) hC
    linarith
  have hδ : 0 ≤ C / √r * (r / 4 * |1 - a - b|) := by positivity
  refine hB.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith [mul_nonneg hC hB0]

/-- *The Hermitian part is bounded above by the defect density*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 1`, $`\|\beta\|^2 \le (K / r) w_+ + K / r^2`, where
$`w_+ = \max (1 - \|\varphi\|^2) 0`, and Taubes's coarse anti-self-dual bound
$`\|F^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C` with $`C \ge 0`, where
$`F^- = (F - \star F) / 2`, then the Hermitian part $`h_F(v, v) = F(v, J v)` of {lean}`F` satisfies

$`h_F(v, v) \le ((1 + C / \sqrt{r}) \delta + (1 + C) K + \sqrt{2} \|\eta\| / 2 + C) \|v\|^2`,
$`\delta = (r / 4) |1 - \|\varphi\|^2 - \|\beta\|^2|`.

This is the case $`P = \sqrt{2} \|\eta\| / 4`, $`B = 2 K` of
{name}`TauCeti.SeibergWitten.hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le`: the curvature
equation gives the projected equation ({name}`abs_inner_div_two_sub_le_of_add_hodgeStar_eq`) and the
bound on $`\|\beta\|^2` gives $`r \|\beta\|^2 \le 2 K`
({name}`mul_le_two_mul_of_le_div_mul_add_div`). This is the bound on the Hermitian part in Taubes's
monotonicity inequality for the defect energy, with the factor $`1 + \kappa = 1 + C r^{-1/2}`. -/
theorem hermitianForm_apply_self_le_of_add_hodgeStar_eq (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hC : 0 ≤ C)
    (hFm : ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ‖ ^ 2) 0 + C) (v : V) :
    J.hermitianForm F v v ≤
      ((1 + C / √r) * (r / 4 * |1 - ‖φ‖ ^ 2 - ‖β‖ ^ 2|) + (1 + C) * K + √2 * ‖η‖ / 2 + C) *
        ‖v‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div (sq_nonneg _) hr0 (le_max_right _ _) hβK
  have hc := abs_inner_div_two_sub_le_of_add_hodgeStar_eq hQ hkl
    (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he)
    (AlmostComplexStructure.norm_kahlerForm_sq_eq_two
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)) hφ hβ hr0.le hF
  refine (hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le h₀ h₂₃ hkl he hr (sq_nonneg _) hC
    hc (mul_le_two_mul_of_le_div_mul_add_div (sq_nonneg _) (sq_nonneg _) hr hβK) hFm v).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hC2 : C / √2 ≤ C := div_le_self hC (Real.one_le_sqrt.2 one_le_two)
  have hη : 0 ≤ √2 * ‖η‖ := by positivity
  nlinarith [mul_nonneg hC hK]

/-- *The full curvature bound*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 1`, $`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r` and
$`\|\beta\|^2 \le (K / r) w_+ + K / r^2`, where $`w_+ = \max (1 - \|\varphi\|^2) 0`, and the
Hermitian part of {lean}`F` satisfies $`B \ge -C g`, then
$`\|F\| \le (r / (2 \sqrt{2})) w_+ + (2 K + 1) / (2 \sqrt{2}) + \|\eta\| + \sqrt{2} C`. This is the
sum of the self-dual and anti-self-dual bounds, since $`F = F^+ + F^-`. Thus, for bounded {lean}`K`,
{lean}`C` and {lean}`η`, {lean}`F` is bounded independently of {lean}`r` where $`w_+ = O(1 / r)`,
and is of size {lean}`r` only where $`w_+` is not small. -/
theorem norm_le_of_add_hodgeStar_eq (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hC : ∀ v, -C * ‖v‖ ^ 2 ≤ J.hermitianForm F v v) :
    ‖F‖ ≤ r / (2 * √2) * max (1 - ‖φ‖ ^ 2) 0 + (2 * K + 1) / (2 * √2) + ‖η‖ + √2 * C := by
  have hω₂ : ‖J.kahlerForm‖ ^ 2 = 2 := AlmostComplexStructure.norm_kahlerForm_sq_eq_two
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)
  have hplus := norm_smul_add_hodgeStar_le hQ hkl
    (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he) hω₂ hφ hβ hρ h₂ hr hβK hφβ hF
  have hminus := norm_smul_sub_hodgeStar_le h₀ h₂₃ hQ hkl he hφ hβ hr hβK hF hC
  calc ‖F‖ ≤ ‖(2⁻¹ : ℝ) • (F + o.hodgeStar hkl F)‖ + ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ :=
        norm_le_norm_inv_two_smul_add_add_norm_inv_two_smul_sub (R := ℝ) F (o.hodgeStar hkl F)
    _ ≤ (r / (4 * √2) * max (1 - ‖φ‖ ^ 2) 0 + (K + 1) / (2 * √2) + ‖η‖ / 2) +
          (r / (4 * √2) * max (1 - ‖φ‖ ^ 2) 0 + K / (2 * √2) + ‖η‖ / 2 + √2 * C) :=
        add_le_add hplus hminus
    _ = _ := by
        field_simp
        ring

/-- *The full curvature bound by the defect density*: if
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 1`, $`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r` and
$`\|\beta\|^2 \le (K / r) w_+ + K / r^2`, where $`w_+ = \max (1 - \|\varphi\|^2) 0`, and Taubes's
coarse anti-self-dual bound $`\|F^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C` holds with
$`C \ge 0`, where $`F^- = (F - \star F) / 2`, then

$`\|F\| \le (2 + C) \delta + (2 + C) (K + 1) + \|\eta\|`,
$`\delta = (r / 4) |1 - \|\varphi\|^2 - \|\beta\|^2|`.

So the whole curvature, not only its Hermitian part, is bounded by a fixed multiple of the defect
density up to a constant. This is the form in which the curvature enters when the almost complex
structure of a Darboux chart is replaced by its value at a point. -/
theorem norm_le_of_add_hodgeStar_eq_of_norm_smul_sub_hodgeStar_le
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hC : 0 ≤ C)
    (hFm : ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ‖ ^ 2) 0 + C) :
    ‖F‖ ≤ (2 + C) * (r / 4 * |1 - ‖φ‖ ^ 2 - ‖β‖ ^ 2|) + (2 + C) * (K + 1) + ‖η‖ := by
  have hr0 : 0 < r := by linarith
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div (sq_nonneg _) hr0 (le_max_right _ _) hβK
  have hω₂ : ‖J.kahlerForm‖ ^ 2 = 2 := AlmostComplexStructure.norm_kahlerForm_sq_eq_two
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)
  have hplus := norm_smul_add_hodgeStar_le hQ hkl
    (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he) hω₂ hφ hβ hρ h₂ hr hβK hφβ hF
  have htri :=
    norm_le_norm_inv_two_smul_add_add_norm_inv_two_smul_sub (R := ℝ) F (o.hodgeStar hkl F)
  -- Both parts are at most a multiple of `r w₊ / 4`, and `r w₊ / 4 ≤ δ + K / 2`.
  have hw₀ := div_mul_max_le_div_mul_abs_add (s := ‖φ‖ ^ 2) hr0.le (sq_nonneg ‖β‖)
  set m := max (1 - ‖φ‖ ^ 2) 0
  set δ := r / 4 * |1 - ‖φ‖ ^ 2 - ‖β‖ ^ 2|
  have hm : 0 ≤ m := le_max_right _ _
  have hrb : r * ‖β‖ ^ 2 ≤ 2 * K :=
    mul_le_two_mul_of_le_div_mul_add_div (sq_nonneg _) (sq_nonneg _) hr hβK
  have hw : r / 4 * m ≤ δ + K / 2 := by linarith
  have hs2 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have hrm : r / (4 * √2) * m ≤ r / 4 * m :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hr0.le (by norm_num) (by linarith)) hm
  have hCr : C / √r ≤ C := div_le_self hC (Real.one_le_sqrt.2 hr)
  have hrmC : r / (4 * √2) * (1 + C / √r) * m ≤ (1 + C) * (r / 4 * m) := by
    calc r / (4 * √2) * (1 + C / √r) * m = (1 + C / √r) * (r / (4 * √2) * m) := by ring
      _ ≤ (1 + C) * (r / 4 * m) := by
        exact mul_le_mul (by linarith) hrm (mul_nonneg (div_nonneg hr0.le (by positivity)) hm)
          (by linarith)
  have hK1 : (K + 1) / (2 * √2) ≤ (K + 1) / 2 := by
    gcongr
    linarith
  have hδ : 0 ≤ δ := mul_nonneg (by linarith) (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hw hC, norm_nonneg η, hδ]

/-- *The anti-{lean}`J`-invariant part of the curvature is the cross term.* If
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, then

$`D_J^2 F = 2 r q'(\varphi, \beta) - D_J^2 \eta / 2`,

where $`-D_J^2 / 4` is the projection onto the anti-{lean}`J`-invariant two-forms. Indeed the
anti-self-dual part of {lean}`F` is {lean}`J`-invariant, $`q(\sqrt{r} (\varphi + \beta))` differs
from $`r q'(\varphi, \beta)` by a multiple of $`\omega`, which is {lean}`J`-invariant, and
$`D_J^2 = -4` on the self-dual forms orthogonal to $`\omega`. -/
theorem lieMap_lieMap_eq_of_add_hodgeStar_eq
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    exteriorPower.lieMap 2 J.toLinearMap (exteriorPower.lieMap 2 J.toLinearMap F) =
      (2 * r) • (quadraticTwoFormPolar o ρ hkl φ β : ⋀[ℝ]^2 V) -
        (2⁻¹ : ℝ) •
          exteriorPower.lieMap 2 J.toLinearMap (exteriorPower.lieMap 2 J.toLinearMap η) := by
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  set D := exteriorPower.lieMap 2 J.toLinearMap
  set X : ⋀[ℝ]^2 V := (quadraticTwoFormPolar o ρ hkl φ β : ⋀[ℝ]^2 V)
  -- `F + ⋆F = -c ω - r X - η` for a scalar `c`.
  have hsum : F + o.hodgeStar hkl F =
      -((r / 4 * (‖φ‖ ^ 2 - ‖β‖ ^ 2 - 1)) • J.kahlerForm) - r • X - η := by
    have h := coe_quadraticTwoForm_sqrt_smul_add_sub_smul o hQ hkl hω hρ h₂ hφ hβ hr
    rw [hF]
    linear_combination (norm := module) -h
  -- The anti-self-dual part of `F` is `J`-invariant.
  have hASD : D ((2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)) = 0 :=
    AlmostComplexStructure.lieMap_of_hodgeStar_eq_neg h₀ h₂₃ hkl he
      (o.hodgeStar_smul_sub_hodgeStar even_two hkl F)
  -- `D_J² X = -4 X`, since `X` is self-dual and orthogonal to `ω`.
  have hX : D (D X) = -(4 : ℝ) • X := by
    have hXsd : o.hodgeStar hkl X = X :=
      (Module.End.mem_eigenspace_iff.1 (quadraticTwoFormPolar o ρ hkl φ β).property).trans
          (one_smul ℝ _)
    have hXω : ⟪J.kahlerForm, X⟫ = 0 := by
      rw [real_inner_comm]
      exact inner_quadraticTwoFormPolar_of_cliffordProjection o hQ hkl hω hρ hφ hβ
    rw [AlmostComplexStructure.lieMap_lieMap_of_hodgeStar_eq_self h₀ h₂₃ hkl he hXsd, hXω,
      mul_zero, zero_smul, zero_sub, neg_smul]
  have hDω : D J.kahlerForm = 0 := AlmostComplexStructure.lieMap_kahlerForm J
  have hsplit :
      F = (2⁻¹ : ℝ) • (F + o.hodgeStar hkl F) + (2⁻¹ : ℝ) • (F - o.hodgeStar hkl F) := by
    module
  rw [hsplit, map_add, hASD, add_zero, map_smul, map_smul, hsum]
  simp only [map_sub, map_neg, map_smul, hDω, hX, smul_zero, neg_zero, zero_sub]
  module

/-- *The size of the anti-{lean}`J`-invariant part of the curvature.* If
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, then

$`\|D_J^2 F\| \le \sqrt{2} r \|\varphi\| \|\beta\| + 2 \|\eta\|`,

so the anti-{lean}`J`-invariant part $`-D_J^2 F / 4` of {lean}`F` is at most
$`r \|\varphi\| \|\beta\| / (2 \sqrt{2}) + \|\eta\| / 2`: it is $`-(r / 2) q'(\varphi, \beta)`, of
norm at most $`r \|\varphi\| \|\beta\| / (2 \sqrt{2})`
({name}`TauCeti.SeibergWitten.norm_quadraticTwoFormPolar_le`), minus half the
anti-{lean}`J`-invariant part of {lean}`η` ({name}`lieMap_lieMap_eq_of_add_hodgeStar_eq`). -/
theorem norm_lieMap_lieMap_le_of_add_hodgeStar_eq
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    ‖exteriorPower.lieMap 2 J.toLinearMap (exteriorPower.lieMap 2 J.toLinearMap F)‖ ≤
      √2 * r * ‖φ‖ * ‖β‖ + 2 * ‖η‖ := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  rw [lieMap_lieMap_eq_of_add_hodgeStar_eq h₀ h₂₃ hQ hkl he hφ hβ hρ h₂ hr hF]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by norm_num)]
  have h1 : ‖(quadraticTwoFormPolar o ρ hkl φ β : ⋀[ℝ]^2 V)‖ ≤ ‖φ‖ * ‖β‖ / √2 :=
    norm_quadraticTwoFormPolar_le o hQ hkl hρ φ β
  have h2 := AlmostComplexStructure.norm_lieMap_lieMap_le hJ η
  have h3 : 2 * r * (‖φ‖ * ‖β‖ / √2) = √2 * r * ‖φ‖ * ‖β‖ := by
    have hs2 : √2 ≠ 0 := by positivity
    have hs2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    clear * - hs2 hs2sq
    grind
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * r)
  linarith

/-- *The anti-{lean}`J`-invariant part of the curvature form.* If
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, then the form $`G = \langle F, \cdot \wedge \cdot \rangle` of {lean}`F` and
its pullback $`J^* G = G(J \cdot, J \cdot)` satisfy

$`\|G - J^* G\| \le r \|\varphi\| \|\beta\| / \sqrt{2} + \|\eta\|`

in comass. With $`F = i F_a` and $`\varphi = \alpha u_0`, this is the anti-{lean}`J`-invariant
curvature $`\|F_a - J^* F_a\|` that bounds the Newton defects of the slices of the cutoff current
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.NewtonDefect")}`TauCeti.SeibergWitten.norm_cutoffCurrent_sub_compContinuousLinearMap_le_of_norm_sub_le`):
it is of size $`r |\alpha| |\beta|`, small where {lean}`β` is. -/
theorem norm_alternatingFormEquiv_sub_compContinuousLinearMap_le_of_add_hodgeStar_eq
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 0 ≤ r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    ‖alternatingFormEquiv V 2 F - (alternatingFormEquiv V 2 F).compContinuousLinearMap
        (LinearMap.toContinuousLinearMap J.toLinearMap)‖ ≤ r * ‖φ‖ * ‖β‖ / √2 + ‖η‖ := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  refine (AlmostComplexStructure.norm_alternatingFormEquiv_sub_compContinuousLinearMap_le hJ
    F).trans ?_
  have h := norm_lieMap_lieMap_le_of_add_hodgeStar_eq h₀ h₂₃ hQ hkl he hφ hβ hρ h₂ hr hF
  have h3 : √2 * r * ‖φ‖ * ‖β‖ / 2 = r * ‖φ‖ * ‖β‖ / √2 := by
    have hs2 : √2 ≠ 0 := by positivity
    have hs2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    clear * - hs2 hs2sq
    grind
  linarith

/-- *The anti-{lean}`J`-invariant part of the curvature form under the coarse bounds.* Let
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 1`, and suppose $`\|\varphi\|^2 \le 1 + K / r`, a consequence
of Taubes's coarse bound $`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r`, and
$`\|\beta\|^2 \le (K / r) w_+ + K / r^2`, where $`w_+ = \max (1 - \|\varphi\|^2) 0`. Then the form
$`G = \langle F, \cdot \wedge \cdot \rangle` of {lean}`F` satisfies

$`\|G - J^* G\| \le \sqrt{K r w_+ / 2} + \sqrt{(K + 2 K^2) / 2} + \|\eta\|`.

So the anti-{lean}`J`-invariant curvature is $`O(\sqrt{r w_+} + 1)`: of size $`\sqrt{r}` at most,
and bounded independently of {lean}`r` wherever $`w_+ = O(1 / r)`. -/
theorem norm_alternatingFormEquiv_sub_compContinuousLinearMap_le_sqrt
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2) (hφK : ‖φ‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η) :
    ‖alternatingFormEquiv V 2 F - (alternatingFormEquiv V 2 F).compContinuousLinearMap
        (LinearMap.toContinuousLinearMap J.toLinearMap)‖ ≤
      √(K * r * max (1 - ‖φ‖ ^ 2) 0 / 2) + √((K + 2 * K ^ 2) / 2) + ‖η‖ := by
  have hr0 : 0 < r := by linarith
  refine (norm_alternatingFormEquiv_sub_compContinuousLinearMap_le_of_add_hodgeStar_eq h₀ h₂₃ hQ
    hkl he hφ hβ hρ h₂ hr0.le hF).trans (add_le_add_left ?_ _)
  set w := max (1 - ‖φ‖ ^ 2) 0
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div (sq_nonneg _) hr0 (le_max_right _ _) hβK
  have hw1 : w ≤ 1 := max_le (by nlinarith [sq_nonneg ‖φ‖]) zero_le_one
  -- `r² ‖φ‖² ‖β‖² ≤ (r + K) (K w + K / r) ≤ K r w + K + 2 K²`.
  have hprod : (r * ‖φ‖ * ‖β‖) ^ 2 ≤ K * r * w + (K + 2 * K ^ 2) := by
    have h1 : (r * ‖φ‖ * ‖β‖) ^ 2 ≤ r ^ 2 * (1 + K / r) * (K / r * w + K / r ^ 2) := by
      rw [mul_pow, mul_pow, mul_assoc, mul_assoc (r ^ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hφK hβK (sq_nonneg _) (by positivity))
        (sq_nonneg r)
    have h2 : r ^ 2 * (1 + K / r) * (K / r * w + K / r ^ 2) =
        K * r * w + K + K ^ 2 * w + K ^ 2 / r := by
      field_simp
      ring
    have h3 : K ^ 2 / r ≤ K ^ 2 := div_le_self (sq_nonneg K) hr
    have h4 : K ^ 2 * w ≤ K ^ 2 := mul_le_of_le_one_right (sq_nonneg K) hw1
    linarith
  -- `r ‖φ‖ ‖β‖ / √2 = √((r ‖φ‖ ‖β‖)² / 2) ≤ √((K r w + K + 2 K²) / 2)`.
  have hx : r * ‖φ‖ * ‖β‖ / √2 = √((r * ‖φ‖ * ‖β‖) ^ 2 / 2) := by
    rw [Real.sqrt_div' _ zero_le_two, Real.sqrt_sq (by positivity)]
  rw [hx]
  calc √((r * ‖φ‖ * ‖β‖) ^ 2 / 2) ≤ √((K * r * w + (K + 2 * K ^ 2)) / 2) := by gcongr
    _ = √(K * r * w / 2 + (K + 2 * K ^ 2) / 2) := by rw [add_div]
    _ ≤ √(K * r * w / 2) + √((K + 2 * K ^ 2) / 2) :=
      Real.sqrt_add_le_add_sqrt _ _

/-- *The coarse lower bound on the Hermitian part of the curvature.* Let
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 1`, and suppose Taubes's coarse bounds
$`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r`, $`\|\beta\|^2 \le (K / r) w_+ + K / r^2` and
$`\|F^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C`, where
$`w_+ = \max (1 - \|\varphi\|^2) 0` and $`F^- = (F - \star F) / 2`. Then the Hermitian form
$`B(v, v) = F(v, J v)` satisfies

$`B(v, v) \ge -(C \sqrt{r} w_+ / 8 + C / \sqrt{2} + K / 4 + \sqrt{2} \|\eta\| / 4) \|v\|^2`.

Indeed the smallest eigenvalue of $`B` is $`\langle \omega, F \rangle / 2 - \|F^-\| / \sqrt{2}`
({name}`TauCeti.AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le`), and
$`\langle \omega, F \rangle / 2 = r w_+ / 8 + O(1)` ({name}`abs_inner_div_two_sub_le`), so the
coarse anti-self-dual bound only allows a negative part of size $`O(\sqrt{r})`. -/
theorem neg_mul_norm_sq_le_inner_ιMulti_of_add_hodgeStar_eq (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hFm : ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ‖ ^ 2) 0 + C) (v : V) :
    -((C * √r * max (1 - ‖φ‖ ^ 2) 0 / 8 + C / √2 + K / 4 + √2 * ‖η‖ / 4) * ‖v‖ ^ 2) ≤
      ⟪F, exteriorPower.ιMulti ℝ 2 ![v, J v]⟫ := by
  have hr0 : 0 < r := by linarith
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he
  have hω₂ : ‖J.kahlerForm‖ ^ 2 = 2 := AlmostComplexStructure.norm_kahlerForm_sq_eq_two hJ
  set w := max (1 - ‖φ‖ ^ 2) 0
  set Fm := ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖
  set s := C * √r * w / 8 + C / √2 + K / 4 + √2 * ‖η‖ / 4 with hs_def
  have hc := abs_inner_div_two_sub_le hQ hkl hω hω₂ hφ hβ hr hβK hφβ hF
  -- `⟪ω, F⟫ / 2 - ‖F⁻‖ / √2 ≥ -s`.
  have hmin : -s ≤ ⟪J.kahlerForm, F⟫ / 2 - Fm / √2 := by
    have hFm' : Fm / √2 ≤ r / 8 * w + C * √r * w / 8 + C / √2 :=
      div_sqrt_two_le_of_le_mul_add hr0 hFm
    have := (abs_le.1 hc).1
    linarith
  rw [← AlmostComplexStructure.hermitianForm_apply_self]
  have h : -(Fm / √2 * ‖v‖ ^ 2) ≤ J.hermitianForm F v v - ⟪J.kahlerForm, F⟫ / 2 * ‖v‖ ^ 2 :=
    (abs_le.1 (AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le h₀ h₂₃ hkl he F v)).1
  nlinarith [mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)]

/-- *The coarse distance of the curvature to the positive cone.* Let
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` for the Kähler two-vector
$`\omega` of {lean}`J`, with $`r \ge 1`, and suppose Taubes's coarse bounds
$`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r`, $`\|\beta\|^2 \le (K / r) w_+ + K / r^2` and
$`\|F^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C`, where
$`w_+ = \max (1 - \|\varphi\|^2) 0`, $`F^- = (F - \star F) / 2` and $`C \ge 0`. Then the distance
from {lean}`F` to the cone of positive $`(1,1)`-forms satisfies

$`\operatorname{dist}(F, \operatorname{positiveCone}) \le r \|\varphi\| \|\beta\| / (2 \sqrt{2}) + C \sqrt{r} w_+ / (4 \sqrt{2}) + C + K / (2 \sqrt{2}) + \|\eta\|`.

The first term bounds the anti-{lean}`J`-invariant part, which is $`r q'(\varphi, \beta)` up to
{lean}`η` ({name}`lieMap_lieMap_eq_of_add_hodgeStar_eq`); the second is the negative part
$`O(\sqrt{r})` of the Hermitian form $`B(v, v) = F(v, J v)` allowed by the coarse anti-self-dual
bound ({name}`neg_mul_norm_sq_le_inner_ιMulti_of_add_hodgeStar_eq`). Both are large only where
$`|\alpha|` is small. -/
theorem infDist_positiveCone_le_of_add_hodgeStar_eq
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hr : 1 ≤ r) {K : ℝ}
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hF : F + o.hodgeStar hkl F = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - η)
    {C : ℝ} (hC : 0 ≤ C)
    (hFm : ‖(2⁻¹ : ℝ) • (F - o.hodgeStar hkl F)‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ‖ ^ 2) 0 + C) :
    infDist F (J.positiveCone : Set (⋀[ℝ]^2 V)) ≤
      r * ‖φ‖ * ‖β‖ / (2 * √2) + C * √r * max (1 - ‖φ‖ ^ 2) 0 / (4 * √2) + C +
        K / (2 * √2) + ‖η‖ := by
  have hr0 : 0 < r := by linarith
  have hK : 0 ≤ K := nonneg_of_le_div_mul_add_div (sq_nonneg _) hr0 (le_max_right _ _) hβK
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have hω₂ : ‖J.kahlerForm‖ ^ 2 = 2 := AlmostComplexStructure.norm_kahlerForm_sq_eq_two hJ
  have hω' : ‖J.kahlerForm‖ = √2 := by rw [← hω₂, Real.sqrt_sq (norm_nonneg _)]
  have hs2 : √2 ≠ 0 := by positivity
  have hs2sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs : 0 ≤ C * √r * max (1 - ‖φ‖ ^ 2) 0 / 8 + C / √2 + K / 4 + √2 * ‖η‖ / 4 := by
    have := le_max_right (1 - ‖φ‖ ^ 2) 0
    positivity
  refine (AlmostComplexStructure.infDist_positiveCone_le hJ hs
    (neg_mul_norm_sq_le_inner_ιMulti_of_add_hodgeStar_eq h₀ h₂₃ hQ hkl he hφ hβ hr hβK hφβ hF
      hFm)).trans ?_
  -- The anti-`J`-invariant part.
  have hD := norm_lieMap_lieMap_le_of_add_hodgeStar_eq h₀ h₂₃ hQ hkl he hφ hβ hρ h₂ hr0.le hF
  rw [hω']
  have heq : (√2 * r * ‖φ‖ * ‖β‖ + 2 * ‖η‖) / 4 +
        (C * √r * max (1 - ‖φ‖ ^ 2) 0 / 8 + C / √2 + K / 4 + √2 * ‖η‖ / 4) * √2 =
      r * ‖φ‖ * ‖β‖ / (2 * √2) + C * √r * max (1 - ‖φ‖ ^ 2) 0 / (4 * √2) + C +
        K / (2 * √2) + ‖η‖ := by
    clear * - hs2 hs2sq
    grind
  rw [← heq]
  gcongr

end AntiSelfDual

end TauCeti.SeibergWitten
