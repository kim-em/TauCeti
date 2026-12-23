/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.FlatBoundary.LowerOrder
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Holder.BoundaryInterpolation
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schauder estimate at a flat boundary in scaled form

Let $`H = \{x \mid c_0 < \langle x, \nu \rangle\}` be an open half-space of $`\mathbb{R}^{n+1}`,
$`\nu \ne 0`, with closure $`\operatorname{closure}(H) = \{x \mid c_0 \le \langle x, \nu \rangle\}`,
let $`0 < \alpha < 1`, and let
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u` be a non-divergence-form
operator whose principal part is uniformly elliptic and bounded with constants
$`0 < \lambda \le \Lambda` on $`S_{2r} = B(x_0, 2r) \cap \operatorname{closure}(H)`. This file
proves the $`C^{2,\alpha}` estimate up to the flat boundary $`\partial H` in scaled form, in the
TauCeti.PDE namespace,
{forward (full := TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace)}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace`:
for every bound $`M` there is a constant $`C`, depending only on $`n`, $`\alpha`, $`\lambda`,
$`\Lambda` and $`M`, such that whenever the dimensionless coefficient quantities

$`r^{\alpha} [a]_{\alpha}`, $`r \|b\|_{\infty}`, $`r^{1+\alpha} [b]_{\alpha}`,
$`r^2 \|c\|_{\infty}`, $`r^{2+\alpha} [c]_{\alpha}`

are at most $`M`, every $`u` which is $`C^2` near $`S_{2r}`, vanishes on
$`B(x_0, 2r) \cap \partial H` and has $`\alpha`-Hölder Hessian on $`S_{2r}` satisfies

$`[D^2u]_{\alpha; \operatorname{closedBall}(x_0, r) \cap \operatorname{closure}(H)} \le C (r^{-2-\alpha} \sup_{S_{2r}} |u| + [L u]_{\alpha; B(x_0, 2r) \cap H})`.

Both sides scale in the same way under $`u \mapsto u(x_0 + r \cdot)`, and $`C` depends neither on
$`r`, nor on the centre, nor on the half-space. Unlike the estimate on small half-balls, in the
TauCeti.PDE namespace
{name (full := TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul_of_halfSpace)}`exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul_of_halfSpace`,
whose constant depends on the radii and which needs bounds on $`u`, $`Du` and $`D^2u` on the right,
only the supremum of $`|u|` remains among the lower-order terms. The Hölder constant of $`D^2u` on
$`S_{2r}` is assumed finite, with any value, and does not enter the estimate. This is the boundary
counterpart of the interior estimate in scaled form, in the TauCeti.PDE namespace
{name (full := TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul)}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`.

Dividing $`a`, $`b` and $`c` by $`\lambda` divides $`L u` by $`\lambda` and normalizes the
ellipticity constants to $`1` and $`\Lambda / \lambda`. So the estimate also holds with a constant
depending only on $`n`, $`\alpha`, a bound for the ratio $`\Lambda / \lambda` and a bound $`M` for
the dimensionless coefficient quantities divided by $`\lambda`, with $`[L u]_{\alpha} / \lambda` in
place of $`[L u]_{\alpha}`
({forward (full := TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace_of_le_mul)}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace_of_le_mul`).

## The argument

The estimate on small half-balls applies at every centre of $`\operatorname{closure}(H)`, whether or
not the ball meets $`\partial H`. Dilating it by $`y \mapsto \delta y`, at radius $`1` and with the
bound $`M` on the dilated lower-order coefficients, gives it on every ball $`B(y, \delta)` with
$`[a]_{\alpha} \delta^{\alpha}` below a threshold depending only on $`n`, $`\alpha`, $`\lambda` and
$`\Lambda`: there $`[D^2u]_{\alpha}` on
$`\operatorname{closedBall}(y, \delta / 2) \cap \operatorname{closure}(H)` is at most a constant
times
$`[L u]_{\alpha} + \delta^{-2-\alpha} \sup |u| + \delta^{-1-\alpha} \sup \|Du\| + \delta^{-\alpha} \sup \|D^2u\|`.

For $`r \le s < t` with $`t - s` small compared with $`r`, put $`\delta = (t - s) / 2`. A point $`z`
of $`\operatorname{closure}(H)` is the end of a segment of length $`2 \varepsilon` normal to
$`\partial H` whose other end $`z'` is the centre of a closed ball of radius $`2 \varepsilon` in
$`\operatorname{closure}(H)`. The interpolation inequalities up to a flat boundary
({name}`HolderOnWith.norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_halfSpace`) give
$`\|Du(z)\| \le 5 M_u / \varepsilon + 11 \Psi \varepsilon^{1+\alpha}` and
$`\|D^2u(z)\| \le 2 M_u / \varepsilon^2 + 5 \Psi \varepsilon^{\alpha}`, where $`\Psi` is the Hölder
constant of $`D^2u` on $`\operatorname{closedBall}(x_0, t) \cap \operatorname{closure}(H)`. At the
scale $`\varepsilon = \kappa \delta`, with a small fixed $`\kappa`, covering
$`\operatorname{closedBall}(x_0, s) \cap \operatorname{closure}(H)` by the sets
$`\operatorname{closedBall}(y, \delta / 2) \cap \operatorname{closure}(H)`
({name}`TauCeti.PDE.nnHolderNorm_domRestrict_le_of_schauder_covering`, shared with the interior
estimate) gives

$`\Phi(s) \le \Phi(t) / 2 + A (t - s)^{-2-\alpha} + C [L u]_{\alpha}`

for the Hölder constant $`\Phi(s)` of $`D^2u` on
$`\operatorname{closedBall}(x_0, s) \cap \operatorname{closure}(H)`, with $`A` a multiple of
$`\sup |u|`, and the absorption lemma
({name (scope := "TauCeti.Analysis.SpecificLimits.Absorption")}`TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add`)
bounds $`\Phi(r)` ({name}`TauCeti.PDE.exists_holderOnWith_of_schauder_covering_step`, also shared).

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 6.5 and Lemma 6.35 (the boundary estimate on half-balls, and interpolation up to a flat
  boundary).
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter V, Lemma 3.1 (the absorption lemma).
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace NNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The estimate on small half-balls at every radius.* Dilating the estimate on small half-balls
with lower-order terms by $`y \mapsto \delta y` gives a threshold $`c_1` and a constant $`C`,
depending only on {lean}`n`, {lean}`α`, $`\lambda`, $`\Lambda` and {lean}`M`, such that on every
ball $`B(x_0, \delta)` centred in $`\operatorname{closure}(H)` with
$`[a]_{\alpha} \delta^{\alpha} \le c_1`, and with $`\delta \|b\|`,
$`\delta^{1+\alpha} [b]_{\alpha}`, $`\delta^2 \|c\|` and $`\delta^{2+\alpha} [c]_{\alpha}` at most
{lean}`M`, the Hölder constant of $`D^2u` on
$`\operatorname{closedBall}(x_0, \delta / 2) \cap \operatorname{closure}(H)` is at most
$`C (\delta^{2+\alpha} K + N_0 + \delta N_1 + \delta^2 N_2) \delta^{-2-\alpha}`, where $`K` bounds
$`[L u]_{\alpha}` and $`N_0`, $`N_1`, $`N_2` bound $`|u|`, $`\|Du\|` and $`\|D^2u\|` on
$`B(x_0, \delta) \cap \operatorname{closure}(H)`. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_half_inter_of_mul_rpow_le
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) (M : ℝ≥0) :
    ∃ c₁ : ℝ≥0, 0 < c₁ ∧ ∃ C : ℝ≥0,
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ} {x₀ ν : E}
        {c₀ : ℝ} {δ Ka Kb Mb Kc Mc : ℝ≥0}, ν ≠ 0 → c₀ ≤ ⟪x₀, ν⟫_ℝ → 0 < δ →
      Ka * δ ^ (α : ℝ) ≤ c₁ → Mb * δ ≤ M → Kb * δ ^ (1 + (α : ℝ)) ≤ M → Mc * δ ^ 2 ≤ M →
      Kc * δ ^ (2 + (α : ℝ)) ≤ M →
      (∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x₀).toQuadraticForm' ξ) →
      (∀ ξ : E, (a x₀).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (closedBall x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      (∀ x ∈ ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ∀ i j, |a x i j| ≤ Lam) →
      HolderOnWith Kb α b (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      HolderOnWith Kc α c (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      ∀ {U : Set E} {u : E → ℝ} {N₀ N₁ N₂ K V : ℝ≥0}, IsOpen U →
        ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
        (∀ x ∈ ball x₀ δ, ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
        (∀ x ∈ ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ N₀) →
        (∀ x ∈ ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, ‖fderiv ℝ u x‖ ≤ N₁) →
        (∀ x ∈ ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N₂) →
        HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
        HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
            c x * u x) (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
        HolderOnWith (C * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (N₀ + δ * N₁ + δ ^ 2 * N₂)) *
          δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α (iteratedFDeriv ℝ 2 u)
          (closedBall x₀ (δ / 2) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
  obtain ⟨C₀, -, hhalf⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul_of_halfSpace
      hα hα1 (n := n)
  -- The threshold `c₁` makes the scale condition of the half-ball estimate hold at radius `1`.
  set D : ℝ := 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + α / 2)) * ((n : ℝ) + 1) ^ 2 *
    (1 + 2 ^ (α : ℝ))
  obtain ⟨c, hc, hDc⟩ := exists_pos_mul_lt hlam D
  set c₁ : ℝ≥0 := c.toNNReal
  have hcc : (c₁ : ℝ) = c := Real.coe_toNNReal c hc.le
  have hc₁ : 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + α / 2)) * ((n : ℝ) + 1) ^ 2 *
      ((1 + 2 ^ (α : ℝ)) * c₁ * (1 : ℝ) ^ (α : ℝ)) ≤ lam := by
    calc _ = D * c := by rw [Real.one_rpow, mul_one, hcc]; ring
      _ ≤ lam := hDc.le
  obtain ⟨C₁, hC₁⟩ := hhalf (L := c₁) (M := Lam.toNNReal) hlam hc₁ (ρ := 1 / 2) (by norm_num) M
  refine ⟨c₁, Real.toNNReal_pos.2 hc, C₁, ?_⟩
  intro a b c x₀ ν c₀ δ Ka Kb Mb Kc Mc hν hx₀ hδ hKa hMbM hKbM hMcM hKcM hlo hup hhol hent hb hbM
    hc hcM U u N₀ N₁ N₂ K V hU hBU hu hu0 hN₀ hN₁ hN₂ hV hK
  -- The dilation `e y = δ y` maps `B(x₁, ρ) ∩ {c₀ / δ ≤ ⟪·, ν⟫}` onto
  -- `B(x₀, δ ρ) ∩ {c₀ ≤ ⟪·, ν⟫}`, where `x₁ = δ⁻¹ x₀`.
  have hδ' : (0 : ℝ) < δ := hδ
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (δ : ℝ) hδ'.ne')
  have he : ∀ y, e y = (δ : ℝ) • y := fun y => by simp [e, Units.smul_def]
  set x₁ : E := (δ : ℝ)⁻¹ • x₀
  set c₂ : ℝ := c₀ / δ
  have hx₁ : e x₁ = x₀ := by rw [he, smul_inv_smul₀ hδ'.ne']
  have hinner : ∀ y, ⟪e y, ν⟫_ℝ = δ * ⟪y, ν⟫_ℝ := fun y => by rw [he, real_inner_smul_left]
  have hle : ∀ y, c₀ ≤ ⟪e y, ν⟫_ℝ ↔ c₂ ≤ ⟪y, ν⟫_ℝ := fun y => by
    rw [hinner, div_le_iff₀' hδ']
  have hlt : ∀ y, c₀ < ⟪e y, ν⟫_ℝ ↔ c₂ < ⟪y, ν⟫_ℝ := fun y => by
    rw [hinner, div_lt_iff₀' hδ']
  have hmB : MapsTo e (ball x₁ 1) (ball x₀ δ) := by
    rw [mapsTo_iff_subset_preimage, preimage_ball_dilation hδ he, div_self hδ'.ne']
  have hmBle : MapsTo e (ball x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ}) (ball x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) :=
    hmB.inter_inter fun y => (hle y).2
  have hmBlt : MapsTo e (ball x₁ 1 ∩ {y | c₂ < ⟪y, ν⟫_ℝ}) (ball x₀ δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) :=
    hmB.inter_inter fun y => (hlt y).2
  have hmC : MapsTo e (closedBall x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ})
      (closedBall x₀ δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
    refine MapsTo.inter_inter ?_ fun y => (hle y).2
    rw [mapsTo_iff_subset_preimage, preimage_closedBall_dilation hδ he, div_self hδ'.ne']
  have hpre : e ⁻¹' (closedBall x₀ (δ / 2) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) =
      closedBall x₁ (1 / 2) ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ} := by
    rw [preimage_inter, preimage_closedBall_dilation hδ he, div_right_comm, div_self hδ'.ne']
    exact congrArg (closedBall x₁ (1 / 2) ∩ ·) (ext hle)
  -- The bounds for `v = u ∘ e`, which scale with `δ`; the estimate takes their sum
  -- `N₀ + δ N₁ + δ² N₂` as one bound.
  have hb1 : ∀ y ∈ ball x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ},
      ‖fderiv ℝ (u ∘ e) y‖ ≤ (N₀ + δ * N₁ + δ ^ 2 * N₂ : ℝ≥0) := fun y hy => by
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_comp_dilation_le he hmBle
      (fun x hx => by rw [norm_iteratedFDeriv_one]; exact hN₁ x hx) y hy).trans ?_
    rw [pow_one]
    exact_mod_cast le_add_right (le_add_left le_rfl)
  have hb2 : ∀ y ∈ ball x₁ 1 ∩ {y | c₂ ≤ ⟪y, ν⟫_ℝ},
      ‖iteratedFDeriv ℝ 2 (u ∘ e) y‖ ≤ (N₀ + δ * N₁ + δ ^ 2 * N₂ : ℝ≥0) :=
    fun y hy => (norm_iteratedFDeriv_comp_dilation_le he hmBle hN₂ y hy).trans
      (by exact_mod_cast le_add_left le_rfl)
  have hVv := hV.iteratedFDeriv_comp_dilation he hmBle
  -- The dilated coefficients `b ∘ e` scaled by `δ` and `c ∘ e` scaled by `δ²`.
  have hbv : HolderOnWith M α (fun y => (δ : ℝ) • b (e y)) (ball x₁ 1 ∩ {y | c₂ < ⟪y, ν⟫_ℝ}) := by
    simpa only [pow_one] using hb.pow_smul_comp_dilation (k := 1) he hmBlt (by simpa using hKbM)
  have hcv : HolderOnWith M α (fun y => (δ : ℝ) ^ 2 * c (e y))
      (ball x₁ 1 ∩ {y | c₂ < ⟪y, ν⟫_ℝ}) := by
    simpa only [smul_eq_mul] using hc.pow_smul_comp_dilation (k := 2) he hmBlt (by simpa using hKcM)
  have hδn : ‖(δ : ℝ)‖ = δ := Real.norm_of_nonneg δ.coe_nonneg
  -- The operator applied to `v` is `δ²` times the operator applied to `u`, at `e y`.
  have hKv := holderOnWith_sum_smul_fderiv_fderiv_add_fderiv_add_mul_comp_dilation he hmBlt hK
  have hres := hC₁ (a := fun y => a (e y)) (b := fun y => (δ : ℝ) • b (e y))
    (c := fun y => (δ : ℝ) ^ 2 * c (e y)) (x₀ := x₁) (ν := ν) (c₀ := c₂) hν
    (by rw [← hle, hx₁]; exact hx₀) (by simpa only [hx₁] using hlo) (by simpa only [hx₁] using hup)
    (fun i j => by
      have h := (hhol i j).comp ((lipschitzWith_dilation he).holderWith.holderOnWith _) hmC
      rw [mul_one] at h
      exact h.mono_const hKa)
    (fun y hy i j => (hent (e y) (hmBlt hy) i j).trans (Real.le_coe_toNNReal _))
    hbv
    (fun y hy => by
      rw [norm_smul, hδn]
      calc (δ : ℝ) * ‖b (e y)‖ ≤ δ * Mb := by gcongr; exact hbM _ (hmBlt hy)
        _ = Mb * δ := mul_comm _ _
        _ ≤ M := by exact_mod_cast hMbM)
    hcv
    (fun y hy => by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (δ : ℝ) ^ 2 * |c (e y)| ≤ (δ : ℝ) ^ 2 * Mc := by gcongr; exact hcM _ (hmBlt hy)
        _ = Mc * (δ : ℝ) ^ 2 := mul_comm _ _
        _ ≤ (M : ℝ) := by exact_mod_cast hMcM)
    (U := e ⁻¹' U) (u := u ∘ e) (hU.preimage e.continuous)
    (fun y hy => hBU (hmBle hy)) (hu.comp e.contDiff.contDiffOn (mapsTo_preimage e U))
    (fun y hy hyν => hu0 (e y) (hmB hy)
      (by rw [hinner, hyν]; simp only [c₂]; field_simp))
    (fun y hy => (hN₀ (e y) (hmBle hy)).trans
      (by exact_mod_cast le_add_right (le_add_right le_rfl)))
    hb1 hb2 hVv hKv
  -- Back to `u`: precompose with `e⁻¹`, which costs `δ^{-2-α}`.
  exact HolderOnWith.iteratedFDeriv_of_comp_dilation hδ he (by rw [hpre]; exact hres)

/-- *One covering step.* There are a threshold $`c_1 > 0` and a constant $`C_1`, depending only on
{lean}`n`, {lean}`α`, $`\lambda`, $`\Lambda` and {lean}`M`, with the following property. Let
$`0 < \kappa \le 1 / 4` with $`(16 C_1 + 20) \kappa^{\alpha} \le 1 / 2`. Let
$`S_R = B(x_0, R) \cap \operatorname{closure}(H)` and $`S_R^0 = B(x_0, R) \cap H`, let $`a` be
uniformly elliptic and bounded on $`S_R` with entrywise Hölder constant $`[a]_{\alpha}`, let $`b`
and $`c` be bounded and {lean}`α`-Hölder on $`S_R^0`, and let $`u` be $`C^2` near $`S_R`, vanishing
on $`B(x_0, R) \cap \partial H`, with $`|u| \le M_u` on $`S_R` and $`[L u]_{\alpha} \le K` on
$`S_R^0`, where $`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u`. Let
$`s < t < R` and $`\delta = (t - s) / 2`, with $`[a]_{\alpha} \delta^{\alpha} \le c_1` and with
$`\delta \|b\|`, $`\delta^{1+\alpha} [b]_{\alpha}`, $`\delta^2 \|c\|` and
$`\delta^{2+\alpha} [c]_{\alpha}` at most {lean}`M`. If $`D^2u` is {lean}`α`-Hölder on
$`\operatorname{closedBall}(x_0, t) \cap \operatorname{closure}(H)` with constant $`\Psi`, then the
Hölder constant of $`D^2u` on $`\operatorname{closedBall}(x_0, s) \cap \operatorname{closure}(H)` is
at most $`\Psi / 2 + (8 C_1 + 8) \kappa^{-2} 2^{2+\alpha} M_u (t - s)^{-2-\alpha} + C_1 K`. -/
private theorem exists_nnHolderNorm_closedBall_inter_le_of_lt
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) (M : ℝ≥0) :
    ∃ c₁ : ℝ≥0, 0 < c₁ ∧ ∃ C₁ : ℝ≥0, ∀ {κ : ℝ}, 0 < κ → 4 * κ ≤ 1 →
      (16 * C₁ + 20) * κ ^ (α : ℝ) ≤ 1 / 2 →
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ} {x₀ ν : E}
        {c₀ R s t : ℝ} {Ka Kb Mb Kc Mc Mu K Ψ : ℝ≥0} {U : Set E} {u : E → ℝ}, ν ≠ 0 →
      UniformlyEllipticOn (ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      HolderOnWith Kb α b (ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      HolderOnWith Kc α c (ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      IsOpen U → ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ ball x₀ R, ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
      (∀ x ∈ ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ Mu) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      s < t → t < R → Ka * ((t - s) / 2) ^ (α : ℝ) ≤ c₁ → Mb * ((t - s) / 2) ≤ M →
      Kb * ((t - s) / 2) ^ (1 + (α : ℝ)) ≤ M → Mc * ((t - s) / 2) ^ 2 ≤ M →
      Kc * ((t - s) / 2) ^ (2 + (α : ℝ)) ≤ M →
      HolderOnWith Ψ α (iteratedFDeriv ℝ 2 u) (closedBall x₀ t ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
      (nnHolderNorm α ((closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}).domRestrict
          (iteratedFDeriv ℝ 2 u)) : ℝ) ≤
        1 / 2 * Ψ + (8 * C₁ + 8) * κ⁻¹ ^ 2 * 2 ^ (2 + (α : ℝ)) * Mu *
          (t - s) ^ (-(2 + (α : ℝ))) + C₁ * K := by
  obtain ⟨c₁, hc₁, C₁, hC₁⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_half_inter_of_mul_rpow_le hα hα1 hlam Lam M
      (n := n)
  refine ⟨c₁, hc₁, C₁, ?_⟩
  intro κ hκ hκ4 hκα a b c x₀ ν c₀ R s t Ka Kb Mb Kc Mc Mu K Ψ U u hν hA hKa hKb hMb hKc hMc hU
    hBU hu hu0 hMu hK hst ht hscale hMbs hKbs hMcs hKcs hH
  set δ : ℝ≥0 := ⟨(t - s) / 2, by linarith⟩
  have hδ : (δ : ℝ) = (t - s) / 2 := NNReal.coe_mk _ _
  have hδ0 : 0 < δ := by rw [← NNReal.coe_pos, hδ]; linarith
  have hδ0' : (0 : ℝ) < δ := hδ0
  set ε : ℝ := κ * δ
  have hε : 0 < ε := by positivity
  set T : Set E := closedBall x₀ t ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}
  have hTR : T ⊆ ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} :=
    inter_subset_inter_left _ (closedBall_subset_ball ht)
  -- At every point of `closure H` within `s + δ` of `x₀`, the closed `4 ε`-ball meets
  -- `closure H` inside `T`, where the interpolation inequalities bound `‖Du‖` and `‖D²u‖`.
  have hint : ∀ z, c₀ ≤ ⟪z, ν⟫_ℝ → dist z x₀ ≤ s + δ →
      ‖fderiv ℝ u z‖ ≤ 5 * Mu / ε + 11 * Ψ * ε ^ (1 + (α : ℝ)) ∧
        ‖iteratedFDeriv ℝ 2 u z‖ ≤ 2 * Mu / ε ^ 2 + 5 * Ψ * ε ^ (α : ℝ) := fun z hzν hz =>
    hH.norm_fderiv_le_and_norm_iteratedFDeriv_two_le_of_halfSpace hU hu (hTR.trans hBU) hα1.le
      (fun y hy => (Real.norm_eq_abs _).trans_le (hMu y (hTR hy))) hν hzν hε
      (inter_subset_inter_left _ fun w hw => by
        rw [mem_closedBall] at hw ⊢
        have : 4 * ε ≤ δ := by simp only [ε]; nlinarith
        linarith [dist_triangle w z x₀])
  set N₁ : ℝ≥0 := (5 * Mu / ε + 11 * Ψ * ε ^ (1 + (α : ℝ))).toNNReal
  set N₂ : ℝ≥0 := (2 * Mu / ε ^ 2 + 5 * Ψ * ε ^ (α : ℝ)).toNNReal
  have hN₁ : (N₁ : ℝ) = 5 * Mu / ε + 11 * Ψ * ε ^ (1 + (α : ℝ)) :=
    Real.coe_toNNReal _ (by positivity)
  have hN₂ : (N₂ : ℝ) = 2 * Mu / ε ^ 2 + 5 * Ψ * ε ^ (α : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hscale' : Ka * δ ^ (α : ℝ) ≤ c₁ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [hδ]
  have hMbs' : Mb * δ ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hKbs' : Kb * δ ^ (1 + (α : ℝ)) ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hMcs' : Mc * δ ^ 2 ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  have hKcs' : Kc * δ ^ (2 + (α : ℝ)) ≤ M := by rw [← NNReal.coe_le_coe]; push_cast; rwa [hδ]
  -- The estimate on the half-ball about each `y ∈ closedBall x₀ s ∩ closure H`.
  have hloc : ∀ y ∈ closedBall x₀ s ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ},
      HolderOnWith (C₁ * (δ ^ 2 * (K * δ ^ (α : ℝ)) + (Mu + δ * N₁ + δ ^ 2 * N₂)) *
        δ⁻¹ ^ 2 * δ⁻¹ ^ (α : ℝ)) α (iteratedFDeriv ℝ 2 u)
        (closedBall y (δ / 2) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := fun y hy => by
    have hy' : dist y x₀ ≤ s := mem_closedBall.1 hy.1
    have hyν : c₀ ≤ ⟪y, ν⟫_ℝ := mem_ofPred.1 hy.2
    have hCB : closedBall y δ ⊆ ball x₀ R := fun w hw => by
      rw [mem_ball]
      rw [mem_closedBall] at hw
      linarith [dist_triangle w y x₀]
    have hBR : ball y δ ⊆ ball x₀ R := ball_subset_closedBall.trans hCB
    have hB : ball y δ ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ T := fun w hw => by
      refine ⟨?_, hw.2⟩
      rw [mem_closedBall]
      have := mem_ball.1 hw.1
      linarith [dist_triangle w y x₀]
    have hBs : ∀ w ∈ ball y δ, dist w x₀ ≤ s + δ := fun w hw => by
      rw [mem_ball] at hw
      linarith [dist_triangle w y x₀]
    have hyS : y ∈ ball x₀ R ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} :=
      ⟨hCB (mem_closedBall_self δ.coe_nonneg), hyν⟩
    have hlt : ∀ w ∈ ball y δ ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, w ∈ ball x₀ R ∩ {x | c₀ < ⟪x, ν⟫_ℝ} :=
      fun w hw => ⟨hBR hw.1, hw.2⟩
    exact hC₁ hν hyν hδ0 hscale' hMbs' hKbs' hMcs' hKcs' (hA.lower_bound hyS)
      (hA.toQuadraticForm'_le hyS) (fun i j => (hKa i j).mono (inter_subset_inter_left _ hCB))
      (fun w hw i j => hA.abs_apply_le ⟨hBR hw.1, mem_ofPred.2 (mem_ofPred.1 hw.2).le⟩ i j)
      (hKb.mono hlt) (fun w hw => hMb w (hlt w hw)) (hKc.mono hlt) (fun w hw => hMc w (hlt w hw))
      hU ((inter_subset_inter_left _ hBR).trans hBU) hu (fun w hw hwν => hu0 w (hBR hw) hwν)
      (fun w hw => hMu w ⟨hBR hw.1, hw.2⟩)
      (fun w hw => hN₁ ▸ (hint w hw.2 (hBs w hw.1)).1)
      (fun w hw => hN₂ ▸ (hint w hw.2 (hBs w hw.1)).2) (hH.mono hB) (hK.mono hlt)
  -- Covering `closedBall x₀ s ∩ closure H` by the sets `closedBall y (δ / 2) ∩ closure H`.
  refine (nnHolderNorm_domRestrict_le_of_schauder_covering (p₁ := 5) (p₂ := 11) (p₃ := 5) hα1.le
    hδ hst hκ (by linarith) (by norm_num) (by norm_num) (by norm_num)
    ((le_of_eq (by ring)).trans hκα) hN₁ hN₂
    (fun y hy => (hloc y hy).mono (inter_subset_inter_right _ inter_subset_right))
    (fun z hz => hN₂ ▸ (hint z hz.2 (by linarith [mem_closedBall.1 hz.1])).2)).trans_eq ?_
  ring

/-- *The Schauder estimate at a flat boundary in scaled form, with lower-order terms.* Let
$`0 < \alpha < 1`, and let $`\lambda`, $`\Lambda` and {lean}`M` be given. Then there is a constant
$`C \ge 0`, depending only on {lean}`n`, {lean}`α`, $`\lambda`, $`\Lambda` and {lean}`M`, with the
following property. Let $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, let $`x_0` be
a point and $`r` a radius, and put $`S_{2r} = B(x_0, 2r) \cap \operatorname{closure}(H)` and
$`S_{2r}^0 = B(x_0, 2r) \cap H`. Let $`a` be a matrix-valued coefficient which is uniformly elliptic
and bounded with constants $`0 < \lambda \le \Lambda` on $`S_{2r}` and {lean}`α`-Hölder there
entrywise with constant $`[a]_{\alpha}`, let $`b` be a vector field and $`c` a function,
{lean}`α`-Hölder on $`S_{2r}^0` with constants $`[b]_{\alpha}`, $`[c]_{\alpha}` and bounded there by
$`\|b\|`, $`\|c\|`, and suppose that the dimensionless quantities

$`r^{\alpha} [a]_{\alpha}`, $`r \|b\|`, $`r^{1+\alpha} [b]_{\alpha}`, $`r^2 \|c\|`,
$`r^{2+\alpha} [c]_{\alpha}`

are at most {lean}`M`. Put
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u`. Let $`u` be $`C^2` on an
open set containing $`S_{2r}`, vanishing on $`B(x_0, 2r) \cap \partial H`, with $`|u| \le M_u` on
$`S_{2r}` and with $`D^2u` {lean}`α`-Hölder on $`S_{2r}` (with any constant). If $`L u` is
{lean}`α`-Hölder on $`S_{2r}^0` with constant $`K`, then $`D^2u` is {lean}`α`-Hölder on
$`\operatorname{closedBall}(x_0, r) \cap \operatorname{closure}(H)` with constant
$`C (r^{-2-\alpha} M_u + K)`.

The constant is independent of $`r`, $`x_0`, the half-space and $`u`. The centre need not lie in
$`\operatorname{closure}(H)`, for $`r \le 0` the statement concerns at most one point, and no sign
condition on $`c` is needed (Gilbarg–Trudinger, Lemma 6.5, in scaled form). -/
theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
      {x₀ ν : E} {c₀ r : ℝ} {Ka Kb Mb Kc Mc Mu K V : ℝ≥0} {U : Set E} {u : E → ℝ}, ν ≠ 0 →
      UniformlyEllipticOn (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) a lam Lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      Ka * r ^ (α : ℝ) ≤ M →
      HolderOnWith Kb α b (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      Mb * r ≤ M → Kb * r ^ (1 + (α : ℝ)) ≤ M →
      HolderOnWith Kc α c (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      Mc * r ^ 2 ≤ M → Kc * r ^ (2 + (α : ℝ)) ≤ M →
      IsOpen U → ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ ball x₀ (2 * r), ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ Mu) →
      HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun _ hA => absurd hA.pos (not_lt.2 hlam)⟩
  obtain ⟨c₁, hc₁, C₁, hstep₀⟩ :=
    exists_nnHolderNorm_closedBall_inter_le_of_lt hα hα1 hlam Lam M (n := n)
  obtain ⟨C, hC, habs⟩ := exists_holderOnWith_of_schauder_covering_step (X := E)
    (Y := E [×2]→L[ℝ] ℝ) hα hc₁ M (A₀ := 8 * C₁ + 8) (B := 16 * C₁ + 20) (by positivity)
    (by positivity) C₁.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a b c x₀ ν c₀ r Ka Kb Mb Kc Mc Mu K V U u hν hA hKa hKaM hKb hMb hMbr hKbr hKc hMc hMcr
    hKcr hU hBU hu hu0 hMu hV hK
  -- For `r ≤ 0` the set `closedBall x₀ r ∩ closure H` has at most one point.
  rcases le_or_gt r 0 with hr | hr
  · exact ((subsingleton_closedBall x₀ hr).anti inter_subset_left).holderOnWith _ _ _
  exact habs hr (fun _ _ h => inter_subset_inter_left _ (closedBall_subset_closedBall h)) hKaM hMbr
    hKbr hMcr hKcr
    (fun s hs => ⟨V, hV.mono (inter_subset_inter_left _ (closedBall_subset_ball hs))⟩)
    (fun {_} hκ hκ4 hκα {_ _ _} hst ht hscale hMbs hKbs hMcs hKcs hH => hstep₀ hκ hκ4 hκα hν hA
      hKa hKb hMb hKc hMc hU hBU hu hu0 hMu hK hst ht hscale hMbs hKbs hMcs hKcs hH)

/-! ### Normalizing the ellipticity constant

Dividing the coefficients $`a`, $`b`, $`c` of $`L` by $`\lambda > 0` divides $`L u` by $`\lambda`
and turns the ellipticity constants $`\lambda`, $`\Lambda` into $`1`, $`\Lambda / \lambda`, without
changing $`u` or the boundary condition. The scaled boundary estimate therefore holds with a
constant depending on $`\lambda` and $`\Lambda` only through the ratio $`\Lambda / \lambda`, once
the Hölder constant of $`L u` and the dimensionless coefficient quantities are measured relative to
$`\lambda`. -/

/-- *The Schauder estimate at a flat boundary in scaled form, normalized by the ellipticity
constant.* Let $`0 < \alpha < 1`. For every bound {lean}`ratio` of the ellipticity ratio
$`\Lambda / \lambda` and every bound {lean}`M` there is a constant $`C`, depending only on
{lean}`n`, {lean}`α`, {lean}`ratio` and {lean}`M`, with the following property. Let
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, let $`x_0` be a point and $`r` a
radius, and put $`S_{2r} = B(x_0, 2r) \cap \operatorname{closure}(H)` and
$`S_{2r}^0 = B(x_0, 2r) \cap H`. Let $`a` be uniformly elliptic and bounded with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` on $`S_{2r}` and {lean}`α`-Hölder
there entrywise with constant $`[a]_{\alpha}`; let $`b` be a vector field and $`c` a function,
{lean}`α`-Hölder on $`S_{2r}^0` with constants $`[b]_{\alpha}`, $`[c]_{\alpha}` and bounded there by
$`\|b\|`, $`\|c\|`, and suppose that the dimensionless quantities

$`r^{\alpha} [a]_{\alpha}`, $`r \|b\|`, $`r^{1+\alpha} [b]_{\alpha}`, $`r^2 \|c\|`,
$`r^{2+\alpha} [c]_{\alpha}`

are at most $`M \lambda`. Put
$`L u = \sum_{ij} a_{ij} \partial_i \partial_j u + b \cdot \nabla u + c u`. Let $`u` be $`C^2` on an
open set containing $`S_{2r}`, vanishing on $`B(x_0, 2r) \cap \partial H`, with $`|u| \le M_u` on
$`S_{2r}` and with $`D^2u` {lean}`α`-Hölder on $`S_{2r}` (with any constant). If $`L u` is
{lean}`α`-Hölder on $`S_{2r}^0` with constant $`K`, then $`D^2u` is {lean}`α`-Hölder on
$`\operatorname{closedBall}(x_0, r) \cap \operatorname{closure}(H)` with constant
$`C (r^{-2-\alpha} M_u + K / \lambda)`.

Compare
{name}`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace`,
whose constant depends on $`\lambda`, $`\Lambda` and {lean}`M` separately. -/
theorem
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace_of_le_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (ratio : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E} {c : E → ℝ}
      {x₀ ν : E} {c₀ r lam Lam : ℝ} {Ka Kb Mb Kc Mc Mu K V : ℝ≥0} {U : Set E} {u : E → ℝ},
      ν ≠ 0 →
      UniformlyEllipticOn (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) a lam Lam →
      Lam ≤ ratio * lam →
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ})) →
      Ka * r ^ (α : ℝ) ≤ M * lam →
      HolderOnWith Kb α b (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, ‖b x‖ ≤ Mb) →
      Mb * r ≤ M * lam → Kb * r ^ (1 + (α : ℝ)) ≤ M * lam →
      HolderOnWith Kc α c (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}, |c x| ≤ Mc) →
      Mc * r ^ 2 ≤ M * lam → Kc * r ^ (2 + (α : ℝ)) ≤ M * lam →
      IsOpen U → ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ} ⊆ U → ContDiffOn ℝ 2 u U →
      (∀ x ∈ ball x₀ (2 * r), ⟪x, ν⟫_ℝ = c₀ → u x = 0) →
      (∀ x ∈ ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}, |u x| ≤ Mu) →
      HolderOnWith V α (iteratedFDeriv ℝ 2 u) (ball x₀ (2 * r) ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) →
      HolderOnWith K α (fun x => ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          c x * u x) (ball x₀ (2 * r) ∩ {x | c₀ < ⟪x, ν⟫_ℝ}) →
      HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K / lam)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x₀ r ∩ {x | c₀ ≤ ⟪x, ν⟫_ℝ}) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_add_fderiv_add_mul_of_halfSpace
      (n := n) hα hα1 1 ratio M
  refine ⟨C, hC, ?_⟩
  intro a b c x₀ ν c₀ r lam Lam Ka Kb Mb Kc Mc Mu K V U u hν hA hratio hKa hKaM hKb hMb
    hMbr hKbr hKc hMc hMcr hKcr hU hBU hu hu0 hMu hV hK
  have hlam := hA.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  have hK' := hK.smul lam⁻¹
  rw [← sum_smul_fderiv_fderiv_add_fderiv_add_mul_smul_coefficients] at hK'
  have h := hmain hν (hA.inv_smul_of_le_mul hratio) (fun i j => (hKa i j).smul lam⁻¹)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKaM) (hKb.smul lam⁻¹)
    (fun x hx => by
      simp only [Pi.smul_apply, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_comm ‖lam⁻¹‖]
      gcongr
      exact hMb x hx)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hMbr) (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKbr)
    (hKc.smul lam⁻¹)
    (fun x hx => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
        mul_comm |lam⁻¹|]
      gcongr
      exact hMc x hx)
    (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hMcr) (coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKcr)
    hU hBU hu hu0 hMu hV hK'
  simpa only [NNReal.coe_mul, coe_nnNorm, hnorm, div_eq_mul_inv] using h

end TauCeti.PDE
