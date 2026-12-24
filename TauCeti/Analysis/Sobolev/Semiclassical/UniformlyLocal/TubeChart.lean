/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.TubeChart
public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Mixed
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of tube chart in the uniformly local mixed semiclassical Sobolev norms

Let $`E` be a finite-dimensional real inner product space, $`V` a subspace of $`E`, the normal
directions of a tube, and $`h > 0` a length scale, with normal dilation
$`N_t = \operatorname{normalDilation}(V, t)` ({name}`Submodule.normalDilation`). The uniformly local
mixed norm

$`\|f\|_{j,h,V,\eta} = \sup_x \|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V}`

({name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`) measures $`f` on every box of normal
size comparable to $`h` and horizontal size comparable to one. This file proves that it is stable
under changes of tube chart, with constants independent of $`h` and of the centre, under the
hypotheses of the non-local estimate
{name}`Submodule.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le` of
{module}`TauCeti.Analysis.Sobolev.Semiclassical.TubeChart`, together with a Lipschitz bound for the
chart in the rescaled normal coordinate.

Let $`\Phi'`, the chart $`\Phi` read in the rescaled normal coordinate
($`\Phi(N_h(w)) = N_h(\Phi'(w))` on an open set $`U`), be a change of variables of order $`j` on
$`U` with constants $`L` and $`c` ($`\operatorname{IsChangeOfVariables}(j, U, \top, \Phi', L, c)`
({name}`TauCeti.Wkp.IsChangeOfVariables`)), and $`K`-Lipschitz on $`U`. Let $`\eta` be a cutoff of
class $`C^j` supported in the closed ball of radius $`R`, with derivatives through order $`j`
bounded by $`B`, and let $`\chi` be a compactly supported cutoff of class $`C^j` equal to $`1` on
the closed ball of radius $`2 K R`. If $`f \circ \Phi` is supported in $`N_h '' U` and the
$`\chi`-localizations of $`f` are bounded above, then so are the $`\eta`-localizations of
$`f \circ \Phi`, and

$`\|f \circ \Phi\|_{j,h,V,\eta} \le (j + 1)^2 8^j B ((j + 1) K' 2^j) \|f\|_{j,h,V,\chi}`,

with {forward_lean}`K' = TauCeti.Wkp.compLBound 2 j L c`
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset`).

The larger cutoff $`\chi` on the right is needed: a chart distorts the boxes, so the box about $`x`
is carried into a box about $`\Phi x` of a size controlled by $`K`. For real-valued fields with
$`2j > \dim E`, the equivalence of cutoffs
{name}`Submodule.exists_uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul` returns to any other
nonzero compactly supported cutoff of class $`C^j`.

When the hypotheses hold on all of $`E`, no support condition is needed
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le`), and with a controlled
right inverse the uniformly local mixed norms of $`f` and $`f \circ \Phi` are equivalent
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_comp`). A fibrewise linear
tube chart $`x \mapsto \varphi(P_{V^\perp}(x)) + A(P_{V^\perp}(x))(P_V(x))` commutes with the normal
dilations and is its own chart in the rescaled coordinate
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear`).

## Main results

* {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset`: the
  change of tube chart for fields supported in the dilated image of the chart domain.
* {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear`: the
  change of a fibrewise linear tube chart.
* {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le`: the change of tube chart
  for a chart controlled in the rescaled coordinate on all of $`E`.
* {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_comp`:
  the equivalence under a change of tube chart with a controlled right inverse.

## Implementation notes

Fix a centre $`x`. If the localization of $`f \circ \Phi` about $`x` vanishes there is nothing to
prove. Otherwise pick $`y_0` where it does not vanish, and localize $`f` with $`\chi` about
$`\Phi y_0`. On the box about $`x`, wherever $`f \circ \Phi` does not vanish, the rescaled distance
from $`\Phi y` to $`\Phi y_0` is $`\|\Phi' w - \Phi' w_0\| \le K \|w - w_0\| \le 2 K R`, with
$`w = N_{h^{-1}} y` and $`w_0 = N_{h^{-1}} y_0` in $`U`, so the $`\chi`-localization of $`f` about
$`\Phi y_0` agrees with $`f` at $`\Phi y`. Hence the localization of $`f \circ \Phi` about $`x` is
the profile $`\eta (N_{h^{-1}} (\cdot - x))` times the pullback along $`\Phi` of the
$`\chi`-localization of $`f` about $`\Phi y_0`. The profile has the mixed semiclassical bounds
$`h^{n - a} \|\partial^{a, n - a} (\eta(N_{h^{-1}}(\cdot - x)))\| \le B`
({name}`Submodule.pow_mul_norm_mixedIteratedFDeriv_comp_normalDilation_inv_sub_le`), so it is a
multiplier with constant $`(j + 1)^2 8^j B`
({name}`Submodule.mixedSemiclassicalSobolevNorm_smul_le_of_le_left`); the non-local change of tube
chart bounds the pullback by $`(j + 1) K' 2^j` times the $`\chi`-localization, which is at most
$`\|f\|_{j,h,V,\chi}`.

## References

* T. Kato, _The Cauchy problem for quasi-linear symmetric hyperbolic systems_, Arch. Rational
  Mech. Anal. 58 (1975), 181–205 (uniformly local Sobolev spaces).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

open MeasureTheory Module Function TopologicalSpace Set Metric
open scoped NNReal

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Submodule ℝ E)
  [V.HasOrthogonalProjection] {j : ℕ} {h L c R B : ℝ} {K : ℝ≥0} {η χ : E → ℝ} {f : E → F}
  {Φ Φ' : E → E} {U : Opens E}

/-- *The localizations agree with those of a pulled-back localization.* If the localization of
$`f \circ \Phi` about {lean}`x` does not vanish at {lean}`y₀`, then on the box about {lean}`x` the
function $`f \circ \Phi` agrees with the pullback along {lean}`Φ` of the {lean}`χ`-localization of
{lean}`f` about {lean}`Φ y₀`: wherever $`f \circ \Phi` does not vanish there, the rescaled distance
from $`\Phi y` to {lean}`Φ y₀` is at most $`2 K R`. -/
private theorem localization_comp_eq_localization_comp_localization
    (hηR : support η ⊆ closedBall 0 R) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R))) (hh : 0 < h)
    (hK : LipschitzOnWith K Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) {x y₀ : E}
    (hy₀ : η (V.normalDilation h⁻¹ (y₀ - x)) • (f ∘ Φ) y₀ ≠ 0) :
    (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) =
      fun y ↦ η (V.normalDilation h⁻¹ (y - x)) •
        ((fun z ↦ χ (V.normalDilation h⁻¹ (z - Φ y₀)) • f z) ∘ Φ) y := by
  -- Where `f ∘ Φ` does not vanish, the point lies in the dilated chart domain.
  have hmem (y : E) (hy : (f ∘ Φ) y ≠ 0) : V.normalDilation h⁻¹ y ∈ U ∧
      Φ y = V.normalDilation h (Φ' (V.normalDilation h⁻¹ y)) := by
    obtain ⟨w, hw, rfl⟩ := hsupp (subset_tsupport _ hy)
    rw [V.normalDilation_inv_normalDilation hh.ne']
    exact ⟨hw, hconj w hw⟩
  obtain ⟨hw₀, hΦy₀⟩ := hmem y₀ (right_ne_zero_of_smul hy₀)
  have hR₀ := mem_closedBall_zero_iff.1 (hηR (left_ne_zero_of_smul hy₀))
  funext y
  by_cases hy : η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y = 0
  · rcases smul_eq_zero.1 hy with hy | hy
    · simp only [hy, zero_smul]
    · simp only [comp_apply] at hy
      simp only [comp_apply, hy, smul_zero]
  obtain ⟨hw, hΦy⟩ := hmem y (right_ne_zero_of_smul hy)
  have hR := mem_closedBall_zero_iff.1 (hηR (left_ne_zero_of_smul hy))
  have hd : V.normalDilation h⁻¹ (Φ y - Φ y₀) =
      Φ' (V.normalDilation h⁻¹ y) - Φ' (V.normalDilation h⁻¹ y₀) := by
    rw [hΦy, hΦy₀, ← map_sub, V.normalDilation_inv_normalDilation hh.ne']
  have hsplit : V.normalDilation h⁻¹ y - V.normalDilation h⁻¹ y₀ =
      V.normalDilation h⁻¹ (y - x) - V.normalDilation h⁻¹ (y₀ - x) := by
    simp only [map_sub]
    abel
  have hχy : χ (V.normalDilation h⁻¹ (Φ y - Φ y₀)) = 1 := by
    refine hχ1 (mem_closedBall_zero_iff.2 ?_)
    rw [hd]
    calc ‖Φ' (V.normalDilation h⁻¹ y) - Φ' (V.normalDilation h⁻¹ y₀)‖
        ≤ K * ‖V.normalDilation h⁻¹ y - V.normalDilation h⁻¹ y₀‖ := hK.norm_sub_le hw hw₀
      _ ≤ K * (2 * R) := by
        gcongr
        rw [hsplit]
        linarith [norm_sub_le (V.normalDilation h⁻¹ (y - x)) (V.normalDilation h⁻¹ (y₀ - x))]
      _ = 2 * K * R := by ring
  simp only [comp_apply, hχy, one_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The localization of $`f \circ \Phi` about each centre is bounded by the uniformly local mixed
norm of {lean}`f` with the larger cutoff {lean}`χ`. -/
private theorem mixedSemiclassicalSobolevNorm_localization_comp_le (hη : ContDiff ℝ j η)
    (hηR : support η ⊆ closedBall 0 R) (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c)
    (hK : LipschitzOnWith K Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y))
    (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ≤
      (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
        V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f := by
  have hprof := V.pow_mul_norm_mixedIteratedFDeriv_comp_normalDilation_inv_sub_le hh hηB x
  have hB0 : 0 ≤ (j + 1) ^ 2 * 8 ^ j * B :=
    mul_nonneg (by positivity) (V.nonneg_of_forall_pow_mul_norm_mixedIteratedFDeriv_le hprof)
  have hK0 : 0 ≤ (j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j :=
    mul_nonneg (mul_nonneg (by positivity) (TauCeti.Wkp.compLBound_nonneg 2 j L hΦ'.pos))
      (by positivity)
  by_cases hz : ∀ y, η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y = 0
  · rw [show (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) = 0 from funext hz,
      mixedSemiclassicalSobolevNorm_zero]
    exact mul_nonneg (mul_nonneg hB0 hK0)
      (V.uniformlyLocalMixedSemiclassicalSobolevNorm_nonneg j hh.le χ f)
  push Not at hz
  obtain ⟨y₀, hy₀⟩ := hz
  -- Replace `f ∘ Φ` by the pullback of the `χ`-localization `g` of `f` about `Φ y₀`.
  rw [V.localization_comp_eq_localization_comp_localization hηR hχ1 hh hK hconj hsupp hy₀]
  set g : E → F := fun z ↦ χ (V.normalDilation h⁻¹ (z - Φ y₀)) • f z
  obtain ⟨hg, hgm⟩ := V.contDiff_and_memLp_localization hχ hχc hf hh.ne' (Φ y₀)
  have hgsupp : tsupport (g ∘ Φ) ⊆ V.normalDilation h '' U :=
    (tsupport_smul_subset_right (fun y ↦ χ (V.normalDilation h⁻¹ (Φ y - Φ y₀))) (f ∘ Φ)).trans
      hsupp
  obtain ⟨hgΦm, hgΦ⟩ :=
    V.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le hg hgm hh hΦ'
      hconj hgsupp
  have hgΦc :=
    V.contDiff_comp_of_tsupport_subset_normalDilation_image hg hh.ne' hΦ'.contDiffOn hconj hgsupp
  have hηx : ContDiff ℝ j fun y ↦ η (V.normalDilation h⁻¹ (y - x)) :=
    hη.comp ((V.normalDilation h⁻¹).contDiff.comp (contDiff_id.sub contDiff_const))
  -- The profile is a multiplier, and the chart changes the norm of `g` by a bounded factor.
  calc V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (g ∘ Φ) y)
      ≤ (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j h (g ∘ Φ) :=
        (V.mixedSemiclassicalSobolevNorm_smul_le_of_le_left (𝕜 := ℝ) hηx hgΦc hgΦm hh hprof).2
    _ ≤ (j + 1) ^ 2 * 8 ^ j * B *
        ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f) := by
        refine mul_le_mul_of_nonneg_left (hgΦ.trans (mul_le_mul_of_nonneg_left ?_ hK0)) hB0
        exact V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hb
          (Φ y₀)
    _ = _ := by ring

/-- *Change of tube chart in the uniformly local mixed norm, for fields supported in the chart
domain.* Let $`h > 0` and $`N_h = \operatorname{normalDilation}(V, h)`. Let {lean}`Φ'`, the chart
{lean}`Φ` read in the rescaled normal coordinate ($`\Phi(N_h(w)) = N_h(\Phi'(w))` for $`w \in U`),
be a change of variables of order {lean}`j` on the open set {lean}`U`, with derivatives of orders
$`1` through {lean}`j` bounded by {lean}`L` and Jacobian determinant at least $`c > 0`, and
{lean}`K`-Lipschitz on {lean}`U`. Let {lean}`η` be a cutoff of class $`C^j` supported in the closed
ball of radius {lean}`R` with derivatives through order {lean}`j` bounded by {lean}`B`, and
{lean}`χ` a compactly supported cutoff of class $`C^j` equal to $`1` on the closed ball of radius
$`2 K R`. For {lean}`f` of class $`C^j` whose {lean}`χ`-localizations are bounded above, with
$`f \circ \Phi` supported in $`N_h '' U`, the {lean}`η`-localizations of $`f \circ \Phi` are bounded
above and

$`\|f \circ \Phi\|_{j,h,V,\eta} \le (j + 1)^2 8^j B ((j + 1) K' 2^j) \|f\|_{j,h,V,\chi}`

with {forward_lean}`K' = TauCeti.Wkp.compLBound 2 j L c`, a constant independent of {lean}`h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset
    (hη : ContDiff ℝ j η) (hηR : support η ⊆ closedBall 0 R)
    (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c)
    (hK : LipschitzOnWith K Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦
          η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f ∘ Φ) ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f := by
  have hle := V.mixedSemiclassicalSobolevNorm_localization_comp_le hη hηR hηB hχ hχc hχ1 hf hh hΦ'
    hK hconj hsupp hb
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

/-- *Change of a fibrewise linear tube chart in the uniformly local mixed norm.* Let {lean}`φ` take
values in {lean}`Vᗮ`, let each $`A(p)` be a linear map preserving {lean}`V`, and let
$`\Phi(x) = \varphi(P_{V^\perp}(x)) + A(P_{V^\perp}(x))(P_V(x))`. Such a chart commutes with the
normal dilations, so it is its own chart in the rescaled normal coordinate. If {lean}`Φ` is a change
of variables of order {lean}`j` on the open set {lean}`U` with constants {lean}`L` and {lean}`c`,
and {lean}`K`-Lipschitz on {lean}`U`, then for cutoffs {lean}`η` and {lean}`χ` as in
{name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset`, $`h > 0`
and {lean}`f` of class $`C^j` whose {lean}`χ`-localizations are bounded above, with $`f \circ \Phi`
supported in $`N_h '' U`,

$`\|f \circ \Phi\|_{j,h,V,\eta} \le (j + 1)^2 8^j B ((j + 1) K' 2^j) \|f\|_{j,h,V,\chi}`

with {forward_lean}`K' = TauCeti.Wkp.compLBound 2 j L c`. For {lean}`U` the tube $`\|P_V x\| < R'`,
the constant does not depend on {lean}`h`, while the fields are supported in the thin tube
$`\|P_V x\| < R' h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear {φ : E → E}
    {A : E → E →L[ℝ] E} (hφ : ∀ p, φ p ∈ Vᗮ) (hA : ∀ p, ∀ q ∈ V, A p q ∈ V)
    (hΦ : ∀ x, Φ x = φ (Vᗮ.starProjection x) + A (Vᗮ.starProjection x) (V.starProjection x))
    (hη : ContDiff ℝ j η) (hηR : support η ⊆ closedBall 0 R)
    (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦU : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ L c)
    (hK : LipschitzOnWith K Φ U) (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦
          η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f ∘ Φ) ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f :=
  V.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset hη hηR hηB hχ hχc hχ1
    hf hh hΦU hK (fun x _ ↦ by rw [hΦ, hΦ, V.normalDilation_add_apply_starProjection hφ hA])
    hsupp hb

/-- *Change of tube chart in the uniformly local mixed norm.* Let $`h > 0` and
$`N_h = \operatorname{normalDilation}(V, h)`, and let {lean}`Φ'`, the chart {lean}`Φ` read in the
rescaled normal coordinate ($`\Phi \circ N_h = N_h \circ \Phi'`), be a {lean}`K`-Lipschitz change of
variables of order {lean}`j` of the whole space, with derivatives of orders $`1` through {lean}`j`
bounded by {lean}`L` and Jacobian determinant at least $`c > 0`. For cutoffs {lean}`η` and {lean}`χ`
as in {name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset` and
{lean}`f` of class $`C^j` whose {lean}`χ`-localizations are bounded above, the
{lean}`η`-localizations of $`f \circ \Phi` are bounded above and
$`\|f \circ \Phi\|_{j,h,V,\eta} \le (j + 1)^2 8^j B ((j + 1) K' 2^j) \|f\|_{j,h,V,\chi}` with
{forward_lean}`K' = TauCeti.Wkp.compLBound 2 j L c`, uniformly in {lean}`h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le (hη : ContDiff ℝ j η)
    (hηR : support η ⊆ closedBall 0 R) (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hf : ContDiff ℝ j f) (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Φ' L c)
    (hK : LipschitzWith K Φ')
    (hconj : ∀ x, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦
          η (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f ∘ Φ) ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f :=
  V.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset hη hηR hηB hχ hχc hχ1
    hf hh hΦ' hK.lipschitzOnWith (fun x _ ↦ hconj x)
    ((subset_univ _).trans (V.normalDilation_image_univ hh.ne').superset) hb

/-- *Equivalence of the uniformly local mixed norms under a change of tube chart.* Let {lean}`Ψ` be
a right inverse of a map {lean}`Φ` ({lean}`∀ y, Φ (Ψ y) = y`), read in the rescaled normal
coordinate ($`\Psi \circ N_h = N_h \circ \Psi'`) as a {lean}`K`-Lipschitz change of variables
{lean}`Ψ'` of the whole space with constants {lean}`L` and {lean}`c`. For cutoffs {lean}`η` and
{lean}`χ` as in
{name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le_of_tsupport_subset` and
{lean}`f` such that $`f \circ \Phi` is of class $`C^j` with {lean}`χ`-localizations bounded above,
the {lean}`η`-localizations of {lean}`f` are bounded above and
$`\|f\|_{j,h,V,\eta} \le (j + 1)^2 8^j B ((j + 1) K' 2^j) \|f \circ \Phi\|_{j,h,V,\chi}` with
{forward_lean}`K' = TauCeti.Wkp.compLBound 2 j L c`. Together with
{name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le`, the uniformly local mixed
norms of {lean}`f` and $`f \circ \Phi` are equivalent up to a change of cutoff, with constants
independent of {lean}`h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_comp
    {Ψ Ψ' : E → E} (hη : ContDiff ℝ j η) (hηR : support η ⊆ closedBall 0 R)
    (hηB : ∀ n ≤ j, ∀ y, ‖iteratedFDeriv ℝ n η y‖ ≤ B)
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) (hχ1 : EqOn χ 1 (closedBall 0 (2 * K * R)))
    (hfΦ : ContDiff ℝ j (f ∘ Φ)) (hh : 0 < h)
    (hΨ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Ψ' L c) (hK : LipschitzWith K Ψ')
    (hconj' : ∀ x, Ψ (V.normalDilation h x) = V.normalDilation h (Ψ' x))
    (hΦΨ : RightInverse Ψ Φ)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • (f ∘ Φ) y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f ≤
        (j + 1) ^ 2 * 8 ^ j * B * ((j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j) *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ (f ∘ Φ) := by
  have hfΦΨ : (f ∘ Φ) ∘ Ψ = f := funext fun y ↦ congrArg f (hΦΨ y)
  have hle := V.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_le hη hηR hηB hχ hχc hχ1 hfΦ hh
    hΨ' hK hconj' hb
  rwa [hfΦΨ] at hle

end Submodule
