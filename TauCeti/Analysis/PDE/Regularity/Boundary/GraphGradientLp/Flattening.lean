/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Direction
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp.Coefficients
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Shear
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Flattening weak solutions and $`L^p` gradient bounds by a graph shear

Let $`\nu` be a unit vector of $`\mathbb{R}^{n+1}` and let
$`\gamma : \mathbb{R}^{n+1} \to \mathbb{R}` be differentiable, invariant under translation along
$`\nu`, with $`\|D\gamma\| \le K`. The flattening shear $`\Phi =` {name}`TauCeti.shearAlong`
$`\gamma\ \nu`, $`\Phi y = y + \gamma y \nu`, preserves volume
({name}`TauCeti.measurePreserving_shearAlong`), has inverse the shear $`\Psi` by $`-\gamma`, and
maps the half-space $`H = \{0 < \langle y, \nu \rangle\}` onto the epigraph
$`\Omega = \{x \mid \gamma(x) < \langle x, \nu \rangle\}`. Precomposition with $`\Phi` carries a
weak solution $`u` of $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in $`\Omega` (or
in a local ball intersection $`\Omega \cap B(x_0, \rho)`) to a weak solution $`v = u \circ \Phi` of
$`-\partial_i(a'^{ij} \partial_j v) = -\operatorname{div} G'` on the flattened domain, with
$`a' = \operatorname{pullbackPrincipal}(\Phi, a)` and $`G' = \operatorname{pullbackDrift}(\Phi, G)`,
preserving zero boundary values and controlling $`L^p` norms of $`\nabla u`, $`\nabla v`, $`G` and
$`G'` up to factors $`1 + K`.

This file collects the Sobolev and weak-solution transfer lemmas shared by the curved-boundary
$`W^{1,p}` estimates for continuous and VMO coefficients:

* {forward}`TauCeti.PDE.eLpNorm_gradient_le_of_shearAlong`: transfers a flat half-space a priori
  $`W^{1,p}` estimate to the region above a differentiable graph.
* {forward}`TauCeti.PDE.exists_w1p0_value_ae_eq_mul_of_shearAlong`: preserves local zero boundary
  values on a ball around a graph point under flattening.
* {forward}`TauCeti.PDE.eLpNorm_gradient_inter_ball_le_of_shearAlong`: carries $`L^q` gradient norms
  back through the shear on local ball intersections.
* {forward}`TauCeti.PDE.exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong`: constructs the
  flattened local weak solution $`v \in H^1(U')` together with measurability of $`a'` and
  $`L^p`/$`L^2` bounds for $`G'` and $`\nabla v`.
* {forward}`TauCeti.PDE.Internal.one_add_mul_two_mul_div_eq_and_min_div_sq_mul_le` and
  {forward}`TauCeti.PDE.Internal.le_mul_add_mul_of_le_ball_div`: radii and volume-factor arithmetic
  for carrying local flat-boundary bounds back through the shear.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.2 (flattening the boundary).
* N. V. Krylov, _Lectures on Elliptic and Parabolic Equations in Sobolev Spaces_, Graduate Studies
  in Mathematics 96, American Mathematical Society, 2008.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Whole-graph flattening transfer -/

section Shear

variable {γ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}

/-- *The flattened function.* For the shear $`\Phi = \operatorname{shearAlong}(\gamma, \nu)` and
open sets {lean}`U` and $`U' = \Phi^{-1}(U)`, precomposition with $`\Phi` maps $`u \in H^1(U)` to
some $`v \in H^1(U')` with value $`u \circ \Phi` and gradient $`D\Phi^* (\nabla u \circ \Phi)`. It
lies in $`H^1_0(U')` when $`u \in H^1_0(U)`, and if {lean}`u` solves
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in {lean}`U`, then $`v` solves
$`-\partial_i(a'^{ij} \partial_j v) = -\operatorname{div} G'` weakly in {lean}`U'`, with the
transformed coefficient $`a'` and datum $`G'`. -/
private theorem exists_compL_shearAlong (hν : ‖ν‖ ≤ 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {U U' : Opens E}
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' U) (u : W1p volume U 2) :
    ∃ v : W1p volume U' 2,
      (∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y)) ∧
      (∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
        (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) ∧
      (u ∈ w1p0Submodule volume U 2 → v ∈ w1p0Submodule volume U' 2) ∧
      ∀ (a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (G : E → E),
        (∀ w : W1p0 volume U 2, energyFormH1 a 0 0 u (w : W1p volume U 2) =
          ∫ x in U, ⟪G x, W1p.gradient (w : W1p volume U 2) x⟫_ℝ) →
        ∀ w : W1p0 volume U' 2, energyFormH1 (pullbackPrincipal (shearAlong γ ν) a) 0 0 v
          (w : W1p volume U' 2) = ∫ y in U',
            ⟪pullbackDrift (shearAlong γ ν) G y, W1p.gradient (w : W1p volume U' 2) y⟫_ℝ := by
  have hΦd := differentiable_shearAlong (ν := ν) hγ
  have hmaps : MapsTo (shearAlong γ ν) U' U := fun y hy => by
    rw [hU'] at hy
    exact hy
  have hΨmaps : MapsTo (shearAlong (-γ) ν) U U' := fun x hx => by
    rw [hU', mem_preimage, shearAlong_shearAlong_neg hγν]
    exact hx
  have hinj : InjOn (shearAlong γ ν) U' := (injective_shearAlong hγν).injOn
  have hΦL (y : E) (_ : y ∈ (U' : Set E)) := norm_fderiv_shearAlong_le hν (hγ y) (hK y)
  have hdet (y : E) (_ : y ∈ (U' : Set E)) := (abs_det_fderiv_shearAlong hγ hγν y).ge
  refine ⟨W1p.compL (shearAlong γ ν) ENNReal.ofNat_ne_top hΦd.differentiableOn hinj hmaps hΦL
      one_pos hdet u,
    W1p.value_compL_ae _ _ _ hinj hmaps hΦL one_pos hdet u,
    W1p.gradient_compL_ae _ _ _ hinj hmaps hΦL one_pos hdet u,
    fun hu => W1p.compL_mem_w1p0Submodule_of_leftInvOn _ _ _ hinj hmaps hΦL one_pos hdet
      (differentiable_shearAlong hγ.neg).continuous.continuousOn hΨmaps
      (fun y _ => shearAlong_neg_shearAlong hγν y) hu, fun a G hu w => ?_⟩
  -- The weak equation of `u` in the form of the change of variables theorem, with `f = 0`.
  have hu' : ∀ w : W1p0 volume U 2,
      energyFormH1 a 0 0 u (w : W1p volume U 2) =
        ∫ y in U, (0 : E → ℝ) y * W1p.value (w : W1p volume U 2) y ∂volume +
          ∫ y in U, ⟪G y, W1p.gradient (w : W1p volume U 2) y⟫_ℝ ∂volume := fun w => by
    simpa using hu w
  simpa using energyFormH1_compL_eq_setIntegral_add_setIntegral_inner (mu := volume)
    hΦd.differentiableOn hinj hmaps hΦL one_pos hdet
    (differentiable_shearAlong hγ.neg).differentiableOn hΨmaps
    (fun y _ => norm_fderiv_shearAlong_neg_le hν (hγ y) (hK y)) one_pos
    (fun y _ => (abs_det_fderiv_shearAlong hγ.neg (neg_apply_add_smul_eq hγν) y).ge)
    (fun y _ => shearAlong_neg_shearAlong hγν y) (fun x _ => shearAlong_shearAlong_neg hγν x) hu' w

/-- *The flattened equation.* If $`u \in H^1(\mathbb{R}^{n+1})` solves
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega = \Phi(H)`, for the
shear $`\Phi = \operatorname{shearAlong}(\gamma, \nu)`, then a function {lean}`v` with value
$`u \circ \Phi` solves $`-\partial_i(a'^{ij} \partial_j v) = -\operatorname{div} G'` weakly in
{lean}`H`, with the transformed coefficient $`a'` and datum $`G'`. -/
private theorem energyFormH1_pullbackPrincipal_shearAlong_eq (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Opens E} (hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H)
    (hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : E → E} {u v : W1p volume (⊤ : Opens E) 2}
    (hv : ∀ᵐ y, W1p.value v y = W1p.value u (shearAlong γ ν y))
    (hu : ∀ w : W1p0 volume Ω 2,
      energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (w : W1p volume Ω 2) =
        ∫ x in Ω, ⟪G x, W1p.gradient (w : W1p volume Ω 2) x⟫_ℝ)
    (w : W1p0 volume H 2) :
    energyFormH1 (pullbackPrincipal (shearAlong γ ν) a) 0 0 (W1p.restrictL (le_top : H ≤ ⊤) v)
        (w : W1p volume H 2) =
      ∫ y in H, ⟪pullbackDrift (shearAlong γ ν) G y, W1p.gradient (w : W1p volume H 2) y⟫_ℝ := by
  obtain ⟨v', hv', -, -, hv'eq⟩ :=
    exists_compL_shearAlong hν hγ hγν hK hpre.symm (W1p.restrictL (le_top : Ω ≤ ⊤) u)
  -- On `H` the restriction of `v` is `u ∘ Φ`, the flattening of `u` on `Ω`.
  have hvw : W1p.restrictL (le_top : H ≤ ⊤) v = v' := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_restrictL_ae (le_top : H ≤ ⊤) v, ae_restrict_of_ae hv, hv',
      hmpH.quasiMeasurePreserving.ae (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) u)]
      with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  rw [hvw]
  exact hv'eq a G hu w

/-- *Divergence data under the shear.* For the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` carrying {lean}`H` onto {lean}`Ω`, the transformed
datum $`G' = D\Psi(\Phi \cdot) (G \circ \Phi)` lies in $`L^q(H)` when $`G \in L^q(\Omega)`, with
$`\|G'\|_{L^q(H)} \le (1 + K) \|G\|_{L^q(\Omega)}`. -/
private theorem memLp_pullbackDrift_shearAlong_and_eLpNorm_le (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Opens E} (hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H)
    (hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω))
    {G : E → E} {q : ℝ≥0∞} (hG : MemLp G q (volume.restrict Ω)) :
    MemLp (pullbackDrift (shearAlong γ ν) G) q (volume.restrict H) ∧
      eLpNorm (pullbackDrift (shearAlong γ ν) G) q (volume.restrict H) ≤
        ENNReal.ofReal (1 + K) * eLpNorm G q (volume.restrict Ω) := by
  have hmaps : MapsTo (shearAlong γ ν) H Ω := hpre ▸ mapsTo_preimage _ _
  have hG' := memLp_pullbackDrift (differentiable_shearAlong hγ).differentiableOn hmaps
    (fun y _ => norm_fderiv_shearAlong_le hν (hγ y) (hK y)) one_pos
    (fun y _ => (abs_det_fderiv_shearAlong hγ hγν y).ge)
    (differentiable_shearAlong hγ.neg).differentiableOn
    (fun y _ => norm_fderiv_shearAlong_neg_le hν (hγ y) (hK y))
    (fun y _ => shearAlong_neg_shearAlong hγν y) (fun x _ => shearAlong_shearAlong_neg hγν x) hG
  refine ⟨hG', ?_⟩
  rw [← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hmpH]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hG'.aestronglyMeasurable ?_ q
  -- `G'(y) = |det DΦ(y)| DΨ(Φ y) G(Φ y)` with `|det DΦ| = 1` and `‖DΨ‖ ≤ 1 + K`.
  filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with y hy
  rw [pullbackDrift_eq_of_invOn (differentiable_shearAlong hγ).differentiableOn hmaps
    (differentiable_shearAlong hγ.neg).differentiableOn
    (fun x _ => shearAlong_shearAlong_neg hγν x) (fun y _ => shearAlong_neg_shearAlong hγν y) G hy,
    abs_det_fderiv_shearAlong hγ hγν y, one_smul, Function.comp_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_shearAlong_neg_le hν (hγ _) (hK _)) _

/-- *Transfer through the flattening shear.* Let $`\Phi = \operatorname{shearAlong}(\gamma, \nu)`
carry $`H = \{0 < \langle y, \nu \rangle\}` onto $`\Omega = \{\gamma(x) < \langle x, \nu \rangle\}`,
and let {lean}`b` agree on $`\Phi^{-1}(s)` with the transformed coefficient $`a'`. If the flat
estimate $`\|\nabla v\|_{L^p} \le C \|G'\|_{L^p(H)}` holds for every $`v \in H^1(\mathbb{R}^{n+1})`
vanishing off {lean}`H` with $`\nabla v = 0` off $`\Phi^{-1}(s)`, $`\nabla v \in L^p`, and solving
$`-\partial_i(b^{ij} \partial_j v) = -\operatorname{div} G'` in {lean}`H`, then
$`\|\nabla u\|_{L^p} \le (1 + K)^2 C \|G\|_{L^p(\Omega)}` holds for every corresponding solution
{lean}`u` of $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in {lean}`Ω`, since
$`u \circ \Phi` is such a $`v`. -/
theorem eLpNorm_gradient_le_of_shearAlong (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω H : Opens E}
    (hΩ : ∀ x, x ∈ Ω ↔ γ x < ⟪x, ν⟫_ℝ) (hH : ∀ y, y ∈ H ↔ 0 < ⟪y, ν⟫_ℝ)
    {a b : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {s : Set E}
    (hb : EqOn b (pullbackPrincipal (shearAlong γ ν) a) (shearAlong γ ν ⁻¹' s)) {p : ℝ≥0∞}
    {C : ℝ≥0}
    (hflat : ∀ (v : W1p volume (⊤ : Opens E) 2) (G' : E → E),
      (∀ᵐ y, y ∉ H → W1p.value v y = 0) →
      (∀ᵐ y, y ∉ shearAlong γ ν ⁻¹' s → W1p.gradient v y = 0) →
      (∀ w : W1p0 volume H 2,
        energyFormH1 b 0 0 (W1p.restrictL (le_top : H ≤ ⊤) v) (w : W1p volume H 2) =
          ∫ y in H, ⟪G' y, W1p.gradient (w : W1p volume H 2) y⟫_ℝ) →
      MemLp (W1p.gradient v : E → E) p volume → MemLp G' p (volume.restrict H) →
      eLpNorm (W1p.gradient v : E → E) p volume ≤ C * eLpNorm G' p (volume.restrict H))
    {u : W1p volume (⊤ : Opens E) 2} {G : E → E} (hu0 : ∀ᵐ x, x ∉ Ω → W1p.value u x = 0)
    (hus : ∀ᵐ x, x ∉ s → W1p.gradient u x = 0)
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 a 0 0 (W1p.restrictL (le_top : Ω ≤ ⊤) u) (v : W1p volume Ω 2) =
        ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ)
    (hgp : MemLp (W1p.gradient u : E → E) p volume) (hGp : MemLp G p (volume.restrict Ω)) :
    eLpNorm (W1p.gradient u : E → E) p volume ≤
      ((1 + K) ^ 2 * C : ℝ≥0) * eLpNorm G p (volume.restrict Ω) := by
  have hΩ' : (Ω : Set E) = {x | γ x < ⟪x, ν⟫_ℝ} := Set.ext hΩ
  have hH' : (H : Set E) = {y | 0 < ⟪y, ν⟫_ℝ} := Set.ext hH
  have hpre : shearAlong γ ν ⁻¹' (Ω : Set E) = H := by
    rw [hΩ', hH']
    exact preimage_shearAlong_setOf_lt_inner hν hγν
  have hmp := measurePreserving_shearAlong (ν := ν) volume hγ.continuous.measurable hγν
  have hmpH : MeasurePreserving (shearAlong γ ν) (volume.restrict H) (volume.restrict Ω) := by
    rw [hΩ', hH']
    exact measurePreserving_shearAlong_restrict volume hν hγ.continuous.measurable hγν
  -- The flattened function `v = u ∘ Φ` and the hypotheses of the flat estimate for it.
  obtain ⟨v, hv_val, hv_grad, -, -⟩ :=
    exists_compL_shearAlong (U := ⊤) (U' := ⊤) hν.le hγ hγν hK (by simp) u
  simp only [Opens.coe_top, Measure.restrict_univ] at hv_val hv_grad
  have hv0 : ∀ᵐ y, y ∉ H → W1p.value v y = 0 := by
    filter_upwards [hv_val, hmp.quasiMeasurePreserving.ae hu0] with y h1 h2 hy
    exact h1.trans (h2 fun h => hy (by rw [← SetLike.mem_coe, ← hpre]; exact h))
  have hvs : ∀ᵐ y, y ∉ shearAlong γ ν ⁻¹' s → W1p.gradient v y = 0 := by
    filter_upwards [hv_grad, hmp.quasiMeasurePreserving.ae hus] with y h1 h2 hy
    rw [h1, h2 hy, map_zero]
  obtain ⟨hvp, hgv⟩ := memLp_and_eLpNorm_le_of_eq_adjoint_shearAlong hν.le hγ hγν hK hv_grad hgp
  obtain ⟨hG'p, hG'⟩ := memLp_pullbackDrift_shearAlong_and_eLpNorm_le hν.le hγ hγν hK hpre hmpH hGp
  -- `v` solves the flattened equation with `b`, which agrees with the transformed coefficient
  -- where `∇v` does not vanish.
  have hvb (w : W1p0 volume H 2) :
      energyFormH1 b 0 0 (W1p.restrictL (le_top : H ≤ ⊤) v) (w : W1p volume H 2) =
        ∫ y in H, ⟪pullbackDrift (shearAlong γ ν) G y, W1p.gradient (w : W1p volume H 2) y⟫_ℝ := by
    rw [← energyFormH1_pullbackPrincipal_shearAlong_eq hν.le hγ hγν hK hpre hmpH hv_val hu w]
    refine energyFormH1_eq_of_eqOn_of_ae_gradient_eq_zero (s := shearAlong γ ν ⁻¹' s) hb 0 0 ?_ _
    filter_upwards [W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) v,
      ae_restrict_of_ae (μ := volume) (s := (H : Set E)) hvs] with y h1 h2 hy
    rw [h1]
    exact h2 hy
  -- Back to `Ω`: the norms of `∇u` and `G` are those of `∇v` and `G'` up to factors `1 + K`.
  calc eLpNorm (W1p.gradient u : E → E) p volume ≤
        ENNReal.ofReal (1 + K) * eLpNorm (W1p.gradient v : E → E) p volume := hgv
    _ ≤ ENNReal.ofReal (1 + K) * (C * (ENNReal.ofReal (1 + K) * eLpNorm G p (volume.restrict Ω))) :=
        mul_le_mul_right ((hflat v _ hv0 hvs hvb hvp hG'p).trans (mul_le_mul_right hG' _)) _
    _ = ((1 + K) ^ 2 * C : ℝ≥0) * eLpNorm G p (volume.restrict Ω) := by
        rw [ENNReal.ofReal_add zero_le_one K.coe_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_coe_nnreal]
        push_cast
        ring

/-! ### Local boundary-ball flattening transfer -/

section Local

open Metric InnerProductSpace
open scoped Distributions Gradient

/-- *The flattened local solution.* Let $`U \subseteq \Omega` be open, $`U' = \Phi^{-1}(U)` for the
shear $`\Phi = \operatorname{shearAlong}(\gamma, \nu)`, and let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in {lean}`Ω`, tested against test
functions, with {lean}`a` bounded on {lean}`U` and $`G \in L^2(U)`. Then some $`v \in H^1(U')` has
value $`u \circ \Phi`, gradient $`D\Phi^* (\nabla u \circ \Phi)`, and solves
$`-\partial_i(a'^{ij} \partial_j v) = -\operatorname{div} G'` weakly in {lean}`U'` with the
transformed coefficient $`a'` and datum $`G'`. -/
private theorem exists_value_gradient_and_energyFormH1_eq_of_shearAlong (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U U' : Opens E} (hUΩ : U ≤ Ω)
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' U) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {M : ℝ} (hM : 0 ≤ M) (ha : AEStronglyMeasurable a (volume.restrict U))
    (hbd : ∀ x ∈ (U : Set E), ‖matrixBilinearForm (a x)‖ ≤ M) {u : W1p volume Ω 2} {G : E → E}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (hG : MemLp G 2 (volume.restrict U)) :
    ∃ v : W1p volume U' 2,
      (∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y)) ∧
      (∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
        (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) ∧
      ∀ φ : 𝓓(U', ℝ), energyFormH1 (pullbackPrincipal (shearAlong γ ν) a) 0 0 v
        (W1p.ofTestFunctionₗ volume U' 2 φ) =
          ∫ y in U', ⟪pullbackDrift (shearAlong γ ν) G y, ∇ (φ : E → ℝ) y⟫_ℝ := by
  have hmp : MeasurePreserving (shearAlong γ ν) (volume.restrict U') (volume.restrict U) :=
    hU' ▸ (measurePreserving_shearAlong volume hγ.continuous.measurable hγν).restrict_preimage
      U.isOpen.measurableSet
  -- The restriction of `u` to `U` solves the equation tested against `H¹₀(U)`.
  have hU : ∀ w : W1p0 volume U 2, energyFormH1 a 0 0 (W1p.restrictL hUΩ u) (w : W1p volume U 2) =
      ∫ y in U, ⟪G y, W1p.gradient (w : W1p volume U 2) y⟫_ℝ := fun w => by
    rw [forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner hUΩ
      (memLp_energyIntegrand_zero_zero_of_norm_le hM ha hbd) (G := G) (f := 0)
      (fun φ => by simp [hu φ]) (c := 0) (by simp only [sub_zero]; exact hG) MemLp.zero w]
    simp [inner_neg_left, integral_neg]
  obtain ⟨v, hv_val, hv_grad, -, hv_eq⟩ :=
    exists_compL_shearAlong hν hγ hγν hK hU' (W1p.restrictL hUΩ u)
  refine ⟨v, ?_, ?_, fun φ => ?_⟩
  · filter_upwards [hv_val, hmp.quasiMeasurePreserving.ae (W1p.value_restrictL_ae hUΩ u)]
      with y h1 h2
    rw [h1, h2]
  · filter_upwards [hv_grad, hmp.quasiMeasurePreserving.ae (W1p.gradient_restrictL_ae hUΩ u)]
      with y h1 h2
    rw [h1, h2]
  · have h := hv_eq a G hU
      ⟨W1p.ofTestFunctionₗ volume U' 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    simp only [W1p.gradient_ofTestFunctionₗ] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with y hy
    rw [hy]

/-- *Zero boundary values through the shear.* If $`\chi u \in H^1_0(\Omega)` for every smooth
{lean}`χ` compactly supported in $`B(x_0, \rho)`, and {lean}`v` has value $`u \circ \Phi` on
$`U' = \Phi^{-1}(\Omega \cap B(x_0, \rho))` for the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` (with $`\|\nu\| \le 1`), then
$`\chi v \in H^1_0(U')` for every smooth {lean}`χ` compactly supported in the ball of radius
{lean}`r` about $`\Psi x_0`, for the inverse shear $`\Psi = \operatorname{shearAlong}(-\gamma, \nu)`
and $`(1 + K) r \le \rho / 2`. -/
theorem exists_w1p0_value_ae_eq_mul_of_shearAlong (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ)) {u : W1p volume Ω 2}
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ ball x₀ ρ → ∃ w : W1p0 volume Ω 2,
        W1p.value (w : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x => χ x * W1p.value u x)
    {v : W1p volume U' 2}
    (hv : ∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y))
    {r : ℝ} (hr : (1 + K) * r ≤ ρ / 2) {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball (shearAlong (-γ) ν x₀) r) :
    ∃ w : W1p0 volume U' 2,
      W1p.value (w : W1p volume U' 2) =ᵐ[volume.restrict U'] fun y => χ y * W1p.value v y := by
  set U : Opens E := Ω ⊓ ⟨ball x₀ ρ, isOpen_ball⟩
  -- `ψ u ∈ H¹₀(Ω)` for a cutoff `ψ` equal to one on `closedBall x₀ (ρ / 2)`, and it restricts to
  -- an element of `H¹₀(U)`, since it vanishes off the compact `tsupport ψ ⊆ B(x₀, ρ)`.
  -- `«E»` names the lemma's type argument, since `E` is a local notation token in this file.
  obtain ⟨c, -, hcut⟩ := exists_forall_contDiff_cutoff_ball («E» := E)
  obtain ⟨ψ, hψ, hψc, -, hψ1, hψs, -⟩ := hcut x₀ (half_pos hρ).le (half_lt_self hρ)
  obtain ⟨w₁, hw₁⟩ := hu0 ψ hψ hψc hψs
  have hw₂ : W1p.restrictL (inf_le_left : U ≤ Ω) (w₁ : W1p volume Ω 2) ∈ w1p0Submodule volume U 2 :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact (V := ⟨ball x₀ ρ, isOpen_ball⟩) hψc hψs
      w₁.property (by
        filter_upwards [hw₁] with x hx hxK
        rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  -- Its composition with `Φ` lies in `H¹₀(U')`, and so does the product with `χ`.
  obtain ⟨w₃, hw₃, -, hw₃0, -⟩ := exists_compL_shearAlong hν hγ hγν hK hU'
    (W1p.restrictL (inf_le_left : U ≤ Ω) (w₁ : W1p volume Ω 2))
  obtain ⟨w, hw⟩ := W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hχ hχc (hw₃0 hw₂)
  refine ⟨w, ?_⟩
  -- On `tsupport χ`, `ψ ∘ Φ = 1`, so `χ (ψ u) ∘ Φ = χ (u ∘ Φ)`.
  have hmp : MeasurePreserving (shearAlong γ ν) (volume.restrict U') (volume.restrict U) :=
    hU' ▸ (measurePreserving_shearAlong volume hγ.continuous.measurable hγν).restrict_preimage
      U.isOpen.measurableSet
  filter_upwards [hw, hw₃,
    hmp.quasiMeasurePreserving.ae
      (W1p.value_restrictL_ae (inf_le_left : U ≤ Ω) (w₁ : W1p volume Ω 2)),
    hmp.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left) hw₁), hv]
    with y h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  by_cases hy : y ∈ tsupport χ
  · have h := dist_shearAlong_lt hν
      (lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγ x).hasFDerivAt) hK) (hχs hy)
    rw [shearAlong_shearAlong_neg hγν] at h
    rw [hψ1 (ball_subset_closedBall (h.trans_le hr)), Pi.one_apply, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]

/-- *Gradients back through the shear.* If $`v \in H^1(U')` has gradient
$`D\Phi^* (\nabla u \circ \Phi)` on $`U' = \Phi^{-1}(\Omega \cap B(x_0, \rho))`, for the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` (with $`\|\nu\| \le 1`), then for $`r \le \rho` and
$`(1 + K) r \le s`,
$`\|\nabla u\|_{L^p(\Omega \cap B(x_0, r))} \le (1 + K) \|\nabla v\|_{L^p(U' \cap B(\Psi x_0, s))}`,
for the inverse shear $`\Psi = \operatorname{shearAlong}(-\gamma, \nu)`. -/
theorem eLpNorm_gradient_inter_ball_le_of_shearAlong (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {x₀ : E} {ρ r s : ℝ}
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ)) (hr : r ≤ ρ)
    (hrs : (1 + K) * r ≤ s) {u : W1p volume Ω 2} {v : W1p volume U' 2}
    (hv : ∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
      (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) (q : ℝ≥0∞) :
    eLpNorm (W1p.gradient u) q (volume.restrict ((Ω : Set E) ∩ ball x₀ r)) ≤
      ENNReal.ofReal (1 + K) * eLpNorm (W1p.gradient v) q
        (volume.restrict ((U' : Set E) ∩ ball (shearAlong (-γ) ν x₀) s)) :=
  eLpNorm_restrict_le_of_ae_norm_comp_shearAlong_le hγ.continuous.measurable hγν
    (Ω.isOpen.measurableSet.inter measurableSet_ball)
    (hU' ▸ preimage_shearAlong_inter_ball_subset hν
      (lipschitzWith_of_norm_hasFDerivAt_le (fun x ↦ (hγ x).hasFDerivAt) hK) hγν hr hrs)
    ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl))
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (hv.mono fun y hy => by
        rw [hy]
        exact norm_le_mul_norm_adjoint_fderiv_shearAlong_apply hν (hγ y)
          (fderiv_apply_eq_zero_of_forall_periodic_smul (fun t z => hγν z t) y) (hK y) _)) q

/-- *The flattened local data.* Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in {lean}`Ω`, with {lean}`a`
measurable and bounded on $`S = \Omega \cap B(x_0, \rho)` and $`G \in L^p(S)`, $`p \ge 2`. For the
shear $`\Phi = \operatorname{shearAlong}(\gamma, \nu)` ($`\|\nu\| \le 1`, $`\|D\gamma\| \le K`),
$`U' = \Phi^{-1}(S)`, $`a' = \operatorname{pullbackPrincipal}(\Phi, a)` and
$`G' = \operatorname{pullbackDrift}(\Phi, G)`, some $`v \in H^1(U')` with value $`u \circ \Phi` and
gradient $`D\Phi^* (\nabla u \circ \Phi)` a.e. solves
$`-\partial_i(a'^{ij} \partial_j v) = -\operatorname{div} G'` weakly in {lean}`U'`, and for
$`t \subseteq U'`, $`a'` is measurable on {lean}`t`, $`G' \in L^p(t)`,
$`\|G'\|_{L^p(t)} \le (1 + K) \|G\|_{L^p(S)}` and
$`\|\nabla v\|_{L^2(t)} \le (1 + K) \|\nabla u\|_{L^2(S)}`. -/
theorem exists_w1p_value_gradient_and_energyFormH1_eq_of_shearAlong (hν : ‖ν‖ ≤ 1)
    (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {x₀ : E} {ρ : ℝ}
    (hU' : (U' : Set E) = shearAlong γ ν ⁻¹' ((Ω : Set E) ∩ ball x₀ ρ))
    {t : Set E} (ht : t ⊆ U') {p : ℝ≥0∞} (hp : 2 ≤ p)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : AEStronglyMeasurable a (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)))
    (hbd : ∀ x ∈ (Ω : Set E) ∩ ball x₀ ρ, ‖matrixBilinearForm (a x)‖ ≤ M) {u : W1p volume Ω 2}
    {G : E → E} (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ)
    (hGp : MemLp G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ))) :
    ∃ v : W1p volume U' 2,
      (∀ᵐ y ∂volume.restrict U', W1p.value v y = W1p.value u (shearAlong γ ν y)) ∧
      (∀ᵐ y ∂volume.restrict U', W1p.gradient v y =
        (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) ∧
      (∀ φ : 𝓓(U', ℝ), energyFormH1 (pullbackPrincipal (shearAlong γ ν) a) 0 0 v
        (W1p.ofTestFunctionₗ volume U' 2 φ) =
          ∫ y in U', ⟪pullbackDrift (shearAlong γ ν) G y, ∇ (φ : E → ℝ) y⟫_ℝ) ∧
      AEStronglyMeasurable (pullbackPrincipal (shearAlong γ ν) a) (volume.restrict t) ∧
      MemLp (pullbackDrift (shearAlong γ ν) G) p (volume.restrict t) ∧
      eLpNorm (pullbackDrift (shearAlong γ ν) G) p (volume.restrict t) ≤
        ENNReal.ofReal (1 + K) * eLpNorm G p (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) ∧
      eLpNorm (W1p.gradient v) 2 (volume.restrict t) ≤ ENNReal.ofReal (1 + K) *
        eLpNorm (W1p.gradient u) 2 (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) := by
  set U : Opens E := Ω ⊓ ⟨ball x₀ ρ, isOpen_ball⟩
  have hfin : IsFiniteMeasure (volume.restrict ((Ω : Set E) ∩ ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  obtain ⟨v, hv_val, hv_grad, hv_eq⟩ := exists_value_gradient_and_energyFormH1_eq_of_shearAlong hν
    hγ hγν hK (inf_le_left : U ≤ Ω) hU' hM ha hbd hu (hGp.mono_exponent hp)
  have hmp : MeasurePreserving (shearAlong γ ν) (volume.restrict U') (volume.restrict U) :=
    hU' ▸ (measurePreserving_shearAlong volume hγ.continuous.measurable hγν).restrict_preimage
      U.isOpen.measurableSet
  have hS : MeasurableSet ((Ω : Set E) ∩ ball x₀ ρ) := U.isOpen.measurableSet
  have hmono : volume.restrict t ≤ volume.restrict U' := Measure.restrict_mono ht le_rfl
  -- `‖∇v‖_{L²(t)} ≤ (1 + K) ‖∇u‖_{L²(S)}`, since `‖DΦ‖ ≤ 1 + K`.
  have hgv := W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong hν hγ hγν hK hS ht (hU' ▸ ht) hv_grad
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  obtain ⟨hG'p, hG'⟩ := memLp_pullbackDrift_shearAlong_and_eLpNorm_le hν hγ hγν hK
    (Ω := U) (H := U') hU'.symm hmp hGp
  exact ⟨v, hv_val, hv_grad, hv_eq,
    (aestronglyMeasurable_pullbackPrincipal_shearAlong hγ hγν hmp ha).mono_measure hmono,
    hG'p.mono_measure hmono, (eLpNorm_mono_measure _ hmono).trans hG', hgv.2⟩

end Local

end Shear

namespace Internal

open Metric

/-- For $`R = \rho / (4 (1 + K))` and $`\theta = \min \theta_0 1 / (4 (1 + K)^2)`:
$`(1 + K) \cdot 2R = \rho / 2`, $`\theta\rho \le \rho` and $`(1 + K) \theta\rho \le \theta_0 R`, the
radii conditions for the shear ($`\|D\gamma\| \le K`) to map $`B(\Psi x_0, 2R)` into
$`B(x_0, \rho / 2)` and for its inverse to map $`B(x_0, \theta\rho) \subseteq B(x_0, \rho)` into
$`B(\Psi x_0, \theta_0R)`. -/
theorem one_add_mul_two_mul_div_eq_and_min_div_sq_mul_le (K : ℝ≥0) (θ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (1 + (K : ℝ)) * (2 * (ρ / (4 * (1 + K)))) = ρ / 2 ∧
      min θ₀ 1 / (4 * (1 + K) ^ 2) * ρ ≤ ρ ∧
      (1 + K) * (min θ₀ 1 / (4 * (1 + K) ^ 2) * ρ) ≤ θ₀ * (ρ / (4 * (1 + K))) := by
  refine ⟨by field_simp; ring, mul_le_of_le_one_left hρ.le (div_le_one_of_le₀
    ((min_le_right _ _).trans (by nlinarith [K.coe_nonneg])) (by positivity)), ?_⟩
  calc (1 + K) * (min θ₀ 1 / (4 * (1 + K) ^ 2) * ρ) = min θ₀ 1 * (ρ / (4 * (1 + K))) := by
        field_simp
    _ ≤ θ₀ * (ρ / (4 * (1 + K))) := by
        gcongr
        exact min_le_left _ _

/-- *Carrying a flat bound back through the shear.* For $`R = \rho / c`, $`c \ge 1`, and
$`L = 1 + K`: if $`X \le L Y` and $`Y \le C_0 (g' + |B(y_0, R)|^{1/p - 1/2} w')` with $`g' \le L g`
and $`w' \le L w`, then $`X \le L^2 C_0 c^{n+1} (g + |B(x_0, \rho)|^{1/p - 1/2} w)`. -/
theorem le_mul_add_mul_of_le_ball_div {K c C₀ : ℝ≥0} (hc : 1 ≤ c) {ρ : ℝ}
    (hρ : 0 < ρ) (x₀ y₀ : E) {p : ℝ≥0∞} {X Y g g' w w' : ℝ≥0∞}
    (hX : X ≤ ENNReal.ofReal (1 + K) * Y)
    (hY : Y ≤ C₀ * (g' + volume (ball y₀ (ρ / c)) ^ (p.toReal⁻¹ - 2⁻¹) * w'))
    (hg : g' ≤ ENNReal.ofReal (1 + K) * g) (hw : w' ≤ ENNReal.ofReal (1 + K) * w) :
    X ≤ ((1 + K) ^ 2 * C₀ * c ^ (n + 1) : ℝ≥0) *
      (g + volume (ball x₀ ρ) ^ (p.toReal⁻¹ - 2⁻¹) * w) := by
  have hW := Measure.addHaar_ball_div_rpow_le volume x₀ y₀ hρ (κ := c) (by exact_mod_cast hc)
    (e := p.toReal⁻¹ - 2⁻¹) (by linarith [inv_nonneg.2 (ENNReal.toReal_nonneg (a := p))])
  rw [finrank_euclideanSpace_fin, ENNReal.ofReal_coe_nnreal] at hW
  refine (ENNReal.le_mul_add_mul_of_le (one_le_pow₀ (by exact_mod_cast hc)) hX hY hg hW hw).trans_eq
    ?_
  simp [ENNReal.ofReal_add, ENNReal.ofReal_coe_nnreal]

end Internal

end PDE

end TauCeti
