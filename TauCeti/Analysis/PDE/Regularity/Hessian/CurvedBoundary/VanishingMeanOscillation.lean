/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary
public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.PDE.Ellipticity.OperatorNorm
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Analysis.Normed.Module.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# The Calderón–Zygmund estimate up to a $`C^{1,1}` boundary for VMO coefficients

Let $`1 < p < \infty` and let $`\Omega \subseteq \mathbb{R}^{n+1}` be open. This file proves the
$`W^{2,p}` estimate up to the boundary for strong solutions of the non-divergence-form equation

$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f` in $`\Omega`, $`u = 0` on
$`\partial\Omega`,

whose principal coefficients $`A` are bounded, uniformly elliptic and of vanishing mean oscillation,
neither symmetric nor continuous in general, and whose lower-order coefficients are bounded
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv`). The
estimate is $`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\| + \|\nabla u\| + \|u\|)` for a compact $`K`
inside an open set $`U` on which a change of variables $`\Phi` of class $`C^{1,1}`, of order one
with Lipschitz derivative, straightens $`\Omega` to a half-space $`H`, for solutions vanishing on
$`\partial\Omega \cap U`; norms without a subscript are those of $`L^p(\Omega)`. It is the curved
counterpart of the estimate near a flat boundary portion
({name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`), and the VMO
counterpart of the estimate for continuous coefficients
({name}`TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_lipschitzOnWith_fderiv`).
Together with the interior estimate it is the local ingredient of the global $`W^{2,p}` estimate for
the Dirichlet problem with VMO coefficients on a domain of class $`C^{1,1}`, which this file also
proves.

Vanishing mean oscillation is a property of the coefficient field on the whole space, not only near
$`K`, and it is carried along the chart only by a chart defined on the whole space. So, besides the
local properties of the chart on $`U` and on the flat side $`U'`, $`\Phi` is asked to be Lipschitz
on $`\mathbb{R}^{n+1}` with $`\Phi_* \operatorname{vol} \le K_0 \operatorname{vol}`, and its inverse
$`\Psi` to have a derivative $`D\Psi \circ \Phi` that is bounded and uniformly continuous on
$`\mathbb{R}^{n+1}`. The shear $`z \mapsto z + \gamma z \nu` flattening the graph of a function
$`\gamma` over the hyperplane $`\nu^\perp`, invariant along $`\nu` and with bounded Lipschitz
derivative, satisfies these global conditions: it is Lipschitz, it preserves Lebesgue measure, and
the derivative of its inverse is bounded and Lipschitz along it. So the estimate holds near every
boundary point at which $`\Omega` is the region above the graph of such a function
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`).

On a bounded open set $`\Omega` with $`C^{1,1}` graph boundary ({name}`Set.HasC11GraphBoundary`),
near each boundary point the region $`\{z \mid \gamma(z) < \langle z, \nu\rangle\}` above the graph
of a function $`\gamma` over a hyperplane $`\nu^\perp`, with $`D\gamma` bounded and Lipschitz, the
local estimates give the global ones:

* {forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`:
  the estimate near a point of such a boundary graph, in the chart $`z \mapsto z + \gamma z \nu`;
* {forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`:
  the global estimate $`\|D^2u\|_{L^p(\Omega)} \le C (\|f\| + \|\nabla u\| + \|u\|)` for
  $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)`, for $`A` elliptic on a neighbourhood of
  $`\operatorname{closure}(\Omega)`;
* {forward}`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`: the a priori
  estimate $`\|u\|_{W^{2,p}(\Omega)} \le C (\|f\| + \|u\|)` of Gilbarg–Trudinger's Theorem 9.14, by
  Ehrling's inequality on the Lipschitz domain $`\Omega`.

Each of these estimates holds with a constant depending on the coefficient field $`A` only through
its ellipticity constant $`\lambda`, its bound $`\Lambda` and its VMO modulus: there is a threshold
$`\delta > 0`, depending on $`A` only through $`\lambda` and $`\Lambda`, such that for every radius
$`r_0 > 0` one constant serves for all $`A` with $`\eta_A(r_0) \le \delta` and all lower-order
coefficients with given bounds. These are the forms whose names contain {lit}`_of_vmoModulus_le_`,
among them
{forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`
and {forward}`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`; the forms
for a single field of vanishing mean oscillation follow by choosing $`r_0` with
$`\eta_A(r_0) \le \delta`. This is how the constants of Chiarenza–Frasca–Longo depend on the
coefficients.

The forms whose names end in {lit}`_of_le_mul` state these with $`\delta` and $`C` depending on
$`\lambda` and $`\Lambda` only through a bound $`\operatorname{ratio}` for $`\Lambda / \lambda`,
uniformly over $`\lambda > 0`: $`A` is elliptic with constant $`\lambda` and bounded by
$`\operatorname{ratio} \cdot \lambda`, $`\eta_A(r_0) \le \lambda \delta`, the lower-order bounds are
multiples of $`\lambda`, and $`\|f\|` is replaced by $`\|f\| / \lambda`; among them
{forward}`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul`,
giving $`\|u\|_{W^{2,p}(\Omega)} \le C (\|f\| / \lambda + \|u\|)`. They follow by dividing the
equation by $`\lambda` ({name}`TauCeti.PDE.inv_smul_coefficients_of_le_mul`). The factor
$`1 / \lambda` cannot be dropped: for $`A = \lambda I`, $`b = 0` and $`c = 0` the solutions of
$`\lambda \Delta u = f` are those of $`\Delta u = f / \lambda`.

## The argument

This is the proof of Gilbarg–Trudinger, Theorem 9.13, by flattening the boundary, with the
$`W^{2,p}` estimate near a flat boundary portion for VMO coefficients in place of the one for
continuous coefficients.

* *Flattening.* $`v = u \circ \Phi` solves on $`H \cap U'` an equation of the same form, with
  principal part $`A' = D\Psi \circ A \circ D\Psi^\dagger` composed with $`\Phi`
  ({name}`TauCeti.PDE.nondivPullbackPrincipal`) and a bounded first-order coefficient involving the
  almost everywhere defined $`D^2\Phi`.
* *The new coefficients.* The VMO modulus of $`A'` at a radius $`r` is at most
  $`C (\eta_A(L_1 r) + \varepsilon)`, where $`\varepsilon` bounds the variation of
  $`D\Psi \circ \Phi` at scale $`2 r` ({name}`TauCeti.PDE.vmoModulus_nondivPullbackPrincipal_le`),
  so a threshold on $`\eta_A(r_0)` gives one on $`\eta_{A'}` at a radius depending only on $`r_0`
  and the chart; and at the points of $`U'` it is elliptic with constant $`\lambda / \max(L, 1)^2`
  and bounded by $`L'^2 \Lambda`
  ({forward}`TauCeti.PDE.nondivPullbackPrincipal_mem_ellipticCLMSet`), where $`L` and $`L'` bound
  the derivatives of $`\Phi` and $`\Psi`.
* *The flat estimate and back.* The flat estimate on the compact set $`\Psi(K)` bounds $`D^2v`, and
  the chain rule along $`\Psi` bounds $`D^2u`
  ({name}`TauCeti.exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le`).
* *Covering.* At interior points $`\Omega` agrees with a half-space on a small ball, where the flat
  estimate needs no boundary condition
  ({name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset`). Finitely
  many of the balls about points of the compact set $`\operatorname{closure}(\Omega)` cover it, the
  least of their thresholds serves for all of them, and the $`L^p` norm on $`\Omega` is at most the
  sum of those on the pieces ({name}`MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`).
  Ehrling's inequality then absorbs the lower-order terms
  ({name}`TauCeti.Wkp.exists_norm_le_of_norm_iteratedGradient_succ_le_add_of_isCompactOperator`).

## References

* F. Chiarenza, M. Frasca, P. Longo, *$`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. *336* (1993),
  841–853.
* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.2 (straightening the boundary) and Theorem 9.13 with its proof.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace
open scoped ENNReal NNReal Gradient ContDiff Topology

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *The pulled-back principal coefficient is elliptic and bounded.* Let {lean}`Φ` and {lean}`Ψ` be
mutually inverse changes of variables of order one between {lean}`U'` and {lean}`U`, with
$`\|D\Phi\| \le L` on {lean}`U'` and $`\|D\Psi\| \le L'` on {lean}`U`. If {lean}`A` is bounded by
{lean}`Λ` and elliptic with constant $`\lambda > 0` at {lean}`Φ x`, for some $`x \in U'`, then
$`A'(x) = D\Psi(\Phi(x)) \circ A(\Phi(x)) \circ D\Psi(\Phi(x))^\dagger` is elliptic with constant
$`\lambda / \max(L, 1)^2` and bounded by $`L'^2 \Lambda`. -/
theorem nondivPullbackPrincipal_mem_ellipticCLMSet {U U' : Opens E} {Φ Ψ : E → E}
    {L L' c c' : ℝ} (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    {A : E → E →L[ℝ] E} {x : E} (hx : x ∈ (U' : Set E)) {lam Λ : ℝ} (hlam : 0 < lam)
    (hAΛ : ‖A (Φ x)‖ ≤ Λ) (hell : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A (Φ x) ξ, ξ⟫_ℝ) :
    nondivPullbackPrincipal Φ Ψ A x ∈ ellipticCLMSet (lam / max L 1 ^ 2) (L' ^ 2 * Λ) := by
  have hΨn : ‖fderiv ℝ Ψ (Φ x)‖ ≤ L' := hΨ.norm_fderiv_le _ (hΦ.mapsTo hx)
  have hnorm : ‖nondivPullbackPrincipal Φ Ψ A x‖ ≤ L' ^ 2 * Λ :=
    (norm_nondivPullbackPrincipal_le Φ Ψ A x).trans (by gcongr)
  exact mem_ellipticCLMSet_of_le_inner_of_norm_le
    (nondivPullbackPrincipal_elliptic (k := 0) hΦ hΨ hΨΦ hΦΨ hx hlam hell).2 hnorm

/-- The arithmetic of the modulus threshold: if $`a \le \delta' / (2 (B + 1))` and
$`\varepsilon \le \delta' / (2 (C + 1))`, then $`B a + C \varepsilon \le \delta'`. -/
private theorem coe_mul_add_coe_mul_le_ofReal (B C : ℝ≥0) {δ' : ℝ} (hδ' : 0 < δ') {a ε : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (δ' / (2 * (B + 1))))
    (hε : ε ≤ ENNReal.ofReal (δ' / (2 * (C + 1)))) :
    B * a + C * ε ≤ ENNReal.ofReal δ' := by
  have key (D : ℝ≥0) : (D : ℝ) * (δ' / (2 * (D + 1))) ≤ δ' / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [D.coe_nonneg]
  calc (B : ℝ≥0∞) * a + C * ε
      ≤ ENNReal.ofReal (B * (δ' / (2 * (B + 1)))) +
          ENNReal.ofReal (C * (δ' / (2 * (C + 1)))) := by
        rw [ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_mul C.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        gcongr
    _ ≤ ENNReal.ofReal (δ' / 2) + ENNReal.ofReal (δ' / 2) := by
        gcongr
        exacts [key B, key C]
    _ = ENNReal.ofReal δ' := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- *The flat estimate for the pulled-back equation, uniformly in the VMO modulus.* In the setting
of
{forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv`,
the coefficients of the equation for $`u \circ \Phi` on $`H \cap U'`, written with the right
inverses $`D\Psi(\Phi(x))` of $`D\Phi(x)`, satisfy the hypotheses of the uniform flat estimate on
the compact set $`\Psi(K)`. The pulled-back principal coefficient is elliptic and bounded with
constants depending only on $`\lambda`, {lean}`Λ` and the chart
({name}`TauCeti.PDE.nondivPullbackPrincipal_mem_ellipticCLMSet`), and its VMO modulus at a radius
$`r_1` depending only on $`r_0` and the chart is below the flat threshold as soon as $`\eta_A(r_0)`
is below a threshold depending only on the chart and on $`\lambda`, {lean}`Λ`
({name}`TauCeti.PDE.vmoModulus_nondivPullbackPrincipal_le`). -/
private theorem exists_lpNorm_iteratedGradient_le_of_pullback {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {H Omega U U' : Opens E} {ν : E} {t₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ t₀ < ⟪x, ν⟫_ℝ) {Φ Ψ : E → E} {L L' c c' : ℝ} {M : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U) {L₀ K₀ N : ℝ≥0}
    (hΦL : LipschitzWith L₀ Φ) (hmap : (volume : Measure E).map Φ ≤ K₀ • volume)
    (hDΨ : UniformContinuous fun x => fderiv ℝ Ψ (Φ x)) (hDΨN : ∀ x, ‖fderiv ℝ Ψ (Φ x)‖ ≤ N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam)
    (β γ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C₀ : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ (U : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ γ) →
      ∀ (v : Wkp volume (H ⊓ U') p 2) (g : Lp ℝ p (volume.restrict (H ⊓ U' : Opens E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U' →
          ∃ w : W1p0 volume (H ⊓ U') p, W1p.value (w : W1p volume (H ⊓ U') p) =ᵐ[volume.restrict
            (H ⊓ U' : Opens E)] fun x => ψ x * value 2 v x) →
        (∀ᵐ x ∂volume.restrict (H ⊓ U' : Opens E),
          traceCLM ℝ E (nondivPullbackPrincipal Φ Ψ A x ∘L iteratedGradient 1 v x) +
            ⟪fderiv ℝ Ψ (Φ x) (b (Φ x) - ∑ i, fderiv ℝ (fderiv ℝ Φ) x
                (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (fderiv ℝ Ψ (Φ x) ((A (Φ x)).adjoint
                  ((fderiv ℝ Ψ (Φ x)).adjoint (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i))))),
              iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ + c₀ (Φ x) * value 2 v x = g x) →
        lpNorm (iteratedGradient 1 v) p (volume.restrict ((H ⊓ U' : Opens E) ∩ Ψ '' K)) ≤
          C₀ * (‖g‖ + ‖iteratedGradient 0 (lowerOrder 1 v)‖ + ‖value 2 v‖) := by
  have hlam' : 0 < lam / max L 1 ^ 2 := div_pos hlam (pow_pos (lt_max_of_lt_right one_pos) 2)
  obtain ⟨δ', hδ', hflat⟩ := exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq
    (n := n) hp hp_top hlam' (L' ^ 2 * Λ)
  -- The VMO modulus of the pulled-back coefficient at `r` is at most `B η_A(L₁ r) + C₁ ε`.
  set L₁ : ℝ≥0 := max L₀ 1 with hL₁def
  set B : ℝ≥0 := 8 * N ^ 2 * K₀ * L₁ ^ Module.finrank ℝ E with hBdef
  set C₁ : ℝ≥0 := 3 * Λ * N with hC₁def
  refine ⟨δ' / (2 * (B + 1)), by positivity, fun {r₀} hr₀ => ?_⟩
  -- The radius `r₁` on the flat side: `L₁ r₁ ≤ r₀`, and `DΨ ∘ Φ` varies little at scale `2 r₁`.
  obtain ⟨s, hs, hsM⟩ :=
    Metric.uniformContinuous_iff.1 hDΨ (δ' / (2 * (C₁ + 1))) (by positivity)
  have hL₁ : (0 : ℝ) < L₁ := NNReal.coe_pos.2 (lt_max_of_lt_right one_pos)
  set r₁ : ℝ := min (r₀ / L₁) (s / 2) with hr₁def
  have hr₁ : 0 < r₁ := lt_min (div_pos hr₀ hL₁) (half_pos hs)
  have hr₁L : (L₁ : ℝ) * r₁ ≤ r₀ := by
    have h := min_le_left (r₀ / L₁) (s / 2)
    rw [← hr₁def, le_div_iff₀ hL₁] at h
    linarith
  obtain ⟨C₀, hC₀⟩ := hflat (H := H) (Omega := H ⊓ U') (U := U') hν hH (by simp)
    (hK.image_of_continuousOn (hΨ.differentiableOn.continuousOn.mono hKU))
    ((hΨ.mapsTo.mono_left hKU).image_subset) hr₁
    (L' * (β + Fintype.card (Fin (n + 1)) * (M * (L' ^ 2 * Λ)))) γ
  refine ⟨C₀, fun {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcγ => ?_⟩
  obtain ⟨-, hb', hbβ', hc', hcγ'⟩ := aestronglyMeasurable_comp_and_ae_norm_apply_sub_sum_le
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hΦ hΦM hΨ hΨΦ himage hAm.restrict
    (fun y _ => hAΛ y) hb hbβ hc hcγ
  have hA'li := locallyIntegrable_nondivPullbackPrincipal hAm (ae_of_all _ hAΛ) hΦL hmap
    hDΨ.continuous hDΨN
  -- Its VMO modulus at `r₁` is below the flat threshold.
  have hη' : vmoModulus (nondivPullbackPrincipal Φ Ψ A) volume r₁ ≤ ENNReal.ofReal δ' := by
    refine (vmoModulus_nondivPullbackPrincipal_le hAm (ae_of_all _ hAΛ) hΦL hmap
      hDΨ.continuous hDΨN (ε := ENNReal.ofReal (δ' / (2 * (C₁ + 1)))) fun x y hxy => ?_).trans ?_
    · rw [← ofReal_norm, ← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal
        (hsM (hxy.trans_le (by linarith [min_le_right (r₀ / L₁) (s / 2)]))).le
    · refine Eq.trans_le ?_ (coe_mul_add_coe_mul_le_ofReal B C₁ hδ'
        ((monotone_vmoModulus A volume hr₁L).trans hη) le_rfl)
      simp only [hBdef, hC₁def, hL₁def]
      push_cast
      ring
  exact hC₀ hA'li (fun x hx => nondivPullbackPrincipal_mem_ellipticCLMSet hΦ hΨ hΨΦ hΦΨ hx hlam
    (hAΛ _) (hell _ (hΦ.mapsTo hx))) hη' hb' hbβ' hc' hcγ'

/-- *The Calderón–Zygmund estimate near a boundary portion straightened by a $`C^{1,1}` chart,
uniformly in the VMO modulus.* Let $`1 < p < \infty`, let
$`H = \{x \mid t_0 < \langle x, \nu\rangle\}` with $`\nu \ne 0` be a half-space of
$`\mathbb{R}^{n+1}`, let $`\Omega, U, U' \subseteq \mathbb{R}^{n+1}` be open, and let {lean}`Φ` and
{lean}`Ψ` be mutually inverse changes of variables of order one between {lean}`U'` and {lean}`U`,
with Lipschitz derivatives, such that {lean}`Φ` maps the part of {lean}`U'` in {lean}`H` onto
$`\Omega \cap U`. Suppose moreover that {lean}`Φ` is Lipschitz on $`\mathbb{R}^{n+1}` with
$`\Phi_* \operatorname{vol} \le K_0 \operatorname{vol}` and that $`x \mapsto D\Psi(\Phi(x))` is
bounded and uniformly continuous on $`\mathbb{R}^{n+1}`. Let $`K \subseteq U` be compact, and fix
$`\lambda > 0` and bounds {lean}`Λ`, {lean}`β`, {lean}`γ`. There is a threshold $`\delta > 0` such
that for every radius $`r_0 > 0` there is a constant $`C` with the following property. Let $`A` be a
measurable field of endomorphisms of $`\mathbb{R}^{n+1}`, bounded by {lean}`Λ` on
$`\mathbb{R}^{n+1}` and elliptic with constant $`\lambda` at every point of {lean}`U`, with VMO
modulus $`\eta_A(r_0) \le \delta`, and let $`b` and {lean}`c` be measurable with $`\|b\| \le \beta`
and $`|c| \le \gamma` almost everywhere on $`\Omega`. Then every $`u \in W^{2,p}(\Omega)` with
$`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` compactly supported in {lean}`U` and
solving

$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega`

satisfies
$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.
The threshold depends only on the chart, {lean}`K`, {lean}`p`, $`\lambda`, {lean}`Λ`, {lean}`β` and
{lean}`γ`, and the constant only on these and $`r_0`; neither depends on $`A`, $`b` or {lean}`c`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {H Omega U U' : Opens E} {ν : E}
    {t₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ t₀ < ⟪x, ν⟫_ℝ) {Φ Ψ : E → E} {L L' c c' : ℝ}
    {M M' : ℝ≥0} (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U') (hΨ : IsChangeOfVariables 1 U U' Ψ L' c')
    (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U) (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U) {L₀ K₀ N : ℝ≥0}
    (hΦL : LipschitzWith L₀ Φ) (hmap : (volume : Measure E).map Φ ≤ K₀ • volume)
    (hDΨ : UniformContinuous fun x => fderiv ℝ Ψ (Φ x)) (hDΨN : ∀ x, ‖fderiv ℝ Ψ (Φ x)‖ ≤ N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam)
    (β γ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ (U : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ γ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hpull⟩ := exists_lpNorm_iteratedGradient_le_of_pullback hp hp_top hν hH hΦ hΦM
    hΨ hΨΦ hΦΨ himage hΦL hmap hDΨ hDΨN hK hKU Λ hlam β γ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C₀, hC₀⟩ := hpull hr₀
  -- Transport the flat estimate back to `Ω` along the chart; the constant does not see `A`.
  obtain ⟨C, hC⟩ := exists_lpNorm_iteratedGradient_le_of_forall_lpNorm_iteratedGradient_le
    (mu := volume) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hp_top (le_max_right L 0)
    (hΦ.mono_const (le_max_left L 0) hΦ.pos le_rfl) hΦM hΨ hΨM hΨΦ hΦΨ himage hK hKU C₀
  refine ⟨C, fun {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcγ => hC (A := A) (b := b) (c₀ := c₀)
    fun v g hv0 heq => ?_⟩
  simpa only [nondivPullbackPrincipal_apply] using hC₀ hAm hAΛ hell hη hb hbβ hc hcγ v g hv0 (by
    simpa only [nondivPullbackPrincipal_apply, Function.comp_apply] using heq)

/-- *The Calderón–Zygmund estimate near a boundary portion straightened by a $`C^{1,1}` chart, for
VMO coefficients.* Let $`1 < p < \infty`, let $`H = \{x \mid t_0 < \langle x, \nu\rangle\}` with
$`\nu \ne 0` be a half-space of $`\mathbb{R}^{n+1}`, let $`\Omega, U, U' \subseteq \mathbb{R}^{n+1}`
be open, and let {lean}`Φ` and {lean}`Ψ` be mutually inverse changes of variables of order one
between {lean}`U'` and {lean}`U`, with Lipschitz derivatives, such that {lean}`Φ` maps the part of
{lean}`U'` in {lean}`H` onto $`\Omega \cap U`. Suppose moreover that {lean}`Φ` is Lipschitz on
$`\mathbb{R}^{n+1}` with $`\Phi_* \operatorname{vol} \le K_0 \operatorname{vol}` and that
$`x \mapsto D\Psi(\Phi(x))` is bounded and uniformly continuous on $`\mathbb{R}^{n+1}`. Let
$`K \subseteq U` be compact, let {lean}`A` be a field of endomorphisms of $`\mathbb{R}^{n+1}` of
vanishing mean oscillation, bounded by {lean}`Λ` on $`\mathbb{R}^{n+1}` and elliptic with constant
$`\lambda > 0` at every point of {lean}`U`, and let {lean}`b` and {lean}`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on $`\Omega`. Then there is a constant
$`C` such that every $`u \in W^{2,p}(\Omega)` with $`\psi u \in W^{1,p}_0(\Omega)` for every smooth
$`\psi` compactly supported in {lean}`U` (zero boundary values on $`\partial\Omega \cap U`) and
solving

$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega`

satisfies
$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.
The set {lean}`K` may meet $`\partial\Omega`, and nothing is assumed about $`\partial\Omega` outside
{lean}`U`. For the dependence of $`C` on {lean}`A` through its VMO modulus, see
{name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv`. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzOnWith_fderiv {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {H Omega U U' : Opens E} {ν : E} {t₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ t₀ < ⟪x, ν⟫_ℝ) {Φ Ψ : E → E} {L L' c c' : ℝ} {M M' : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U)
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U) {L₀ K₀ N : ℝ≥0}
    (hΦL : LipschitzWith L₀ Φ) (hmap : (volume : Measure E).map Φ ≤ K₀ • volume)
    (hDΨ : UniformContinuous fun x => fderiv ℝ Ψ (Φ x)) (hDΨN : ∀ x, ‖fderiv ℝ Ψ (Φ x)‖ ≤ N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ (U : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv hp hp_top hν hH
      hΦ hΦM hΨ hΨM hΨΦ hΦΨ himage hΦL hmap hDΨ hDΨN hK hKU Λ hlam β γ
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hA).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C, hC⟩ := hunif hr₀
  exact ⟨C, hC hA.memBMO.locallyIntegrable.aestronglyMeasurable hAΛ hell hη hb hbβ hc hcγ⟩

/-! ### The global estimate on a bounded $`C^{1,1}` domain -/

/-- *The Calderón–Zygmund estimate near a $`C^{1,1}` boundary graph, uniformly in the VMO modulus.*
Let $`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, and suppose that in the
ball $`B(x, r)` the set $`\Omega` is the region $`\{z \mid \gamma(z) < \langle z, \nu\rangle\}`
above the graph of a function {lean}`γ` over the hyperplane $`\nu^\perp`: {lean}`ν` is a unit vector
and {lean}`γ` is differentiable, invariant along {lean}`ν`, with $`\|D\gamma\| \le G` and $`D\gamma`
Lipschitz on $`\mathbb{R}^{n+1}`. Let $`K \subseteq B(x, r)` be compact, and fix $`\lambda > 0` and
bounds {lean}`Λ`, {lean}`β`, {lean}`κ`. There is a threshold $`\delta > 0` such that for every
radius $`r_0 > 0` there is a constant $`C` with the following property. Let $`A` be a measurable
field of endomorphisms of $`\mathbb{R}^{n+1}`, bounded by {lean}`Λ` on $`\mathbb{R}^{n+1}` and
elliptic with constant $`\lambda` at every point of $`B(x, r)`, with VMO modulus
$`\eta_A(r_0) \le \delta`, and let $`b` and $`c` be measurable with $`\|b\| \le \beta` and
$`|c| \le \kappa` almost everywhere on $`\Omega`. Then every $`u \in W^{2,p}(\Omega)` with
$`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` compactly supported in $`B(x, r)` and
solving $`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)`
almost everywhere on $`\Omega` satisfies
$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.
The chart is the shear $`z \mapsto z + \gamma z \nu`, which preserves Lebesgue measure and carries
the half-space $`\{0 < \langle z, \nu\rangle\}` onto the region above the graph. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x ν : E}
    {γ : E → ℝ} {G M : ℝ≥0} {r : ℝ} (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hG : ∀ z, ‖fderiv ℝ γ z‖ ≤ G)
    (hM : LipschitzWith M (fderiv ℝ γ))
    (hΩ : ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {K : Set E}
    (hK : IsCompact K) (hKr : K ⊆ ball x r) (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ ball x r, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x r →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- The chart `Φ` is the shear by `γ` along `ν`, with inverse `Ψ`, the shear by `-γ`.
  have hν1 : ‖ν‖ ≤ 1 := hν.le
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_fderiv.2 ⟨hγ, hM.continuous⟩
  have hγν' := neg_apply_add_smul_eq hγν
  have hDγ' : fderiv ℝ (-γ) = -fderiv ℝ γ := funext fun z => fderiv_neg
  have hG' : ∀ z, ‖fderiv ℝ (-γ) z‖ ≤ G := fun z => by
    rw [hDγ', Pi.neg_apply, norm_neg]
    exact hG z
  have hΦc : Continuous (shearAlong γ ν) := (differentiable_shearAlong hγ).continuous
  let U : Opens E := ⟨ball x r, isOpen_ball⟩
  let U' : Opens E := ⟨shearAlong γ ν ⁻¹' ball x r, isOpen_ball.preimage hΦc⟩
  let H : Opens E := ⟨{y | 0 < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const
    (continuous_id.inner continuous_const)⟩
  have hΦ : Wkp.IsChangeOfVariables 1 U' U (shearAlong γ ν) (1 + G) 1 :=
    Wkp.isChangeOfVariables_one_shearAlong hν1 hγ1 hγν (fun z _ => hG z) fun _ hz => hz
  have hΨ : Wkp.IsChangeOfVariables 1 U U' (shearAlong (-γ) ν) (1 + G) 1 :=
    Wkp.isChangeOfVariables_one_shearAlong hν1 hγ1.neg hγν' (fun z _ => hG' z) fun z hz => by
      simpa only [U, U', Opens.coe_mk, mem_preimage, shearAlong_shearAlong_neg hγν] using hz
  -- `Φ` maps the half-space onto the region above the graph, which agrees with `Ω` in `U`.
  have hsurj : Function.Surjective (shearAlong γ ν) := fun z =>
    ⟨shearAlong (-γ) ν z, shearAlong_shearAlong_neg hγν z⟩
  have himage : shearAlong γ ν '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U := by
    have hH : (H : Set E) = shearAlong γ ν ⁻¹' {z | γ z < ⟪z, ν⟫_ℝ} :=
      (preimage_shearAlong_setOf_lt_inner hν hγν).symm
    simp only [U, U', Opens.coe_mk]
    rw [hH, ← preimage_inter, image_preimage_eq _ hsurj, inter_comm, ← hΩ, inter_comm]
  -- The global conditions: `Φ` is Lipschitz and preserves volume, and `DΨ ∘ Φ` is bounded and
  -- Lipschitz, hence uniformly continuous.
  have hγG : LipschitzWith G γ := lipschitzWith_of_nnNorm_fderiv_le hγ fun z => hG z
  have hΦL : LipschitzWith (1 + G) (shearAlong γ ν) := lipschitzWith_shearAlong hν1 hγG
  have hΦM : LipschitzWith M (fderiv ℝ (shearAlong γ ν)) :=
    lipschitzWith_fderiv_shearAlong hν1 hγ hM
  have hΨM : LipschitzWith M (fderiv ℝ (shearAlong (-γ) ν)) :=
    lipschitzWith_fderiv_shearAlong hν1 hγ.neg (hDγ' ▸ hM.neg)
  have hmap : (volume : Measure E).map (shearAlong γ ν) ≤ (1 : ℝ≥0) • volume := by
    rw [(measurePreserving_shearAlong volume hγ.continuous.measurable hγν).map_eq, one_smul]
  have hDΨN : ∀ y, ‖fderiv ℝ (shearAlong (-γ) ν) (shearAlong γ ν y)‖ ≤ (1 + G : ℝ≥0) :=
    fun y => by
      push_cast
      exact norm_fderiv_shearAlong_neg_le hν1 (hγ _) (hG _)
  exact exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv hp hp_top
    (H := H) (t₀ := 0) (norm_ne_zero_iff.1 (by rw [hν]; exact one_ne_zero))
    (fun _ => by simp only [H, Opens.mem_mk, mem_ofPred_eq])
    hΦ (hΦM.lipschitzOnWith) hΨ (hΨM.lipschitzOnWith)
    (fun y _ => shearAlong_neg_shearAlong hγν y) (fun y _ => shearAlong_shearAlong_neg hγν y)
    himage hΦL hmap (hΨM.comp hΦL).uniformContinuous hDΨN hK hKr Λ hlam β κ

/-- *The Calderón–Zygmund estimate near a $`C^{1,1}` boundary graph, for VMO coefficients.* Let
$`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, and suppose that in the ball
$`B(x, r)` the set $`\Omega` is the region $`\{z \mid \gamma(z) < \langle z, \nu\rangle\}` above the
graph of a function {lean}`γ` over the hyperplane $`\nu^\perp`: {lean}`ν` is a unit vector and
{lean}`γ` is differentiable, invariant along {lean}`ν`, with $`\|D\gamma\| \le G` and $`D\gamma`
Lipschitz on $`\mathbb{R}^{n+1}`. Let {lean}`A` be a field of endomorphisms of $`\mathbb{R}^{n+1}`
of vanishing mean oscillation, bounded by {lean}`Λ` on $`\mathbb{R}^{n+1}` and elliptic with
constant $`\lambda > 0` at every point of $`B(x, r)`, and let {lean}`b` and $`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \kappa` almost everywhere on $`\Omega`. Then there is a constant
$`C` such that every $`u \in W^{2,p}(\Omega)` with $`\psi u \in W^{1,p}_0(\Omega)` for every smooth
$`\psi` compactly supported in $`B(x, r)` (zero boundary values on $`\partial\Omega \cap B(x, r)`)
and solving

$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega`

satisfies
$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`,
for a given compact set $`K \subseteq B(x, r)`. The chart is the shear
$`z \mapsto z + \gamma z \nu`, which preserves Lebesgue measure and carries the half-space
$`\{0 < \langle z, \nu\rangle\}` onto the region above the graph. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x ν : E} {γ : E → ℝ}
    {G M : ℝ≥0} {r : ℝ} (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ)
    (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z) (hG : ∀ z, ‖fderiv ℝ γ z‖ ≤ G)
    (hM : LipschitzWith M (fderiv ℝ γ))
    (hΩ : ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {K : Set E}
    (hK : IsCompact K) (hKr : K ⊆ ball x r) {A : E → E →L[ℝ] E} (hA : MemVMO A volume)
    {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {lam : ℝ}
    (hlam : 0 < lam) (hell : ∀ y ∈ ball x r, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E}
    {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x r →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top hν
      hγ hγν hG hM hΩ hK hKr Λ hlam β κ
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hA).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C, hC⟩ := hunif hr₀
  exact ⟨C, hC hA.memBMO.locallyIntegrable.aestronglyMeasurable hAΛ hell hη hb hbβ hc hcκ⟩

/-- *The estimate near a point of the closure, uniformly in the VMO modulus.* Under the hypotheses
of
{forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`,
every point {lean}`x` of the closure of $`\Omega` has a neighbourhood $`V` with a threshold
$`\delta > 0` and, for every radius $`r_0 > 0`, a constant $`C` such that the $`W^{2,p}` estimate
holds on $`\Omega \cap V` for solutions in $`W^{1,p}_0(\Omega)`, for all coefficients $`A` with
$`\eta_A(r_0) \le \delta`: by the interior estimate at points of $`\Omega`, by flattening the
boundary at points of $`\partial\Omega`. -/
private theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_mem_closure {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W) (Λ : ℝ≥0)
    {lam : ℝ} (hlam : 0 < lam) (β κ : ℝ) {x : E} (hx : x ∈ closure (Omega : Set E))
    (hxW : x ∈ W) :
    ∃ V ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ V)) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Zero boundary values give `ψ u ∈ W^{1,p}_0(Ω)` for every smooth compactly supported `ψ`.
  have hu0 : ∀ u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x :=
    fun u hu ψ hψ hψc => by
      simpa only [value_firstOrder] using
        W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu
  by_cases hxΩ : x ∈ (Omega : Set E)
  · obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 (Omega.isOpen.inter hW) x ⟨hxΩ, hxW⟩
    have hKρ := closedBall_subset_ball (x := x) (half_lt_self hρ)
    obtain ⟨δ, hδ, hint⟩ := exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset hp
      hp_top (fun y hy => (hρΩ hy).1) (isCompact_closedBall x (ρ / 2)) hKρ Λ hlam β κ
    refine ⟨closedBall x (ρ / 2), closedBall_mem_nhds x (half_pos hρ), δ, hδ, fun {r₀} hr₀ => ?_⟩
    obtain ⟨C, hC⟩ := hint hr₀
    refine ⟨C, fun {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f _ heq => ?_⟩
    rw [inter_eq_right.2 (hKρ.trans fun y hy => (hρΩ hy).1)]
    exact hC ((memLp_top_of_bound hAm Λ (ae_of_all _ hAΛ)).locallyIntegrable le_top)
      (fun y _ => hAΛ y) (fun y hy => hell y (hρΩ hy).2) hη hb hbβ hc hcκ u f heq
  · obtain ⟨ν, γ, G, M, r, hν, hγ, hγν, hG, hM, hr, hΩr⟩ :=
      Set.hasC11GraphBoundary_iff.1 hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
    -- Shrink the chart ball into `W`, where `A` is elliptic.
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW x hxW
    set r' := min r ρ
    have hr' : 0 < r' := lt_min hr hρ
    have hΩr' : ball x r' ∩ (Omega : Set E) = ball x r' ∩ {z | γ z < ⟪z, ν⟫_ℝ} := by
      have hsub : ball x r' ⊆ ball x r := ball_subset_ball (min_le_left _ _)
      rw [← inter_eq_left.2 hsub, inter_assoc, hΩr, ← inter_assoc]
    obtain ⟨δ, hδ, hbd⟩ :=
      exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top
        hν hγ hγν hG hM hΩr' (isCompact_closedBall x (r' / 2))
        (closedBall_subset_ball (half_lt_self hr')) Λ hlam β κ
    refine ⟨closedBall x (r' / 2), closedBall_mem_nhds x (half_pos hr'), δ, hδ,
      fun {r₀} hr₀ => ?_⟩
    obtain ⟨C, hC⟩ := hbd hr₀
    exact ⟨C, fun {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu heq =>
      hC hAm hAΛ (fun y hy => hell y (hρW (ball_subset_ball (min_le_right _ _) hy))) hη hb hbβ hc
        hcκ u f (fun ψ hψ hψc _ => hu0 u hu ψ hψ hψc) heq⟩

/-- *The global Calderón–Zygmund estimate on a bounded $`C^{1,1}` domain, uniformly in the VMO
modulus.* Let $`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with
$`C^{1,1}` graph boundary ({name}`Set.HasC11GraphBoundary`), let {lean}`W` be an open set containing
the closure of $`\Omega`, and fix $`\lambda > 0` and bounds {lean}`Λ`, {lean}`β`, {lean}`κ`. There
is a threshold $`\delta > 0` such that for every radius $`r_0 > 0` there is a constant $`C` with the
following property. Let $`A` be a measurable field of endomorphisms of $`\mathbb{R}^{n+1}`, neither
symmetric nor continuous in general, bounded by {lean}`Λ` on $`\mathbb{R}^{n+1}` and elliptic with
constant $`\lambda` on {lean}`W`, whose VMO modulus satisfies $`\eta_A(r_0) \le \delta`, and let
$`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \kappa` almost everywhere on
$`\Omega`. Then every $`u \in W^{2,p}(\Omega)` with $`u \in W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|D^2u\|_{L^p(\Omega)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

The threshold depends only on $`\Omega`, {lean}`W`, {lean}`p`, $`\lambda`, {lean}`Λ`, {lean}`β` and
{lean}`κ`, and the constant only on these and $`r_0`: the estimate holds with one constant for all
coefficients sharing a VMO modulus, as in Chiarenza–Frasca–Longo's Theorem 4.4 (Trans. Amer. Math.
Soc. 336 (1993)), whose constant depends on the coefficients only through their ellipticity, bound
and VMO modulus. -/
theorem exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {W : Set E} (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Every point of the closure of `Ω` has a neighbourhood `V` on whose part in `Ω` the estimate
  -- holds, with its own threshold.
  have hloc := fun x (hx : x ∈ closure (Omega : Set E)) =>
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_mem_closure hp hp_top hbdry hW Λ hlam
      β κ hx (hΩW hx)
  choose! V hV δx hδx hCx using hloc
  -- Finitely many such neighbourhoods cover the compact closure of `Ω`; the smallest of their
  -- thresholds serves for all of them.
  obtain ⟨t, htK, hcover⟩ := hΩ.isCompact_closure.elim_nhds_subcover V hV
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ t, δ ≤ δx x := by
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨t.inf' ht δx, (Finset.lt_inf'_iff ht).2 fun x hx => hδx x (htK x hx),
        fun x hx => Finset.inf'_le δx hx⟩
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  choose! C hC using fun x (hx : x ∈ t) => hCx x (htK x hx) hr₀
  refine ⟨∑ x ∈ t, C x, fun {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu heq => ?_⟩
  have hcoverΩ : (Omega : Set E) ⊆ ⋃ x ∈ t, (Omega : Set E) ∩ V x := fun y hy => by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover (subset_closure hy))
    exact mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  -- Sum the local estimates over the cover.
  rw [Lp.norm_eq_lpNorm_of_ae_eq (Filter.EventuallyEq.refl _ _)]
  calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (Omega : Set E))
      ≤ ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ V x)) :=
        lpNorm_restrict_le_sum_of_subset_biUnion (Fact.out : 1 ≤ p) hcoverΩ fun x _ =>
          (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    _ ≤ ∑ x ∈ t, C x * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.value 2 u‖) := Finset.sum_le_sum fun x hxt =>
        hC x hxt hAm hAΛ hell (hη.trans (ENNReal.ofReal_le_ofReal (hδt x hxt))) hb hbβ hc hcκ u f
          hu heq
    _ = (∑ x ∈ t, C x) * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.value 2 u‖) := (Finset.sum_mul _ _ _).symm

/-- *The global Calderón–Zygmund estimate on a bounded $`C^{1,1}` domain for VMO coefficients.* Let
$`1 < p < \infty` and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,1}`
graph boundary ({name}`Set.HasC11GraphBoundary`): near every boundary point $`x`, in a ball
$`B(x, r)`, $`\Omega` is the region $`\{z \mid \gamma(z) < \langle z, \nu\rangle\}` above the graph
of a function $`\gamma` over the hyperplane $`\nu^\perp`, where $`\nu` is a unit vector and
$`\gamma` is differentiable, invariant along $`\nu`, with $`D\gamma` bounded and Lipschitz on
$`\mathbb{R}^{n+1}`. Let {lean}`A` be a field of endomorphisms of $`\mathbb{R}^{n+1}` of vanishing
mean oscillation, neither symmetric nor continuous in general, bounded by {lean}`Λ` on
$`\mathbb{R}^{n+1}` and elliptic with constant $`\lambda > 0` on an open set {lean}`W` containing
the closure of $`\Omega`, and let {lean}`b` and $`c` be measurable with $`\|b\| \le \beta` and
$`|c| \le \kappa` almost everywhere on $`\Omega`. Then there is a constant $`C`, independent of $`u`
and $`f`, such that every $`u \in W^{2,p}(\Omega)` with $`u \in W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|D^2u\|_{L^p(\Omega)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

This is the a priori estimate of Chiarenza–Frasca–Longo's Theorem 4.4 (Trans. Amer. Math. Soc. 336
(1993)) for every $`1 < p < \infty`, with the lower-order terms still on the right; the VMO
counterpart of
{name}`TauCeti.exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`
(Gilbarg–Trudinger, Theorem 9.13). For the dependence of $`C` on {lean}`A` through its VMO modulus,
see
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`.
-/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      ‖Wkp.iteratedGradient 1 u‖ ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top hΩ
      hbdry hW hΩW Λ hlam β κ
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hA).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C, hC⟩ := hunif hr₀
  exact ⟨C, hC hA.memBMO.locallyIntegrable.aestronglyMeasurable hAΛ hell hη hb hbβ hc hcκ⟩

/-- *The $`W^{2,p}` a priori estimate on a bounded $`C^{1,1}` domain, uniformly in the VMO modulus.*
Under the hypotheses of
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`,
there is a threshold $`\delta > 0` such that for every radius $`r_0 > 0` there is a constant $`C`
such that every $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega`, for coefficients as there with $`\eta_A(r_0) \le \delta`, satisfies

$`\|u\|_{W^{2,p}(\Omega)} \le C (\|f\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

The threshold depends only on $`\Omega`, {lean}`W`, {lean}`p`, $`\lambda`, {lean}`Λ`, {lean}`β` and
{lean}`κ`, and the constant only on these and $`r_0`. The lower-order terms are absorbed by
Ehrling's inequality on the bounded Lipschitz domain $`\Omega`, whose constant depends only on
$`\Omega` and the constant it absorbs. This is Gilbarg–Trudinger's Theorem 9.14 for VMO
coefficients, with the constant depending on the coefficients only through $`\lambda`, {lean}`Λ`,
{lean}`β`, {lean}`κ` and the VMO modulus. -/
theorem exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ Λ) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        ‖u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hglob⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top hΩ
      hbdry hW hΩW Λ hlam β κ
  -- `Ω` is a Lipschitz domain, so Ehrling's inequality absorbs the lower-order terms.
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C₀, hC₀⟩ := hglob hr₀
  obtain ⟨D, -, hD⟩ := exists_norm_le_of_norm_iteratedGradient_succ_le_add_of_isCompactOperator
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain (mu := volume) (p := p) hL hΩ 1) C₀
  exact ⟨D, fun {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu0 heq =>
    hD u ‖f‖ (norm_nonneg f) (hC₀ hAm hAΛ hell hη hb hbβ hc hcκ u f hu0 heq)⟩

/-- *The $`W^{2,p}` a priori estimate on a bounded $`C^{1,1}` domain for VMO coefficients.* Under
the hypotheses of
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_lipschitzWith_fderiv_graph`, there
is a constant $`C` such that every $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|u\|_{W^{2,p}(\Omega)} \le C (\|f\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

The lower-order terms are absorbed by Ehrling's inequality, which holds since $`\Omega` is a bounded
Lipschitz domain, so that $`W^{2,p}(\Omega) \to W^{1,p}(\Omega)` is compact. This is the form of the
a priori estimate in Gilbarg–Trudinger's Theorem 9.14, the VMO counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Basic")}`TauCeti.exists_norm_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`;
for the dependence of $`C` on {lean}`A` through its VMO modulus, see
{name}`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`. -/
theorem exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      ‖u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp
    hp_top hΩ hbdry hW hΩW Λ hlam β κ
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hA).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C, hC⟩ := hunif hr₀
  exact ⟨C, hC hA.memBMO.locallyIntegrable.aestronglyMeasurable hAΛ hell hη hb hbβ hc hcκ⟩

section Normalized

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The Calderón–Zygmund estimate near a boundary portion straightened by a $`C^{1,1}` chart,
uniformly in the VMO modulus, with constants depending on the coefficients only through the
ellipticity ratio.* Let $`1 < p < \infty`, let $`H = \{x \mid t_0 < \langle x, \nu\rangle\}` with
$`\nu \ne 0` be a half-space of $`\mathbb{R}^{n+1}`, let $`\Omega, U, U' \subseteq \mathbb{R}^{n+1}`
be open, and let {lean}`Φ` and {lean}`Ψ` be mutually inverse changes of variables of order one
between {lean}`U'` and {lean}`U`, with Lipschitz derivatives, such that {lean}`Φ` maps the part of
{lean}`U'` in {lean}`H` onto $`\Omega \cap U`. Suppose moreover that {lean}`Φ` is Lipschitz on
$`\mathbb{R}^{n+1}` with $`\Phi_* \operatorname{vol} \le K_0 \operatorname{vol}` and that
$`x \mapsto D\Psi(\Phi(x))` is bounded and uniformly continuous on $`\mathbb{R}^{n+1}`. Let
$`K \subseteq U` be compact, and fix a bound {lean}`ratio` on the ellipticity ratio and bounds
{lean}`β`, {lean}`γ`. There is a threshold $`\delta > 0` such that for every radius $`r_0 > 0` there
is a constant $`C` with the following property. Let $`\lambda > 0`, let $`A` be a measurable field
of endomorphisms of $`\mathbb{R}^{n+1}`, bounded by $`\operatorname{ratio} \cdot \lambda` on
$`\mathbb{R}^{n+1}` and elliptic with constant $`\lambda` at every point of {lean}`U`, with VMO
modulus $`\eta_A(r_0) \le \lambda \delta`, and let $`b` and {lean}`c` be measurable with
$`\|b\| \le \beta \lambda` and $`|c| \le \gamma \lambda` almost everywhere on $`\Omega`. Then every
$`u \in W^{2,p}(\Omega)` with $`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` compactly
supported in {lean}`U` and solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} / \lambda + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

This is the normalized form of
{name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {H Omega U U' : Opens E} {ν : E} {t₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ t₀ < ⟪x, ν⟫_ℝ) {Φ Ψ : E → E} {L L' c c' : ℝ} {M M' : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U)
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((H : Set E) ∩ U') = (Omega : Set E) ∩ U) {L₀ K₀ N : ℝ≥0}
    (hΦL : LipschitzWith L₀ Φ) (hmap : (volume : Measure E).map Φ ≤ K₀ • volume)
    (hDΨ : UniformContinuous fun x => fderiv ℝ Ψ (Φ x)) (hDΨN : ∀ x, ‖fderiv ℝ Ψ (Φ x)‖ ≤ N)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (ratio : ℝ≥0) (β γ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ (U : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ γ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzOnWith_fderiv hp hp_top hν hH
      hΦ hΦM hΨ hΨM hΨΦ hΦΨ himage hΦL hmap hDΨ hDΨN hK hKU ratio one_pos β γ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcγ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcγ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcγ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcγ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- *The Calderón–Zygmund estimate near a $`C^{1,1}` boundary graph, uniformly in the VMO modulus,
with constants depending on the coefficients only through the ellipticity ratio.* Let
$`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, and suppose that in the ball
$`B(x, r)` the set $`\Omega` is the region $`\{z \mid \gamma(z) < \langle z, \nu\rangle\}` above the
graph of a function {lean}`γ` over the hyperplane $`\nu^\perp`: {lean}`ν` is a unit vector and
{lean}`γ` is differentiable, invariant along {lean}`ν`, with $`\|D\gamma\| \le G` and $`D\gamma`
Lipschitz on $`\mathbb{R}^{n+1}`. Let $`K \subseteq B(x, r)` be compact, and fix a bound
{lean}`ratio` on the ellipticity ratio and bounds {lean}`β`, {lean}`κ`. There is a threshold
$`\delta > 0` such that for every radius $`r_0 > 0` there is a constant $`C` with the following
property. Let $`\lambda > 0`, let $`A` be a measurable field of endomorphisms of
$`\mathbb{R}^{n+1}`, bounded by $`\operatorname{ratio} \cdot \lambda` on $`\mathbb{R}^{n+1}` and
elliptic with constant $`\lambda` at every point of $`B(x, r)`, with VMO modulus
$`\eta_A(r_0) \le \lambda \delta`, and let $`b` and $`c` be measurable with
$`\|b\| \le \beta \lambda` and $`|c| \le \kappa \lambda` almost everywhere on $`\Omega`. Then every
$`u \in W^{2,p}(\Omega)` with $`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` compactly
supported in $`B(x, r)` and solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} / \lambda + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

This is the normalized form of
{name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`.
-/
theorem
exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x ν : E} {γ : E → ℝ} {G M : ℝ≥0} {r : ℝ}
    (hν : ‖ν‖ = 1) (hγ : Differentiable ℝ γ) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hG : ∀ z, ‖fderiv ℝ γ z‖ ≤ G) (hM : LipschitzWith M (fderiv ℝ γ))
    (hΩ : ball x r ∩ (Omega : Set E) = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ}) {K : Set E}
    (hK : IsCompact K) (hKr : K ⊆ ball x r) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ ball x r, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x r →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top hν
      hγ hγν hG hM hΩ hK hKr ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcκ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- *The global Calderón–Zygmund estimate on a bounded $`C^{1,1}` domain, uniformly in the VMO
modulus, with constants depending on the coefficients only through the ellipticity ratio.* Let
$`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,1}`
graph boundary ({name}`Set.HasC11GraphBoundary`), let {lean}`W` be an open set containing the
closure of $`\Omega`, and fix a bound {lean}`ratio` on the ellipticity ratio and bounds {lean}`β`,
{lean}`κ`. There is a threshold $`\delta > 0` such that for every radius $`r_0 > 0` there is a
constant $`C` with the following property. Let $`\lambda > 0`, let $`A` be a measurable field of
endomorphisms of $`\mathbb{R}^{n+1}`, bounded by $`\operatorname{ratio} \cdot \lambda` on
$`\mathbb{R}^{n+1}` and elliptic with constant $`\lambda` on {lean}`W`, whose VMO modulus satisfies
$`\eta_A(r_0) \le \lambda \delta`, and let $`b` and $`c` be measurable with
$`\|b\| \le \beta \lambda` and $`|c| \le \kappa \lambda` almost everywhere on $`\Omega`. Then every
$`u \in W^{2,p}(\Omega)` with $`u \in W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|D^2u\|_{L^p(\Omega)} \le C (\|f\|_{L^p(\Omega)} / \lambda + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

This is the normalized form of
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`.
-/
theorem exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ‖iteratedGradient 1 u‖ ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top hΩ
      hbdry hW hΩW ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcκ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- *The $`W^{2,p}` a priori estimate on a bounded $`C^{1,1}` domain, uniformly in the VMO modulus,
with constants depending on the coefficients only through the ellipticity ratio.* Under the
hypotheses of
{name}`exists_norm_iteratedGradient_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul`,
there is a threshold $`\delta > 0` such that for every radius $`r_0 > 0` there is a constant $`C`
such that, for every $`\lambda > 0` and coefficients as there, every
$`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|u\|_{W^{2,p}(\Omega)} \le C (\|f\|_{L^p(\Omega)} / \lambda + \|u\|_{L^p(\Omega)})`.

The threshold depends only on $`\Omega`, {lean}`W`, {lean}`p`, {lean}`ratio`, {lean}`β` and
{lean}`κ`, and the constant only on these and $`r_0`, not on $`\lambda`. This is the normalized form
of {name}`TauCeti.PDE.exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph`. -/
theorem exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {W : Set E} (hW : IsOpen W)
    (hΩW : closure (Omega : Set E) ⊆ W) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, AEStronglyMeasurable A volume → (∀ y, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        ‖u‖ ≤ C * (‖f‖ / lam + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ := exists_norm_le_of_vmoModulus_le_of_lipschitzWith_fderiv_graph hp hp_top
    hΩ hbdry hW hΩW ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hAm hAΛ hell hη {b c₀} hb hbβ hc hcκ u f hu0 heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul (S := univ) hlam (fun y _ => hAΛ y) hell
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x)
    (hAm.const_smul _) (fun y => hAΛ' y (mem_univ y)) hell' hη' (hb.const_smul _) hbβ'
    (hc.const_mul _) hcκ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

end Normalized

end PDE

end TauCeti
