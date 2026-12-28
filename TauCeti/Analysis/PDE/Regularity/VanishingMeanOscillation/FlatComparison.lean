/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Comparison
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.Sobolev.Poincare.HalfSpace
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.SpecialFunctions.LinearCutoff
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.Slab
import TauCeti.MeasureTheory.Measure.OpenPos
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison with a flat problem at a flat boundary piece

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, of finite measure, with exterior density at
least $`\kappa > 0` up to a scale $`r_0`, let $`a` be measurable and uniformly elliptic on
$`\Omega` with constants $`0 < \lambda \le \Lambda \le K \lambda`, let $`A` be a constant matrix,
uniformly elliptic with the same constants, and let $`u \in H^1_0(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`. Let
$`B_R = B(x_0, R)`, $`R \le r_0`, let $`\nu` be a unit vector,
$`h(z) = \langle z - x_0, \nu \rangle`, and suppose that inside $`B_R` the set $`\Omega` is
trapped between the hyperplanes $`\{h = \pm\delta R\}`:

$`B_R \cap \{h > \delta R\} \subseteq \Omega` and $`B_R \cap \Omega \subseteq \{h > -\delta R\}`.

At a frontier point of a $`(\delta, R)`-Reifenberg-flat domain
({name (scope := "TauCeti.Analysis.InnerProductSpace.ReifenbergFlat")}`Set.IsReifenbergFlat`)
this holds at every scale up to $`R`. This file proves that $`u` is then close in energy to a
solution of a frozen problem on a flat half-ball: with $`H = \{h > \delta R\}` there is
$`v \in H^1(B_{R/4})`, vanishing on $`B_{R/4} \setminus H` and solving
$`-\partial_i(A^{ij} \partial_j v) = 0` weakly on $`B_{R/4} \cap H`, with

$$`⨍_{B_{R/4}} \|1_\Omega \nabla u - \nabla v\|^2 \le C \left(\left(\left(⨍_{B_{R/2}} 1_\Omega \theta / \lambda\right)^\gamma + \delta^\gamma\right) ⨍_{B_R} \|1_\Omega \nabla u\|^2 + \lambda^{-2} ⨍_{B_R} \|1_\Omega G\|^2\right),`

where $`\theta = \|a - A\|` and $`\gamma > 0`, $`C` depend only on $`n`, $`K` and $`\kappa`
({forward}`TauCeti.PDE.exists_ae_eq_zero_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le`).
The function $`v` has exactly the form, zero below a hyperplane and a solution above it, that the
decay estimates at a flat boundary for constant coefficients take as hypothesis
({name (scope := "TauCeti.Analysis.PDE.Regularity.Boundary.ConstantCoefficientDecay")}`TauCeti.PDE.exists_setIntegral_ball_inter_norm_gradient_sq_le`).
This is the flat approximation at boundary balls in the method of Byun and Wang for $`W^{1,p}`
estimates on Reifenberg-flat domains, which compares the solution with a solution of a
constant-coefficient problem on a half-ball. Byun and Wang argue by compactness; the estimate here
is quantitative, with the flatness entering through $`\delta^\gamma`.

## The argument

* *Splitting off the datum.* As for the comparison with a frozen problem up to the boundary
  ({name}`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le`),
  $`u = u_1 + u_2` with $`u_1 \in H^1_0(\Omega)` carrying the datum $`1_{B_R} G` and Meyers'
  estimate up to the boundary bounding $`1_\Omega \nabla u_2` in $`L^{2+\varepsilon}(B_{R/2})`.
* *Cutting off across the boundary layer.* Let $`\bar u` be the zero extension of $`u_2`,
  restricted to $`B_{R/4}`, and $`\psi = \zeta \bar u` for a smooth cutoff $`\zeta` of $`h`
  vanishing below $`\delta R` and equal to one above $`2\delta R`, with
  $`\|\nabla\zeta\| \lesssim 1/(\delta R)`. Since $`\bar u` vanishes below the level $`-\delta R`,
  the Poincaré inequality near that hyperplane
  ({name}`TauCeti.W1p.setIntegral_inter_ball_value_sq_le_of_forall_lt_inner_sub`) bounds
  $`\|\nabla(\psi - \bar u)\|^2` by the energy of $`u_2` in the layer
  $`S = \{-\delta R < h < 2\delta R\}`.
* *Two frozen replacements.* On $`V = B_{R/4} \cap H \subseteq \Omega` the replacement $`w_1` of
  $`u_2` is close to $`u_2` by the frozen comparison
  ({name}`TauCeti.PDE.UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le`, in the form
  {name}`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le_of_forall_eq_zero`),
  and the replacement $`w` of $`\psi` has
  $`\|\nabla(w_1 - w)\| \le (\Lambda/\lambda + 1) \|\nabla(\psi - \bar u)\|`
  ({name}`TauCeti.PDE.UniformlyEllipticOn.norm_gradient_sub_le_of_sub_mem_w1p0Submodule`). The
  function $`v` is $`w` on $`V` and zero off $`H`
  ({name}`TauCeti.W1p0.exists_restrictL_eq_and_value_eq_zero`).
* *Hölder's inequality with Meyers' bound.* The coefficient term is bounded as in the frozen
  comparison. The layer term is small because the layer fills a fraction at most
  $`3 \cdot 2^{n+3} \delta` of $`B_{R/2}`
  ({name}`MeasureTheory.Measure.addHaar_ball_inter_setOf_inner_sub_mem_Ioo_le`).
* *Thick layers.* For $`\delta > 1/16` the function $`v = 0` will do.

## References

* S.-S. Byun, L. Wang, _Elliptic equations with BMO coefficients in Reifenberg domains_, Comm. Pure
  Appl. Math. *57* (2004), 1283–1310.
* L. A. Caffarelli, I. Peral, _On $`W^{1,p}` estimates for elliptic equations in divergence form_,
  Comm. Pure Appl. Math. *51* (1998), 1–21.
-/

public section

open InnerProductSpace MeasureTheory Metric Module TopologicalSpace
open scoped Distributions Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- On an open $`V \subseteq \Omega`, for $`u \in H^1(\Omega)` and $`w_1, w \in H^1(V)`,
$`\int_V \|\nabla u - \nabla w\|^2 \le 2 \left(\int_V \|\nabla u - \nabla w_1\|^2 + \|\nabla(w_1 - w)\|^2_{L^2(V)}\right)`.
-/
private theorem setIntegral_norm_gradient_sub_sq_le_two_mul
    {Omega V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hV : V ≤ Omega) (u : W1p volume Omega 2)
    (w₁ w : W1p volume V 2) :
    ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
      2 * ((∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ‖W1p.gradient u x - W1p.gradient w₁ x‖ ^ 2) + ‖W1p.gradient (w₁ - w)‖ ^ 2) := by
  have hgu : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → _) 2
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV) le_rfl)
  have hint1 : Integrable (fun x => ‖W1p.gradient u x - W1p.gradient w₁ x‖ ^ 2)
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hgu.sub (Lp.memLp (W1p.gradient w₁))).integrable_norm_pow two_ne_zero
  have hint2 : Integrable (fun x => ‖W1p.gradient (w₁ - w) x‖ ^ 2)
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (Lp.memLp (W1p.gradient (w₁ - w))).integrable_norm_pow two_ne_zero
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_add hint1 hint2,
    ← integral_const_mul]
  refine integral_mono_ae ((hgu.sub (Lp.memLp (W1p.gradient w))).integrable_norm_pow two_ne_zero)
    ((hint1.add hint2).const_mul 2) ?_
  filter_upwards [W1p.gradient_sub_ae w₁ w] with x hx
  rw [hx, Pi.sub_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2).trans
    add_sq_le

/-- *Two frozen replacements on $`V = U \cap H`.* Let $`u \in H^1_0(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` on $`\Omega`, with {lean}`F` vanishing on the
open set $`V = U \cap H \subseteq \Omega`, {lean}`U` bounded, and let $`\bar{u} \in H^1(U)` agree
with {lean}`u` on $`V`. For every $`\psi \in H^1(U)` the solution $`w` of the frozen problem
$`-\partial_i(A^{ij} \partial_j w) = 0` on $`V` with the boundary values of {lean}`ψ` satisfies
$`\int_V \|\nabla u - \nabla w\|^2 \le 4 \lambda^{-2} \int_V \theta^2 \|\nabla u\|^2 + 2 (\Lambda/\lambda + 1)^2 \|\nabla(\psi - \bar{u})\|^2_{L^2(U)}`,
$`\theta = \|a - A\|`: it is compared with the replacement $`w_1` of {lean}`u` by the frozen
comparison, and $`w_1 - w` with {lean}`ψ - ū` by the energy estimate. -/
private theorem exists_sub_mem_w1p0Submodule_setIntegral_norm_gradient_sub_sq_le
    {Omega U H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : MemLp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    (hUH : U ⊓ H ≤ Omega)
    (hF0 : ∀ x ∈ ((U ⊓ H : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))), F x = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hUb : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z r) {ū : W1p volume U 2}
    (hū : W1p.restrictL inf_le_left ū = W1p.restrictL hUH (u : W1p volume Omega 2))
    (ψ : W1p volume U 2) :
    ∃ w : W1p volume (U ⊓ H) 2,
      W1p.restrictL inf_le_left ψ - w ∈ w1p0Submodule volume (U ⊓ H) 2 ∧
      (∀ v : W1p0 volume (U ⊓ H) 2,
        energyFormH1 (fun _ => A) 0 0 w (v : W1p volume (U ⊓ H) 2) = 0) ∧
      ∫ x in ((U ⊓ H : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ‖W1p.gradient (u : W1p volume Omega 2) x - W1p.gradient w x‖ ^ 2 ≤
        4 / lam ^ 2 * (∫ x in ((U ⊓ H : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
              ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2) +
          2 * (Lam / lam + 1) ^ 2 * ‖W1p.gradient (ψ - ū)‖ ^ 2 := by
  set V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := U ⊓ H
  have hVU : V ≤ U := inf_le_left
  have hlam := ha.pos
  have hVΩ : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Omega := SetLike.coe_subset_coe.mpr hUH
  have hAV : UniformlyEllipticOn (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam :=
    hA.mono_set hVΩ
  have hVb : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z r :=
    (SetLike.coe_subset_coe.mpr hVU).trans hUb
  -- The frozen replacement `w₁` of `u` on `V`, and its comparison with `u`.
  obtain ⟨w₁, hw₁, hw₁u, hcomp⟩ :=
    exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le_of_forall_eq_zero ha
      ham hA hF hu hUH hVb hF0
  -- The frozen replacement `w` of `ψ` on `V`, and the energy estimate for `w₁ - w`.
  obtain ⟨w, hwψ, hw⟩ := hAV.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero
    aestronglyMeasurable_const hVb (W1p.restrictL hVU ψ)
  refine ⟨w, hwψ, hw, ?_⟩
  -- `‖∇(w₁ - w)‖ ≤ (Λ/λ + 1) ‖∇(ψ - ū)‖`.
  have hd : W1p.restrictL hVU ψ - W1p.restrictL hUH (u : W1p volume Omega 2) =
      W1p.restrictL hVU (ψ - ū) := by
    rw [← hū, map_sub]
  have hw₁w : ‖W1p.gradient (w₁ - w)‖ ≤ (Lam / lam + 1) * ‖W1p.gradient (ψ - ū)‖ :=
    (hAV.norm_gradient_sub_le_of_sub_mem_w1p0Submodule aestronglyMeasurable_const hw₁u hw₁ hwψ
      hw).trans
      (mul_le_mul_of_nonneg_left (hd ▸ W1p.norm_gradient_restrictL_le hVU (ψ - ū))
        (by have := hAV.upper_nonneg; positivity))
  calc _ ≤ 2 * ((∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ‖W1p.gradient (u : W1p volume Omega 2) x - W1p.gradient w₁ x‖ ^ 2) +
          ‖W1p.gradient (w₁ - w)‖ ^ 2) :=
        setIntegral_norm_gradient_sub_sq_le_two_mul hUH _ w₁ w
    _ ≤ 2 * (2 / lam ^ 2 * (∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
              ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2) +
          ((Lam / lam + 1) * ‖W1p.gradient (ψ - ū)‖) ^ 2) := by
        gcongr
    _ = _ := by ring

/-- *The replacement on {lean}`U`.* Under the hypotheses of the two frozen replacements on
$`V = U \cap H`, let $`\psi \in H^1(U)` vanish on $`U \setminus H`. Then there is $`v \in H^1(U)`,
vanishing on $`U \setminus H` and solving $`-\partial_i(A^{ij} \partial_j v) = 0` weakly on $`V`,
with
$`\int_U \|1_\Omega \nabla u - \nabla v\|^2 \le 4 \lambda^{-2} \int_V \theta^2 \|\nabla u\|^2 + 2 (\Lambda/\lambda + 1)^2 \|\nabla(\psi - \bar{u})\|^2 + \int_{U \setminus H} \|1_\Omega \nabla u\|^2`.
-/
private theorem exists_value_eq_zero_setIntegral_norm_indicator_gradient_sub_sq_le
    {Omega U H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : MemLp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u : W1p0 volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ)
    (hUH : U ⊓ H ≤ Omega)
    (hF0 : ∀ x ∈ ((U ⊓ H : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))), F x = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hUb : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z r) {ū : W1p volume U 2}
    (hū : W1p.restrictL inf_le_left ū = W1p.restrictL hUH (u : W1p volume Omega 2))
    {ψ : W1p volume U 2}
    (hψ : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      x ∉ H → W1p.value ψ x = 0) :
    ∃ v : W1p volume U 2,
      (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        x ∉ H → W1p.value v x = 0) ∧
      (∀ w : W1p0 volume (U ⊓ H) 2, energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left v)
        (w : W1p volume (U ⊓ H) 2) = 0) ∧
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x - W1p.gradient v x‖ ^ 2 ≤
        4 / lam ^ 2 * (∫ x in ((U ⊓ H : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
              ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2) +
          2 * (Lam / lam + 1) ^ 2 * ‖W1p.gradient (ψ - ū)‖ ^ 2 +
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ H,
            ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
              (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2 := by
  obtain ⟨w, hwψ, hw, hest⟩ := exists_sub_mem_w1p0Submodule_setIntegral_norm_gradient_sub_sq_le
    ha ham hA hF hu hUH hF0 hUb hū ψ
  obtain ⟨v, hvw, hv0⟩ := W1p0.exists_restrictL_eq_and_value_eq_zero hψ hwψ
  refine ⟨v, hv0, fun χ => by rw [hvw]; exact hw χ, ?_⟩
  set g := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (W1p.gradient (u : W1p volume Omega 2) : EuclideanSpace ℝ (Fin (n + 1)) → _)
  have hVΩ : ((U ⊓ H : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Omega := SetLike.coe_subset_coe.mpr hUH
  have hint : IntegrableOn (fun x => ‖g x - W1p.gradient v x‖ ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (((W1p.memLp_indicator_gradient (u : W1p volume Omega 2)).restrict _).sub
      (Lp.memLp _)).integrable_norm_pow two_ne_zero
  rw [← integral_inter_add_sdiff H.isOpen.measurableSet hint]
  -- On `V`, `1_Ω ∇u - ∇v = ∇u - ∇w`.
  have hV : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ H, ‖g x - W1p.gradient v x‖ ^ 2 =
      ∫ x in ((U ⊓ H : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖W1p.gradient (u : W1p volume Omega 2) x - W1p.gradient w x‖ ^ 2 := by
    rw [← Opens.coe_inf]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae inf_le_left v,
      ae_restrict_mem (U ⊓ H).isOpen.measurableSet] with x hx hxV
    rw [← hx, hvw, show g x = _ from Set.indicator_of_mem (hVΩ hxV) _]
  -- On `U \ H`, `v` vanishes, and so does its gradient.
  have hD : ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ H, ‖g x - W1p.gradient v x‖ ^ 2 =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ H, ‖g x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset
      (W1p.gradient_ae_eq_zero_on_level_set (by norm_num) v 0),
      ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hv0,
      ae_restrict_mem (U.isOpen.measurableSet.diff H.isOpen.measurableSet)] with x hx hx0 hxD
    rw [hx (hx0 hxD.2), sub_zero]
  rw [hV, hD]
  linarith

/-- The argument of the smooth transition in the cutoff $`\zeta` =
{lean}`linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)` is $`(\langle z - x_0, \nu \rangle - d) / d`:
the cutoff vanishes where $`\langle z - x_0, \nu \rangle \le d` and is one where
$`\langle z - x_0, \nu \rangle \ge 2d`. -/
private theorem inv_mul_innerSL_sub_eq {ν x₀ z : EuclideanSpace ℝ (Fin (n + 1))} {d : ℝ}
    (hd : 0 < d) :
    d⁻¹ * (innerSL ℝ ν z - (⟪ν, x₀⟫_ℝ + d)) = (⟪z - x₀, ν⟫_ℝ - d) / d := by
  rw [innerSL_apply_apply, inner_sub_left, real_inner_comm x₀, real_inner_comm z]
  field_simp
  ring

/-- *The cutoff across a flat layer.* Let
$`\zeta(z) = \sigma((\langle z - x_0, \nu \rangle - d) / d)` for a unit vector {lean}`ν` and
$`d > 0`, where $`\sigma` is the smooth transition, with $`|\sigma'| \le B`. Then for every vector
{lean}`p` and real {lean}`t`, $`\|(\zeta - 1) p + t \nabla\zeta\|^2 \le 2 \|p\|^2 + 2 (B / d)^2 t^2`
where $`\langle z - x_0, \nu \rangle < 2d`, and the left side vanishes elsewhere. -/
private theorem norm_sub_one_smul_add_smul_gradient_sq_le {B : ℝ}
    (hB : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ B) {ν x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hν : ‖ν‖ = 1) {d : ℝ} (hd : 0 < d) (z p : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    ‖(linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d) z - 1) • p +
        t • ∇ (linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)) z‖ ^ 2 ≤
      {y | ⟪y - x₀, ν⟫_ℝ < 2 * d}.indicator (fun _ => 2 * ‖p‖ ^ 2 + 2 * (B / d) ^ 2 * t ^ 2) z := by
  set ζ := linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)
  have hgrad : ‖∇ ζ z‖ = ‖deriv Real.smoothTransition
      (d⁻¹ * (innerSL ℝ ν z - (⟪ν, x₀⟫_ℝ + d)))‖ * d⁻¹ := by
    rw [norm_gradient_eq_norm_fderiv, (hasFDerivAt_linearCutoff _ _ _ z).fderiv, norm_smul,
      norm_mul, innerSL_apply_norm, hν, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
  by_cases hz : ⟪z - x₀, ν⟫_ℝ < 2 * d
  · rw [Set.indicator_of_mem hz]
    have h1 : |ζ z - 1| ≤ 1 := by
      rw [abs_sub_comm, show ζ z = Real.smoothTransition _ from linearCutoff_def _ _ _ z]
      exact Real.smoothTransition.abs_one_sub_le_one _
    have h2 : ‖∇ ζ z‖ ≤ B / d := by
      rw [hgrad, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hB _) (inv_nonneg.2 hd.le)
    have h3 : ‖(ζ z - 1) • p + t • ∇ ζ z‖ ≤ ‖p‖ + |t| * (B / d) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    calc _ ≤ (‖p‖ + |t| * (B / d)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ ≤ 2 * (‖p‖ ^ 2 + (|t| * (B / d)) ^ 2) := add_sq_le
      _ = _ := by rw [mul_pow, sq_abs]; ring
  · -- Above the layer `ζ = 1` and `∇ζ = 0`.
    rw [Set.indicator_of_notMem hz]
    have harg : 1 ≤ d⁻¹ * (innerSL ℝ ν z - (⟪ν, x₀⟫_ℝ + d)) := by
      rw [inv_mul_innerSL_sub_eq hd, le_div_iff₀ hd]
      linarith [not_lt.1 hz]
    have hζ1 : ζ z = 1 := linearCutoff_eq_one harg
    have hdζ : ∇ ζ z = 0 := by
      rw [← norm_eq_zero, hgrad, Real.smoothTransition.deriv_of_one_le harg, norm_zero, zero_mul]
    simp [hζ1, hdζ]

/-- The integral bound behind the cutoff across the layer: with $`d = \delta R > 0`,
$`\delta \le 1/16`, and $`\Omega` above the level $`-d` inside $`B(x_0, R)`, for
$`u \in H^1_0(\Omega)` and $`S = \{h < 2d\}`,
$`\int_{\Omega \cap B(x_0, R/4) \cap S} (2 \|\nabla u\|^2 + 2 (B/d)^2 u^2) \le (2 + 18 B^2) \int_{\Omega \cap B(x_0, R/2) \cap S} \|\nabla u\|^2`,
by the Poincaré inequality near the hyperplane $`\{h = -d\}` across the layer of width $`3d`. -/
private theorem setIntegral_inter_ball_inter_add_mul_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p0 volume Omega 2}
    {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ} (hν : ‖ν‖ = 1) (hδ : δ ≤ 1 / 16)
    (hδR : 0 < δ * R) (hR : 0 < R)
    (hout : ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ}) (B : ℝ) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (ball x₀ (R / 4) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}),
        (2 * ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 +
          2 * (B / (δ * R)) ^ 2 * W1p.value (u : W1p volume Omega 2) x ^ 2) ≤
      (2 + 18 * B ^ 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}),
          ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 := by
  set d := δ * R
  have h3d : 3 * d ≤ R / 4 := by
    have := mul_le_mul_of_nonneg_right hδ hR.le
    linarith
  set E := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
    (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * d}), ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2
  have hsub : ∀ {ρ : ℝ}, ρ ≤ R / 2 → (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (ball x₀ ρ ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * d}) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * d}) := fun hρ =>
    Set.inter_subset_inter_right _ (Set.inter_subset_inter_left _ (ball_subset_ball hρ))
  have hg : IntegrableOn (fun x => ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (Lp.memLp (W1p.gradient (u : W1p volume Omega 2))).integrable_norm_pow two_ne_zero
  have hmono : ∀ {ρ : ℝ}, ρ ≤ R / 2 → ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (ball x₀ ρ ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * d}), ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 ≤
        E := fun hρ =>
    setIntegral_mono_set (hg.mono_set (Set.inter_subset_left.trans le_rfl))
      (.of_forall fun x => by positivity) (.of_forall (hsub hρ))
  -- The Poincaré inequality across the layer `{-d < h < 2d}` of width `3d`.
  have hP := W1p.setIntegral_inter_ball_value_sq_le_of_forall_lt_inner_sub (μ := volume) hν
    (x := x₀) (ρ := R / 4) (a := -d) (b := 2 * d) (by linarith)
    (fun z hz => hout ⟨ball_subset_ball (by linarith) hz.2, hz.1⟩)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)
  rw [show 2 * d - -d = 3 * d by ring] at hP
  have hv : IntegrableOn (fun x => W1p.value (u : W1p volume Omega 2) x ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (Lp.memLp (W1p.value (u : W1p volume Omega 2))).integrable_sq
  rw [integral_add ((hg.mono_set Set.inter_subset_left).const_mul 2)
    ((hv.mono_set Set.inter_subset_left).const_mul _), integral_const_mul, integral_const_mul]
  have h1 := hmono (ρ := R / 4) (by linarith)
  have h2 := hP.trans (mul_le_mul_of_nonneg_left (hmono (ρ := R / 4 + 3 * d) (by linarith))
    (sq_nonneg _))
  calc _ ≤ 2 * E + 2 * (B / d) ^ 2 * ((3 * d) ^ 2 * E) := by gcongr
    _ = (2 + 18 * B ^ 2) * E := by field_simp; ring

/-- The cutoff estimate across the layer: for $`d = \delta R > 0`, $`\delta \le 1/16`, the cutoff
$`\zeta(z) = \sigma((\langle z - x_0, \nu \rangle - d)/d)` with $`|\sigma'| \le B`, and the
restriction $`\bar{u} \in H^1(B(x_0, R/4))` of the zero extension of $`u \in H^1_0(\Omega)`, where
$`\Omega` lies above the level $`-d` inside $`B(x_0, R)`,
$`\|\nabla(\zeta \bar{u} - \bar{u})\|^2 \le (2 + 18 B^2) \int_{\Omega \cap B(x_0, R/2) \cap \{h < 2d\}} \|\nabla u\|^2`.
-/
private theorem norm_gradient_contDiffSMul_sub_sq_le {B : ℝ}
    (hB : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ B) {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p0 volume Omega 2} {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ} (hν : ‖ν‖ = 1)
    (hδ : δ ≤ 1 / 16) (hδR : 0 < δ * R) (hR : 0 < R)
    (hout : ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ}) {Mζ : ℝ} (hMζ : 0 ≤ Mζ)
    (hζM : ∀ x ∈ (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      |linearCutoff (innerSL ℝ ν) (δ * R)⁻¹ (⟪ν, x₀⟫_ℝ + δ * R) x| ≤ Mζ)
    (hgM : ∀ x ∈ (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖∇ (linearCutoff (innerSL ℝ ν) (δ * R)⁻¹ (⟪ν, x₀⟫_ℝ + δ * R)) x‖ ≤ Mζ) :
    ‖W1p.gradient (W1p.contDiffSMul (linearCutoff (innerSL ℝ ν) (δ * R)⁻¹ (⟪ν, x₀⟫_ℝ + δ * R))
        (contDiff_linearCutoff _ _ _) hMζ hζM hgM
          (W1p.restrictL le_top (W1p0.extendByZeroL le_top u : W1p volume ⊤ 2)) -
        W1p.restrictL le_top (W1p0.extendByZeroL le_top u : W1p volume ⊤ 2))‖ ^ 2 ≤
      (2 + 18 * B ^ 2) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}),
          ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 := by
  set U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (R / 4), isOpen_ball⟩
  set ū := W1p.restrictL (le_top : U ≤ ⊤) (W1p0.extendByZeroL le_top u : W1p volume ⊤ 2)
  have hūv := W1p0.value_restrictL_extendByZeroL_ae (le_top : Omega ≤ ⊤) (le_top : U ≤ ⊤) u
  have hūg := W1p0.gradient_restrictL_extendByZeroL_ae (le_top : Omega ≤ ⊤) (le_top : U ≤ ⊤) u
  set d := δ * R
  set ζ := linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)
  have hζ := contDiff_linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)
  set S := {z : EuclideanSpace ℝ (Fin (n + 1)) | ⟪z - x₀, ν⟫_ℝ < 2 * d}
  have hSm : MeasurableSet S := measurableSet_setOf_inner_sub_lt x₀ ν (2 * d)
  have hΩm := Omega.isOpen.measurableSet
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x =>
    2 * ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 +
      2 * (B / d) ^ 2 * W1p.value (u : W1p volume Omega 2) x ^ 2
  -- Pointwise, `‖∇(ζ ū - ū)‖² ≤ 1_{Ω ∩ S} f`.
  have hpt : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖W1p.gradient (W1p.contDiffSMul ζ hζ hMζ hζM hgM ū - ū) x‖ ^ 2 ≤
        ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ S).indicator f x := by
    filter_upwards [W1p.gradient_sub_ae (W1p.contDiffSMul ζ hζ hMζ hζM hgM ū) ū,
      W1p.gradient_contDiffSMul_ae hζ hMζ hζM hgM ū, hūv, hūg] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
    · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ,
        show ζ x • W1p.gradient (u : W1p volume Omega 2) x +
            W1p.value (u : W1p volume Omega 2) x • ∇ ζ x - W1p.gradient (u : W1p volume Omega 2) x =
          (ζ x - 1) • W1p.gradient (u : W1p volume Omega 2) x +
            W1p.value (u : W1p volume Omega 2) x • ∇ ζ x by rw [sub_smul, one_smul]; abel]
      refine (norm_sub_one_smul_add_smul_gradient_sq_le hB hν hδR x _ _).trans_eq ?_
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem
          (show x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ S from ⟨hxΩ, hxS⟩)]
      · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem
          fun h : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ S => hxS h.2]
    · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem
        fun h : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ S => hxΩ h.1]
      simp
  have hint : IntegrableOn (((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ S).indicator f)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    refine ((integrable_indicator_iff (hΩm.inter hSm)).2 ?_).integrableOn
    have hg := (Lp.memLp (W1p.gradient (u : W1p volume Omega 2))).integrable_norm_pow two_ne_zero
    have hv := (Lp.memLp (W1p.value (u : W1p volume Omega 2))).integrable_sq
    exact IntegrableOn.mono_set ((hg.const_mul 2).add (hv.const_mul _)) Set.inter_subset_left
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine (integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero) hint hpt).trans ?_
  rw [setIntegral_indicator (hΩm.inter hSm), Set.inter_left_comm]
  exact setIntegral_inter_ball_inter_add_mul_sq_le hν hδ hδR hR hout B


/-- *Cutting off across the boundary layer.* There is a constant $`M \ge 0` with the following
property. Let $`\nu` be a unit vector, $`h(z) = \langle z - x_0, \nu \rangle`,
$`0 \le \delta \le 1/16`, let $`H = \{h > \delta R\}`, and let $`\Omega` lie above the level
$`-\delta R` inside $`B(x_0, R)`. For $`u \in H^1_0(\Omega)` let $`\bar{u} \in H^1(B(x_0, R/4))` be
the restriction of its zero extension. Then some $`\psi \in H^1(B(x_0, R/4))` vanishes on
$`B(x_0, R/4) \setminus H` and has
$`\|\nabla(\psi - \bar{u})\|^2 \le M \int_{\Omega \cap B(x_0, R/2) \cap \{h < 2\delta R\}} \|\nabla u\|^2`.
For $`\delta R > 0` it is $`\zeta \bar{u}` for a cutoff $`\zeta` across the layer
$`\{\delta R < h < 2\delta R\}`, and the Poincaré inequality near the hyperplane bounds the term
$`\bar{u} \nabla\zeta`; for $`\delta R \le 0` it is {forward_lean}`ū` itself. -/
private theorem exists_value_eq_zero_norm_gradient_sub_restrictL_sq_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Omega H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p0 volume Omega 2} {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ},
      ‖ν‖ = 1 → 0 ≤ δ → δ ≤ 1 / 16 → (∀ z, z ∈ H ↔ δ * R < ⟪z - x₀, ν⟫_ℝ) →
      ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ} →
      ∃ ψ : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        (∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)), x ∉ H → W1p.value ψ x = 0) ∧
        ‖W1p.gradient (ψ - W1p.restrictL le_top
            (W1p0.extendByZeroL le_top u : W1p volume ⊤ 2))‖ ^ 2 ≤
          M * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
            (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}),
              ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 := by
  obtain ⟨B, hB⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨2 + 18 * B ^ 2, by positivity, fun {Omega H u x₀ ν R δ} hν hδ0 hδ hH hout => ?_⟩
  set U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (R / 4), isOpen_ball⟩
  set ū := W1p.restrictL (le_top : U ≤ ⊤) (W1p0.extendByZeroL le_top u : W1p volume ⊤ 2)
  have hūv := W1p0.value_restrictL_extendByZeroL_ae (le_top : Omega ≤ ⊤) (le_top : U ≤ ⊤) u
  have hE0 : 0 ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}),
        ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  rcases le_or_gt (δ * R) 0 with hδR | hδR
  · -- With no layer, `ū` already vanishes off `H`.
    refine ⟨ū, ?_, by simpa using mul_nonneg (by positivity) hE0⟩
    filter_upwards [hūv, ae_restrict_mem measurableSet_ball] with x hx hxU hxH
    rw [hx, Set.indicator_of_notMem fun hxΩ => ?_]
    have hR : 0 < R := by linarith [dist_nonneg.trans_lt (mem_ball.1 hxU)]
    have h1 := hout ⟨ball_subset_ball (by linarith) hxU, hxΩ⟩
    have h2 := mt (hH x).2 hxH
    simp only [Set.mem_ofPred_eq] at h1
    linarith
  have hR : 0 < R := pos_of_mul_pos_right hδR hδ0
  set d := δ * R
  set ζ := linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)
  obtain ⟨Mζ, hMζ, hζM, hdζM⟩ := exists_linearCutoff_bound (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)
  have hgM : ∀ x ∈ U, ‖∇ ζ x‖ ≤ Mζ := fun x _ =>
    (norm_gradient_eq_norm_fderiv ζ x).trans_le (hdζM x)
  have hζ := contDiff_linearCutoff (innerSL ℝ ν) d⁻¹ (⟪ν, x₀⟫_ℝ + d)
  refine ⟨W1p.contDiffSMul ζ hζ hMζ (fun x _ => hζM x) hgM ū, ?_, ?_⟩
  · -- Below the layer the cutoff vanishes.
    filter_upwards [W1p.value_contDiffSMul_ae hζ hMζ (fun x _ => hζM x) hgM ū] with x hx hxH
    rw [hx, linearCutoff_eq_zero, zero_smul]
    rw [inv_mul_innerSL_sub_eq hδR]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 (mt (hH x).2 hxH)]) hδR.le
  exact norm_gradient_contDiffSMul_sub_sq_le hB hν hδ hδR hR hout hMζ (fun x _ => hζM x) hgM

/-- Inside $`B_R`, where $`\Omega` lies above the level $`-\delta R` of
$`h(z) = \langle z - x_0, \nu \rangle`, the energy of {lean}`u` on
$`\Omega \cap B_{R/2} \cap \{h < 2\delta R\}` is the integral over $`B_{R/2}` of
$`1_S \|1_\Omega \nabla u\|^2`, for $`S = \{-\delta R < h < 2\delta R\}`. -/
private theorem setIntegral_inter_ball_inter_eq_setIntegral_indicator
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p0 volume Omega 2}
    {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ} (hR : 0 < R)
    (hout : ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ}) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}),
        ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2 =
      ∫ x in ball x₀ (R / 2), {z | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}.indicator
        (fun y => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (u : W1p volume Omega 2)) y‖ ^ 2) x := by
  have hm : MeasurableSet ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}) :=
    Omega.isOpen.measurableSet.inter (measurableSet_setOf_inner_sub_lt x₀ ν _)
  rw [show (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}) = ball x₀ (R / 2) ∩
        ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}) by
      ext; simp only [Set.mem_inter_iff]; tauto, ← setIntegral_indicator hm]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  · have hlow : -(δ * R) < ⟪x - x₀, ν⟫_ℝ := hout ⟨ball_subset_ball (by linarith) hx, hxΩ⟩
    by_cases hxS : ⟪x - x₀, ν⟫_ℝ < 2 * (δ * R)
    · rw [Set.indicator_of_mem (show x ∈ _ ∩ _ from ⟨hxΩ, hxS⟩), Set.indicator_of_mem
        (show x ∈ {z | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))} from ⟨hlow, hxS⟩),
        Set.indicator_of_mem hxΩ]
    · rw [Set.indicator_of_notMem (fun h : x ∈ _ ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)} =>
        hxS h.2), Set.indicator_of_notMem (fun h : x ∈ {z | ⟪z - x₀, ν⟫_ℝ ∈
          Set.Ioo (-(δ * R)) (2 * (δ * R))} => hxS h.2)]
  · rw [Set.indicator_of_notMem (fun h : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ _ =>
      hxΩ h.1)]
    by_cases hxS : x ∈ {z | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_notMem hxΩ]
      simp
    · rw [Set.indicator_of_notMem hxS]

/-- The coefficient term on an open $`V \subseteq \Omega \cap B(x_0, \rho)` is at most the integral
over the ball of $`(1_\Omega \theta)^2 \|1_\Omega \nabla u\|^2`, $`\theta = \|a - A\|`. -/
private theorem setIntegral_sq_mul_norm_sq_le_setIntegral_ball
    {Omega V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam)
    (u : W1p volume Omega 2) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ}
    (hV : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Omega ∩ ball x₀ ρ) :
    ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 * ‖W1p.gradient u x‖ ^ 2 ≤
      ∫ x in ball x₀ ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x ^ 2 *
        ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (W1p.gradient u) x‖ ^ 2 := by
  have hΩm := Omega.isOpen.measurableSet
  obtain ⟨hθ, hθm⟩ :=
    indicator_norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable ha hA ham hΩm
  have hint := (W1p.integrable_norm_indicator_gradient_sq u).bdd_mul (hθm.pow 2)
    (c := (2 * Lam) ^ 2)
    (.of_forall fun x => by
      rw [Pi.pow_apply, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg (hθ x).1).trans_le (hθ x).2) 2)
  refine le_of_eq_of_le (setIntegral_congr_fun V.isOpen.measurableSet fun x hx => ?_)
    (setIntegral_mono_set hint.integrableOn (.of_forall fun x => by positivity)
      (.of_forall fun x hx => (hV hx).2))
  simp only [Set.indicator_of_mem (hV hx).1]

/-- Off $`H = \{h > \delta R\}`, inside $`B(x_0, R/4)`, the points of $`\Omega` lie in the layer
$`S = \{-\delta R < h < 2\delta R\}`, so
$`\int_{B(x_0, R/4) \setminus H} \|1_\Omega \nabla u\|^2 \le \int_{B(x_0, R/2)} 1_S \|1_\Omega \nabla u\|^2`.
-/
private theorem setIntegral_ball_sdiff_norm_indicator_sq_le
    {Omega H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ} (hR : 0 < R)
    (hH : ∀ z, z ∈ H ↔ δ * R < ⟪z - x₀, ν⟫_ℝ)
    (hout : ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ}) :
    ∫ x in ball x₀ (R / 4) \ (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (W1p.gradient u) x‖ ^ 2 ≤
      ∫ x in ball x₀ (R / 2), {z | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}.indicator
        (fun y => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient u) y‖ ^ 2) x := by
  set S := {z : EuclideanSpace ℝ (Fin (n + 1)) | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}
  have hSm : MeasurableSet S := measurableSet_setOf_inner_sub_mem_Ioo x₀ ν _ _
  have hg := W1p.integrable_norm_indicator_gradient_sq u
  refine (setIntegral_mono_on hg.integrableOn (hg.indicator hSm).integrableOn
    (measurableSet_ball.diff H.isOpen.measurableSet) fun x hx => ?_).trans
      (setIntegral_mono_set (hg.indicator hSm).integrableOn
        (.of_forall fun x => Set.indicator_nonneg (fun y _ => by positivity) x)
        (.of_forall (Set.sdiff_subset.trans (ball_subset_ball (by linarith)))))
  by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  · have hlow : -(δ * R) < ⟪x - x₀, ν⟫_ℝ := hout ⟨ball_subset_ball (by linarith) hx.1, hxΩ⟩
    have hup : ⟪x - x₀, ν⟫_ℝ ≤ δ * R := not_lt.1 (mt (hH x).2 hx.2)
    rw [Set.indicator_of_mem (show x ∈ S from ⟨hlow, by linarith⟩)]
  · rw [Set.indicator_of_notMem hxΩ, norm_zero, zero_pow two_ne_zero]
    exact Set.indicator_nonneg (fun y _ => by positivity) x

/-- *The flat comparison in integral form.* There is a constant $`M`, depending only on {lean}`K`,
with the following property. Let $`a` be measurable and uniformly elliptic on $`\Omega` with
constants $`\lambda \le \Lambda \le K \lambda`, $`A` constant and uniformly elliptic on $`\Omega`
with the same constants, and let $`u \in H^1_0(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` with $`F` vanishing on $`B_R = B(x_0, R)`. Let
$`\nu` be a unit vector, $`h(z) = \langle z - x_0, \nu \rangle`, $`0 \le \delta \le 1/16`,
$`H = \{h > \delta R\}`, and let $`\Omega` be trapped between the levels $`-\delta R` and
$`\delta R` inside $`B_R`. Then some $`v \in H^1(B_{R/4})`, vanishing off $`H` and solving
$`-\partial_i(A^{ij} \partial_j v) = 0` on $`B_{R/4} \cap H`, satisfies, with
$`g = 1_{\Omega} \nabla u` and $`S = \{-\delta R < h < 2\delta R\}`,

$`\int_{B_{R/4}} \|g - \nabla v\|^2 \le 4 \lambda^{-2} \int_{B_{R/2}} (1_\Omega \theta)^2 \|g\|^2 + M \int_{B_{R/2}} 1_S \|g\|^2`.
-/
private theorem exists_value_eq_zero_setIntegral_ball_norm_indicator_gradient_sub_sq_le (K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Omega H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
      {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {u : W1p0 volume Omega 2} {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam →
      MemLp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (∀ x ∈ ball x₀ R, F x = 0) → ‖ν‖ = 1 → 0 ≤ δ → δ ≤ 1 / 16 →
      (∀ z, z ∈ H ↔ δ * R < ⟪z - x₀, ν⟫_ℝ) →
      ball x₀ R ∩ {z | δ * R < ⟪z - x₀, ν⟫_ℝ} ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ} → 0 < R →
      ∃ v : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        (∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)), x ∉ H → W1p.value v x = 0) ∧
        (∀ w : W1p0 volume (⟨ball x₀ (R / 4), isOpen_ball⟩ ⊓ H) 2,
          energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left v)
            (w : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ ⊓ H) 2) = 0) ∧
        ∫ x in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x - W1p.gradient v x‖ ^ 2 ≤
          4 / lam ^ 2 * (∫ x in ball x₀ (R / 2),
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
              (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x ^ 2 *
            ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
              (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) +
          M * ∫ x in ball x₀ (R / 2),
            {z | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}.indicator
              (fun y => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
                (W1p.gradient (u : W1p volume Omega 2)) y‖ ^ 2) x := by
  obtain ⟨M₁, hM₁, hψ⟩ := exists_value_eq_zero_norm_gradient_sub_restrictL_sq_le (n := n)
  refine ⟨2 * (K + 1) ^ 2 * M₁ + 1, by positivity,
    fun {Omega H a A lam Lam F u x₀ ν R δ} ha hK ham hA hF hu hF0 hν hδ0 hδ hH hin hout hR => ?_⟩
  set U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (R / 4), isOpen_ball⟩
  -- A point of `U ⊓ H` lies in `B(x₀, R/4)` and in `H` (`Opens.mem_inf`, `Opens.mem_mk`).
  have hUH : U ⊓ H ≤ Omega := fun z hz => by
    rw [Opens.mem_inf, Opens.mem_mk] at hz
    exact hin ⟨ball_subset_ball (by linarith) hz.1, (hH z).1 hz.2⟩
  have hū : W1p.restrictL inf_le_left (W1p.restrictL (le_top : U ≤ ⊤)
      (W1p0.extendByZeroL le_top u : W1p volume ⊤ 2)) =
        W1p.restrictL hUH (u : W1p volume Omega 2) := by
    rw [W1p.restrictL_restrictL, W1p0.restrictL_extendByZeroL_of_le]
  obtain ⟨ψ, hψ0, hψb⟩ := hψ hν hδ0 hδ hH hout (u := u)
  -- The coercion of `U ⊓ H` to a set is `B(x₀, R/4) ∩ H` and that of `U` is `B(x₀, R/4)`, by
  -- `Opens.coe_inf` and `Opens.coe_mk`; both hold by definition, which `hF0`, `subset_rfl` and
  -- `hψ0` (stated on `B(x₀, R/4)`) use.
  obtain ⟨v, hv0, hvA, hest⟩ := exists_value_eq_zero_setIntegral_norm_indicator_gradient_sub_sq_le
    ha ham hA hF hu hUH (fun x hx => hF0 x (ball_subset_ball (by linarith) hx.1)) subset_rfl hū hψ0
  refine ⟨v, hv0, hvA, hest.trans ?_⟩
  have h1 := setIntegral_sq_mul_norm_sq_le_setIntegral_ball ha ham hA (u : W1p volume Omega 2)
    (V := U ⊓ H) (x₀ := x₀) (ρ := R / 2) fun z hz =>
      ⟨hUH hz, ball_subset_ball (by linarith) hz.1⟩
  have h2 := setIntegral_ball_sdiff_norm_indicator_sq_le (u : W1p volume Omega 2) hR hH hout
  rw [← setIntegral_inter_ball_inter_eq_setIntegral_indicator hR hout] at h2 ⊢
  have hlam := ha.pos
  have hK' : (Lam / lam + 1) ^ 2 ≤ (K + 1) ^ 2 := by
    have := ha.upper_nonneg
    exact pow_le_pow_left₀ (by positivity) (by gcongr; rwa [div_le_iff₀ hlam]) 2
  have h3 : 2 * (Lam / lam + 1) ^ 2 * ‖W1p.gradient (ψ - W1p.restrictL (le_top : U ≤ ⊤)
      (W1p0.extendByZeroL le_top u : W1p volume ⊤ 2))‖ ^ 2 ≤
        2 * ((K + 1) ^ 2 * (M₁ * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
          (ball x₀ (R / 2) ∩ {z | ⟪z - x₀, ν⟫_ℝ < 2 * (δ * R)}),
            ‖W1p.gradient (u : W1p volume Omega 2) x‖ ^ 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hK' hψb (by positivity) (by positivity))
      zero_le_two
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / lam ^ 2)
  calc _ ≤ _ := add_le_add (add_le_add h4 h3) h2
    _ = _ := by ring

/-- *Hölder's inequality with Meyers' bound on the boundary layer.* Let
$`g \in L^{2+\varepsilon}(B(x_0, R/2))` satisfy
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/2)} \|g\|^{2+\varepsilon} \le C \left(\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R)} \|g\|^2\right)^{(2+\varepsilon)/2}`.
For a unit vector {lean}`ν`, $`\delta \ge 0` and the layer
$`S = \{-\delta R < \langle z - x_0, \nu \rangle < 2\delta R\}`, with $`q = (2+\varepsilon)/2`,
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/2)} 1_S \|g\|^2 \le (3 \cdot 2^{n+3} \delta)^{1/q'} C^{1/q} \mathop{-\!\!\!\!\!\!\int}_{B(x_0, R)} \|g\|^2`:
the layer fills a fraction at most $`3 \cdot 2^{n+3} \delta` of the ball. -/
private theorem setAverage_indicator_norm_sq_le_of_setAverage_rpow_le
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1) {R δ ε C : ℝ} (hR : 0 < R)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hmem : MemLp g (ENNReal.ofReal (2 + ε)) (volume.restrict (ball x₀ (R / 2))))
    (hmey : ⨍ x in ball x₀ (R / 2), ‖g x‖ ^ (2 + ε) ≤
      C * (⨍ x in ball x₀ R, ‖g x‖ ^ 2) ^ ((2 + ε) / 2)) :
    ⨍ x in ball x₀ (R / 2), {z | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}.indicator
        (fun y => ‖g y‖ ^ 2) x ≤
      (3 * 2 ^ (n + 3) * δ) ^ ((2 + ε) / 2).conjExponent⁻¹ *
        (C ^ ((2 + ε) / 2)⁻¹ * ⨍ x in ball x₀ R, ‖g x‖ ^ 2) := by
  set S := {z : EuclideanSpace ℝ (Fin (n + 1)) | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}
  have hSm : MeasurableSet S := measurableSet_setOf_inner_sub_mem_Ioo x₀ ν _ _
  set γ := ((2 + ε) / 2).conjExponent⁻¹
  have hγ : 0 ≤ γ := inv_nonneg.2 (Real.HolderConjugate.conjExponent (by linarith)).symm.pos.le
  set θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := S.indicator fun _ => 1
  have key := setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le (M := 1) (m := 1) hε hC one_pos
    le_rfl (θ := θ) ((aestronglyMeasurable_const.indicator hSm)) (.of_forall fun x => by
      by_cases hx : x ∈ S <;> simp [θ, hx]) hmem hmey
  have hB : 0 < volume.real (ball x₀ (R / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (by linarith)).ne' measure_ball_lt_top.ne
  -- The weight `θ = 1_S` averages to `|B ∩ S| / |B|`, at most `3 · 2^{n+3} δ`.
  have hθ : ⨍ x in ball x₀ (R / 2), θ x ≤ 3 * 2 ^ (n + 3) * δ := by
    have hm := volume.addHaar_ball_inter_setOf_inner_sub_mem_Ioo_le hν x₀ (R / 2) (-(δ * R))
      (2 * (δ * R))
    rw [finrank_euclideanSpace_fin, show 2 * (δ * R) - -(δ * R) = 3 * δ * R by ring,
      show (2 : ℝ) ^ (n + 1 + 1) * (3 * δ * R / (R / 2)) = 3 * 2 ^ (n + 3) * δ by
        field_simp; ring] at hm
    have hmr := ENNReal.toReal_mono (by finiteness) hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hmr
    have havθ : ⨍ x in ball x₀ (R / 2), θ x =
        volume.real (ball x₀ (R / 2) ∩ S) / volume.real (ball x₀ (R / 2)) := by
      rw [setAverage_eq, integral_indicator_const _ hSm,
        measureReal_restrict_apply hSm, Set.inter_comm S, smul_eq_mul, smul_eq_mul]
      ring
    rw [havθ, div_le_iff₀ hB]
    simpa only [measureReal_def] using hmr
  have hav : ⨍ x in ball x₀ (R / 2), θ x ^ 2 * ‖g x‖ ^ 2 =
      ⨍ x in ball x₀ (R / 2), S.indicator (fun y => ‖g y‖ ^ 2) x := by
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [θ, hx]
  rw [hav, one_pow, one_mul, one_mul, div_one] at key
  refine key.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (average_nonneg fun x => by
    by_cases hx : x ∈ S <;> simp [θ, hx]) hθ hγ) ?_)
  exact mul_nonneg (Real.rpow_nonneg hC _) (average_nonneg fun x => by positivity)

/-- *From the integral bound to averages.* If
$`\int_{B(x_0, R/4)} f \le 4 \lambda^{-2} \int_{B(x_0, R/2)} P + M \int_{B(x_0, R/2)} Q` with
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/2)} P \le (2K)^2 \lambda^2 T X` and
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/2)} Q \le (c \delta)^{\gamma} X`, then
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/4)} f \le 2^{n+1} (4 (2K)^2 + M c^{\gamma}) (T + \delta^{\gamma}) X`,
since $`|B(x_0, R/2)| = 2^{n+1} |B(x_0, R/4)|` in dimension $`n + 1`. -/
private theorem setAverage_ball_div_four_le {f P Q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R lam K M T X c δ γ : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hX : 0 ≤ X) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hint : ∫ x in ball x₀ (R / 4), f x ≤
      4 / lam ^ 2 * (∫ x in ball x₀ (R / 2), P x) + M * ∫ x in ball x₀ (R / 2), Q x)
    (hP : ⨍ x in ball x₀ (R / 2), P x ≤ (2 * K) ^ 2 * lam ^ 2 * T * X)
    (hQ : ⨍ x in ball x₀ (R / 2), Q x ≤ (c * δ) ^ γ * X) :
    ⨍ x in ball x₀ (R / 4), f x ≤
      2 ^ (n + 1) * (4 * (2 * K) ^ 2 + M * c ^ γ) * ((T + δ ^ γ) * X) := by
  have h4 : 0 < volume.real (ball x₀ (R / 4)) := Metric.measureReal_ball_pos volume x₀ (by linarith)
  have h2 : volume.real (ball x₀ (R / 2)) = 2 ^ (n + 1) * volume.real (ball x₀ (R / 4)) := by
    rw [measureReal_def, measureReal_def, show R / 2 = 2 * (R / 4) by ring,
      volume.addHaar_ball_two_mul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ h4]
  rw [setAverage_eq, smul_eq_mul, h2, inv_mul_le_iff₀ (by positivity)] at hP hQ
  have hδγ : 0 ≤ δ ^ γ := Real.rpow_nonneg hδ γ
  rw [Real.mul_rpow hc hδ] at hQ
  refine hint.trans ?_
  have e : 4 / lam ^ 2 * (2 ^ (n + 1) * volume.real (ball x₀ (R / 4)) *
      ((2 * K) ^ 2 * lam ^ 2 * T * X)) = 4 * 2 ^ (n + 1) * volume.real (ball x₀ (R / 4)) *
        ((2 * K) ^ 2 * T * X) := by
    field_simp
  calc _ ≤ 4 / lam ^ 2 * (2 ^ (n + 1) * volume.real (ball x₀ (R / 4)) *
        ((2 * K) ^ 2 * lam ^ 2 * T * X)) + M * (2 ^ (n + 1) * volume.real (ball x₀ (R / 4)) *
          (c ^ γ * δ ^ γ * X)) := by gcongr
    _ ≤ _ := by
      rw [e]
      have : 0 ≤ 2 ^ (n + 1) * volume.real (ball x₀ (R / 4)) * X *
          (4 * (2 * K) ^ 2 * δ ^ γ + M * c ^ γ * T) := by positivity
      nlinarith

/-- *Putting back the datum near the ball.* For $`u, u_1 \in H^1_0(\Omega)` and a field {lean}`f`,
if $`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R)} \|1_\Omega \nabla u_1\|^2 \le G` and
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/4)} \|1_\Omega \nabla(u - u_1) - f\|^2 \le Y`, then
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/4)} \|1_\Omega \nabla u - f\|^2 \le 2 (4^{n+1} G + Y)` and
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R)} \|1_\Omega \nabla(u - u_1)\|^2 \le 2 \left(\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R)} \|1_\Omega \nabla u\|^2 + G\right)`.
-/
private theorem setAverage_norm_indicator_gradient_sub_sq_le_of_sub
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u u₁ : W1p0 volume Omega 2}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R G Y : ℝ} (hR : 0 < R)
    (hf : MemLp f 2 (volume.restrict (ball x₀ (R / 4))))
    (hG : ⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u₁ : W1p volume Omega 2)) x‖ ^ 2 ≤ G)
    (hY : ⨍ x in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x - f x‖ ^ 2 ≤ Y) :
    ⨍ x in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x - f x‖ ^ 2 ≤ 2 * (4 ^ (n + 1) * G + Y) ∧
      ⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x‖ ^ 2 ≤
      2 * ((⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) + G) := by
  have hsub := (ae_restrict_iff' Omega.isOpen.measurableSet).1
    (W1p.gradient_sub_ae (u : W1p volume Omega 2) (u₁ : W1p volume Omega 2))
  have hI₁ : ∀ s, IntegrableOn (fun x => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u₁ : W1p volume Omega 2)) x‖ ^ 2) s := fun s =>
    (W1p.integrable_norm_indicator_gradient_sq _).integrableOn
  have hI₃ : IntegrableOn (fun x => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x - f x‖ ^ 2)
      (ball x₀ (R / 4)) :=
    (((W1p.memLp_indicator_gradient _).restrict _).sub hf).integrable_norm_pow two_ne_zero
  have h1 := volume.setAverage_ball_div_le_pow_mul_setAverage_ball
    (.of_forall fun x => by positivity) hR
    (by norm_num : (1 : ℝ) ≤ 4) (hI₁ (ball x₀ R))
  rw [finrank_euclideanSpace_fin] at h1
  constructor
  · refine (setAverage_le_mul_add_of_ae_le (k := 2) (hI₁ _) hI₃
      (.of_forall fun x => by positivity) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hsub] with x hx
      by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      · simp only [Set.indicator_of_mem hxΩ, Submodule.coe_sub, hx hxΩ]
        rw [show W1p.gradient (u : W1p volume Omega 2) x - f x =
          W1p.gradient (u₁ : W1p volume Omega 2) x + (W1p.gradient (u : W1p volume Omega 2) x -
            W1p.gradient (u₁ : W1p volume Omega 2) x - f x) by abel]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
      · simp only [Set.indicator_of_notMem hxΩ, zero_sub, norm_neg]
        nlinarith [sq_nonneg ‖f x‖]
    · gcongr
      exact h1.trans (by gcongr)
  · exact setAverage_norm_indicator_sq_le_two_mul_add
      (hsub.mono fun x hx hxΩ => by simp only [Submodule.coe_sub, hx hxΩ, Pi.sub_apply])
      (W1p.memLp_indicator_gradient _) (W1p.memLp_indicator_gradient _) hG

/-- For a thick layer, $`\delta > 1/16`, the comparison holds with $`v = 0`: by doubling,
$`\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/4)} \|1_\Omega \nabla u\|^2 \le 4^{n+1} \mathop{-\!\!\!\!\!\!\int}_{B(x_0, R)} \|1_\Omega \nabla u\|^2`,
and $`1 \le (16 \delta)^{\gamma}`. -/
private theorem setAverage_ball_div_four_norm_indicator_gradient_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R δ γ T G : ℝ} (hR : 0 < R) (hδ : 1 / 16 < δ)
    (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hG : 0 ≤ G) :
    ⨍ x in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient u) x‖ ^ 2 ≤
      4 ^ (n + 1) * 16 ^ γ * ((T + δ ^ γ) * (⨍ x in ball x₀ R,
        ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (W1p.gradient u) x‖ ^ 2) +
          G) := by
  have h1 := volume.setAverage_ball_div_le_pow_mul_setAverage_ball
    (.of_forall fun x => by positivity) hR
    (by norm_num : (1 : ℝ) ≤ 4) (W1p.integrable_norm_indicator_gradient_sq u).integrableOn
    (x := x₀)
  rw [finrank_euclideanSpace_fin] at h1
  have h16 : 1 ≤ 16 ^ γ * δ ^ γ := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.one_le_rpow (by linarith) hγ
  set U := ⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (W1p.gradient u) x‖ ^ 2
  have hU : 0 ≤ U := average_nonneg fun x => by positivity
  have h16γ : (0 : ℝ) ≤ 16 ^ γ := by positivity
  refine h1.trans ?_
  have : U ≤ 16 ^ γ * ((T + δ ^ γ) * U + G) := by nlinarith [mul_nonneg hT hU]
  calc 4 ^ (n + 1) * U ≤ 4 ^ (n + 1) * (16 ^ γ * ((T + δ ^ γ) * U + G)) := by gcongr
    _ = _ := by ring

/-- The zero function of $`H^1(B(x_0, R/4))` vanishes off {lean}`H` and solves every homogeneous
equation on $`B(x_0, R/4) \cap H`, and comparing a field {lean}`f` with its gradient is comparing
{lean}`f` with $`0`. -/
private theorem value_zero_ae_and_setAverage_norm_sub_gradient_zero
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    (∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)), x ∉ H →
      W1p.value (0 : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) x = 0) ∧
    (∀ w : W1p0 volume (⟨ball x₀ (R / 4), isOpen_ball⟩ ⊓ H) 2,
      energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left (0 : W1p volume
        (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2))
        (w : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ ⊓ H) 2) = 0) ∧
    ⨍ x in ball x₀ (R / 4), ‖f x - W1p.gradient (0 : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) x‖ ^ 2 = ⨍ x in ball x₀ (R / 4), ‖f x‖ ^ 2 := by
  refine ⟨?_, fun w => by simp [energyFormH1_zero_left], ?_⟩
  · rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (ball x₀ (R / 4)))] with x hx _
    simpa using hx
  · have hg0 : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)),
        W1p.gradient (0 : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) x = 0 := by
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict (ball x₀ (R / 4)))] with x hx
      simpa using hx
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg0] with x hx
    rw [hx, sub_zero]

/-- If, inside a ball $`B(x_0, R)`, $`R > 0`, a set contains the part above the level $`\delta R` of
$`h(z) = \langle z - x_0, \nu \rangle` and lies above the level $`-\delta R`, then $`\delta \ge 0`:
otherwise the centre would lie in the set and below it. -/
private theorem nonneg_of_ball_inter_subset {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ} (hR : 0 < R)
    (hin : ball x₀ R ∩ {z | δ * R < ⟪z - x₀, ν⟫_ℝ} ⊆ Ω)
    (hout : ball x₀ R ∩ Ω ⊆ {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ}) : 0 ≤ δ := by
  by_contra hneg
  have hδR : δ * R < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hR
  have h := hout ⟨mem_ball_self hR, hin ⟨mem_ball_self hR, by simpa using hδR⟩⟩
  simp only [Set.mem_ofPred_eq, sub_self, inner_zero_left] at h
  linarith

/-- *The bound for a thin layer from Meyers' estimate.* With $`q = (2 + \varepsilon)/2`,
$`\gamma = 1/q'`, $`\theta = 1_{\Omega} \|a - A\|`,
$`T = \left(\mathop{-\!\!\!\!\!\!\int}_{B(x_0, R/2)} \theta / \lambda\right)^{\gamma}` and
$`0 \le \delta \le 1/16`, if {lean}`u₁` carries the datum near $`B_R`,
$`\mathop{-\!\!\!\!\!\!\int}_{B_R} \|1_\Omega \nabla u_1\|^2 \le G`, the field
$`g = 1_{\Omega} \nabla(u - u_1)` satisfies Meyers' bound on $`B_{R/2}`, and {lean}`v` satisfies the
flat comparison in integral form for $`u - u_1`, then
$`\mathop{-\!\!\!\!\!\!\int}_{B_{R/4}} \|1_\Omega \nabla u - \nabla v\|^2 \le (2 \cdot 4^{n+1} + 4 C_3 (2K + 2)) \left((T + \delta^{\gamma}) \mathop{-\!\!\!\!\!\!\int}_{B_R} \|1_\Omega \nabla u\|^2 + G\right)`
with $`C_3 = 2^{n+1} (4 (2K)^2 + M (3 \cdot 2^{n+3})^{\gamma}) C^{1/q}`. -/
private theorem setAverage_norm_indicator_gradient_sub_sq_le_of_setIntegral_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam K : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (hK : Lam ≤ K * lam)
    (ham : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam)
    {u u₁ : W1p0 volume Omega 2} {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ ε CM M G : ℝ}
    {v : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hR : 0 < R) (hν : ‖ν‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 16) (hε : 0 < ε) (hCM : 0 ≤ CM)
    (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hmem : MemLp ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)))
      (ENNReal.ofReal (2 + ε)) (volume.restrict (ball x₀ (R / 2))))
    (hmey : ⨍ x in ball x₀ (R / 2), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x‖ ^ (2 + ε) ≤
      CM * (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x‖ ^ 2) ^
          ((2 + ε) / 2))
    (hE₁ : ⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u₁ : W1p volume Omega 2)) x‖ ^ 2 ≤ G)
    (hint : ∫ x in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x -
          W1p.gradient v x‖ ^ 2 ≤
      4 / lam ^ 2 * (∫ x in ball x₀ (R / 2),
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x ^ 2 *
        ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x‖ ^ 2) +
      M * ∫ x in ball x₀ (R / 2),
        {z | ⟪z - x₀, ν⟫_ℝ ∈ Set.Ioo (-(δ * R)) (2 * (δ * R))}.indicator
          (fun y => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) y‖ ^ 2) x) :
    ⨍ x in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) x - W1p.gradient v x‖ ^ 2 ≤
      (2 * 4 ^ (n + 1) + 4 * (2 ^ (n + 1) *
          (4 * (2 * K) ^ 2 + M * (3 * 2 ^ (n + 3)) ^ ((2 + ε) / 2).conjExponent⁻¹) *
            CM ^ ((2 + ε) / 2)⁻¹) *
          (1 + 2 * (K + 1 / 2))) *
        ((((⨍ x in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x) / lam) ^
              ((2 + ε) / 2).conjExponent⁻¹ + δ ^ ((2 + ε) / 2).conjExponent⁻¹) *
          (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) + G) := by
  have hq : ((2 + ε) / 2).HolderConjugate ((2 + ε) / 2).conjExponent :=
    Real.HolderConjugate.conjExponent (by linarith)
  have hγ0 : 0 < ((2 + ε) / 2).conjExponent⁻¹ := inv_pos.2 hq.symm.pos
  obtain ⟨hθ, hθm⟩ := indicator_norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable
    ha hA ham Omega.isOpen.measurableSet
  obtain ⟨hT0, hT⟩ := rpow_setAverage_div_le_two_mul (x₀ := x₀) ha.pos ha.le hK (half_pos hR)
    hγ0.le (inv_le_one_of_one_le₀ hq.symm.lt.le) hθm.restrict (.of_forall hθ)
  have hδγ0 := Real.rpow_nonneg hδ0 ((2 + ε) / 2).conjExponent⁻¹
  have hX : 0 ≤ CM ^ ((2 + ε) / 2)⁻¹ * ⨍ x in ball x₀ R,
      ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (W1p.gradient
        ((u - u₁ : W1p0 volume Omega 2) : W1p volume Omega 2)) x‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hCM _) (average_nonneg fun x => by positivity)
  have h4 := setAverage_ball_div_four_le hR ha.pos hM hT0 hX (by positivity) hδ0 hint
    (setAverage_sq_mul_norm_sq_le_of_setAverage_rpow_le (M := 2 * K) hε hCM ha.pos
      (by nlinarith [ha.pos, ha.le]) hθm.restrict
      (.of_forall fun x => ⟨(hθ x).1, (hθ x).2.trans (by linarith)⟩) hmem hmey)
    (setAverage_indicator_norm_sq_le_of_setAverage_rpow_le hν hR hδ0 hε hCM hmem hmey)
  obtain ⟨h5, h6⟩ := setAverage_norm_indicator_gradient_sub_sq_le_of_sub hR (Lp.memLp _) hE₁ h4
  exact le_mul_add_of_le_two_mul_add (by positivity)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hCM _)) (add_nonneg hT0 hδγ0)
    (by linarith [Real.rpow_le_one hδ0 (by linarith : δ ≤ 1) hγ0.le])
    (average_nonneg fun x => by positivity) hG (h5.trans_eq (by ring)) h6

/-- *Comparison with a flat problem at a flat boundary piece.* For a bound {lean}`K` on the
ellipticity ratio and an exterior density $`\kappa > 0` there are an exponent $`\gamma > 0` and a
constant $`C`, depending only on {lean}`n`, {lean}`K` and {lean}`κ`, with the following property.
Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, of finite measure, with
$`\kappa |B(z, r)| \le |B(z, r) \setminus \Omega|` for $`z \notin \Omega` and $`0 < r \le r_0`. Let
$`a` be measurable and uniformly elliptic on $`\Omega` with constants
$`0 < \lambda \le \Lambda \le K \lambda`, let $`A` be a constant matrix, uniformly elliptic on
$`\Omega` with the same constants, and let $`u \in H^1_0(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`. Let
$`B_R = B(x_0, R)` with $`R \le r_0`, let $`\nu` be a unit vector and
$`h(z) = \langle z - x_0, \nu \rangle`, and suppose that $`\Omega` is trapped between two
hyperplanes at distance $`\delta R` from $`x_0` inside $`B_R`:
$`B_R \cap \{h > \delta R\} \subseteq \Omega \subseteq \{h > -\delta R\}` within $`B_R`. Then, for
the half-space $`H = \{h > \delta R\}`, there is $`v \in H^1(B_{R/4})` vanishing on
$`B_{R/4} \setminus H` and solving the frozen problem $`-\partial_i(A^{ij} \partial_j v) = 0` weakly
on $`B_{R/4} \cap H`, with

$`\mathop{-\!\!\!\!\!\!\int}_{B_{R/4}} \|1_\Omega \nabla u - \nabla v\|^2`
$`\le C \left(\left(\left(\mathop{-\!\!\!\!\!\!\int}_{B_{R/2}} 1_\Omega \theta / \lambda\right)^{\gamma} + \delta^{\gamma}\right) \mathop{-\!\!\!\!\!\!\int}_{B_R} \|1_\Omega \nabla u\|^2 + \lambda^{-2} \mathop{-\!\!\!\!\!\!\int}_{B_R} \|1_\Omega G\|^2\right)`,

where $`\theta(x) = \|a(x) - A\|` in the operator norm of the attached bilinear forms. -/
theorem exists_ae_eq_zero_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le
    (K : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ,
      ∀ {Omega H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {r₀ : ℝ} {x₀ ν : EuclideanSpace ℝ (Fin (n + 1))} {R δ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ r, 0 < r → r ≤ r₀ →
        κ * volume.real (ball z r) ≤
          volume.real (ball z r \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      R ≤ r₀ → ‖ν‖ = 1 → (∀ z, z ∈ H ↔ δ * R < ⟪z - x₀, ν⟫_ℝ) →
      ball x₀ R ∩ {z | δ * R < ⟪z - x₀, ν⟫_ℝ} ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ} →
      ∃ v : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        (∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)), x ∉ H → W1p.value v x = 0) ∧
        (∀ w : W1p0 volume (⟨ball x₀ (R / 4), isOpen_ball⟩ ⊓ H) 2,
          energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left v)
            (w : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ ⊓ H) 2) = 0) ∧
        ⨍ x in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) x - W1p.gradient v x‖ ^ 2 ≤
          C * ((((⨍ x in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
                (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x) / lam) ^ γ +
              δ ^ γ) *
              (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
                (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) +
            (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G x‖ ^ 2) /
              lam ^ 2) := by
  obtain ⟨ε, hε, CM, hCM, hMey⟩ :=
    exists_memLp_and_setAverage_norm_indicator_gradient_rpow_le (n := n) K hκ
  obtain ⟨M, hM, hD⟩ :=
    exists_value_eq_zero_setIntegral_ball_norm_indicator_gradient_sub_sq_le (n := n) K
  have hq := Real.HolderConjugate.conjExponent (show 1 < (2 + ε) / 2 by linarith)
  set γ := ((2 + ε) / 2).conjExponent⁻¹
  have hγ0 : 0 < γ := inv_pos.2 hq.symm.pos
  set C₃ := 2 ^ (n + 1) * (4 * (2 * K) ^ 2 + M * (3 * 2 ^ (n + 3)) ^ γ) * CM ^ ((2 + ε) / 2)⁻¹
  refine ⟨γ, hγ0, 2 * 4 ^ (n + 1) + 4 * C₃ * (1 + 2 * (K + 1 / 2)) + 4 ^ (n + 1) * 16 ^ γ, ?_⟩
  intro Omega H a A lam Lam G u r₀ x₀ ν R δ ha hK ham hA hfin hG hu hdens hR hν hH hin hout
  obtain ⟨hv0, hvA, hv⟩ := value_zero_ae_and_setAverage_norm_sub_gradient_zero (H := H) A x₀ R
    ((Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (W1p.gradient (u : W1p volume Omega 2)))
  rcases le_or_gt R 0 with hR0 | hR0
  · -- For `R ≤ 0` every ball is empty and every average vanishes.
    refine ⟨0, hv0, hvA, ?_⟩
    simp only [ball_eq_empty.2 hR0, ball_eq_empty.2 (by linarith : R / 4 ≤ 0),
      Measure.restrict_empty, average_zero_measure, zero_div, mul_zero, add_zero, le_refl]
  have hδ0 := nonneg_of_ball_inter_subset hR0 hin hout
  obtain ⟨hθ, hθm⟩ := indicator_norm_matrixBilinearForm_sub_le_two_mul_and_aestronglyMeasurable
    ha hA ham Omega.isOpen.measurableSet
  obtain ⟨hT0, -⟩ := rpow_setAverage_div_le_two_mul (x₀ := x₀) ha.pos ha.le hK (half_pos hR0)
    hγ0.le (inv_le_one_of_one_le₀ hq.symm.lt.le) hθm.restrict (.of_forall hθ)
  have hG0 : 0 ≤ (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G x‖ ^
      2) / lam ^ 2 := div_nonneg (average_nonneg fun x => by positivity) (sq_nonneg _)
  have hX : 0 ≤ (((⨍ x in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (fun y => ‖matrixBilinearForm (a y) - matrixBilinearForm A‖) x) / lam) ^ γ + δ ^ γ) *
        (⨍ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (W1p.gradient (u : W1p volume Omega 2)) x‖ ^ 2) + (⨍ x in ball x₀ R,
            ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G x‖ ^ 2) / lam ^ 2 :=
    add_nonneg (mul_nonneg (add_nonneg hT0 (Real.rpow_nonneg hδ0 γ))
      (average_nonneg fun x => by positivity)) hG0
  rcases le_or_gt δ (1 / 16) with hδ | hδ
  · -- Split off the datum near `B_R`, then compare the rest with a flat problem.
    obtain ⟨u₁, hE₁, hu₂⟩ :=
      exists_setAverage_le_and_forall_energyFormH1_sub_eq ha ham hfin hG hu x₀ R
    have hF0 : ∀ x ∈ ball x₀ R, (ball x₀ R).indicator G x - G x = 0 := fun x hx => by simp [hx]
    have hFm := (hG.indicator (measurableSet_ball (x := x₀) (ε := R)).nullMeasurableSet).sub hG
    obtain ⟨hmem, hmey⟩ := hMey ha hK ham hFm hu₂ hdens hR hF0
    obtain ⟨v, hv, hvA, hint⟩ := hD ha hK ham hA hFm hu₂ hF0 hν hδ0 hδ hH hin hout hR0
    exact ⟨v, hv, hvA, (setAverage_norm_indicator_gradient_sub_sq_le_of_setIntegral_le ha hK ham
      hA hR0 hν hδ0 hδ hε hCM hM hG0 hmem hmey hE₁ hint).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hX)⟩
  · -- A thick layer: `v = 0` will do.
    refine ⟨0, hv0, hvA, hv.trans_le ((setAverage_ball_div_four_norm_indicator_gradient_sq_le
      (u : W1p volume Omega 2) hR0 hδ hγ0.le hT0 hG0).trans (mul_le_mul_of_nonneg_right ?_ hX))⟩
    have hK1 : 1 ≤ K := (le_mul_iff_one_le_left ha.pos).1 (ha.le.trans hK)
    have : 0 ≤ 4 * C₃ * (1 + 2 * (K + 1 / 2)) := by positivity
    linarith [(by positivity : (0 : ℝ) ≤ 2 * 4 ^ (n + 1))]

end PDE

end TauCeti
