/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Order.Monotone.Basic
import TauCeti.Topology.Constructions.SumProd
import scripts.DocRoles

set_option doc.verso true

/-!
# The action shift of continuation cylinders for arbitrary homotopies

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M` and $`G_z`,
$`z = (s, t)`, a $`C^1` family of Hamiltonians. A continuation cylinder for $`G` solves the Floer
equation $`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0`, the inhomogeneous equation of the
perturbation $`K = G_z dt`, whose curvature is $`\partial_s G`. By the energy identity
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`),
the capped action of the loop at $`s = b`, for the Hamiltonian $`G(b, \cdot)`, is the capped action
of the loop at $`s = a`, for $`G(a, \cdot)` and with the cap carried along the cylinder, minus the
energy and minus the integral of $`\partial_s G` along $`u`. Since the energy of a solution is
nonnegative, every upper bound for $`-\partial_s G` along $`u` bounds the increase of the action
from $`s = a` to $`s = b`. This file records the three forms of this bound used for the action
filtration of continuation maps, which hold for any homotopy, not only for the linear one of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold`.

* *Arbitrary homotopies.* If $`-\partial_s G(s, t, x) \le c(s)` along $`u`, the action increases by
  at most $`\int_a^b c`. On a compact manifold the best choice is
  $`c(s) = \max_{t, x} (-\partial_s G)(s, t, x)`, and $`c = 0` for a homotopy that is monotone in
  $`s`, which therefore preserves the action filtration.
* *Reparametrized paths.* If $`G(s, t) = K(\beta(s), t)` for a $`C^1` path $`K_{\vartheta}` of
  Hamiltonians and a monotone $`C^1` reparametrization $`\beta`, and
  $`-\partial_{\vartheta} K(\vartheta, t, x) \le k(t)` along $`u`, the action increases by at most
  $`(\beta(b) - \beta(a)) \int_0^1 k`. For $`\beta` running from $`0` to $`1` the bound is
  $`\int_0^1 k`, independent of the profile $`\beta` and of the length of the cylinder; the best
  choice is $`k(t) = \max_{\vartheta, x} (-\partial_{\vartheta} K)(\vartheta, t, x)`.
* *Paths close to the linear one.* If moreover $`\partial_{\vartheta} K \ge K_1 - K_0 - \varepsilon`
  along $`u` and $`K_0 - K_1 \le h`, the action increases by at most $`\int_0^1 h + \varepsilon`.
  For the linear path $`K_{\vartheta} = K_0 + \vartheta (K_1 - K_0)` this holds with
  $`\varepsilon = 0`, which is the linear-homotopy estimate.

Each of the three bounds is stated for the capped action {name}`TauCeti.cylinderAction` of an
arbitrary nondegenerate form, with the cap carried along the cylinder, and for the action
{name}`TauCeti.contractibleLoopAction` of contractible loops of a weakly exact form. The capped
forms of the exact estimate and of the monotone case are also here; their contractible forms are
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral)}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral`
and
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone)}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone`,
in {module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction`. The underlying estimates of the
integrated curvature along a map are {name}`TauCeti.Floer.neg_setIntegral_fderiv_le_setIntegral`,
also in {module}`TauCeti.Geometry.Symplectic.Floer.CylinderAction`, and
{forward}`TauCeti.Floer.neg_setIntegral_fderiv_reparam_le` and
{forward}`TauCeti.Floer.neg_setIntegral_fderiv_reparam_le_integral_add`, here. For a homotopy
constant in $`s` outside $`[a, b]`, the curvature vanishes outside $`[a, b] \times \mathbb{R}`
({forward}`TauCeti.Floer.fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc`), so along a $`C^1`
map it is integrable over the strip $`\mathbb{R} \times [0, 1]`, with its integral over
$`[a, b] \times [0, 1]`.

The end $`s = a` is the input of the continuation map and $`s = b` its output. Barraud, Damian,
Humilière and Oancea state the same estimates with the two ends exchanged, for continuation maps
running from the positive to the negative end.

## Main results

* {forward}`TauCeti.Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod`,
  {forward}`TauCeti.Floer.integrableOn_univ_prod_fderiv`: the curvature of a homotopy constant
  outside $`[a, b]` is integrable over the strip, with its integral over $`[a, b] \times [0, 1]`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_sub_integral`:
  the capped action at $`s = b` is at most the capped action at $`s = a` minus the integrated
  curvature.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_of_monotone`:
  monotone homotopies do not increase the capped action.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_integral`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_integral)}`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_integral`:
  arbitrary homotopies increase the action by at most $`\int_a^b c`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_reparam`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_reparam)}`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_reparam`:
  reparametrized paths increase the action by at most $`(\beta(b) - \beta(a)) \int_0^1 k`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_integral_add_of_reparam)}`IsNondegenerate.cylinderAction_le_cylinderAction_add_integral_add_of_reparam`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_integral_add_of_reparam)}`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_integral_add_of_reparam`:
  paths $`\varepsilon`-close to the linear one increase the action by at most
  $`\int_0^1 h + \varepsilon`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollaries 3.24
  and 3.25.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
-/

public section

open Function MeasureTheory Set Real
open scoped Manifold

namespace TauCeti

namespace Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] {u : ℝ × ℝ → M}
  {a b : ℝ}

/-- *The integrated curvature of a reparametrized path along a map.* Let $`K_w`,
$`w = (\vartheta, t)`, be a $`C^1` family of Hamiltonians on a manifold, {lean}`β` a monotone $`C^1`
reparametrization and {lean}`u` a $`C^1` map. If
$`-\partial_{\vartheta} K(\beta(s), t, u(s, t)) \le k(t)` on $`[a, b] \times [0, 1]` for a function
{lean}`k` integrable on $`[0, 1]`, then minus the integral of the curvature
$`\partial_s G = \beta'(s) \partial_{\vartheta} K(\beta(s), t)` of the homotopy
$`G(s, t) = K(\beta(s), t)` along {lean}`u` over the rectangle is at most
$`(\beta(b) - \beta(a)) \int_0^1 k`. -/
theorem neg_setIntegral_fderiv_reparam_le {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hab : a ≤ b) {k : ℝ → ℝ}
    (hk : IntegrableOn k (Icc 0 1))
    (hKk : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) ≤ k z.2) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ K (β w.1, w.2) (u z)) z stdComplexLineReal ≤
      (β b - β a) * ∫ t in Icc 0 1, k t := by
  have hKu : ContDiff ℝ 1 (uncurry fun (z w : ℝ × ℝ) ↦ K w (u z)) :=
    contMDiff_iff_contDiff.mp (hK.comp (contDiff_snd.contMDiff.prodMk
      (hu.comp contDiff_fst.contMDiff)))
  have hd (z : ℝ × ℝ) : ContDiff ℝ 1 fun w ↦ K w (u z) :=
    hKu.comp (contDiff_const.prodMk contDiff_id)
  have hp : ContDiff ℝ 1 fun w : ℝ × ℝ ↦ (β w.1, w.2) := (hβ.comp contDiff_fst).prodMk contDiff_snd
  -- The `ϑ`-derivative of `K` at `(β(s), t)`, as a partial derivative of a `C¹` function.
  have hθ (z : ℝ × ℝ) : deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) =
      fderiv ℝ (fun w ↦ K w (u z)) (β z.1, z.2) (1, 0) :=
    (fderiv_apply_mk_one_zero (z := (β z.1, z.2)) ((hd z).differentiable one_ne_zero _)).symm
  -- The chain rule: `∂_s G = β'(s) ∂_ϑ K(β(s), t)`.
  have hcurv (z : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ K (β w.1, w.2) (u z)) z stdComplexLineReal =
        deriv β z.1 * deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) := by
    rw [stdComplexLineReal_eq,
      fderiv_apply_mk_one_zero (u := fun w ↦ K (β w.1, w.2) (u z))
        ((((hd z).comp hp).differentiable one_ne_zero) z), mul_comm]
    exact deriv_comp (h₂ := fun θ ↦ K (θ, z.2) (u z)) z.1
      ((((hd z).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) _)
      ((hβ.differentiable one_ne_zero) z.1)
  have hf : Continuous fun z : ℝ × ℝ ↦ deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) := by
    simp only [hθ]
    exact (Continuous.fderiv_one hKu ((hβ.continuous.comp continuous_fst).prodMk
      continuous_snd)).clm_apply continuous_const
  simp only [hcurv]
  have hle := neg_mul_setIntegral_le_setIntegral_deriv_mul hβ hβm hab hf.continuousOn hk
    fun z hz ↦ neg_le.mp (hKk z hz)
  linarith

/-- *The integrated curvature of a path close to the linear one.* Under the hypotheses of
{name}`TauCeti.Floer.neg_setIntegral_fderiv_reparam_le`, with $`\beta(a) = 0` and $`\beta(b) = 1`,
suppose that $`\partial_{\vartheta} K \ge K(1, \cdot) - K(0, \cdot) - \varepsilon` at
$`(\beta(s), t, u(s, t))` and that $`K(0, t, u(s, t)) - K(1, t, u(s, t)) \le h(t)`, on
$`[a, b] \times [0, 1]`, for a function {lean}`h` integrable on $`[0, 1]`. Then minus the integral
of the curvature of $`G(s, t) = K(\beta(s), t)` along {lean}`u` over the rectangle is at most
$`\int_0^1 h + \varepsilon`. -/
theorem neg_setIntegral_fderiv_reparam_le_integral_add {K : ℝ × ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβa : β a = 0) (hβb : β b = 1) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hab : a ≤ b) {ε : ℝ} (hε : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      K (1, z.2) (u z) - K (0, z.2) (u z) - ε ≤ deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1))
    {h : ℝ → ℝ} (hhi : IntegrableOn h (Icc 0 1))
    (hh : ∀ z ∈ Icc a b ×ˢ Icc 0 1, K (0, z.2) (u z) - K (1, z.2) (u z) ≤ h z.2) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ K (β w.1, w.2) (u z)) z stdComplexLineReal ≤
      (∫ t in Icc 0 1, h t) + ε := by
  have hε' : IntegrableOn (fun _ ↦ ε) (Icc (0 : ℝ) 1) := integrableOn_const measure_Icc_lt_top.ne
  simpa [hβa, hβb, integral_add hhi hε'] using
    neg_setIntegral_fderiv_reparam_le (k := fun t ↦ h t + ε) hK hβ hβm hu hab (hhi.add hε')
      fun z hz ↦ by linarith [hε z hz, hh z hz]

section ConstantOutside

variable {X : Type*} {G : ℝ × ℝ → X → ℝ} {H₀ H₁ : ℝ → X → ℝ}

/-- *The curvature of a homotopy constant outside $`[a, b]`.* If $`G(s, \cdot) = H_0` for $`s \le a`
and $`G(s, \cdot) = H_1` for $`s \ge b`, then the $`s`-derivative $`\partial_s G(z, x)` vanishes at
every $`z = (s, t)` with $`s \notin [a, b]`. -/
theorem fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t) (x : X)
    {z : ℝ × ℝ} (hz : z.1 ∉ Icc a b) :
    fderiv ℝ (fun w ↦ G w x) z stdComplexLineReal = 0 := by
  rcases not_and_or.mp hz with hz | hz
  · -- Near `z` the homotopy is `H₀`, which does not depend on `s`.
    rw [(eventuallyEq_comp_snd_of_lt (f := fun w ↦ G w x)
      (fun s hs t ↦ congrFun (hG₀ s hs t) x) (not_le.mp hz)).fderiv_eq,
      fderiv_cylindrical_apply_stdComplexLineReal]
  · -- Near `z` the homotopy is `H₁`, which does not depend on `s`.
    rw [(eventuallyEq_comp_snd_of_gt (f := fun w ↦ G w x)
      (fun s hs t ↦ congrFun (hG₁ s hs t) x) (not_le.mp hz)).fderiv_eq,
      fderiv_cylindrical_apply_stdComplexLineReal]

/-- *The integrated curvature of a homotopy constant outside $`[a, b]`.* If $`G(s, \cdot) = H_0` for
$`s \le a` and $`G(s, \cdot) = H_1` for $`s \ge b`, the integral of $`\partial_s G` along a map
{lean}`u` over the strip $`\mathbb{R} \times [0, 1]` is its integral over the rectangle
$`[a, b] \times [0, 1]`. -/
theorem setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t) (u : ℝ × ℝ → X) :
    ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal =
      ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
    (prod_mono (subset_univ _) le_rfl) fun _ hz ↦
      fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc hG₀ hG₁ _ fun h ↦ hz.2 ⟨h, hz.1.2⟩

/-- A reparametrization {lean}`β` with $`\beta = 0` on $`(-\infty, a]` and $`\beta = 1` on
$`[b, \infty)` forces $`a \le b`, and the homotopy $`K(\beta(s), t)` is then $`K(0, \cdot)` for
$`s \le a` and $`K(1, \cdot)` for $`s \ge b`. -/
theorem le_and_reparam_eq {K : ℝ × ℝ → X} {β : ℝ → ℝ} (hβ₀ : ∀ s ≤ a, β s = 0)
    (hβ₁ : ∀ s ≥ b, β s = 1) :
    a ≤ b ∧ (∀ s ≤ a, ∀ t, K (β s, t) = K (0, t)) ∧ ∀ s ≥ b, ∀ t, K (β s, t) = K (1, t) := by
  exact ⟨le_of_forall_le_eq_of_forall_ge_eq hβ₀ hβ₁ zero_ne_one, fun s hs t ↦ by rw [hβ₀ s hs],
    fun s hs t ↦ by rw [hβ₁ s hs]⟩

end ConstantOutside

/-- *The curvature of a homotopy constant outside $`[a, b]` is integrable.* If {lean}`G` is a $`C^1`
family of Hamiltonians with $`G(s, \cdot) = H_0` for $`s \le a` and $`G(s, \cdot) = H_1` for
$`s \ge b`, then $`\partial_s G` along a $`C^1` map {lean}`u` is integrable over the strip
$`\mathbb{R} \times [0, 1]`. -/
theorem integrableOn_univ_prod_fderiv {G : ℝ × ℝ → M → ℝ} {H₀ H₁ : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t) :
    IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal)
      ((univ : Set ℝ) ×ˢ Icc 0 1) :=
  ((continuous_fderiv_of_contMDiff hu hG).clm_apply continuous_const).integrableOn_Icc_prod_Icc
    |>.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) fun _ hz ↦
      fderiv_apply_stdComplexLineReal_eq_zero_of_notMem_Icc hG₀ hG₁ _ fun h ↦ hz.2 ⟨h, hz.1.2⟩

end Floer

namespace SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
  {G K : ℝ × ℝ → M → ℝ} {u v : ℝ × ℝ → M} {a b : ℝ}

/-! ### The capped action -/

/-- *The capped action estimate along a continuation cylinder.* Let {lean}`ω` be a nondegenerate
two-form on a finite-dimensional manifold, $`G_z` a $`C^1` family of Hamiltonians, {lean}`u` a
$`C^1` map and {lean}`v` a $`C^1` map with $`v (0, \cdot) = u (b, \cdot)`. If {lean}`u` solves the
Floer equation $`\partial_s u + J_z (\partial_t u - X_{G_z}(u)) = 0` on $`[a, b] \times [0, 1]`,
with almost complex structures {lean}`J` at $`z` on $`T_{u z} M` tamed by {lean}`ω`, then the action
of $`\gamma_b = u(b, \cdot)` for $`G(b, \cdot)` measured against {lean}`v` is at most the action of
$`\gamma_a = u(a, \cdot)` for $`G(a, \cdot)` measured against the glued map $`w \# v`, minus the
integral of the curvature $`\partial_s G` along {lean}`u`. Here $`w \# v`
({name}`TauCeti.rectangleTrans`) glues {lean}`u` on $`[a, b] \times [0, 1]`, rescaled to
$`[0, 1] \times [0, 1]`, to {lean}`v`. When {lean}`v` is a cap of $`\gamma_b`, both actions are
capped actions. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_sub_integral (hω : ω.IsNondegenerate)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hab : a ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    cylinderAction ω.val (fun t ↦ G (b, t)) v ≤
      cylinderAction ω.val (fun t ↦ G (a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have h := hω.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral hG hu hab hv hv₀
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- *Monotone homotopies do not increase the capped action.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_sub_integral`, if
every $`s \mapsto G_{(s, t)}(x)` is monotone, then the action of $`\gamma_b` for $`G(b, \cdot)`
measured against {lean}`v` is at most the action of $`\gamma_a` for $`G(a, \cdot)` measured against
$`w \# v`. So continuation maps along monotone homotopies preserve the action filtration. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_of_monotone (hω : ω.IsNondegenerate)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hab : a ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    cylinderAction ω.val (fun t ↦ G (b, t)) v ≤
      cylinderAction ω.val (fun t ↦ G (a, t))
        (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) := by
  have h := hω.cylinderAction_le_cylinderAction_sub_integral hG hu hab hv hv₀ J hJ hfloer
  have hc := neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG hu integrableOn_zero
    fun z _ ↦ neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- *The capped action shift of an arbitrary homotopy.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_sub_integral`, if
$`-\partial_s G(s, t, u(s, t)) \le c(s)` on $`[a, b] \times [0, 1]` for a function {lean}`c`
integrable on $`[a, b]`, then the action of $`\gamma_b` for $`G(b, \cdot)` measured against
{lean}`v` is at most the action of $`\gamma_a` for $`G(a, \cdot)` measured against $`w \# v` plus
$`\int_a^b c`. On a compact manifold one may take $`c(s) = \max_{t, x} (-\partial_s G)(s, t, x)`. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_integral (hω : ω.IsNondegenerate)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hab : a ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {c : ℝ → ℝ} (hc : IntegrableOn c (Icc a b))
    (hGc : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun s ↦ G (s, z.2) (u z)) z.1 ≤ c z.1) :
    cylinderAction ω.val (fun t ↦ G (b, t)) v ≤
      cylinderAction ω.val (fun t ↦ G (a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        ∫ s in Icc a b, c s := by
  have h := hω.cylinderAction_le_cylinderAction_sub_integral hG hu hab hv hv₀ J hJ hfloer
  linarith [neg_setIntegral_fderiv_le_setIntegral hG hu hc hGc]

/-- *The capped action shift of a reparametrized path.* Let $`K_w`, $`w = (\vartheta, t)`, be a
$`C^1` family of Hamiltonians, {lean}`β` a monotone $`C^1` reparametrization and
$`G(s, t) = K(\beta(s), t)`. Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_sub_integral` for
$`G`, if $`-\partial_{\vartheta} K(\beta(s), t, u(s, t)) \le k(t)` on $`[a, b] \times [0, 1]` for a
function {lean}`k` integrable on $`[0, 1]`, then the action of $`\gamma_b` for $`K(\beta(b), \cdot)`
measured against {lean}`v` is at most the action of $`\gamma_a` for $`K(\beta(a), \cdot)` measured
against $`w \# v` plus $`(\beta(b) - \beta(a)) \int_0^1 k`. For $`\beta(a) = 0` and $`\beta(b) = 1`
the shift is at most $`\int_0^1 k`, whatever the profile {lean}`β`; on a compact manifold one may
take $`k(t) = \max_{\vartheta, x} (-\partial_{\vartheta} K)(\vartheta, t, x)`. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_of_reparam (hω : ω.IsNondegenerate)
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hab : a ≤ b)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 1))
    (hKk : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) ≤ k z.2) :
    cylinderAction ω.val (fun t ↦ K (β b, t)) v ≤
      cylinderAction ω.val (fun t ↦ K (β a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        (β b - β a) * ∫ t in Icc 0 1, k t := by
  have h := hω.cylinderAction_le_cylinderAction_sub_integral (contMDiff_uncurry_reparam hβ hK) hu
    hab hv hv₀ J hJ hfloer
  linarith [neg_setIntegral_fderiv_reparam_le hK hβ hβm hu hab hk hKk]

/-- *The capped action shift of a path close to the linear one.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_reparam`, with
$`\beta(a) = 0` and $`\beta(b) = 1`, suppose that
$`\partial_{\vartheta} K \ge K(1, \cdot) - K(0, \cdot) - \varepsilon` at $`(\beta(s), t, u(s, t))`
and that $`K(0, t, u(s, t)) - K(1, t, u(s, t)) \le h(t)`, on $`[a, b] \times [0, 1]`, for a function
{lean}`h` integrable on $`[0, 1]`. Then the action of $`\gamma_b` for $`K(1, \cdot)` measured
against {lean}`v` is at most the action of $`\gamma_a` for $`K(0, \cdot)` measured against $`w \# v`
plus $`\int_0^1 h + \varepsilon`. A path {lean}`ε`-close in $`C^1` to the linear path from
$`K(0, \cdot)` to $`K(1, \cdot)` satisfies the first hypothesis. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_integral_add_of_reparam
    (hω : ω.IsNondegenerate) (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K))
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (hβm : Monotone β) (hβa : β a = 0) (hβb : β b = 1)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hab : a ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {ε : ℝ} (hε : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      K (1, z.2) (u z) - K (0, z.2) (u z) - ε ≤ deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1))
    {h : ℝ → ℝ} (hhi : IntegrableOn h (Icc 0 1))
    (hh : ∀ z ∈ Icc a b ×ˢ Icc 0 1, K (0, z.2) (u z) - K (1, z.2) (u z) ≤ h z.2) :
    cylinderAction ω.val (fun t ↦ K (1, t)) v ≤
      cylinderAction ω.val (fun t ↦ K (0, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        (∫ t in Icc 0 1, h t) + ε := by
  have h' := hω.cylinderAction_le_cylinderAction_sub_integral (contMDiff_uncurry_reparam hβ hK) hu
    hab hv hv₀ J hJ hfloer
  simp only [hβa, hβb] at h'
  linarith [neg_setIntegral_fderiv_reparam_le_integral_add hK hβ hβm hβa hβb hu hab hε hhi hh]

/-! ### The action of contractible loops -/

/-- *The action shift of an arbitrary homotopy for contractible loops.* Under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral`,
if $`-\partial_s G(s, t, u(s, t)) \le c(s)` on $`[a, b] \times [0, 1]` for a function {lean}`c`
integrable on $`[a, b]`, then the action of the loop at $`s = b` for $`G(b, \cdot)` is at most that
of the loop at $`s = a` for $`G(a, \cdot)` plus $`\int_a^b c`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_integral
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hab : a ≤ b)
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0)
    {c : ℝ → ℝ} (hc : IntegrableOn c (Icc a b))
    (hGc : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun s ↦ G (s, z.2) (u z)) z.1 ≤ c z.1) :
    contractibleLoopAction ω.val (fun t ↦ G (b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ G (a, t)) (fun t ↦ u (a, t)) +
        ∫ s in Icc a b, c s := by
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe hG hu hper hab hv
    J hJ hfloer
  linarith [neg_setIntegral_fderiv_le_setIntegral hG (hu.of_le one_le_two) hc hGc]

/-- *The action shift of a reparametrized path for contractible loops.* Let $`K_w`,
$`w = (\vartheta, t)`, be a $`C^1` family of Hamiltonians, {lean}`β` a monotone $`C^1`
reparametrization and $`G(s, t) = K(\beta(s), t)`. Under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral`
for $`G`, if $`-\partial_{\vartheta} K(\beta(s), t, u(s, t)) \le k(t)` on $`[a, b] \times [0, 1]`
for a function {lean}`k` integrable on $`[0, 1]`, then the action of the loop at $`s = b` for
$`K(\beta(b), \cdot)` is at most that of the loop at $`s = a` for $`K(\beta(a), \cdot)` plus
$`(\beta(b) - \beta(a)) \int_0^1 k`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_reparam
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hab : a ≤ b)
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {k : ℝ → ℝ} (hk : IntegrableOn k (Icc 0 1))
    (hKk : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1) ≤ k z.2) :
    contractibleLoopAction ω.val (fun t ↦ K (β b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ K (β a, t)) (fun t ↦ u (a, t)) +
        (β b - β a) * ∫ t in Icc 0 1, k t := by
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe
    (contMDiff_uncurry_reparam hβ hK) hu hper hab hv J hJ hfloer
  linarith [neg_setIntegral_fderiv_reparam_le hK hβ hβm (hu.of_le one_le_two) hab hk hKk]

/-- *The action shift of a path close to the linear one, for contractible loops.* Under the
hypotheses of
{name}`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_reparam`, with
$`\beta(a) = 0` and $`\beta(b) = 1`, suppose that
$`\partial_{\vartheta} K \ge K(1, \cdot) - K(0, \cdot) - \varepsilon` at $`(\beta(s), t, u(s, t))`
and that $`K(0, t, u(s, t)) - K(1, t, u(s, t)) \le h(t)`, on $`[a, b] \times [0, 1]`, for a function
{lean}`h` integrable on $`[0, 1]`. Then the action of the loop at $`s = b` for $`K(1, \cdot)` is at
most that of the loop at $`s = a` for $`K(0, \cdot)` plus $`\int_0^1 h + \varepsilon`. -/
theorem
    IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_integral_add_of_reparam
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hβa : β a = 0) (hβb : β b = 1) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hab : a ≤ b)
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (K (β z.1, z.2)) (u z)) = 0)
    {ε : ℝ} (hε : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      K (1, z.2) (u z) - K (0, z.2) (u z) - ε ≤ deriv (fun θ ↦ K (θ, z.2) (u z)) (β z.1))
    {h : ℝ → ℝ} (hhi : IntegrableOn h (Icc 0 1))
    (hh : ∀ z ∈ Icc a b ×ˢ Icc 0 1, K (0, z.2) (u z) - K (1, z.2) (u z) ≤ h z.2) :
    contractibleLoopAction ω.val (fun t ↦ K (1, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ K (0, t)) (fun t ↦ u (a, t)) +
        (∫ t in Icc 0 1, h t) + ε := by
  have h' := hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe
    (contMDiff_uncurry_reparam hβ hK) hu hper hab hv J hJ hfloer
  simp only [hβa, hβb] at h'
  linarith [neg_setIntegral_fderiv_reparam_le_integral_add hK hβ hβm hβa hβb (hu.of_le one_le_two)
    hab hε hhi hh]

end SmoothTwoForm

end TauCeti
