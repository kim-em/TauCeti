/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Bregman
public import TauCeti.Analysis.PDE.ConservationLaws.EntropyPair
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative entropy of systems of conservation laws

Let $`(\eta, q)` be an entropy pair of the flux $`f = (f_j)_j` of the system
$`\partial_t u + \sum_j \partial_j f_j(u) = 0` ({name}`TauCeti.IsEntropyPair`). The _relative
entropy_ of a state $`a` with respect to a state $`b` is the Bregman divergence of $`\eta`,
$`\eta(a \mid b) = \eta(a) - \eta(b) - D\eta(b)(a - b)` ({name}`TauCeti.bregmanDiv` applied to
η, a and b), and the *relative entropy fluxes* are
$`q_j(a \mid b) = q_j(a) - q_j(b) - D\eta(b)(f_j(a) - f_j(b))`
({forward}`TauCeti.relativeEntropyFlux` applied to f j, η, q j, a and b). For a strongly convex
entropy $`\eta(a | b)` measures the distance from $`a` to $`b`, and Dafermos and DiPerna's relative
entropy method compares an entropy solution $`u` with a classical solution {forward_lean}`ū` through
the evolution of $`\eta(u \mid \bar{u})`: the quantity
$`\partial_t \eta(u \mid \bar{u}) + \sum_j \partial_j q_j(u \mid \bar{u})` contains no first-order
terms in $`u - \bar{u}`, only $`-\sum_j D^2\eta(\bar{u})(\partial_j \bar{u}, f_j(u \mid \bar{u}))`,
where $`f_j(a \mid b) = f_j(a) - f_j(b) - Df_j(b)(a - b)` has no first-order term in $`a - b`. This
file proves the identity for two classical solutions, together with the quadratic bounds on compact
convex sets of states that make it useful for $`C^2` data: the relative fluxes
$`q_j(u \mid \bar{u})` and $`f_j(u \mid \bar{u})` are at most constant multiples of
$`\eta(u \mid \bar{u})`. The first bound gives the finite speed $`s` of the cones on which the
relative entropy is controlled, the second the Grönwall constant.

## Main definitions

* {forward}`TauCeti.relativeEntropyFlux` applied to f, η, q, a and b: the relative entropy flux
  $`q(a \mid b) = q(a) - q(b) - D\eta(b)(f(a) - f(b))`. For the identity flux and $`q = \eta` it is
  the relative entropy {name}`TauCeti.bregmanDiv` of η, a and b
  ({forward}`TauCeti.relativeEntropyFlux_id`).

## Main results

* {forward}`HasFDerivAt.relativeEntropyFlux`: the derivative of $`x \mapsto q(u(x) \mid \bar{u}(x))`
  along two differentiable maps.
* {forward}`TauCeti.IsEntropyPair.fderiv_bregmanDiv_add_sum_fderiv_relativeEntropyFlux`: *the
  relative entropy identity*,
  $`\partial_\tau \eta(u \mid \bar{u}) + \sum_j \partial_{\xi_j} q_j(u \mid \bar{u}) = -\sum_j D^2\eta(\bar{u})(\partial_{\xi_j}\bar{u}, f_j(u \mid \bar{u}))`
  at a point where two maps $`u`, {forward_lean}`ū` solve the system.
* {forward}`TauCeti.IsEntropyPair.abs_relativeEntropyFlux_le`:
  $`|q_j(a \mid b)| \le L M \|a - b\|^2` on a convex set on which $`D\eta` is $`L`-Lipschitz and
  $`\|Df_j\| \le M`; {forward}`TauCeti.IsEntropyPair.exists_abs_relativeEntropyFlux_le` gives such a
  constant on a compact convex set for $`C^2` data.
* {forward}`TauCeti.IsEntropyPair.exists_abs_relativeEntropyFlux_le_mul_bregmanDiv`: for an entropy
  that is $`\alpha`-strongly convex on a compact convex set $`K`, $`|q_j(a | b)| \le s \eta(a | b)`
  on $`K`, the finiteness of the speed $`s`;
  {forward}`TauCeti.exists_norm_sub_sub_fderiv_le_mul_bregmanDiv` is the bound
  $`\|f_j(a | b)\| \le c \eta(a | b)`.

## References

* C. M. Dafermos, _The second law of thermodynamics and stability_, Arch. Rational Mech. Anal. 70
  (1979), 167–179.
* R. J. DiPerna, _Uniqueness of solutions to hyperbolic conservation laws_, Indiana Univ. Math. J.
  28 (1979), 137–188.
* C. M. Dafermos, _Hyperbolic Conservation Laws in Continuum Physics_, 4th ed., Springer, 2016,
  Section 5.3.
-/

public section

open Set Filter Topology
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace TauCeti

/-- The *relative entropy flux* $`q(a \mid b) = q(a) - q(b) - D\eta(b)(f(a) - f(b))` of the entropy
flux {lean}`q` of {lean}`η` for the flux {lean}`f`, at the state {lean}`a` relative to the state
{lean}`b`. With the identity flux and $`q = \eta` it is the relative entropy $`\eta(a | b)`, the
Bregman divergence {lean}`TauCeti.bregmanDiv η a b`. -/
noncomputable def relativeEntropyFlux (f : E → E) (η q : E → ℝ) (a b : E) : ℝ :=
  q a - q b - fderiv ℝ η b (f a - f b)

theorem relativeEntropyFlux_def (f : E → E) (η q : E → ℝ) (a b : E) :
    relativeEntropyFlux f η q a b = q a - q b - fderiv ℝ η b (f a - f b) :=
  (rfl)

@[simp]
theorem relativeEntropyFlux_self (f : E → E) (η q : E → ℝ) (a : E) :
    relativeEntropyFlux f η q a a = 0 := by
  simp [relativeEntropyFlux_def]

/-- The relative entropy flux of the identity flux with $`q = \eta` is the relative entropy, the
Bregman divergence of {lean}`η`. -/
@[simp]
theorem relativeEntropyFlux_id (η : E → ℝ) (a b : E) :
    relativeEntropyFlux id η η a b = bregmanDiv η a b := by
  simp only [relativeEntropyFlux_def, bregmanDiv_def, id_eq]

end TauCeti

open TauCeti

/-- *The derivative of a relative entropy flux along two maps.* If {lean}`u` and {lean}`ū` have
derivatives {lean}`u'` and {lean}`ū'` at {lean}`p`, $`D\eta` is differentiable at {lean}`ū p`, and
{lean}`f` and {lean}`q` are differentiable at $`u(p)` and {lean}`ū p`, then
$`x \mapsto q(u(x) \mid \bar{u}(x))` has derivative
$`Dq(u)\, u' - Dq(\bar{u})\, \bar{u}' - D^2\eta(\bar{u})(\bar{u}' \cdot, f(u) - f(\bar{u})) - D\eta(\bar{u})(Df(u)\, u' - Df(\bar{u})\, \bar{u}')`
at {lean}`p`. -/
theorem HasFDerivAt.relativeEntropyFlux {f : E → E} {η q : E → ℝ} {u ū : F → E}
    {u' ū' : F →L[ℝ] E} {p : F} (hu : HasFDerivAt u u' p) (hū : HasFDerivAt ū ū' p)
    (hη : DifferentiableAt ℝ (fderiv ℝ η) (ū p)) (hf : DifferentiableAt ℝ f (u p))
    (hf' : DifferentiableAt ℝ f (ū p)) (hq : DifferentiableAt ℝ q (u p))
    (hq' : DifferentiableAt ℝ q (ū p)) :
    HasFDerivAt (fun x ↦ relativeEntropyFlux f η q (u x) (ū x))
      ((fderiv ℝ q (u p)).comp u' - (fderiv ℝ q (ū p)).comp ū' -
        ((fderiv ℝ (fderiv ℝ η) (ū p)).comp ū').flip (f (u p) - f (ū p)) -
        (fderiv ℝ η (ū p)).comp ((fderiv ℝ f (u p)).comp u' - (fderiv ℝ f (ū p)).comp ū')) p := by
  have hDη := (hη.hasFDerivAt.comp p hū).clm_apply
    ((hf.hasFDerivAt.comp p hu).sub (hf'.hasFDerivAt.comp p hū))
  have h := ((hq.hasFDerivAt.comp p hu).sub (hq'.hasFDerivAt.comp p hū)).sub hDη
  refine h.congr_fderiv ?_
  ext v
  simp only [Function.comp_apply, ContinuousLinearMap.comp_sub, Pi.sub_apply, map_sub, sub_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply]
  ring

namespace TauCeti

namespace IsEntropyPair

variable {ι : Type*} {f : ι → E → E} {U K : Set E} {η : E → ℝ} {q : ι → E → ℝ}

/-- *The relative entropy identity.* Let $`(\eta, q)` be an entropy pair of {lean}`f`, and let
{lean}`u`, {lean}`ū` (maps {lean}`F → E`) be differentiable at {lean}`p`, with $`u(p) \in U`,
{lean}`U` a neighbourhood of {lean}`ū p`, $`D\eta` differentiable and every $`Df_j` continuous at
{lean}`ū p`. If both maps solve $`\partial_\tau u + \sum_j \partial_{\xi_j} f_j(u) = 0` at
{lean}`p`, for a time direction {lean}`τ` and space directions $`\xi_j`, then the relative entropy
$`\eta(u \mid \bar{u})` and the relative entropy fluxes $`q_j(u \mid \bar{u})` satisfy
$`\partial_\tau \eta(u \mid \bar{u}) + \sum_j \partial_{\xi_j} q_j(u \mid \bar{u}) = -\sum_j D^2\eta(\bar{u})(\partial_{\xi_j} \bar{u}, f_j(u) - f_j(\bar{u}) - Df_j(\bar{u})(u - \bar{u}))`
at {lean}`p`. The right side has no first-order terms in {lean}`u - ū`; when the $`f_j` are $`C^2`,
it is bounded on a compact convex set of states by a multiple of $`\|u - \bar{u}\|^2`, and of
$`\eta(u \mid \bar{u})` for a strongly convex {lean}`η`
({forward}`TauCeti.exists_norm_sub_sub_fderiv_le_mul_bregmanDiv`). -/
theorem fderiv_bregmanDiv_add_sum_fderiv_relativeEntropyFlux [Fintype ι]
    (h : IsEntropyPair f U η q) {u ū : F → E} {p : F} (hu : DifferentiableAt ℝ u p)
    (hū : DifferentiableAt ℝ ū p) (hup : u p ∈ U) (hU : U ∈ 𝓝 (ū p))
    (hη : DifferentiableAt ℝ (fderiv ℝ η) (ū p))
    (hf : ∀ j, ContinuousAt (fderiv ℝ (f j)) (ū p)) (τ : F) (ξ : ι → F)
    (hsol : fderiv ℝ u p τ + ∑ j, fderiv ℝ (f j ∘ u) p (ξ j) = 0)
    (hsol' : fderiv ℝ ū p τ + ∑ j, fderiv ℝ (f j ∘ ū) p (ξ j) = 0) :
    fderiv ℝ (fun x ↦ bregmanDiv η (u x) (ū x)) p τ +
        ∑ j, fderiv ℝ (fun x ↦ relativeEntropyFlux (f j) η (q j) (u x) (ū x)) p (ξ j) =
      -∑ j, fderiv ℝ (fderiv ℝ η) (ū p) (fderiv ℝ ū p (ξ j))
        (f j (u p) - f j (ū p) - fderiv ℝ (f j) (ū p) (u p - ū p)) := by
  have hūp : ū p ∈ U := mem_of_mem_nhds hU
  have hB := hu.hasFDerivAt.relativeEntropyFlux (f := id) hū.hasFDerivAt hη differentiableAt_id
    differentiableAt_id (h.differentiableAt hup) (h.differentiableAt hūp)
  simp only [relativeEntropyFlux_id] at hB
  have hQ (j : ι) := hu.hasFDerivAt.relativeEntropyFlux hū.hasFDerivAt hη
    (h.differentiableAt_flux hup j) (h.differentiableAt_flux hūp j)
    (h.differentiableAt_entropyFlux hup j) (h.differentiableAt_entropyFlux hūp j)
  rw [hB.fderiv]
  simp only [(hQ _).fderiv, h.fderiv_entropyFlux hup, h.fderiv_entropyFlux hūp,
    fderiv_comp p (h.differentiableAt_flux hup _) hu,
    fderiv_comp p (h.differentiableAt_flux hūp _) hū, fderiv_id, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, id] at hsol hsol' ⊢
  -- Test the equation of `u` against `Dη(u)` and `Dη(ū)`, and that of `ū` against
  -- `D²η(ū)(·, u - ū)`, moving `Dfⱼ(ū)` across `D²η(ū)` by the Friedrichs–Lax symmetry.
  have h₁ := congrArg (fderiv ℝ η (u p)) hsol
  have h₂ := congrArg (fderiv ℝ η (ū p)) hsol
  have h₃ := congrArg (fun v ↦ fderiv ℝ (fderiv ℝ η) (ū p) v (u p - ū p)) hsol'
  simp only [map_add, map_sum, map_zero, add_apply, FunLike.coe_sum, Finset.sum_apply,
    zero_apply, ← h.hessian_apply_fderiv_apply hU (hf _)] at h₁ h₂ h₃
  simp only [ContinuousLinearMap.id_apply, map_sub, Finset.sum_sub_distrib] at h₃ ⊢
  linear_combination h₁ - h₂ - h₃

/-- *The relative entropy flux is quadratic.* Let $`(\eta, q)` be an entropy pair of {lean}`f` on a
convex set {lean}`K`, with $`D\eta` {lean}`L`-Lipschitz on {lean}`K` and $`\|Df_j\| \le M` on
{lean}`K`. Then $`|q_j(a \mid b)| \le L M \|a - b\|^2` for $`a, b \in K`. -/
theorem abs_relativeEntropyFlux_le (h : IsEntropyPair f K η q) (hK : Convex ℝ K)
    {L : ℝ≥0} (hL : LipschitzOnWith L (fderiv ℝ η) K) {j : ι} {M : ℝ}
    (hM : ∀ x ∈ K, ‖fderiv ℝ (f j) x‖ ≤ M) {a b : E} (ha : a ∈ K) (hb : b ∈ K) :
    |relativeEntropyFlux (f j) η (q j) a b| ≤ L * M * ‖a - b‖ ^ 2 := by
  -- `x ↦ qⱼ(x) - Dη(b)(fⱼ(x))` has derivative `(Dη(x) - Dη(b)) ∘ Dfⱼ(x)`, of norm at most
  -- `L ‖x - b‖ M ≤ L M ‖a - b‖` on the segment from `b` to `a`.
  have hseg : segment ℝ b a ⊆ K := hK.segment_subset hb ha
  have hderiv (x : E) (hx : x ∈ segment ℝ b a) :
      HasFDerivWithinAt (fun y ↦ q j y - fderiv ℝ η b (f j y))
        ((fderiv ℝ η x - fderiv ℝ η b).comp (fderiv ℝ (f j) x)) (segment ℝ b a) x := by
    have hx' := hseg hx
    refine (((h.hasFDerivAt hx' j).sub ((fderiv ℝ η b).hasFDerivAt.comp x
      (h.differentiableAt_flux hx' j).hasFDerivAt)).congr_fderiv ?_).hasFDerivWithinAt
    rw [ContinuousLinearMap.sub_comp]
  have hbound (x : E) (hx : x ∈ segment ℝ b a) :
      ‖(fderiv ℝ η x - fderiv ℝ η b).comp (fderiv ℝ (f j) x)‖ ≤ L * M * ‖a - b‖ := by
    have hxb : ‖x - b‖ ≤ ‖a - b‖ := by
      simpa [dist_eq_norm, norm_sub_rev a b] using segment_subset_closedBall_left b a hx
    have hLx : ‖fderiv ℝ η x - fderiv ℝ η b‖ ≤ L * ‖a - b‖ := by
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul x (hseg hx) b hb).trans (by rw [dist_eq_norm]; gcongr)
    calc ‖(fderiv ℝ η x - fderiv ℝ η b).comp (fderiv ℝ (f j) x)‖
        ≤ ‖fderiv ℝ η x - fderiv ℝ η b‖ * ‖fderiv ℝ (f j) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L * ‖a - b‖ * M :=
        mul_le_mul hLx (hM x (hseg hx)) (norm_nonneg _) (by positivity)
      _ = L * M * ‖a - b‖ := by ring
  have h := (convex_segment b a).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
  rw [← Real.norm_eq_abs, relativeEntropyFlux_def, sq, ← mul_assoc]
  convert h using 2
  rw [map_sub]
  ring

/-- *The relative entropy flux is quadratic on compact convex sets.* Let $`(\eta, q)` be an entropy
pair of {lean}`f` on an open set {lean}`U`, with {lean}`η` of class $`C^2` and $`f_j` of class
$`C^1` on {lean}`U`. On a compact convex $`K \subseteq U` there is a constant $`C` with
$`|q_j(a \mid b)| \le C \|a - b\|^2` for all $`a, b \in K`. -/
theorem exists_abs_relativeEntropyFlux_le (h : IsEntropyPair f U η q) (hU : IsOpen U)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U) (hη : ContDiffOn ℝ 2 η U) {j : ι}
    (hf : ContDiffOn ℝ 1 (f j) U) :
    ∃ C, ∀ a ∈ K, ∀ b ∈ K, |relativeEntropyFlux (f j) η (q j) a b| ≤ C * ‖a - b‖ ^ 2 := by
  obtain ⟨L, hL⟩ := ((hη.fderiv_of_isOpen hU (by norm_num)).mono hKU).exists_lipschitzOnWith
    one_ne_zero hKc hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  exact ⟨L * M, fun a ha b hb ↦ (h.mono hKU).abs_relativeEntropyFlux_le hKc hL hM ha hb⟩

/-- *The relative entropy controls the relative entropy flux.* Let $`(\eta, q)` be an entropy pair
of {lean}`f` on an open set {lean}`U`, with {lean}`η` of class $`C^2` and $`f_j` of class $`C^1` on
{lean}`U`, and let {lean}`η` be {lean}`α`-strongly convex, $`\alpha > 0`, on a compact convex
$`K \subseteq U`. Then there is $`s` with $`|q_j(a | b)| \le s \eta(a | b)` for all $`a, b \in K`:
the speed $`\sup |q_j(a | b)| / \eta(a | b)` over $`a \ne b` in {lean}`K`, with which the relative
entropy method shrinks its cones, is finite. -/
theorem exists_abs_relativeEntropyFlux_le_mul_bregmanDiv (h : IsEntropyPair f U η q)
    (hU : IsOpen U) (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U) (hη : ContDiffOn ℝ 2 η U)
    {j : ι} (hf : ContDiffOn ℝ 1 (f j) U) {α : ℝ} (hα : 0 < α) (hconv : StrongConvexOn K α η) :
    ∃ s, ∀ a ∈ K, ∀ b ∈ K, |relativeEntropyFlux (f j) η (q j) a b| ≤ s * bregmanDiv η a b := by
  obtain ⟨C, hC⟩ := h.exists_abs_relativeEntropyFlux_le hU hK hKc hKU hη hf
  refine ⟨2 * max C 0 / α, fun a ha b hb ↦ ?_⟩
  calc |relativeEntropyFlux (f j) η (q j) a b| ≤ max C 0 * ‖a - b‖ ^ 2 :=
        (hC a ha b hb).trans (by gcongr; exact le_max_left _ _)
    _ ≤ 2 * max C 0 / α * bregmanDiv η a b :=
      hconv.mul_norm_sub_sq_le_mul_bregmanDiv hα (le_max_right _ _) ha hb
        (h.differentiableAt (hKU hb))

end IsEntropyPair

/-- *The relative entropy controls the relative flux.* Let {lean}`f` be of class $`C^2` on an open
set {lean}`U`, and let $`K \subseteq U` be compact and convex, with {lean}`η` differentiable at
every point of {lean}`K` and {lean}`α`-strongly convex on {lean}`K`, $`\alpha > 0`. Then there is
$`c` with $`\|f(a) - f(b) - Df(b)(a - b)\| \le c\, \eta(a \mid b)` for all $`a, b \in K`. -/
theorem exists_norm_sub_sub_fderiv_le_mul_bregmanDiv {f : E → F} {η : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKc : Convex ℝ K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (hη : ∀ b ∈ K, DifferentiableAt ℝ η b) {α : ℝ} (hα : 0 < α) (hconv : StrongConvexOn K α η) :
    ∃ c, ∀ a ∈ K, ∀ b ∈ K, ‖f a - f b - fderiv ℝ f b (a - b)‖ ≤ c * bregmanDiv η a b := by
  obtain ⟨L, hL⟩ := ((hf.fderiv_of_isOpen hU (by norm_num)).mono hKU).exists_lipschitzOnWith
    one_ne_zero hKc hK
  refine ⟨2 * L / α, fun a ha b hb ↦ ?_⟩
  calc ‖f a - f b - fderiv ℝ f b (a - b)‖ ≤ L * ‖a - b‖ ^ 2 :=
        hL.norm_sub_sub_fderiv_le (fun x hx ↦ (hf.differentiableOn (by norm_num) x
          (hKU hx)).differentiableAt (hU.mem_nhds (hKU hx))) hKc hb ha
    _ ≤ 2 * L / α * bregmanDiv η a b :=
      hconv.mul_norm_sub_sq_le_mul_bregmanDiv hα L.coe_nonneg ha hb (hη b hb)

/-- For Burgers' equation `∂ₜu + ∂ₓ(u²/2) = 0` with the entropy pair `(u²/2, u³/3)`, the relative
entropy flux is `q(a | b) = (a - b)² (2a + b) / 6`. -/
example (a b : ℝ) :
    relativeEntropyFlux (fun u : ℝ ↦ u ^ 2 / 2) (fun u ↦ u ^ 2 / 2) (fun u ↦ u ^ 3 / 3) a b =
      (a - b) ^ 2 * (2 * a + b) / 6 := by
  have hη : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) b b :=
    ((hasDerivAt_pow 2 b).div_const 2).congr_deriv (by norm_num)
  rw [relativeEntropyFlux_def, hη.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

end TauCeti
