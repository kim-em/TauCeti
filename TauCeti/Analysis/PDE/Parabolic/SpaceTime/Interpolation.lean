/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Absorption of lower-order parabolic Hölder seminorms

Schauder estimates for parabolic equations bound the top-order part of the norm of
$`C^{2+\alpha, 1+\alpha/2}`: the parabolic $`\alpha`-seminorms of the Hessian $`D_x^2 u` and of the
time derivative $`\partial_t u`. The lower-order terms, the parabolic $`\alpha`-seminorms of $`u`
and of $`D_x u`, must then be absorbed: they are at most a small multiple of the top-order part plus
a large multiple of the supremum of $`u`. This file proves that absorption on a slab
$`E \times [a, b]`.

The parabolic seminorm is bounded by the sum of the separate spatial and temporal seminorms. A
function with bounded oscillation which is $`\beta`-Hölder is $`\gamma`-Hölder for every
$`\gamma \le \beta`, with constant $`K \delta^{\beta - \gamma} + D \delta^{-\gamma}` at every scale
$`\delta > 0`; on a slab we use the spatial scale $`\varepsilon` and the temporal scale
$`\varepsilon^2`. For $`u` the higher exponents are Lipschitz in space and in time, from the bounds
on $`D_x u` and $`\partial_t u`. For $`D_x u` they are Lipschitz in space, from the bound on
$`D_x^2 u`, and $`(1 + \alpha) / 2`-Hölder in time, with constant controlled by the parabolic
seminorms of $`D_x^2 u` and $`\partial_t u`. The supremum of $`D_x u` is in turn controlled by the
Landau-type inequality
$`\|D_x u\| \le 2 \varepsilon^{-1} \|u\|_{\infty} + \varepsilon \|D_x^2 u\|_{\infty}`.

The resulting estimate, for $`\alpha \le 1` and $`0 < \varepsilon \le 1`, is

$`[u]_{\alpha,\mathrm{par}} + [D_x u]_{\alpha,\mathrm{par}} \le 6 \varepsilon^{1 - \alpha} N + 14 \varepsilon^{-(1 + \alpha)} \|u\|_{\infty}`,

where
$`N = \|D_x^2 u\|_{\infty} + \|\partial_t u\|_{\infty} + [D_x^2 u]_{\alpha,\mathrm{par}} + [\partial_t u]_{\alpha,\mathrm{par}}`
is the top-order part.

Its constants depend neither on the dimension nor on the slab. For $`\alpha < 1` the coefficient
$`6 \varepsilon^{1 - \alpha}` of the top-order terms is as small as desired.

## Main declarations

* {forward}`TauCeti.ParabolicSpaceTime.spaceEHolderNorm_one_le_of_hasFDerivAt` and
  {forward}`TauCeti.ParabolicSpaceTime.timeEHolderNorm_one_le_of_hasDerivWithinAt`: bounded
  derivatives give Lipschitz bounds in space and in time.
* {forward}`TauCeti.ParabolicSpaceTime.timeEHolderNorm_le_of_timeEHolderNorm_le`: the temporal
  seminorm with a smaller exponent, from a temporal seminorm and an oscillation bound.
* {forward}`TauCeti.ParabolicSpaceTime.eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le`:
  the parabolic seminorm with a smaller exponent, from separate seminorms and an oscillation
  bound.
* {forward}`TauCeti.ParabolicSpaceTime.eHolderNorm_add_eHolderNorm_le`: the absorption of the
  lower-order parabolic seminorms of $`u` and $`D_x u`.
* {forward}`TauCeti.ParabolicSpaceTime.holderWith_comp_time`: a function of time alone with bounded
  derivative is parabolically Hölder, with a constant depending on a chosen time scale.

## References

* N. V. Krylov, _Lectures on elliptic and parabolic equations in Hölder spaces_, AMS, 1996.
* A. Lunardi, _Linear and nonlinear diffusion problems_, lecture notes, Cortona, 2004.
-/

public section
noncomputable section

open Set
open scoped ENNReal NNReal

namespace TauCeti.ParabolicSpaceTime

variable {E F : Type*} {a b : ℝ}

/-- *The temporal seminorm at a smaller exponent.* Let {lean}`v` be a function on the slab
$`E \times [a, b]` whose values lie within distance {lean}`D` of each other, with temporal
{lean}`β`-seminorm at most {lean}`K`. If $`\gamma \le \beta`, then for every scale $`\delta > 0` the
temporal {lean}`γ`-seminorm of {lean}`v` is at most
$`K \delta^{\beta - \gamma} + D \delta^{-\gamma}`. -/
theorem timeEHolderNorm_le_of_timeEHolderNorm_le [PseudoMetricSpace F]
    {v : slab (E := E) a b → F} {β γ K D δ : ℝ≥0} (h : timeEHolderNorm β v ≤ K)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hγ : γ ≤ β) (hδ : 0 < δ) :
    timeEHolderNorm γ v ≤ ↑(K * δ ^ ((β : ℝ) - γ) + D * δ ^ (-(γ : ℝ))) := by
  refine timeEHolderNorm_le_iff.2 fun x => ?_
  have hx : HolderOnWith K β (fun t => v (slabMk x t)) univ :=
    fun t _ s _ => timeEHolderNorm_le_iff.1 h x t s
  exact fun t s => HolderOnWith.of_le_of_dist_le (fun _ ht _ hs _ => hx.dist_le ht hs)
    (fun _ _ _ _ => hD _ _) hγ hδ t (mem_univ t) s (mem_univ s)

/-- *The parabolic seminorm at a smaller exponent.* Let {lean}`v` be a function on the slab
$`E \times [a, b]` whose values lie within distance {lean}`D` of each other, with spatial
{lean}`β₁`-seminorm at most {lean}`K₁` and temporal {lean}`β₂`-seminorm at most {lean}`K₂`. If
$`\alpha \le \beta_1` and $`\alpha / 2 \le \beta_2`, then for all spatial and temporal scales
$`\delta_1, \delta_2 > 0` the parabolic {lean}`α`-seminorm of {lean}`v` is at most
$`K_1 \delta_1^{\beta_1 - \alpha} + D \delta_1^{-\alpha} + K_2 \delta_2^{\beta_2 - \alpha / 2} + D \delta_2^{-\alpha / 2}`.
-/
theorem eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le [MetricSpace E]
    [PseudoMetricSpace F] {v : slab (E := E) a b → F} {α β₁ β₂ K₁ K₂ D δ₁ δ₂ : ℝ≥0}
    (h₁ : spaceEHolderNorm β₁ v ≤ K₁) (h₂ : timeEHolderNorm β₂ v ≤ K₂)
    (hD : ∀ p q, dist (v p) (v q) ≤ D) (hα₁ : α ≤ β₁) (hα₂ : α / 2 ≤ β₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    eHolderNorm α v ≤ ↑(K₁ * δ₁ ^ ((β₁ : ℝ) - α) + D * δ₁ ^ (-(α : ℝ)) +
      (K₂ * δ₂ ^ ((β₂ : ℝ) - (α / 2 : ℝ≥0)) + D * δ₂ ^ (-((α / 2 : ℝ≥0) : ℝ)))) := by
  refine (eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α v).trans ?_
  rw [ENNReal.coe_add]
  gcongr
  · refine spaceEHolderNorm_le_iff.2 fun t => ?_
    have ht : HolderOnWith K₁ β₁ (fun x => v (slabMk x t)) univ :=
      fun x _ y _ => spaceEHolderNorm_le_iff.1 h₁ t x y
    exact fun x y => HolderOnWith.of_le_of_dist_le (fun _ hx _ hy _ => ht.dist_le hx hy)
      (fun _ _ _ _ => hD _ _) hα₁ hδ₁ x (mem_univ x) y (mem_univ y)
  · exact timeEHolderNorm_le_of_timeEHolderNorm_le h₂ hD hα₂ hδ₂

/-- Values bounded in norm by {lean}`C` on the slab lie within distance {lean}`2 * C` of each other.
-/
private theorem dist_le_two_mul_of_norm_le [SeminormedAddCommGroup F] {w : E → ℝ → F} {C : ℝ≥0}
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w y t‖ ≤ C) (p q : slab (E := E) a b) :
    dist (w (p : ParabolicSpaceTime E).space (slabTime p))
      (w (q : ParabolicSpaceTime E).space (slabTime q)) ≤ ((2 * C : ℝ≥0) : ℝ) := by
  have := add_le_add (hC (p : ParabolicSpaceTime E).space _ (slabTime p).property)
    (hC (q : ParabolicSpaceTime E).space _ (slabTime q).property)
  push_cast
  linarith [dist_le_norm_add_norm (w (p : ParabolicSpaceTime E).space (slabTime p))
    (w (q : ParabolicSpaceTime E).space (slabTime q))]

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *Bounded time derivatives give a temporal Lipschitz bound.* If $`w (x, \cdot)` has derivative
$`w_t (x, \cdot)` within $`[a, b]`, and $`\|w_t (x, t)\| \le C` on the slab $`E \times [a, b]`, then
the temporal Lipschitz seminorm of {lean}`w` on the slab is at most {lean}`C`. -/
theorem timeEHolderNorm_one_le_of_hasDerivWithinAt {w wₜ : E → ℝ → F} {C : ℝ≥0}
    (hw : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (w y) (wₜ y t) (Icc a b) t)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖wₜ y t‖ ≤ C) :
    timeEHolderNorm 1
        (fun p : slab (E := E) a b => w (p : ParabolicSpaceTime E).space (slabTime p)) ≤ C := by
  refine timeEHolderNorm_le_iff.2 fun x t s => ?_
  have hlip := ((convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (hw x)
    fun t ht => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hC x t ht).to_restrict
  simpa only [space_slabMk, slabTime_slabMk, Set.domRestrict_apply] using holderWith_one.2 hlip t s

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Bounded spatial derivatives give a spatial Lipschitz bound.* If $`w (\cdot, t)` has derivative
$`w' (\cdot, t)` for every $`t \in [a, b]`, and $`\|w' (x, t)\| \le C` on the slab
$`E \times [a, b]`, then the spatial Lipschitz seminorm of {lean}`w` on the slab is at most
{lean}`C`. -/
theorem spaceEHolderNorm_one_le_of_hasFDerivAt {w : E → ℝ → F} {w' : E → ℝ → E →L[ℝ] F}
    {C : ℝ≥0} (hw : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (w · t) (w' y t) y)
    (hC : ∀ y, ∀ t ∈ Icc a b, ‖w' y t‖ ≤ C) :
    spaceEHolderNorm 1
        (fun p : slab (E := E) a b => w (p : ParabolicSpaceTime E).space (slabTime p)) ≤ C := by
  refine spaceEHolderNorm_le_iff.2 fun t x y => ?_
  have hlip := lipschitzOnWith_univ.1 (convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun z _ => (hw t t.property z).hasFDerivWithinAt)
    fun z _ => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hC z t t.property)
  simpa only [space_slabMk, slabTime_slabMk] using holderWith_one.2 hlip x y

omit [NormedSpace ℝ E] in
/-- *Functions of time alone.* If {lean}`g` has derivative {lean}`g'` on the line, with
$`\|g\| \le A` and $`\|g'\| \le A'`, then for $`\alpha \le 2` the map $`(x, t) \mapsto g t` on the
slab $`E \times [a, b]` is parabolically {lean}`α`-Hölder with constant
$`A' \delta^{1 - \alpha/2} + 2 A \delta^{-\alpha/2}`, for every time scale $`\delta > 0`. -/
theorem holderWith_comp_time {g g' : ℝ → F} {α A A' δ : ℝ≥0}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hA : ∀ t, ‖g t‖ ≤ A) (hA' : ∀ t, ‖g' t‖ ≤ A')
    (hα : α ≤ 2) (hδ : 0 < δ) :
    HolderWith (A' * δ ^ (1 - (α : ℝ) / 2) + 2 * A * δ ^ (-((α : ℝ) / 2))) α
      fun p : slab (E := E) a b => g (p : ParabolicSpaceTime E).time := by
  set v := fun p : slab (E := E) a b => g (p : ParabolicSpaceTime E).time
  -- The map is constant in space ...
  have hspace : spaceEHolderNorm α v = 0 :=
    le_antisymm (spaceEHolderNorm_le_iff.2 fun t x y => by simp [v]) bot_le
  -- ... its time slices are `A'`-Lipschitz ...
  have hlip : timeEHolderNorm 1 v ≤ A' := by
    simpa [v] using timeEHolderNorm_one_le_of_hasDerivWithinAt (E := E) (a := a) (b := b)
      (w := fun _ t => g t) (wₜ := fun _ t => g' t) (C := A')
      (fun _ t _ => (hg t).hasDerivWithinAt) fun _ t _ => hA' t
  -- ... and its oscillation is at most `2 A`, which lowers the exponent to `α / 2`.
  have hD : ∀ p q, dist (v p) (v q) ≤ ((2 * A : ℝ≥0) : ℝ) := fun p q => by
    push_cast
    linarith [dist_le_norm_add_norm (v p) (v q), hA (p : ParabolicSpaceTime E).time,
      hA (q : ParabolicSpaceTime E).time]
  have hα₂ : α / 2 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact hα
  have h := eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α v
  rw [hspace, zero_add] at h
  have h' := h.trans (timeEHolderNorm_le_of_timeEHolderNorm_le hlip hD hα₂ hδ)
  refine fun p q => (eHolderNorm_le_iff.1 h' p q).trans_eq ?_
  simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]

/-- The comparison of constants in {forward}`eHolderNorm_add_eHolderNorm_le`: with
$`M_1 = 2 M_0 / \varepsilon + M_2 \varepsilon` and $`K = H_2 + H_t`, the constants produced by
{name}`eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le` for $`u` and for its spatial
gradient, at the spatial scale {lean}`ε` and the temporal scale $`\varepsilon^2`, add up to at most
$`6 \varepsilon^{1 - \alpha} (M_2 + M_t + H_2 + H_t) + 14 \varepsilon^{-(1 + \alpha)} M_0`. -/
private theorem absorption_constant_le {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (2 * M₀ / ε + M₂ * ε) * ε ^ (((1 : ℝ≥0) : ℝ) - α) + 2 * M₀ * ε ^ (-(α : ℝ)) +
        (Mₜ * (ε ^ 2) ^ (((1 : ℝ≥0) : ℝ) - (α / 2 : ℝ≥0)) +
          2 * M₀ * (ε ^ 2) ^ (-((α / 2 : ℝ≥0) : ℝ))) +
      (M₂ * ε ^ (((1 : ℝ≥0) : ℝ) - α) + 2 * (2 * M₀ / ε + M₂ * ε) * ε ^ (-(α : ℝ)) +
        ((H₂ + Hₜ) * (ε ^ 2) ^ ((((1 + α) / 2 : ℝ≥0) : ℝ) - (α / 2 : ℝ≥0)) +
          2 * (2 * M₀ / ε + M₂ * ε) * (ε ^ 2) ^ (-((α / 2 : ℝ≥0) : ℝ)))) ≤
      6 * ε ^ (1 - (α : ℝ)) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * ε ^ (-(1 + (α : ℝ))) * M₀ := by
  rw [← NNReal.coe_le_coe]
  have hε' : (0 : ℝ) < ε := hε
  have hε₁' : (ε : ℝ) ≤ 1 := hε₁
  -- Every power is a power of `ε` times `P = ε^(-α) ≥ 1`.
  have hsq : ∀ r : ℝ, ((ε : ℝ) ^ 2) ^ r = (ε : ℝ) ^ (2 * r) := fun r => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε'.le]
    norm_num
  have h₁ : (ε : ℝ) ^ (1 - (α : ℝ)) = ε * (ε : ℝ) ^ (-(α : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hε', Real.rpow_one]
  have h₂ : (ε : ℝ) ^ (2 * (1 - (α : ℝ) / 2)) = ε ^ 2 * (ε : ℝ) ^ (-(α : ℝ)) := by
    rw [show 2 * (1 - (α : ℝ) / 2) = 2 + -α by ring, Real.rpow_add hε', Real.rpow_two]
  have h₃ : (ε : ℝ) ^ (2 * -((α : ℝ) / 2)) = (ε : ℝ) ^ (-(α : ℝ)) := by
    rw [show 2 * -((α : ℝ) / 2) = -α by ring]
  have h₄ : (ε : ℝ) ^ (2 * ((1 + (α : ℝ)) / 2 - (α : ℝ) / 2)) = ε := by
    rw [show 2 * ((1 + (α : ℝ)) / 2 - (α : ℝ) / 2) = 1 by ring, Real.rpow_one]
  have h₅ : (ε : ℝ) ^ (-(1 + (α : ℝ))) = (ε : ℝ) ^ (-(α : ℝ)) / ε := by
    rw [neg_add, Real.rpow_add hε', Real.rpow_neg_one, inv_mul_eq_div]
  have hP : 1 ≤ (ε : ℝ) ^ (-(α : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε' hε₁' (neg_nonpos.2 α.coe_nonneg)
  push_cast
  simp only [hsq, h₁, h₂, h₃, h₄, h₅]
  generalize (ε : ℝ) ^ (-(α : ℝ)) = P at hP ⊢
  rw [← sub_nonneg]
  have key : 6 * (ε * P) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * (P / ε) * M₀ -
      ((2 * M₀ / ε + M₂ * ε) * (ε * P) + 2 * M₀ * P + (Mₜ * (ε ^ 2 * P) + 2 * M₀ * P) +
        (M₂ * (ε * P) + 2 * (2 * M₀ / ε + M₂ * ε) * P + ((H₂ + Hₜ) * ε +
          2 * (2 * M₀ / ε + M₂ * ε) * P))) =
      M₂ * (ε * P * (1 - ε)) + Mₜ * (ε * P * (6 - ε)) + (H₂ + Hₜ) * (ε * (6 * P - 1)) +
        6 * M₀ * (P * (1 / ε - 1)) := by
    field_simp
    ring
  rw [key]
  have h1e : 1 ≤ 1 / (ε : ℝ) := by rw [le_div_iff₀ hε']; linarith
  have : 0 ≤ (1 : ℝ) - ε := by linarith
  have : 0 ≤ (6 : ℝ) - ε := by linarith
  have : 0 ≤ 6 * P - 1 := by linarith
  have : 0 ≤ 1 / (ε : ℝ) - 1 := by linarith
  positivity

variable {u : E → ℝ → F} {u' : E → ℝ → E →L[ℝ] F} {u'' : E → ℝ → E →L[ℝ] E →L[ℝ] F}
  {uₜ : E → ℝ → F}

/-- *Absorption of the lower-order parabolic seminorms.* Let $`u(x, t)` be twice differentiable in
$`x \in E` and differentiable in $`t` within $`[a, b]`, with spatial derivatives {lean}`u'`,
{lean}`u''` and time derivative {lean}`uₜ`, bounded on the slab $`E \times [a, b]` by
$`\|u\| \le M_0`, $`\|u''\| \le M_2` and $`\|u_t\| \le M_t`, and with parabolic {lean}`α`-seminorms
$`[u'']_{\alpha,\mathrm{par}} \le H_2` and $`[u_t]_{\alpha,\mathrm{par}} \le H_t`. If
$`\alpha \le 1` and $`0 < \varepsilon \le 1`, then on the slab

$`[u]_{\alpha,\mathrm{par}} + [u']_{\alpha,\mathrm{par}} \le 6 \varepsilon^{1 - \alpha} (M_2 + M_t + H_2 + H_t) + 14 \varepsilon^{-(1 + \alpha)} M_0`.

For $`\alpha < 1` the coefficient of the top-order quantities tends to zero with {lean}`ε`, so the
parabolic {lean}`α`-seminorms of {lean}`u` and of its spatial gradient are absorbed into the
top-order part of the $`C^{2+\alpha, 1+\alpha/2}` norm, at the cost of a multiple of the supremum of
{lean}`u`. -/
theorem eHolderNorm_add_eHolderNorm_le {α ε M₀ M₂ Mₜ H₂ Hₜ : ℝ≥0} (hα : α ≤ 1) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hu' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u · t) (u' y t) y)
    (hu'' : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt (u' · t) (u'' y t) y)
    (huₜ : ∀ y, ∀ t ∈ Icc a b, HasDerivWithinAt (u y) (uₜ y t) (Icc a b) t)
    (hM₀ : ∀ y, ∀ t ∈ Icc a b, ‖u y t‖ ≤ M₀) (hM₂ : ∀ y, ∀ t ∈ Icc a b, ‖u'' y t‖ ≤ M₂)
    (hMₜ : ∀ y, ∀ t ∈ Icc a b, ‖uₜ y t‖ ≤ Mₜ)
    (hH₂ : eHolderNorm α
      (fun p : slab (E := E) a b => u'' (p : ParabolicSpaceTime E).space (slabTime p)) ≤ H₂)
    (hHₜ : eHolderNorm α
      (fun p : slab (E := E) a b => uₜ (p : ParabolicSpaceTime E).space (slabTime p)) ≤ Hₜ) :
    eHolderNorm α (fun p : slab (E := E) a b => u (p : ParabolicSpaceTime E).space (slabTime p)) +
        eHolderNorm α
          (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) * (M₂ + Mₜ + H₂ + Hₜ) + 14 * ε ^ (-(1 + (α : ℝ))) * M₀) := by
  -- The spatial derivative `u'` is Lipschitz in space with constant `M₂`, so the Landau-type
  -- inequality bounds it by `M₁ = 2 M₀ / ε + M₂ ε`.
  have hS₂ := spaceEHolderNorm_one_le_of_hasFDerivAt hu'' hM₂
  set M₁ : ℝ≥0 := 2 * M₀ / ε + M₂ * ε with hM₁_def
  have hM₁ : ∀ y, ∀ t ∈ Icc a b, ‖u' y t‖ ≤ M₁ := fun y t ht => by
    have hlip : HolderWith M₂ 1 fun x => u' x t := fun x z => by
      simpa only [space_slabMk, slabTime_slabMk] using spaceEHolderNorm_le_iff.1 hS₂ ⟨t, ht⟩ x z
    simpa [hM₁_def] using hlip.norm_le_of_hasFDerivAt (hu' t ht) (fun z => hM₀ z t ht)
      (NNReal.coe_pos.2 hε) y
  -- The temporal `(1 + α) / 2`-seminorm of `u'` is at most `H₂ + Hₜ`.
  have hK : timeEHolderNorm ((1 + α) / 2)
      (fun p : slab (E := E) a b => u' (p : ParabolicSpaceTime E).space (slabTime p)) ≤
        ((H₂ + Hₜ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (timeEHolderNorm_le_eHolderNorm_add_eHolderNorm α hu' hu'' huₜ).trans
      (add_le_add hH₂ hHₜ)
  -- Lower the exponents at the spatial scale `ε` and the temporal scale `ε²`.
  have hα₂ : α / 2 ≤ 1 := (half_le_self α.coe_nonneg).trans hα
  have hα₂' : α / 2 ≤ (1 + α) / 2 := by gcongr; exact le_add_self
  have hε₂ : 0 < ε ^ 2 := by positivity
  have hU := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le
    (spaceEHolderNorm_one_le_of_hasFDerivAt hu' hM₁)
    (timeEHolderNorm_one_le_of_hasDerivWithinAt huₜ hMₜ) (dist_le_two_mul_of_norm_le hM₀) hα
    hα₂ hε hε₂
  have hU' := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le hS₂ hK
    (dist_le_two_mul_of_norm_le hM₁) hα hα₂' hε hε₂
  refine (add_le_add hU hU').trans ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact absorption_constant_le hε hε₁

end TauCeti.ParabolicSpaceTime
