/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Topology.Path.Extend.Ioo
import scripts.DocRoles

set_option doc.verso true

/-!
# The path traced by a curve on the real line with limits at both ends

A continuous curve $`g : \mathbb{R} \to X` which converges to $`a` at $`-\infty` and to $`b` at
$`+\infty` traverses a path from $`a` to $`b` ({forward}`Path.ofTendstoAtBotAtTop`): read $`g` along
the logit $`s \mapsto \log (s / (1 - s))`, which maps the open unit interval increasingly onto the
real line, and complete it by the two limits. Its inverse is the sigmoid, so the path passes through
$`g(t)` at the parameter {forward_lean}`unitInterval.sigmoid t`
({forward}`Path.ofTendstoAtBotAtTop_apply_sigmoid`). This is how a trajectory or a family of loops
parametrized by the whole real line, such as the loops of a Floer cylinder between its two
asymptotic orbits, becomes a path or a homotopy.

The construction is {name}`Path.ofContinuousOnIoo` on $`(0, 1)` composed with the logit. It asks
nothing of $`X` beyond a topology: the endpoints are given, not recovered as limits.

## Main declarations

* {forward}`Path.ofTendstoAtBotAtTop`: the path traced by a curve on the real line with limits at
  $`\pm\infty`.
* {forward}`Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo`,
  {forward}`Path.ofTendstoAtBotAtTop_apply_sigmoid`: its values on the interior of the unit
  interval.
* {forward}`Path.ofTendstoAtBotAtTop_eq_refl`: a constant curve traces the constant path.
* {forward}`Path.range_ofTendstoAtBotAtTop`, {forward}`Path.ofTendstoAtBotAtTop_injective`: its
  range is the curve together with its two ends, and it is injective, so its range is an arc, when
  the curve is injective and its two ends are distinct and not on the curve.
* {forward}`Path.ofTendstoAtBotAtTop_comp_apply`: the path traced by $`g \circ \varphi` is the path
  traced by $`g`, read along the path traced by {forward_lean}`unitInterval.sigmoid ∘ φ`.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b : X} {g : ℝ → X}

/-- *The path traced by a curve on the real line with limits at both ends.* If {lean}`g` is
continuous and tends to {lean}`a` at $`-\infty` and to {lean}`b` at $`+\infty`, it traverses a path
from {lean}`a` to {lean}`b`: at $`s \in (0, 1)` the path is $`g(\log(s / (1 - s)))`
({forward}`Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo`), so it passes through $`g(t)` at
{forward_lean}`unitInterval.sigmoid t` ({forward}`Path.ofTendstoAtBotAtTop_apply_sigmoid`), and its
ends are the two limits. -/
noncomputable def ofTendstoAtBotAtTop (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) : Path a b :=
  Path.ofContinuousOnIoo zero_lt_one (hg.comp_continuousOn Real.continuousOn_log_div_one_sub)
    (ha.comp Real.tendsto_log_div_one_sub_nhdsGT_zero)
    (hb.comp Real.tendsto_log_div_one_sub_nhdsLT_one)

/-- On the interior of the unit interval, the path traced by {lean}`g` is {lean}`g` read along the
logit. -/
theorem ofTendstoAtBotAtTop_apply_of_mem_Ioo (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) {s : I} (hs : s ∈ Ioo (0 : I) 1) :
    ofTendstoAtBotAtTop hg ha hb s = g (Real.log (s / (1 - s))) := by
  rw [ofTendstoAtBotAtTop, ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ hs]
  simp [AffineMap.lineMap_apply_ring]

/-- *The path traced by {lean}`g` passes through {lean}`g t` at the sigmoid of {lean}`t`.* -/
@[simp]
theorem ofTendstoAtBotAtTop_apply_sigmoid (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) (t : ℝ) :
    ofTendstoAtBotAtTop hg ha hb (unitInterval.sigmoid t) = g t := by
  rw [ofTendstoAtBotAtTop_apply_of_mem_Ioo hg ha hb
    ⟨unitInterval.sigmoid_pos t, unitInterval.sigmoid_lt_one t⟩]
  exact congrArg g (Real.log_sigmoid_div_one_sub t)

/-- *A constant curve traces the constant path.* -/
theorem ofTendstoAtBotAtTop_eq_refl (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (ha' : Tendsto g atTop (𝓝 a)) (hga : ∀ t, g t = a) :
    ofTendstoAtBotAtTop hg ha ha' = Path.refl a := by
  ext s
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp
  · simp
  rw [ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs, hga, refl_apply]

/-- *The range of the path traced by {lean}`g`* consists of its two ends and the values of
{lean}`g`. -/
theorem range_ofTendstoAtBotAtTop (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) :
    range (ofTendstoAtBotAtTop hg ha hb) = insert a (insert b (range g)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    rcases unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq s with rfl | rfl | ⟨t, rfl⟩ <;> simp
  · rintro _ (rfl | rfl | ⟨t, rfl⟩)
    · exact ⟨0, Path.source _⟩
    · exact ⟨1, Path.target _⟩
    · exact ⟨_, ofTendstoAtBotAtTop_apply_sigmoid hg ha hb t⟩

/-- *The path traced by an injective curve is injective* when its two ends are distinct and are
not values of the curve. -/
theorem ofTendstoAtBotAtTop_injective (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a))
    (hb : Tendsto g atTop (𝓝 b)) (hinj : Function.Injective g) (hag : a ∉ range g)
    (hbg : b ∉ range g) (hab : a ≠ b) : Function.Injective (ofTendstoAtBotAtTop hg ha hb) := by
  intro s s' h
  rcases unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq s with rfl | rfl | ⟨t, rfl⟩ <;>
    rcases unitInterval.eq_zero_or_eq_one_or_exists_sigmoid_eq s' with rfl | rfl | ⟨t', rfl⟩ <;>
    simp only [Path.source, Path.target, ofTendstoAtBotAtTop_apply_sigmoid] at h
  all_goals first
    | rfl
    | exact (hab h).elim
    | exact (hab h.symm).elim
    | exact (hag ⟨_, h.symm⟩).elim
    | exact (hag ⟨_, h⟩).elim
    | exact (hbg ⟨_, h.symm⟩).elim
    | exact (hbg ⟨_, h⟩).elim
    | rw [hinj h]

/-- *Reading a curve through a change of the real variable.* Let $`g' = g \circ \varphi` for a map
$`\varphi : \mathbb{R} \to \mathbb{R}`, and let $`\rho` be the path in the unit interval traced by
{lean}`fun s ↦ unitInterval.sigmoid (φ s)`, from its limit {lean}`α` at $`-\infty` to its limit
{lean}`β` at $`+\infty`. If the path traced by {lean}`g` passes at {lean}`α` and {lean}`β` through
the limits {lean}`a'` and {lean}`b'` of {lean}`g'`, then the path traced by {lean}`g'` is the path
traced by {lean}`g`, read along $`\rho`. For instance a translation $`\varphi s = s + c` gives a
path $`\rho` from $`0` to $`1`, and a truncation $`\varphi s = \min s L` a path from $`0` to
$`\operatorname{sigmoid}(L)`. -/
theorem ofTendstoAtBotAtTop_comp_apply {g' : ℝ → X} {φ : ℝ → ℝ} {a' b' : X} {α β : I}
    (hg : Continuous g) (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b))
    (hg' : Continuous g') (ha' : Tendsto g' atBot (𝓝 a')) (hb' : Tendsto g' atTop (𝓝 b'))
    (hρ : Continuous fun s ↦ unitInterval.sigmoid (φ s))
    (hα : Tendsto (fun s ↦ unitInterval.sigmoid (φ s)) atBot (𝓝 α))
    (hβ : Tendsto (fun s ↦ unitInterval.sigmoid (φ s)) atTop (𝓝 β)) (hgφ : ∀ s, g' s = g (φ s))
    (hα' : ofTendstoAtBotAtTop hg ha hb α = a') (hβ' : ofTendstoAtBotAtTop hg ha hb β = b')
    (s : I) :
    ofTendstoAtBotAtTop hg' ha' hb' s =
      ofTendstoAtBotAtTop hg ha hb (ofTendstoAtBotAtTop hρ hα hβ s) := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp [hα']
  · simp [hβ']
  rw [ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs, ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs,
    ofTendstoAtBotAtTop_apply_sigmoid, hgφ]

end Path
