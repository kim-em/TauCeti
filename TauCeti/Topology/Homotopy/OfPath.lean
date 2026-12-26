/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Homotopic.With
public import TauCeti.Topology.Path.Extend.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopies from paths of maps

When $`Z` and $`Y` form a {name}`LocallyCompactPair`, for instance when $`Z` is locally compact, a
path $`p` in the space of maps $`C(Z, Y)`, with its compact-open topology, through maps with a
property $`P` is a homotopy $`(\tau, z) \mapsto p \tau z` through maps with property $`P` between
its two ends ({name}`Path.toHomotopyWith`), such as a free homotopy of loops, through maps
$`g : I \to Y` with $`g(0) = g(1)`.

A continuous family $`g : \mathbb{R} \to C(Z, Y)` of maps which converges to $`f_0` at $`-\infty`
and to $`f_1` at $`+\infty` traces such a path ({name}`Path.ofTendstoAtBotAtTop`), hence gives a
homotopy from $`f_0` to $`f_1` ({forward}`ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop`), which
passes through $`g(t)` at the sigmoid of $`t`
({forward}`ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop_apply_sigmoid`). For the loops
$`t \mapsto u (s, t)` of a map $`u` of the cylinder $`\mathbb{R} \times S^1` whose loops converge at
both ends, such as a Floer cylinder between two asymptotic orbits, this is the free homotopy of
loops swept out by the cylinder; for the loops of a plane around its centre, it is the disc swept
out by the plane.

## Main declarations

* {forward}`ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop`: the homotopy swept out by a continuous
  family of maps over the real line with limits at both ends.
* {forward}`ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop_eq_refl`: a constant family gives the
  constant homotopy.
-/

public section

open Filter Set Topology
open scoped unitInterval

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [LocallyCompactPair Z Y]
  {f₀ f₁ : C(Z, Y)} {P : C(Z, Y) → Prop}

namespace ContinuousMap.HomotopyWith

variable {g : ℝ → C(Z, Y)}

/-- *The homotopy swept out by a family of maps over the real line.* If
$`g : \mathbb{R} \to C(Z, Y)` is continuous for the compact-open topology, for a locally compact
pair {lean}`Z`, {lean}`Y`, tends to {lean}`f₀` at $`-\infty` and to {lean}`f₁` at $`+\infty`, and
every map of the family as well as {lean}`f₀` and {lean}`f₁` has the property {lean}`P`, then the
path traced by {lean}`g` ({name}`Path.ofTendstoAtBotAtTop`) is a homotopy from {lean}`f₀` to
{lean}`f₁` through maps with property {lean}`P`. It is $`g(t)` at the sigmoid of $`t`
({forward}`ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop_apply_sigmoid`). -/
noncomputable def ofTendstoAtBotAtTop (hg : Continuous g) (h₀ : Tendsto g atBot (𝓝 f₀))
    (h₁ : Tendsto g atTop (𝓝 f₁)) (hP : ∀ t, P (g t)) (hP₀ : P f₀) (hP₁ : P f₁) :
    HomotopyWith f₀ f₁ P :=
  (Path.ofTendstoAtBotAtTop hg h₀ h₁).toHomotopyWith fun τ => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := τ) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
      with rfl | rfl | hτ
    · simpa using hP₀
    · simpa using hP₁
    rw [Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo hg h₀ h₁ hτ]
    exact hP _

theorem ofTendstoAtBotAtTop_apply (hg : Continuous g) (h₀ : Tendsto g atBot (𝓝 f₀))
    (h₁ : Tendsto g atTop (𝓝 f₁)) (hP : ∀ t, P (g t)) (hP₀ : P f₀) (hP₁ : P f₁) (x : I × Z) :
    ofTendstoAtBotAtTop hg h₀ h₁ hP hP₀ hP₁ x = Path.ofTendstoAtBotAtTop hg h₀ h₁ x.1 x.2 :=
  Path.toHomotopyWith_apply _ _ x

/-- On the interior of the unit interval, the homotopy swept out by {lean}`g` is {lean}`g` read
along the logit. -/
theorem ofTendstoAtBotAtTop_apply_of_mem_Ioo (hg : Continuous g) (h₀ : Tendsto g atBot (𝓝 f₀))
    (h₁ : Tendsto g atTop (𝓝 f₁)) (hP : ∀ t, P (g t)) (hP₀ : P f₀) (hP₁ : P f₁) {τ : I}
    (hτ : τ ∈ Ioo (0 : I) 1) (z : Z) :
    ofTendstoAtBotAtTop hg h₀ h₁ hP hP₀ hP₁ (τ, z) = g (Real.log (τ / (1 - τ))) z := by
  rw [ofTendstoAtBotAtTop_apply, Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo hg h₀ h₁ hτ]

/-- *The homotopy swept out by {lean}`g` passes through {lean}`g t` at the sigmoid of {lean}`t`.* -/
@[simp]
theorem ofTendstoAtBotAtTop_apply_sigmoid (hg : Continuous g) (h₀ : Tendsto g atBot (𝓝 f₀))
    (h₁ : Tendsto g atTop (𝓝 f₁)) (hP : ∀ t, P (g t)) (hP₀ : P f₀) (hP₁ : P f₁) (t : ℝ) (z : Z) :
    ofTendstoAtBotAtTop hg h₀ h₁ hP hP₀ hP₁ (unitInterval.sigmoid t, z) = g t z := by
  rw [ofTendstoAtBotAtTop_apply, Path.ofTendstoAtBotAtTop_apply_sigmoid]

/-- *A constant family sweeps out the constant homotopy.* -/
theorem ofTendstoAtBotAtTop_eq_refl (hg : Continuous g) (h₀ : Tendsto g atBot (𝓝 f₀))
    (h₀' : Tendsto g atTop (𝓝 f₀)) (hP : ∀ t, P (g t)) (hP₀ : P f₀) (hP₀' : P f₀)
    (hgf : ∀ t, g t = f₀) :
    ofTendstoAtBotAtTop hg h₀ h₀' hP hP₀ hP₀' = HomotopyWith.refl f₀ hP₀ := by
  ext x
  rw [ofTendstoAtBotAtTop_apply, Path.ofTendstoAtBotAtTop_eq_refl hg h₀ h₀' hgf]
  simp

end ContinuousMap.HomotopyWith
