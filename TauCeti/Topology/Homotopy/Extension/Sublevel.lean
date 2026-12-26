/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.BarTent
public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import TauCeti.Topology.Order.Sublevel
import scripts.DocRoles

set_option doc.verso true

/-!
# Sublevels with a collar are closed cofibrations

Let $`f : X \to \mathbb{R}` be continuous and let $`\varphi t` be a continuous motion of $`X`, with
$`\varphi 0` the identity, which lowers $`f` at unit speed through the band $`a \le f \le b`, where
$`a < b`: if $`f x \le b` and $`f x - t \ge a` with $`t \ge 0`, then $`f(\varphi(t, x)) = f(x) - t`.
The band then serves as a collar of the sublevel $`\{f \le a\}`, and the sublevel is a closed
cofibration.

Explicit NDR data for $`\{f \le a\}` ({forward}`TauCeti.sublevelNDRPair`) push points of the band
down along $`\varphi`. A point of value $`v` moves for the time
{forward_lean (ns := TauCeti)}`barTent (a, b) v = max 0 (min (v - a) (b - v))`
({name}`TauCeti.barTent`): the whole way down to the level $`a` from values $`v \le (a + b) / 2`,
and less and less above, so that no point of value outside $`(a, b)` moves. The control function
$`\max(0, \min(1, 2(f - a) / (b - a)))` vanishes exactly on $`\{f \le a\}` and is less than $`1`
exactly where $`f < (a + b) / 2`. Hence $`\{f \le a\}` has the homotopy extension property in $`X`
({forward}`TauCeti.hasHomotopyExtensionProperty_sublevel_of_apply_eq_sub`).

The deformation never raises $`f`, so it keeps every sublevel $`\{f \le c\}` invariant, and the NDR
data restrict to every larger sublevel ({name}`TauCeti.NDRPair.restrict`): the inclusion of
$`\{f \le a\}` into $`\{f \le c\}`, for $`a \le c`, is a closed cofibration
({forward}`TauCeti.hasHomotopyExtensionProperty_range_sublevelInclusion_of_apply_eq_sub`). This is
the form in which the sublevels of an exhaustion are the stages of a tower of closed cofibrations.

On a manifold the motion is the flow of a vector field $`X` with $`\operatorname{df}(X) = -1` near a
compact band without critical points, so that sublevels at regular values with a compact band above
them are closed cofibrations.

## Main declarations

* {forward}`TauCeti.sublevelNDRPair`: NDR data for a sublevel with a collar.
* {forward}`TauCeti.hasHomotopyExtensionProperty_sublevel_of_apply_eq_sub`: the sublevel
  $`\{f \le a\}` has the homotopy extension property in $`X`.
* {forward}`TauCeti.hasHomotopyExtensionProperty_range_sublevelInclusion_of_apply_eq_sub`: the
  inclusion of $`\{f \le a\}` into a larger sublevel is a closed cofibration.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1, for the descending motion through a band without critical values.
* N. E. Steenrod, _A convenient category of topological spaces_, Michigan Math. J. 14 (1967),
  133–152, Section 6, for NDR pairs.
-/

public section

open Set unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {a b : ℝ}

variable (hf : Continuous f) (hab : a < b) (φ : ℝ → X → X) (hφ : Continuous (Function.uncurry φ))
  (hφ0 : ∀ x, φ 0 x = x)
  (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)

include hf hab hφ hφ0 hφf

/-- *NDR data for a sublevel with a collar.* Let $`\varphi t` be a continuous motion of {lean}`X`,
with {lean}`φ 0` the identity, which lowers the continuous function {lean}`f` at unit speed through
the band $`a \le f \le b`, where $`a < b`. Then $`\{f \le a\}` has NDR data with control function
$`\max(0, \min(1, 2(f - a) / (b - a)))` and deformation $`(t, x) \mapsto \varphi (t \tau(f x)) x`,
where $`\tau(v) = \operatorname{barTent}((a, b), v) = \max(0, \min(v - a, b - v))`. -/
noncomputable def sublevelNDRPair : NDRPair {x | f x ≤ a} where
  control := ⟨fun x ↦ projIcc 0 1 zero_le_one (2 * (f x - a) / (b - a)), by fun_prop⟩
  control_eq_zero_iff x := by
    rw [ContinuousMap.coe_mk, projIcc_eq_zero, div_le_iff₀ (sub_pos.2 hab), zero_mul,
      mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  deformation := ⟨fun p ↦ φ (p.1 * barTent (a, b) (f p.2)) p.2,
    (hφ.comp (by fun_prop : Continuous fun p : I × X ↦
      ((p.1 : ℝ) * barTent (a, b) (f p.2), p.2))).congr fun _ ↦ rfl⟩
  deformation_zero x := by simp [hφ0]
  deformation_of_mem t x hx := by
    simp [(barTent_eq_zero_iff (p := (a, b)) (t := f x)).2 (.inl hx), hφ0]
  deformation_one_mem {x} hx := by
    have hba := sub_pos.2 hab
    rw [← Subtype.coe_lt_coe, ContinuousMap.coe_mk, Icc.coe_one, coe_projIcc, max_lt_iff,
      min_lt_iff, div_lt_one hba] at hx
    have hmid : 2 * (f x - a) < b - a := hx.2.resolve_left (lt_irrefl 1)
    rcases le_or_gt (f x) a with hxa | hxa
    · simp [(barTent_eq_zero_iff (p := (a, b)) (t := f x)).2 (.inl hxa), hφ0, hxa]
    rw [ContinuousMap.coe_mk, Icc.coe_one, one_mul, mem_ofPred_eq,
      barTent_eq_sub_fst (p := (a, b)) hxa.le hmid.le,
      hφf x _ (by linarith) (by linarith) (by linarith)]
    linarith

/-- The control function of {name}`TauCeti.sublevelNDRPair` is
$`\max(0, \min(1, 2(f - a) / (b - a)))`. -/
@[simp]
theorem coe_sublevelNDRPair_control (x : X) :
    ((sublevelNDRPair hf hab φ hφ hφ0 hφf).control x : ℝ) =
      max 0 (min 1 (2 * (f x - a) / (b - a))) :=
  coe_projIcc 0 1 zero_le_one _

/-- The deformation of {name}`TauCeti.sublevelNDRPair` moves a point {lean}`x` along {lean}`φ` for
the time {lean}`t * barTent (a, b) (f x)`. -/
@[simp]
theorem sublevelNDRPair_deformation (t : I) (x : X) :
    (sublevelNDRPair hf hab φ hφ hφ0 hφf).deformation (t, x) =
      φ (t * barTent (a, b) (f x)) x :=
  (rfl)

/-- The deformation of {name}`TauCeti.sublevelNDRPair` fixes every point with {lean}`b ≤ f x`. -/
theorem sublevelNDRPair_deformation_of_le (t : I) {x : X} (hx : b ≤ f x) :
    (sublevelNDRPair hf hab φ hφ hφ0 hφf).deformation (t, x) = x := by
  rw [sublevelNDRPair_deformation, (barTent_eq_zero_iff (p := (a, b))).2 (.inr hx), mul_zero,
    hφ0]

/-- The deformation of {name}`TauCeti.sublevelNDRPair` never raises {lean}`f`. -/
theorem apply_sublevelNDRPair_deformation_le (t : I) (x : X) :
    f ((sublevelNDRPair hf hab φ hφ hφ0 hφf).deformation (t, x)) ≤ f x := by
  rw [sublevelNDRPair_deformation]
  rcases (barTent_nonneg (a, b) (f x)).eq_or_lt with h | h
  · rw [← h, mul_zero, hφ0]
  obtain ⟨hax, hxb⟩ := barTent_pos_iff.1 h
  have hle : barTent (a, b) (f x) ≤ f x - a := barTent_le_sub_fst hax.le
  have hs : (t : ℝ) * barTent (a, b) (f x) ≤ barTent (a, b) (f x) :=
    mul_le_of_le_one_left h.le t.property.2
  rw [hφf x _ (mul_nonneg t.property.1 h.le) (by linarith) hxb.le]
  linarith [mul_nonneg t.property.1 h.le]

/-- *A sublevel with a collar is a closed cofibration.* If a continuous motion {lean}`φ` of
{lean}`X`, with {lean}`φ 0` the identity, lowers the continuous function {lean}`f` at unit speed
through the band $`a \le f \le b`, where $`a < b`, then $`\{f \le a\}` has the homotopy extension
property in {lean}`X`. -/
theorem hasHomotopyExtensionProperty_sublevel_of_apply_eq_sub :
    HasHomotopyExtensionProperty {x | f x ≤ a} :=
  (sublevelNDRPair hf hab φ hφ hφ0 hφf).hasHomotopyExtensionProperty

/-- *The inclusion of a sublevel with a collar into a larger sublevel is a closed cofibration.* If a
continuous motion {lean}`φ` of {lean}`X`, with {lean}`φ 0` the identity, lowers the continuous
function {lean}`f` at unit speed through the band $`a \le f \le b`, where $`a < b`, then for every
$`c \ge a` the image of $`\{f \le a\}` in $`\{f \le c\}` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_range_sublevelInclusion_of_apply_eq_sub {c : ℝ}
    (hac : a ≤ c) : HasHomotopyExtensionProperty (range (sublevelInclusion f a c hac)) := by
  have hrange : range (sublevelInclusion f a c hac) =
      ((↑) ⁻¹' {x | f x ≤ a} : Set {x | f x ≤ c}) := by
    rw [sublevelInclusion_eq_inclusion]
    exact range_inclusion (sublevel_mono f hac)
  rw [hrange]
  exact ((sublevelNDRPair hf hab φ hφ hφ0 hφf).restrict fun t y hy ↦
    (apply_sublevelNDRPair_deformation_le hf hab φ hφ hφ0 hφf t y).trans
      hy).hasHomotopyExtensionProperty

end TauCeti
