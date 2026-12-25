/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import TauCeti.MeasureTheory.Function.FunctionNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Fully symmetric function norms

A function norm $`\rho` on $`(\alpha, \mu)` is _fully symmetric_ if $`\rho g \le \rho f` whenever
the integrated decreasing rearrangements satisfy $`\int_0^t g^* \le \int_0^t f^*` for every
$`t > 0`, that is, whenever $`g` is submajorized by $`f` in the sense of Hardy, Littlewood and
Pólya. A fully symmetric norm is in particular rearrangement invariant: $`\rho f = \rho g` as soon
as $`f^*` and $`g^*` agree on $`(0, \infty)`.

Full symmetry is the property that lets a function norm be compared through rearrangements: it
is what transports a norm from Lebesgue measure on an interval to other measure spaces, and the
Marcinkiewicz norms are the basic examples. The integral is fully symmetric, since
$`\int f \, d\mu = \int_{(0, \infty)} f^*` is the increasing limit of $`\int_0^t f^*`.

## Main declarations

* {forward}`TauCeti.FunctionNorm.IsFullySymmetric`: fully symmetric function norms.
* {forward}`TauCeti.FunctionNorm.IsFullySymmetric.map_eq_of_eqOn`: rearrangement invariance.
* {forward}`TauCeti.FunctionNorm.isFullySymmetric_lintegral`: the integral is fully symmetric.

## References

* C. Bennett and R. Sharpley, _Interpolation of Operators_, Academic Press, 1988, Chapter 2,
  Definition 4.1 and Theorem 4.6.
* P. van den Bosch, _The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces_,
  master's thesis, TU Delft, 2019, Definition 3.21.
-/

public noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace FunctionNorm

variable {ρ : FunctionNorm μ} {f g : α →ₘ[μ] ℝ≥0∞}

/-- A function norm is *fully symmetric* if $`\rho g \le \rho f` whenever
$`\int_0^t g^* \le \int_0^t f^*` for every $`t > 0`. -/
def IsFullySymmetric (ρ : FunctionNorm μ) : Prop :=
  ∀ ⦃f g : α →ₘ[μ] ℝ≥0∞⦄, (∀ t : ℝ, 0 < t →
    μ.integratedDecreasingRearrangement g t ≤
      μ.integratedDecreasingRearrangement f t) → ρ g ≤ ρ f

theorem isFullySymmetric_iff : ρ.IsFullySymmetric ↔
    ∀ ⦃f g : α →ₘ[μ] ℝ≥0∞⦄, (∀ t : ℝ, 0 < t →
      μ.integratedDecreasingRearrangement g t ≤
        μ.integratedDecreasingRearrangement f t) → ρ g ≤ ρ f :=
  Iff.rfl

theorem IsFullySymmetric.map_le (hρ : ρ.IsFullySymmetric)
    (h : ∀ t : ℝ, 0 < t → μ.integratedDecreasingRearrangement g t ≤
      μ.integratedDecreasingRearrangement f t) : ρ g ≤ ρ f :=
  hρ h

/-- A fully symmetric function norm is *rearrangement invariant*: it takes the same value on
two classes whose decreasing rearrangements agree on $`(0, \infty)`. -/
theorem IsFullySymmetric.map_eq_of_eqOn (hρ : ρ.IsFullySymmetric)
    (h : EqOn (μ.decreasingRearrangement f) (μ.decreasingRearrangement g) (Ioi 0)) :
    ρ f = ρ g := by
  exact le_antisymm
    (hρ.map_le fun t _ ↦ (μ.integratedDecreasingRearrangement_congr h t).le)
    (hρ.map_le fun t _ ↦ (μ.integratedDecreasingRearrangement_congr h t).ge)

/-- The integral is a fully symmetric function norm. -/
theorem isFullySymmetric_lintegral : (lintegral μ).IsFullySymmetric := fun f g h ↦ by
  rw [lintegral_apply, lintegral_apply,
    ← μ.iSup_integratedDecreasingRearrangement g.aemeasurable,
    ← μ.iSup_integratedDecreasingRearrangement f.aemeasurable]
  refine iSup_mono fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact h _ (Nat.cast_pos.2 hn)

end FunctionNorm

end TauCeti
