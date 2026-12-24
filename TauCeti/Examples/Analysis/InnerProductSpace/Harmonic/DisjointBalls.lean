/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Topology.Connected.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Subharmonic functions on two disjoint open sets

A subharmonic function $`u : E \to [-\infty, \infty)` ({name}`TauCeti.ESubharmonicOn`) on a
_connected_ open set that is not identically $`-\infty` is locally integrable, and the set where it
equals $`-\infty` is Lebesgue-null (Demailly, Theorem 4.17); if it attains its maximum, it is
constant (Demailly, 4.14, {name}`TauCeti.ESubharmonicOn.eqOn_const_of_isMaxOn`). This file checks
that connectedness cannot be dropped from either statement.

The constant $`-\infty` is subharmonic ({name}`TauCeti.eSubharmonicOn_bot`), and on a nonempty open
set $`U` it equals $`-\infty` on all of $`U`, so it is not locally integrable there. On a
disconnected open set the same happens for a function that is not identically $`-\infty`: if $`V`
and $`W` are disjoint open sets, the function equal to $`0` on $`V` and to $`-\infty` on $`W` is
subharmonic on $`V \cup W` ({forward}`TauCeti.Examples.DisjointBalls.eSubharmonicOn_indicator_bot`),
since every closed ball in $`V \cup W` lies in one of the two sets. When $`W` is nonempty, the set
where it equals $`-\infty` has positive measure
({forward}`TauCeti.Examples.DisjointBalls.not_ae_indicator_bot_ne_bot`).

* {forward}`TauCeti.Examples.DisjointBalls.exists_eSubharmonicOn_of_not_isPreconnected`: on every
  open set that is not preconnected there is a subharmonic function, finite at some point, that
  equals $`-\infty` on a set of positive measure.
* {forward}`TauCeti.Examples.DisjointBalls.eSubharmonicOn_and_ne_bot_and_not_ae_ne_bot_indicator_ball`:
  the instance on two disjoint balls, with $`u = 0` on $`\operatorname{ball}(a, r)` and
  $`u = -\infty` on $`\operatorname{ball}(b, s)`.

For the maximum principle, the function equal to $`0` on $`\operatorname{ball}(a, r)` and to $`-1`
on a disjoint ball $`\operatorname{ball}(b, s)` is harmonic on their union, hence subharmonic, and
attains its maximum at $`a` without being constant
({forward}`TauCeti.Examples.DisjointBalls.harmonicOnNhd_and_isMaxOn_and_not_eqOn_const_indicator_ball`).
On every open set that is not preconnected the same construction refutes the strong maximum
principle ({name}`IsOpen.isPreconnected_iff_forall_eSubharmonicOn_isMaxOn_eqOn_const`).

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4, the maximum
  principle 4.14 and Theorem 4.17.
-/

public section

namespace TauCeti.Examples.DisjointBalls

open InnerProductSpace MeasureTheory Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V W : Set E}

/-- If {lean}`V` and {lean}`W` are disjoint open sets, the function equal to $`0` on {lean}`V` and
to $`-\infty` on {lean}`W` is subharmonic on $`V \cup W`. -/
theorem eSubharmonicOn_indicator_bot (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W) :
    ESubharmonicOn (W.indicator fun _ ↦ (⊥ : EReal)) (V ∪ W) :=
  ((eSubharmonicOn_const EReal.zero_ne_top).congr fun _ hx ↦
      (indicator_of_notMem (hVW.notMem_of_mem_left hx) _).symm).union_of_isOpen_of_disjoint
    (eSubharmonicOn_bot.congr fun _ hx ↦ (indicator_of_mem hx fun _ ↦ ⊥).symm) hV hW hVW

/-- The function equal to $`-\infty` on a nonempty open set $`W \subseteq U` is not finite almost
everywhere on {lean}`U`. -/
theorem not_ae_indicator_bot_ne_bot (hW : IsOpen W) (hWne : W.Nonempty) (hWU : W ⊆ U) :
    ¬ ∀ᵐ x ∂(volume : Measure E).restrict U, W.indicator (fun _ ↦ (⊥ : EReal)) x ≠ ⊥ := by
  intro h
  have h0 : (volume : Measure E).restrict U W = 0 :=
    measure_eq_zero_iff_ae_notMem.2 <| h.mono fun x hx hxW ↦ hx (indicator_of_mem hxW _)
  rw [Measure.restrict_apply hW.measurableSet, inter_eq_left.2 hWU] at h0
  exact hW.measure_ne_zero volume hWne h0

/-- *Connectedness is needed for local integrability.* On an open set {lean}`U` that is not
preconnected there is a subharmonic function $`u`, finite at some point of {lean}`U`, that equals
$`-\infty` on a subset of {lean}`U` of positive measure, so it is not locally integrable on
{lean}`U`. -/
theorem exists_eSubharmonicOn_of_not_isPreconnected (hU : IsOpen U) (hU' : ¬ IsPreconnected U) :
    ∃ u : E → EReal, ESubharmonicOn u U ∧ (∃ x ∈ U, u x ≠ ⊥) ∧
      ¬ ∀ᵐ x ∂(volume : Measure E).restrict U, u x ≠ ⊥ := by
  obtain ⟨V, W, hV, hW, ⟨x, hx⟩, hWne, hVW, rfl⟩ := hU.not_isPreconnected_iff.1 hU'
  refine ⟨_, eSubharmonicOn_indicator_bot hV hW hVW, ⟨x, Or.inl hx, ?_⟩,
    not_ae_indicator_bot_ne_bot hW hWne subset_union_right⟩
  rw [indicator_of_notMem (hVW.notMem_of_mem_left hx)]
  exact EReal.zero_ne_bot

/-- *Two disjoint balls.* On the union of two disjoint balls {lean}`ball a r` and {lean}`ball b s`,
the function equal to $`0` on the first and to $`-\infty` on the second is subharmonic and finite at
{lean}`a`, but it equals $`-\infty` on a set of positive measure. -/
theorem eSubharmonicOn_and_ne_bot_and_not_ae_ne_bot_indicator_ball {a b : E} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hab : Disjoint (ball a r) (ball b s)) :
    ESubharmonicOn ((ball b s).indicator fun _ ↦ (⊥ : EReal)) (ball a r ∪ ball b s) ∧
      (ball b s).indicator (fun _ ↦ (⊥ : EReal)) a ≠ ⊥ ∧
      ¬ ∀ᵐ x ∂(volume : Measure E).restrict (ball a r ∪ ball b s),
        (ball b s).indicator (fun _ ↦ (⊥ : EReal)) x ≠ ⊥ := by
  refine ⟨eSubharmonicOn_indicator_bot isOpen_ball isOpen_ball hab, ?_,
    not_ae_indicator_bot_ne_bot isOpen_ball (nonempty_ball.2 hs) subset_union_right⟩
  rw [indicator_of_notMem (hab.notMem_of_mem_left (mem_ball_self hr))]
  exact EReal.zero_ne_bot

omit [MeasurableSpace E] [BorelSpace E] in
/-- *The maximum principle needs connectedness.* On the union of two disjoint balls {lean}`ball a r`
and {lean}`ball b s`, the function equal to $`0` on the first and to $`-1` on the second is
harmonic, attains its maximum at {lean}`a`, and is not constant. -/
theorem harmonicOnNhd_and_isMaxOn_and_not_eqOn_const_indicator_ball {a b : E} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hab : Disjoint (ball a r) (ball b s)) :
    HarmonicOnNhd ((ball b s).indicator fun _ ↦ (-1 : ℝ)) (ball a r ∪ ball b s) ∧
      IsMaxOn ((ball b s).indicator fun _ ↦ (-1 : ℝ)) (ball a r ∪ ball b s) a ∧
      ∀ c : ℝ, ¬ EqOn ((ball b s).indicator fun _ ↦ (-1 : ℝ)) (Function.const E c)
        (ball a r ∪ ball b s) := by
  have ha : (ball b s).indicator (fun _ ↦ (-1 : ℝ)) a = 0 :=
    indicator_of_notMem (hab.notMem_of_mem_left (mem_ball_self hr)) _
  refine ⟨harmonicOnNhd_indicator_const isOpen_ball isOpen_ball hab _,
    isMaxOn_iff.2 fun x _ ↦ ?_, fun c h ↦ ?_⟩
  · rw [ha]
    exact indicator_nonpos (fun _ _ ↦ neg_nonpos.2 zero_le_one) x
  · have h₁ := h (.inl (mem_ball_self hr))
    have h₂ := h (.inr (mem_ball_self hs))
    rw [ha, Function.const_apply] at h₁
    rw [indicator_of_mem (mem_ball_self hs), Function.const_apply, ← h₁] at h₂
    norm_num at h₂

end TauCeti.Examples.DisjointBalls
