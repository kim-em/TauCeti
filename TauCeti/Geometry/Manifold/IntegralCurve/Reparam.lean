/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Analysis.Calculus.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Topology.VectorBundle.Smul
import scripts.DocRoles

set_option doc.verso true

/-!
# Reparametrizing integral curves

Let $`\gamma` be an integral curve of a vector field $`X` on a manifold, and let
$`Y(\gamma(t)) = h(t) \cdot X(\gamma(t))` for a continuous positive function $`h`. If $`\psi` solves
$`\psi' = h \circ \psi`, then $`\gamma \circ \psi` is an integral curve of $`Y`
({forward}`IsMIntegralCurve.comp_of_hasDerivAt`). When $`h` is moreover bounded above, such a
$`\psi` is an order automorphism of $`\mathbb{R}`: the inverse of $`t \mapsto \int_0^t 1 / h`
({name}`TauCeti.exists_orderIso_contDiff_inverse_intervalIntegral`). So $`\gamma \circ \psi` traces
the same oriented orbit as $`\gamma`, with the same limits at $`\pm\infty`. This is how the
trajectories of a vector field and of a positive multiple of it correspond: if $`h` is also bounded
below by a positive constant, the same argument with the factor $`1 / h` goes back.

Let $`\gamma` be a $`T`-periodic integral curve of a vector field $`X` on a manifold, and let $`Y`
be a second vector field which is a nonzero multiple of $`X` along $`\gamma`:
$`Y(\gamma(t)) = h(t) \cdot X(\gamma(t))` with $`h t \ne 0`, for a continuous $`T`-periodic function
$`h`. Then $`\gamma` traces a periodic integral curve of $`Y` after a change of time. If $`h` is
positive, the new time is $`\theta(t) = \int_0^t 1 / h`, and $`\gamma \circ \theta^{-1}` is an
integral curve of $`Y`, since $`(\theta^{-1})' = h \circ \theta^{-1}`. Periodicity of $`h` makes
$`\theta - (\theta T / T) \cdot id` periodic, so $`\theta` is a homeomorphism of $`\mathbb{R}` and
$`\gamma \circ \theta^{-1}` has period $`\theta T`. If $`h` is negative, the time is reversed.

When $`X` does not vanish along $`\gamma`, the factor $`h(t)` is uniquely determined by
$`Y(\gamma(t)) = h(t) \cdot X(\gamma(t))`; since $`\gamma (t + T) = \gamma t`, uniqueness forces
$`h` to be $`T`-periodic. If moreover $`X` and $`Y` are continuous along $`\gamma`, then $`h` is
continuous, so only the pointwise proportionality has to be checked.

This is how one closed orbit of a line field, the closed characteristic of a hypersurface in a
symplectic manifold, is traced by the periodic orbits of different vector fields spanning the line
field, each with its own period.

## Main results

* {forward}`IsMIntegralCurve.comp_of_hasDerivAt`: a change of time solving $`\psi' = h \circ \psi`
  turns an integral curve of $`X` into one of $`Y`.
* {forward}`IsMIntegralCurve.exists_orderIso_isMIntegralCurve_comp`: reparametrization by an order
  automorphism of $`\mathbb{R}`, for a continuous positive factor which is bounded above.
* {forward}`IsMIntegralCurve.exists_homeomorph_isMIntegralCurve_comp_of_abs_le`: reparametrization
  by a homeomorphism of $`\mathbb{R}`, for a continuous nonvanishing factor which is bounded.
* {forward}`IsMIntegralCurve.exists_homeomorph_isMIntegralCurve_comp_of_periodic`: reparametrization
  by a given continuous, periodic, nonvanishing factor.
* {forward}`IsMIntegralCurve.exists_homeomorph_isMIntegralCurve_comp`: reparametrization when $`Y`
  is pointwise a nonzero multiple of $`X` along $`\gamma`, with both fields continuous along
  $`\gamma`.

## References

* H. Hofer, E. Zehnder, _Symplectic Invariants and Hamiltonian Dynamics_, Birkhäuser, 1994,
  Section 1.1 (closed characteristics and their parametrizations by Hamiltonian flows).
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {X Y : (x : M) → TangentSpace I x} {T : ℝ} {h : ℝ → ℝ}

namespace IsMIntegralCurve

/-- *Changing the time of an integral curve.* Let {lean}`γ` be an integral curve of {lean}`X`, and
let {lean}`Y (γ t) = h t • X (γ t)` for every {lean}`t`. If {lean}`ψ` solves
$`\psi' = h \circ \psi`, then $`\gamma \circ \psi` is an integral curve of {lean}`Y`. -/
theorem comp_of_hasDerivAt (hγ : IsMIntegralCurve γ X) (hY : ∀ t, Y (γ t) = h t • X (γ t))
    {ψ : ℝ → ℝ} (hψ : ∀ s, HasDerivAt ψ (h (ψ s)) s) : IsMIntegralCurve (γ ∘ ψ) Y := fun s ↦ by
  have hcomp := (hγ (ψ s)).comp s (hψ s).hasFDerivAt.hasMFDerivAt
  have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (Y ((γ ∘ ψ) s)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ (ψ s))) ∘L .toSpanSingleton ℝ (h (ψ s)) := by
    ext
    simp [hY]
  rw [heq]
  exact hcomp

/-- *Reparametrizing an integral curve along a positive multiple of the field.* Let {lean}`γ` be an
integral curve of {lean}`X`, and let $`Y(\gamma(t)) = h(t) \cdot X(\gamma(t))` for a continuous
function {lean}`h` with $`0 < h \le c`. Then $`\gamma \circ \psi` is an integral curve of {lean}`Y`
for an order automorphism $`\psi` of $`\mathbb{R}` fixing $`0`. In particular $`\gamma \circ \psi`
has the same image as {lean}`γ`, run in the same direction, and the same limits at $`\pm\infty`
({name}`OrderIso.tendsto_atTop`, {name}`OrderIso.tendsto_atBot`). -/
theorem exists_orderIso_isMIntegralCurve_comp (hγ : IsMIntegralCurve γ X) (hh : Continuous h)
    (hpos : ∀ t, 0 < h t) {c : ℝ} (hc : ∀ t, h t ≤ c) (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ IsMIntegralCurve (γ ∘ ψ) Y := by
  -- The inverse of the new time `θ t = ∫₀ᵗ 1 / h`, where `1 / h ≥ 1 / c > 0`.
  obtain ⟨ψ, -, -, hψθ, -, hψd⟩ := TauCeti.exists_orderIso_contDiff_inverse_intervalIntegral
    (hh.inv₀ fun t ↦ (hpos t).ne') (inv_pos.2 ((hpos 0).trans_le (hc 0)))
    (fun t ↦ inv_anti₀ (hpos t) (hc t)) 0
  exact ⟨ψ, by simpa using hψθ 0, hγ.comp_of_hasDerivAt hY fun s ↦ by simpa using hψd s⟩

/-- *Reparametrizing an integral curve along a nonvanishing multiple of the field.* Let {lean}`γ` be
an integral curve of {lean}`X`, and let $`Y(\gamma(t)) = h(t) \cdot X(\gamma(t))` for a continuous
nowhere vanishing function {lean}`h` with $`|h| \le c`. Then $`\gamma \circ \psi` is an integral
curve of {lean}`Y` for a homeomorphism $`\psi` of $`\mathbb{R}` fixing $`0`. -/
theorem exists_homeomorph_isMIntegralCurve_comp_of_abs_le (hγ : IsMIntegralCurve γ X)
    (hh : Continuous h) (hh0 : ∀ t, h t ≠ 0) {c : ℝ} (hc : ∀ t, |h t| ≤ c)
    (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ IsMIntegralCurve (γ ∘ ψ) Y := by
  -- A continuous nonvanishing function on `ℝ` has the constant sign of its value at `0`.
  have hsign : ∀ t, SignType.sign (h t) = SignType.sign (h 0) := fun t ↦
    isPreconnected_univ.sign_eq_of_continuousOn hh.continuousOn (fun t _ ↦ hh0 t) trivial trivial
  rcases (hh0 0).lt_or_gt with hneg0 | hpos0
  · have hneg (t : ℝ) : h t < 0 := sign_eq_neg_one_iff.1 ((hsign t).trans (sign_neg hneg0))
    -- `γ` run backwards is an integral curve of `-X`, of which `Y` is the positive multiple `-h`.
    obtain ⟨φ, hφ0, hφ⟩ := (hγ.comp_mul (-1)).exists_orderIso_isMIntegralCurve_comp
      (h := fun t ↦ -h (t * -1)) (Y := Y) (hh.comp (continuous_id.mul continuous_const)).neg
      (fun t ↦ neg_pos.2 (hneg _)) (fun t ↦ (neg_le_abs _).trans (hc _)) fun t ↦ by simp [hY]
    refine ⟨φ.toHomeomorph.trans (Homeomorph.neg ℝ), by simp [hφ0], ?_⟩
    convert hφ using 1
    ext t
    simp
  · obtain ⟨φ, hφ0, hφ⟩ := hγ.exists_orderIso_isMIntegralCurve_comp hh
      (fun t ↦ sign_eq_one_iff.1 ((hsign t).trans (sign_pos hpos0)))
      (fun t ↦ (le_abs_self _).trans (hc t)) hY
    exact ⟨φ.toHomeomorph, by simpa using hφ0, hφ⟩

/-- The reparametrization for a positive factor {lean}`h`, by the time change
{name}`Function.Periodic.exists_homeomorph_hasDerivAt_of_pos`. -/
private theorem exists_homeomorph_isMIntegralCurve_comp_of_pos (hγ : IsMIntegralCurve γ X)
    (hT : T ≠ 0) (hper : Periodic γ T) (hh : Continuous h) (hpos : ∀ t, 0 < h t)
    (hhT : Periodic h T) (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ ∃ T', T' ≠ 0 ∧ Periodic (γ ∘ ψ) T' ∧
      IsMIntegralCurve (γ ∘ ψ) Y := by
  -- Replacing `T` by `-T` if necessary, the common period of `γ` and `h` is positive.
  obtain ⟨T₀, hT₀, hper₀, hhT₀⟩ : ∃ T₀, 0 < T₀ ∧ Periodic γ T₀ ∧ Periodic h T₀ := by
    rcases hT.lt_or_gt with hT | hT
    exacts [⟨-T, neg_pos.2 hT, hper.neg, hhT.neg⟩, ⟨T, hT, hper, hhT⟩]
  obtain ⟨ψ, hψ0, ⟨T', hT', hψT'⟩, hψd⟩ := hhT₀.exists_homeomorph_hasDerivAt_of_pos hT₀ hh hpos
  exact ⟨ψ, hψ0, T', hT', fun s ↦ by simp only [comp_apply, hψT', hper₀ (ψ s)],
    hγ.comp_of_hasDerivAt hY hψd⟩

/-- *Reparametrizing a periodic integral curve.* Let {lean}`γ` be an integral curve of {lean}`X` of
nonzero period {lean}`T`, and let $`Y(\gamma(t)) = h(t) \cdot X(\gamma(t))` for a continuous,
{lean}`T`-periodic, nowhere vanishing function {lean}`h`. Then, for a homeomorphism $`\psi` of
$`\mathbb{R}` fixing $`0`, the curve $`\gamma \circ \psi` is a periodic integral curve of {lean}`Y`,
of nonzero period.
-/
theorem exists_homeomorph_isMIntegralCurve_comp_of_periodic
    (hγ : IsMIntegralCurve γ X) (hT : T ≠ 0) (hper : Periodic γ T) (hh : Continuous h)
    (hh0 : ∀ t, h t ≠ 0) (hhT : Periodic h T) (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ ∃ T', T' ≠ 0 ∧ Periodic (γ ∘ ψ) T' ∧
      IsMIntegralCurve (γ ∘ ψ) Y := by
  -- A continuous nonvanishing function on `ℝ` is everywhere negative or everywhere positive.
  rcases isPreconnected_univ.forall_lt_or_forall_lt (g := fun _ ↦ (0 : ℝ)) hh.continuousOn
    continuousOn_const fun t _ ↦ hh0 t with hneg | hpos
  swap
  · exact exists_homeomorph_isMIntegralCurve_comp_of_pos hγ hT hper hh (fun t ↦ hpos t trivial)
      hhT hY
  replace hneg (t : ℝ) : h t < 0 := hneg t trivial
  -- For a negative factor, reparametrize along `-Y` with the factor `-h`, then reverse time.
  obtain ⟨ψ, hψ0, T', hT', hper', hψ⟩ :=
    exists_homeomorph_isMIntegralCurve_comp_of_pos (Y := fun x ↦ -Y x) hγ hT hper hh.neg
      (fun t ↦ neg_pos.2 (hneg t)) (fun t ↦ by simp [hhT t])
      fun t ↦ by rw [hY, Pi.neg_apply, neg_smul]
  refine ⟨(Homeomorph.neg ℝ).trans ψ, by simp [hψ0], T', hT', fun s ↦ ?_, ?_⟩
  · have := hper'.sub_eq (-s)
    simp only [comp_apply, Homeomorph.trans_apply, Homeomorph.coe_neg, neg_add,
      ← sub_eq_add_neg] at this ⊢
    exact this
  · have hrev := (isMIntegralCurve_comp_mul_ne_zero (γ := γ ∘ ψ) (v := fun x ↦ -Y x)
      (neg_ne_zero.2 one_ne_zero)).2 hψ
    have hYY : ((-1 : ℝ) • fun x ↦ -Y x) = Y := by
      funext x
      simp
    rw [hYY] at hrev
    convert hrev using 1
    funext s
    simp

/-- *Reparametrizing a periodic integral curve along a proportional field.* Let {lean}`γ` be an
integral curve of {lean}`X` of nonzero period {lean}`T`, along which {lean}`X` does not vanish and
both {lean}`X` and {lean}`Y` are continuous. If $`Y(\gamma(t))` is a nonzero multiple of
$`X(\gamma(t))` for every $`t`, then, for a homeomorphism $`\psi` of $`\mathbb{R}` fixing $`0`, the
curve $`\gamma \circ \psi` is a periodic integral curve of {lean}`Y`, of nonzero period. -/
theorem exists_homeomorph_isMIntegralCurve_comp [IsManifold I 1 M] (hγ : IsMIntegralCurve γ X)
    (hT : T ≠ 0) (hper : Periodic γ T) (hX : ∀ t, ContinuousAt (T% X) (γ t))
    (hY : ∀ t, ContinuousAt (T% Y) (γ t)) (hX0 : ∀ t, X (γ t) ≠ 0)
    (hYX : ∀ t, ∃ a : ℝ, a ≠ 0 ∧ Y (γ t) = a • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ ∃ T', T' ≠ 0 ∧ Periodic (γ ∘ ψ) T' ∧
      IsMIntegralCurve (γ ∘ ψ) Y := by
  choose a ha0 ha using hYX
  have hcont : Continuous a := continuous_iff_continuousAt.2 fun t ↦
    TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul (φ := fun t ↦ T% X (γ t))
      (ψ := fun t ↦ T% Y (γ t)) ((hX t).comp hγ.continuous.continuousAt)
      ((hY t).comp hγ.continuous.continuousAt) (Filter.Eventually.of_forall fun s ↦ by
        simp only [TotalSpace.mk', ha s]) (hX0 t)
  -- The factor is determined by `X (γ t) ≠ 0`, so it inherits the period of `γ`.
  have haT : Periodic a T := fun t ↦ smul_left_injective ℝ (hX0 t) <| by
    have h1 := ha (t + T)
    rw [hper t] at h1
    exact h1.symm.trans (ha t)
  exact hγ.exists_homeomorph_isMIntegralCurve_comp_of_periodic hT hper hcont ha0 haT ha

end IsMIntegralCurve
