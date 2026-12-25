/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.Matrix.Ultra.Mul
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gauge
import scripts.DocRoles

set_option doc.verso true

/-!
# Data that raise the gauges of dual Weyl modules by a bounded factor

Let $`\omega` be a representation of $`G \times H` on a space of data $`S` over $`R`, and $`J` a
linear map from data to linear maps between the coordinate vectors of two products of dual Weyl
modules (the jet matrix of a theta kernel). Let
$`\gamma_g = \operatorname{weylGauge}(\iota, \mu, e, \pi, g)` and
$`\gamma'_h = \operatorname{weylGauge}(\iota, \mu', e', \pi', h)` be the gauges
({name}`TauCeti.DualWeylModule.weylGauge`) of these modules over the normed field $`K` at points
$`g : G`, $`h : H`, read through a ring homomorphism $`\iota` from $`R` to $`K`; the intended case
is $`p`-adic, e.g. $`K = \mathbb{C}_p`. For base points $`d : G`, $`d' : H` and $`C : \mathbb{R}`, a
datum $`\Phi` *raises gauges by at most $`C` from $`d` to $`d'`*
({forward}`TauCeti.ThetaLift.RaisesGauges`) if

$`\gamma'_{h d'}(J(\omega(g, h)\Phi)(\xi)) \le \max(C, 0) \cdot \gamma_{g d}(\xi)`

for all $`g`, $`h` and $`\xi`. The factor is {forward_lean}`max C 0`, so that the condition with
$`C \ge 0` is the one with factor $`C`, and $`0` raises gauges by at most every $`C`.

## Main definitions and results

* {forward}`TauCeti.ThetaLift.RaisesGauges`: the condition above, unfolded by
  {forward}`TauCeti.ThetaLift.raisesGauges_iff`.
* {forward}`TauCeti.ThetaLift.raisesGaugesSubmonoid`: if $`K` is ultrametric, the data that raise
  gauges by at most $`C` form an additive submonoid
  ({forward (full := TauCeti.ThetaLift.RaisesGauges.add)}`RaisesGauges.add`).
* {forward}`TauCeti.ThetaLift.RaisesGauges.mono`, {forward}`TauCeti.ThetaLift.RaisesGauges.smul`:
  monotonicity in $`C`, and $`c \cdot \Phi` raises gauges by at most $`\|\iota(c)\| \cdot C`.
* {forward}`TauCeti.ThetaLift.RaisesGauges.apply_iff`: translating the datum by $`(g_0, h_0)`
  amounts to translating the base points.
* {forward}`TauCeti.ThetaLift.raisesGauges_mul_integral_iff`: base points matter only up to right
  multiplication by points whose images are integral together with their inverses.
* {forward}`TauCeti.ThetaLift.raisesGauges_of_norm_apply_single_le`: the *entrywise criterion*. If
  all points of $`G` and $`H` are integral and the jet matrices of all translates
  $`\omega (g, h) \Phi` have entries $`J(\omega(g, h)\Phi)(\mathrm{Pi.single}(i, 1))(i')` with
  $`\|\iota(\mathrm{entry})\| \le C`, then $`\Phi` raises gauges by at most $`C`;
  {forward}`TauCeti.ThetaLift.raisesGauges_of_mapsTo_of_norm_apply_single_le`: the same for every
  datum of an $`\omega`-stable set whose jet matrices have such entries.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean][ThetaLiftGauge], declarations the source's
gauge-raising predicate, its scalar-multiplication lemma, its translation lemma and the final
estimate of the source's Schur-jet raising lemma. There the kernel [New.Kernel][Kernel-133] is
abstract too (a representation $`\omega` with an equivariant jet map) and the gauges are
[New.weylGauge][weylGauge-126]. The source's criterion is for the theta kernel of a pair of
definite spaces: it uses weak approximation and rational points to move arbitrary points to integral
ones, and allows a diagonal base point that weights the rows of the jet matrix. Here the
points are assumed integral and the weights are $`1`.

[ThetaLiftGauge]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean
[Kernel-133]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/CompactLift/ThetaKernelDefs.lean#L133
[weylGauge-126]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean#L126
-/

public section

open Matrix TauCeti.DualWeylModule

namespace TauCeti.ThetaLift

variable {R K G H S : Type*} [CommRing R] [NormedField K] [Group G] [Group H]
  [AddCommGroup S] [Module R S]
  {T : Type*} [Fintype T] [DecidableEq T] {N : T → ℕ} {μ : T → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
  {T' : Type*} [Fintype T'] [DecidableEq T'] {N' : T' → ℕ} {μ' : T' → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N' τ) (μ' τ))]

variable (ι : R →+* K) (e : T → ℤ) (π : G →* ∀ τ, GL (Fin (N τ)) K) (e' : T' → ℤ)
  (π' : H →* ∀ τ, GL (Fin (N' τ)) K) (ω : Representation R (G × H) S)
  (J : S →ₗ[R] ((∀ τ, BoundedSSYT (N τ) (μ τ)) → R) →ₗ[R] ((∀ τ, BoundedSSYT (N' τ) (μ' τ)) → R))

/-- A datum {lean}`Φ` *raises gauges by at most {lean}`C` from {lean}`d` to {lean}`d'`* for the
representation {lean}`ω` and the jet map
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` if for all $`g`, $`h` and
$`\xi`, the gauge {lean}`weylGauge ι μ' e' π'` at $`h \cdot d'` of $`J (\omega (g, h) \Phi) \xi` is
at most {lean}`max C 0` times the gauge {lean}`weylGauge ι μ e π` at $`g \cdot d` of $`\xi`. -/
def RaisesGauges (d : G) (d' : H) (C : ℝ) (Φ : S) : Prop :=
  ∀ (g : G) (h : H) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R),
    weylGauge ι μ' e' π' (h * d') (J (ω (g, h) Φ) ξ) ≤ max C 0 * weylGauge ι μ e π (g * d) ξ

variable {ι e π e' π' ω J} {d : G} {d' : H} {C C' : ℝ} {Φ Ψ : S}

/-- The defining property of {name}`RaisesGauges`, for use outside this file. -/
theorem raisesGauges_iff : RaisesGauges ι e π e' π' ω J d d' C Φ ↔
    ∀ (g : G) (h : H) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R),
      weylGauge ι μ' e' π' (h * d') (J (ω (g, h) Φ) ξ) ≤ max C 0 * weylGauge ι μ e π (g * d) ξ :=
  Iff.rfl

namespace RaisesGauges

/-- The zero datum raises gauges by at most every {lean}`C`. -/
theorem zero : RaisesGauges ι e π e' π' ω J d d' C 0 := fun g _ ξ ↦ by
  simpa using mul_nonneg (le_max_right C 0) (apply_nonneg (weylGauge ι μ e π (g * d)) ξ)

/-- If {lean}`K` is ultrametric, sums of data that raise gauges by at most {lean}`C` raise gauges by
at most {lean}`C`. -/
theorem add [IsUltrametricDist K] (hΦ : RaisesGauges ι e π e' π' ω J d d' C Φ)
    (hΨ : RaisesGauges ι e π e' π' ω J d d' C Ψ) :
    RaisesGauges ι e π e' π' ω J d d' C (Φ + Ψ) := fun g h ξ ↦ by
  simp only [map_add, LinearMap.add_apply]
  exact (isNonarchimedean_weylGauge _ _ _).trans (max_le (hΦ g h ξ) (hΨ g h ξ))

/-- Raising gauges by at most {lean}`C` is monotone in {lean}`C`. -/
theorem mono (hΦ : RaisesGauges ι e π e' π' ω J d d' C Φ) (hC : C ≤ C') :
    RaisesGauges ι e π e' π' ω J d d' C' Φ := fun g h ξ ↦
  (hΦ g h ξ).trans (by gcongr)

/-- If {lean}`Φ` raises gauges by at most {lean}`C` and {lean}`‖ι c‖ * C ≤ C'`, then $`c \cdot \Phi`
raises gauges by at most {lean}`C'`. -/
theorem smul (c : R) (hΦ : RaisesGauges ι e π e' π' ω J d d' C Φ) (hC : ‖ι c‖ * C ≤ C') :
    RaisesGauges ι e π e' π' ω J d d' C' (c • Φ) := fun g h ξ ↦ by
  rw [map_smul, map_smul, LinearMap.smul_apply, weylGauge_smul]
  calc
    _ ≤ ‖ι c‖ * (max C 0 * weylGauge ι μ e π (g * d) ξ) := by gcongr; exact hΦ g h ξ
    _ = max (‖ι c‖ * C) 0 * weylGauge ι μ e π (g * d) ξ := by
      rw [← mul_assoc, mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
    _ ≤ max C' 0 * weylGauge ι μ e π (g * d) ξ := by gcongr

/-- Translating the datum by $`(g_0, h_0)` amounts to translating the base points:
{lean}`ω (g₀, h₀) Φ` raises gauges by at most {lean}`C` from $`g_0 \cdot d` to $`h_0 \cdot d'`
exactly when {lean}`Φ` raises gauges by at most {lean}`C` from {lean}`d` to {lean}`d'`. -/
theorem apply_iff {g₀ : G} {h₀ : H} :
    RaisesGauges ι e π e' π' ω J (g₀ * d) (h₀ * d') C (ω (g₀, h₀) Φ) ↔
      RaisesGauges ι e π e' π' ω J d d' C Φ := by
  have hω (a b : G × H) : ω a (ω b Φ) = ω (a * b) Φ := by rw [map_mul, mul_apply_eq_comp]
  refine ⟨fun hΦ g h ξ ↦ ?_, fun hΦ g h ξ ↦ ?_⟩
  · simpa [hω, mul_assoc] using hΦ (g * g₀⁻¹) (h * h₀⁻¹) ξ
  · simpa [hω, mul_assoc] using hΦ (g * g₀) (h * h₀) ξ

end RaisesGauges

variable [IsUltrametricDist K]

variable (ι e π e' π' ω J) in
/-- If {lean}`K` is ultrametric, the data that raise gauges by at most {lean}`C` from {lean}`d` to
{lean}`d'` form an additive submonoid. -/
def raisesGaugesSubmonoid (d : G) (d' : H) (C : ℝ) : AddSubmonoid S where
  carrier := {Φ | RaisesGauges ι e π e' π' ω J d d' C Φ}
  add_mem' := RaisesGauges.add
  zero_mem' := RaisesGauges.zero

/-- Membership in {name}`raisesGaugesSubmonoid` is the condition {name}`RaisesGauges`. -/
@[simp]
theorem mem_raisesGaugesSubmonoid :
    Φ ∈ raisesGaugesSubmonoid ι e π e' π' ω J d d' C ↔ RaisesGauges ι e π e' π' ω J d d' C Φ :=
  Iff.rfl

/-- Moving the base points on the right by points whose images are integral together with their
inverses does not change which data raise gauges by at most {lean}`C`. -/
theorem raisesGauges_mul_integral_iff {k₀ : G} {k₀' : H}
    (u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall K))
    (hu : ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π k₀ τ)
    (u' : ∀ τ, GL (Fin (N' τ)) (Subring.unitClosedBall K))
    (hu' : ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u' τ) = π' k₀' τ) :
    RaisesGauges ι e π e' π' ω J (d * k₀) (d' * k₀') C Φ ↔
      RaisesGauges ι e π e' π' ω J d d' C Φ := by
  simp only [RaisesGauges, ← mul_assoc, weylGauge_mul_of_integral _ u hu,
    weylGauge_mul_of_integral _ u' hu']

/-- *The entrywise criterion.* Suppose that the images under {lean}`π` and {lean}`π'` of all points
are integral together with their inverses. If for all {lean}`g`, {lean}`h` the entries
$`J(\omega(g, h)\Phi)(e_i)(i')` (with $`e_i` the basis vector {name}`Pi.single` at $`i`) of the jet
matrix of {lean}`ω (g, h) Φ` satisfy $`\|\iota(\mathrm{entry})\| \le C`, then {lean}`Φ` raises
gauges by at most {lean}`C` from {lean}`d` to {lean}`d'`. -/
theorem raisesGauges_of_norm_apply_single_le
    (hπ : ∀ g, ∃ u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π g τ)
    (hπ' : ∀ h, ∃ u : ∀ τ, GL (Fin (N' τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π' h τ)
    (hC : ∀ g h i' i, ‖ι (J (ω (g, h) Φ) (Pi.single i 1) i')‖ ≤ C) :
    RaisesGauges ι e π e' π' ω J d d' C Φ := by
  intro g h ξ
  obtain ⟨u, hu⟩ := hπ (g * d)
  obtain ⟨u', hu'⟩ := hπ' (h * d')
  rw [weylGauge_apply_of_integral u hu, weylGauge_apply_of_integral u' hu']
  -- At integral points the gauges are sup norms, and `J Ψ` is the matrix of its entries.
  have hJ : ι ∘ J (ω (g, h) Φ) ξ = (LinearMap.toMatrix' (J (ω (g, h) Φ))).map ι *ᵥ (ι ∘ ξ) := by
    ext i'
    rw [Function.comp_apply, ← LinearMap.toMatrix'_mulVec, RingHom.map_mulVec]
  rw [hJ]
  refine norm_mulVec_le_of_norm_le (le_max_right _ _) (fun i' i ↦ ?_) _
  rw [map_apply, LinearMap.toMatrix'_apply]
  exact (hC g h i' i).trans (le_max_left _ _)

/-- *The entrywise criterion for a stable set.* Suppose that the images under {lean}`π` and
{lean}`π'` of all points are integral together with their inverses, and that {lean}`s` is a set of
data stable under {lean}`ω`. If for every $`\Psi \in s` the entries $`J(\Psi)(e_i)(i')` (with $`e_i`
the basis vector {name}`Pi.single` at $`i`) of the jet matrix of $`\Psi` satisfy
$`\|\iota(\mathrm{entry})\| \le C`, then every datum in {lean}`s` raises gauges by at most {lean}`C`
from {lean}`d` to {lean}`d'`. -/
theorem raisesGauges_of_mapsTo_of_norm_apply_single_le
    (hπ : ∀ g, ∃ u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π g τ)
    (hπ' : ∀ h, ∃ u : ∀ τ, GL (Fin (N' τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π' h τ)
    {s : Set S} (hs : ∀ g h, Set.MapsTo (ω (g, h)) s s)
    (hC : ∀ Ψ ∈ s, ∀ i' i, ‖ι (J Ψ (Pi.single i 1) i')‖ ≤ C) (hΦ : Φ ∈ s) :
    RaisesGauges ι e π e' π' ω J d d' C Φ :=
  raisesGauges_of_norm_apply_single_le hπ hπ' fun g h ↦ hC _ (hs g h hΦ)

end TauCeti.ThetaLift
