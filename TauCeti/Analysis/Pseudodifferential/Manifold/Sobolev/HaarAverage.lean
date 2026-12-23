/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Geometry.Diffeomorphism.HaarAverage
public import TauCeti.Geometry.Manifold.Sobolev.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar averages of pseudodifferential operators on the Sobolev scale

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, with the Sobolev spaces $`H^s(M)` of
chart partitions ({name}`TauCeti.chartSobolevSpace`), and let a monoid homomorphism $`\rho` from
$`G` to the diffeomorphisms of $`M` (written $`\rho : G \to^* (M \simeq_m M)`) be an action of a
group $`G` by diffeomorphisms. Each $`\rho h` acts on the Sobolev spaces by precomposition,
$`(\rho h)^*`, a continuous linear equivalence from $`H^s(M)` to $`H^s(M)`
({name}`Diffeomorph.chartSobolevCompEquiv`). The *Haar average* of an operator $`P` on the smooth
functions on $`M`, for a measure $`\nu` on $`G`, is the operator

$`Q(u)(x) = \int ((\rho g)_* P)(u)(x) \, d\nu(g)`,

where $`(\rho g)_* P : u \mapsto P(u \circ \rho g) \circ (\rho g)^{-1}` is the pushforward. Suppose
that $`M` has positive dimension and that a compact boundaryless manifold $`G` acts on $`M` by
diffeomorphisms, with smooth inverse action $`(g, x) \mapsto (\rho g)^{-1} x` (for instance a
compact Lie group acting smoothly). If $`\nu` is finite and $`P` is a classical pseudodifferential
operator of order $`m`, then the Haar average $`Q` is again one
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage")}`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`),
so it extends to $`H^s(M) \to H^t(M)` for $`t \le s - m` ({name}`TauCeti.chartSobolevExtension`).

This file shows that this extension is *equivariant*: for a left-invariant $`\nu`, such as a Haar
measure, it commutes with the action of every $`\rho h` on the Sobolev spaces,

$`Q \circ (\rho h)^* = (\rho h)^* \circ Q` on $`H^s(M)`

({forward}`TauCeti.chartSobolevExtension_comp_chartSobolevCompEquiv_of_forall_apply_eq_integral`).
On smooth functions $`Q` is invariant, $`(\rho h)_* Q = Q`
({name}`TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral`), and the extension of an
invariant operator satisfying an a priori estimate commutes with the action of the diffeomorphism
({name}`Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv`). The a priori estimate of a
classical pseudodifferential operator of order $`m` is
{name}`TauCeti.exists_norm_chartReading_apply_le`.

## Main results

* {forward}`TauCeti.chartSobolevExtension_comp_chartSobolevCompEquiv_of_forall_apply_eq_integral`:
  the extension of a classical Haar average to the Sobolev spaces commutes with the group action.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ' : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)}
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {ν : Measure G}
  [ν.IsMulLeftInvariant]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {P Q : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m s t : ℝ}

/-- *Haar averages are equivariant on the Sobolev scale.* Let {lean}`ν` be a left-invariant measure
on a group {lean}`G` acting on {lean}`M` by diffeomorphisms $`\rho g`, and let {lean}`Q` be the Haar
average $`Q(u)(x) = \int ((\rho g)_* P)(u)(x) \, d\nu(g)` of an operator {lean}`P`. If {lean}`Q` is
a classical pseudodifferential operator of order {lean}`m` (for instance by
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage")}`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`,
for a classical {lean}`P` and a compact group acting smoothly on {lean}`M`), then for chart
partitions of {lean}`M` and $`t \le s - m` the extension $`H^s(M) \to H^t(M)` of {lean}`Q` commutes
with the action of every {lean}`ρ h` on the Sobolev spaces. -/
theorem chartSobolevExtension_comp_chartSobolevCompEquiv_of_forall_apply_eq_integral
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hψ' : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ' i) 1 x = 1)
    (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hQP : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (ht : t ≤ s - m) (h : G) :
    chartSobolevExtension he ψ he' ψ' Q s t ∘L
        ((ρ h).chartSobolevCompEquiv hψ hψ s : _ →L[ℂ] _) =
      ((ρ h).chartSobolevCompEquiv hψ' hψ' t : _ →L[ℂ] _) ∘L
        chartSobolevExtension he ψ he' ψ' Q s t :=
  Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv hψ hψ'
    (exists_norm_chartReading_apply_le hQ hψ ht)
    (pushforwardOperator_eq_of_forall_apply_eq_integral hQP h)

end TauCeti
