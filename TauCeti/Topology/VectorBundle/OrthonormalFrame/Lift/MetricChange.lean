/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.MetricChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the metric of lifts of orthonormal frame bundles

Let $`E \to B` be a continuous Riemannian vector bundle with finite-dimensional fibres, and let $`g`
be a second continuous Riemannian metric on $`E`, so that {name}`TauCeti.WithFiberMetric` $`g` is
the copy of $`E` whose fibres carry $`g`. Composing the frame map of a lift of the orthonormal frame
bundle along $`\rho : G \to^* \mathrm{GL}(\mathbb{R}^n)` with the metric change of orthonormal
frames ({name}`TauCeti.OrthonormalFrameBundle.metricChangeHomeomorph`) transports the lift to a lift
for $`g` with the same principal bundle ({forward}`TauCeti.OrthonormalFrameLift.metricChange`). For
$`\rho` the vector action of $`\operatorname{Spin}(n)` this carries Spin structures for the given
metric to Spin structures for $`g`.

Metric change is a bijection on lifts and on their equivalence classes
({forward}`TauCeti.OrthonormalFrameLift.metricChange_injective`,
{forward}`TauCeti.OrthonormalFrameLift.metricChange_surjective`,
{forward}`TauCeti.OrthonormalFrameLift.nonempty_equiv_metricChange_iff`): the classification of
lifts does not depend on the metric.

## Main definitions

* {forward}`TauCeti.OrthonormalFrameLift.metricChange`: the lift for $`g` induced by a lift for the
  given metric.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Chapter II,
  §1 (independence of Spin structures from the metric).
-/

public section

open Bundle

universe w

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] (g : ContinuousRiemannianMetric F E)

namespace TauCeti.OrthonormalFrameLift

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

/-- The *metric change of a lift* of the orthonormal frame bundle along {lean}`ρ`: the same
principal bundle, with its frame map composed with the metric change of orthonormal frames to the
second metric {lean}`g`. For {lean}`ρ` the vector action of $`\operatorname{Spin}(n)` this carries a
Spin structure for the given metric to a Spin structure for {lean}`g`. The fibres are
finite-dimensional because {lean}`s` has frames
({name}`TauCeti.OrthonormalFrameLift.finiteDimensional_fiber`). -/
noncomputable abbrev metricChange (s : OrthonormalFrameLift F E n G ρ) :
    OrthonormalFrameLift F (WithFiberMetric g) n G ρ :=
  letI := s.finiteDimensional_fiber
  s.map g.metricChangeIsometry g.continuous_metricChangeIsometry

/-- The frame of a point of the metric change of a lift is the metric change of its frame. -/
theorem toFrame_metricChange (s : OrthonormalFrameLift F E n G ρ) (p : TotalSpace G s.P) :
    letI := s.finiteDimensional_fiber
    (s.metricChange g).toFrame p = OrthonormalFrameBundle.metricChangeHomeomorph g (s.toFrame p) :=
  letI := s.finiteDimensional_fiber
  (s.toFrame_map p).trans (OrthonormalFrameBundle.metricChangeHomeomorph_apply g _).symm

/-- Metric change is injective on lifts. -/
theorem metricChange_injective :
    Function.Injective fun s : OrthonormalFrameLift F E n G ρ ↦ s.metricChange g := fun s _ h ↦
  letI := s.finiteDimensional_fiber
  map_injective h

/-- Every lift for the metric {lean}`g` is the metric change of a lift for the given metric. -/
theorem metricChange_surjective :
    Function.Surjective fun s : OrthonormalFrameLift F E n G ρ ↦ s.metricChange g := fun t ↦
  -- The fibres of `E` are those of `WithFiberMetric g`, finite-dimensional because `t` has frames.
  letI (b : B) : FiniteDimensional ℝ (E b) :=
    have := t.finiteDimensional_fiber b
    (WithFiberMetric.toWithFiberMetric g b).toLinearEquiv.symm.finiteDimensional
  map_surjective (hΦ := g.continuous_metricChangeIsometry) g.continuous_metricChangeIsometry_symm t

/-- *Metric change preserves and reflects equivalence of lifts*, so it is a bijection on
equivalence classes of lifts. -/
theorem nonempty_equiv_metricChange_iff (s t : OrthonormalFrameLift F E n G ρ) :
    Nonempty ((s.metricChange g).Equiv (t.metricChange g)) ↔ Nonempty (s.Equiv t) :=
  letI := s.finiteDimensional_fiber
  nonempty_equiv_map_iff s t

end TauCeti.OrthonormalFrameLift
