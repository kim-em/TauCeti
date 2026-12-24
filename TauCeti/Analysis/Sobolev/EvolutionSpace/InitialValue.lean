/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic
import TauCeti.Analysis.Normed.Operator.EssentialLimit
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Initial values outside $`V` force blow-up

Let $`\iota : V \to H`, a continuous $`\mathbb{R}`-linear map, be a bounded operator from a
reflexive real normed space into a real Hilbert space, such as the inclusion $`V \hookrightarrow H`
of a Gelfand triple. An element $`u` of the energy space
$`\operatorname{EvolutionSpace}(\iota, a, b) = L^2(a, b; V) \cap H^1(a, b; V^*)` has a
representative continuous on $`[a, b]` with values in $`H`
({name}`TauCeti.EvolutionSpace.toContinuousMap`), but its values $`u(t)` lie in $`V` only for almost
every $`t`. This file shows that the continuity into $`H` cannot be improved to continuity into $`V`
in general: if the initial value $`u(a) \in H` is not of the form $`\iota v`, then

$`\|u(t)\|_V \to \infty` as $`t \to a^+`, essentially,

that is, along the filter $`\mathcal{N}_{>}(a) \sqcap \operatorname{ae}(\operatorname{volume})` of
times close to $`a` on the right outside a null set
({forward}`TauCeti.EvolutionSpace.tendsto_norm_value_atTop`). Whether or not $`V` is reflexive, $`u`
has no representative with values in $`V` that is continuous from the right at $`a`
({forward}`TauCeti.EvolutionSpace.not_exists_continuousWithinAt_ae_eq`), since $`\iota` of such a
representative would tend to $`u(a)`.

The argument does not use the equation: it needs only a function $`u : \mathbb{R} \to V` and a
representative $`w` of $`\iota \circ u` continuous from the right at $`a`. In this form both
statements hold over a general {name}`RCLike` field $`\mathbb{k}`
({name}`TauCeti.tendsto_norm_atTop_of_eventuallyEq_of_notMem_range` and
{name}`TauCeti.not_exists_continuousWithinAt_eventuallyEq_of_notMem_range`). If $`\|u(t)\| \le M` at
times $`t \to a^+` with $`\iota(u(t)) = w(t)`, then $`w(a)`, a limit of such values $`\iota(u(t))`,
lies in the image of the closed ball of radius $`M`, which is closed by reflexivity
({name (scope := "TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact")}`ContinuousLinearMap.isClosed_image_closedBall`),
so $`w(a)` lies in the range of $`\iota`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.9.2, Theorem 3 (the embedding of the
  energy space into $`C([0, T]; L^2)`).
-/

public section

namespace TauCeti

open MeasureTheory Filter Set Topology NormedSpace

namespace EvolutionSpace

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : V →L[ℝ] H} {a b : ℝ}

omit [CompleteSpace V] in
/-- *Blow-up in the energy space.* Let {lean}`V` be reflexive and let {lean}`u` be an element of the
energy space $`L^2(a, b; V) \cap H^1(a, b; V^*)` whose initial value $`u(a) \in H`, the value at
{lean}`a` of its continuous representative, is not of the form $`\iota v`. Then
$`\|u(t)\|_V \to \infty` as $`t \to a^+`, outside a null set. Completeness of {lean}`V`, needed to
state that {lean}`u` has a continuous representative, follows from reflexivity
({name}`TauCeti.completeSpace_of_surjective_inclusionInDoubleDual`). -/
theorem tendsto_norm_value_atTop (hV : Function.Surjective (inclusionInDoubleDual ℝ V))
    (hab : a < b) (u : EvolutionSpace ι a b)
    (hu : letI := completeSpace_of_surjective_inclusionInDoubleDual hV
      toContinuousMap hab u ⟨a, left_mem_Icc.2 hab.le⟩ ∉ range ι) :
    Tendsto (fun t ↦ ‖value u t‖) (𝓝[>] a ⊓ ae volume) atTop :=
  letI := completeSpace_of_surjective_inclusionInDoubleDual hV
  tendsto_norm_atTop_of_eventuallyEq_of_notMem_range hV
    ((toContinuousMap hab u).continuous.comp continuous_projIcc).continuousWithinAt
    ((value_ae_eq_toContinuousMap hab u).filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab))
    (by simpa only [Function.comp_apply, projIcc_left])

/-- *The energy space is not contained in $`C([a, b]; V)`.* Let {lean}`u` be an element of the
energy space whose initial value $`u(a) \in H` is not of the form $`\iota v`. Then {lean}`u` has no
representative with values in {lean}`V` that is continuous from the right at {lean}`a`, let alone
one continuous on $`[a, b]`. -/
theorem not_exists_continuousWithinAt_ae_eq (hab : a < b) (u : EvolutionSpace ι a b)
    (hu : toContinuousMap hab u ⟨a, left_mem_Icc.2 hab.le⟩ ∉ range ι) :
    ¬ ∃ v : ℝ → V, ContinuousWithinAt v (Ioi a) a ∧
      value u =ᵐ[volume.restrict (Ioo a b)] v := fun ⟨v, hv, huv⟩ ↦
  not_exists_continuousWithinAt_eventuallyEq_of_notMem_range
    ((toContinuousMap hab u).continuous.comp continuous_projIcc).continuousWithinAt
    ((value_ae_eq_toContinuousMap hab u).filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab))
    (by simpa only [Function.comp_apply, projIcc_left])
    ⟨v, hv, huv.filter_mono (nhdsGT_inf_ae_le_ae_restrict_Ioo hab)⟩

end EvolutionSpace

end TauCeti
