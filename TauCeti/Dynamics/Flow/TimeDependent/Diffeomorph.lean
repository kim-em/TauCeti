/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Dynamics.Flow.TimeDependent
import TauCeti.Dynamics.Flow.Variational
import scripts.DocRoles

set_option doc.verso true

/-!
# The time maps of a time-dependent flow as diffeomorphisms

Let $`v` be a time-dependent vector field on a Banach space $`E` whose suspension is globally
Lipschitz, and which is jointly $`C^r` in the time and the point. Its time-dependent flow
$`\varphi(s, t)` ({name}`TauCeti.timeDependentFlow`) is then $`C^r` jointly in $`(s, t, x)`
({name}`TauCeti.contDiff_timeDependentFlow`), and $`\varphi(t, s)` is inverse to $`\varphi(s, t)`.
So each map $`\varphi(s, t)` is a $`C^r` diffeomorphism of $`E`
({forward}`TauCeti.timeDependentFlowDiffeomorphOfLipschitz`), and from a fixed initial time these
diffeomorphisms and their inverses depend $`C^r` on the final time and the point together.

{name (scope := "TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete")}`TauCeti.timeDependentFlowDiffeomorph`
is the counterpart for the flow
{name (scope := "TauCeti.Geometry.Manifold.Flow.TimeDependent")}`TauCeti.timeDependentFlowOf` of a
time-dependent field with complete suspension on a manifold.

## Main results

* {forward}`TauCeti.timeDependentFlowDiffeomorphOfLipschitz`: the map $`\varphi(s, t)` as a $`C^r`
  diffeomorphism, with inverse $`\varphi(t, s)`.
* {forward}`TauCeti.contDiff_timeDependentFlowDiffeomorphOfLipschitz`,
  {forward}`TauCeti.contDiff_timeDependentFlowDiffeomorphOfLipschitz_symm`: the family
  $`t \mapsto \varphi(s, t)` and the family of its inverses are jointly $`C^r` in the time $`t` and
  the point.
-/

public section

open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
  {v : ℝ → E → E} (hv : LipschitzWith K (timeDependentSuspension v)) {r : ℕ∞}
  (hvs : ContDiff ℝ r fun p : ℝ × E ↦ v p.1 p.2)

/-- The time-dependent flow $`\varphi(s, t)` of a jointly $`C^r` field with globally Lipschitz
suspension, from time {lean}`s` to time {lean}`t`, as a $`C^r` diffeomorphism of the space, with
inverse the flow $`\varphi(t, s)` back from time {lean}`t` to time {lean}`s`. -/
noncomputable def timeDependentFlowDiffeomorphOfLipschitz (s t : ℝ) :
    E ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun := timeDependentFlow v hv s t
  invFun := timeDependentFlow v hv t s
  left_inv := leftInverse_timeDependentFlow v hv s t
  right_inv := rightInverse_timeDependentFlow v hv s t
  contMDiff_toFun := (contDiff_timeDependentFlow_apply hv hvs s t).contMDiff
  contMDiff_invFun := (contDiff_timeDependentFlow_apply hv hvs t s).contMDiff

/-- The diffeomorphism {name}`TauCeti.timeDependentFlowDiffeomorphOfLipschitz` is the time-dependent
flow. -/
@[simp]
theorem coe_timeDependentFlowDiffeomorphOfLipschitz (s t : ℝ) :
    ⇑(timeDependentFlowDiffeomorphOfLipschitz hv hvs s t) = timeDependentFlow v hv s t :=
  (rfl)

/-- The inverse of the flow from time {lean}`s` to time {lean}`t` is the flow from time {lean}`t` to
time {lean}`s`. -/
@[simp]
theorem timeDependentFlowDiffeomorphOfLipschitz_symm (s t : ℝ) :
    (timeDependentFlowDiffeomorphOfLipschitz hv hvs s t).symm =
      timeDependentFlowDiffeomorphOfLipschitz hv hvs t s :=
  (rfl)

/-- From a fixed initial time {lean}`s`, the flow $`\varphi(s, t) x` is jointly $`C^r` in the final
time $`t` and the point $`x`. -/
theorem contDiff_timeDependentFlowDiffeomorphOfLipschitz (s : ℝ) :
    ContDiff ℝ r fun q : ℝ × E ↦ timeDependentFlowDiffeomorphOfLipschitz hv hvs s q.1 q.2 :=
  (contDiff_timeDependentFlow hv hvs).comp
    (contDiff_const.prodMk contDiff_fst |>.prodMk contDiff_snd :
      ContDiff ℝ r fun q : ℝ × E ↦ ((s, q.1), q.2))

/-- From a fixed initial time {lean}`s`, the inverse $`\varphi(t, s) x` of the flow is jointly
$`C^r` in the final time $`t` and the point $`x`. -/
theorem contDiff_timeDependentFlowDiffeomorphOfLipschitz_symm (s : ℝ) :
    ContDiff ℝ r fun q : ℝ × E ↦ (timeDependentFlowDiffeomorphOfLipschitz hv hvs s q.1).symm q.2 :=
  (contDiff_timeDependentFlow hv hvs).comp
    (contDiff_fst.prodMk contDiff_const |>.prodMk contDiff_snd :
      ContDiff ℝ r fun q : ℝ × E ↦ ((q.1, s), q.2))

end TauCeti
