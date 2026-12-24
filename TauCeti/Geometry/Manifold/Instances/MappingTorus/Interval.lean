/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Topology.MappingTorus.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# The closed-interval model of the smooth mapping torus

Let $`\psi` be a $`C^n` diffeomorphism of a manifold $`M`. The smooth mapping torus
$`Y_{\psi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \psi^{-1} x))`
({name}`TauCeti.SmoothMappingTorus` of $`\psi`) lists the time first.
The closed-interval mapping torus of $`f = \psi^{-1}`,

$`T_f = (M \times [0, 1]) / ((x, 0) \sim (f x, 1))`

({name}`TauCeti.IntervalMappingTorus`), lists the point of $`M` first: it is the carrier on which an
$`f`-seamed path $`\gamma`, with $`\gamma 1 = f (\gamma 0)`, traces the closed curve
$`t \mapsto [\gamma t, t]`. The gluing of $`Y_{\psi}` restricted to the times $`0` and $`1` is
$`(0, x) \sim (1, \psi^{-1} x)`, the gluing of $`T_f` with the two coordinates exchanged, so
$`[x, t] \mapsto [t, x]` is a homeomorphism $`T_{\psi^{-1}} \simeq_{t} Y_{\psi}`
({forward}`TauCeti.SmoothMappingTorus.intervalHomeomorph`). Under it, the curve
$`t \mapsto [\gamma t, t]` of a seamed path becomes $`t \mapsto [t, \gamma t]`.

The homeomorphism is the composite of the homeomorphism of $`T_{\psi^{-1}}` with the topological
mapping torus of $`\psi^{-1}` ({name}`TauCeti.IntervalMappingTorus.homeomorphMappingTorus`) and the
inverse of the homeomorphism of $`Y_{\psi}` with the same topological mapping torus
({name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`). It lies over the circle: the time
coordinate of $`T_{\psi^{-1}}` is the projection of $`Y_{\psi}` to $`\mathbb{R} / \mathbb{Z}`, since
$`[t, x]` lies over the class of $`t` ({name}`TauCeti.SmoothMappingTorus.proj_mk`).

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.intervalHomeomorph` ψ: the homeomorphism
  $`T_{\psi^{-1}} \simeq_{t} Y_{\psi}`, $`[x, t] \mapsto [t, x]`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.intervalHomeomorph_mk`,
  {forward}`TauCeti.SmoothMappingTorus.intervalHomeomorph_symm_mk`: the homeomorphism and its
  inverse are $`[x, t] \mapsto [t, x]` on times in $`[0, 1]`.
* {forward}`TauCeti.SmoothMappingTorus.intervalHomeomorph_symm_mk_real`: the inverse sends
  $`[t, x]`, $`t \in \mathbb{R}`, to $`[\psi^{\lfloor t \rfloor}(x), \operatorname{fract}(t)]`.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, for the mapping torus.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (ψ : M ≃ₘ^n⟮I, I⟯ M)

/-- *The closed-interval model of the smooth mapping torus.* For a $`C^n` diffeomorphism {lean}`ψ`,
$`[x, t] \mapsto [t, x]` is a homeomorphism from
$`(M \times [0, 1]) / ((x, 0) \sim (\psi^{-1} x, 1))` onto the smooth mapping torus
$`Y_{\psi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \psi^{-1} x))`. -/
def intervalHomeomorph : IntervalMappingTorus ψ.toHomeomorph.symm ≃ₜ SmoothMappingTorus ψ :=
  (IntervalMappingTorus.homeomorphMappingTorus ψ.toHomeomorph.symm).trans
    (homeomorphMappingTorus ψ).symm

/-- The closed-interval model of the smooth mapping torus sends $`[x, t]` to $`[t, x]`. -/
@[simp]
theorem intervalHomeomorph_mk (x : M) (t : unitInterval) :
    intervalHomeomorph ψ (IntervalMappingTorus.mk _ x t) = mk ψ t x := by
  rw [intervalHomeomorph, Homeomorph.trans_apply, IntervalMappingTorus.homeomorphMappingTorus_mk,
    homeomorphMappingTorus_symm_mk]

/-- The inverse of the closed-interval model of the smooth mapping torus sends $`[t, x]`, for a
time {lean}`t` in $`[0, 1]`, to $`[x, t]`. -/
@[simp]
theorem intervalHomeomorph_symm_mk (x : M) (t : unitInterval) :
    (intervalHomeomorph ψ).symm (mk ψ t x) = IntervalMappingTorus.mk _ x t :=
  (intervalHomeomorph ψ).symm_apply_eq.2 (intervalHomeomorph_mk ψ x t).symm

/-- The inverse of the closed-interval model of the smooth mapping torus sends $`[t, x]`, for any
real time {lean}`t`, to $`[\psi^{\lfloor t \rfloor}(x), \operatorname{fract}(t)]`. -/
theorem intervalHomeomorph_symm_mk_real (x : M) (t : ℝ) :
    (intervalHomeomorph ψ).symm (mk ψ t x) =
      IntervalMappingTorus.mk _ ((ψ ^ ⌊t⌋) x)
        ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := by
  rw [intervalHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    homeomorphMappingTorus_mk, IntervalMappingTorus.homeomorphMappingTorus_symm_mk_real,
    Diffeomorph.toHomeomorph_symm_zpow_apply, neg_neg]

end SmoothMappingTorus

end TauCeti
