/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibre inclusions of a mapping torus and concatenation of maps of the plane

Let $`\varphi : M \to M` (a $`C^n` diffeomorphism, with model $`I` on source and target) be a
diffeomorphism with smooth mapping torus
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t + 1, x) \sim (t, \varphi x))`
({name}`TauCeti.SmoothMappingTorus`). A map $`a : \mathbb{R} \times \mathbb{R} \to M` of the plane,
read as a family of curves in the fibres, gives the map $`(s, t) \mapsto [t, a (s, t)]` into the
mapping torus. This passage commutes with the concatenation {name}`TauCeti.rectangleTrans` of maps
of the plane along the first coordinate, since the concatenation does not change the second
coordinate.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.mk_rectangleTrans`:
  $`[t, \operatorname{rectangleTrans}(a, b)(s, t)] = \operatorname{rectangleTrans}([\cdot, a], [\cdot, b])(s, t)`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- The fibre inclusions $`x \mapsto [t, x]` of the mapping torus commute with the concatenation of
maps of the plane:
$`[t, \operatorname{rectangleTrans}(a, b)(s, t)] = \operatorname{rectangleTrans}([\cdot, a], [\cdot, b])(s, t)`.
-/
theorem mk_rectangleTrans (a b : ℝ × ℝ → M) (z : ℝ × ℝ) :
    mk φ z.2 (rectangleTrans a b z) =
      rectangleTrans (fun z ↦ mk φ z.2 (a z)) (fun z ↦ mk φ z.2 (b z)) z := by
  have hpair : rectangleTrans (fun z ↦ (z.2, a z)) (fun z ↦ (z.2, b z)) z =
      (z.2, rectangleTrans a b z) :=
    Prod.ext ((apply_rectangleTrans Prod.fst _ _ z).trans (rectangleTrans_comp_snd id z))
      (apply_rectangleTrans Prod.snd _ _ z)
  have h := apply_rectangleTrans (Function.uncurry (mk φ)) (fun z ↦ (z.2, a z))
    (fun z ↦ (z.2, b z)) z
  rw [hpair] at h
  exact h

end SmoothMappingTorus

end TauCeti
