/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OnePointSphereHomeomorph
public import TauCeti.Geometry.Manifold.PontryaginThom.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the framing of a Pontryagin–Thom collapse

Let $`\tau : S \times \mathbb{R}^k \to Q` be a tube around a compact core $`S`, and let $`A` be a
linear automorphism of $`\mathbb{R}^k`. Changing the framing by $`A` gives the tube
$`(x, v) \mapsto \tau(x, A v)` around the same core
({name}`TauCeti.IsFramedTube.comp_prodUnitsHomeomorph`). Its collapse onto the sphere $`S^k` is the
collapse of $`\tau` followed by the homeomorphism
{name}`ContinuousLinearEquiv.onePointSphereHomeomorph` of
$`S^k \cong \operatorname{OnePoint}(\mathbb{R}^k)` induced by $`A^{-1}`
({name}`TauCeti.pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`). Composing with that
homeomorphism multiplies degrees by $`\operatorname{sign}(\det A)`
({name}`ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp`).

Hence the degree of the collapse along a map $`\sigma : M \to Q` from a compact oriented
$`k`-manifold, the intersection number of $`\sigma` with the framed core, depends on the framing
only through its orientation: changing the framing by $`A` multiplies it by
$`\operatorname{sign}(\det A)`
({forward}`TauCeti.degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`). In particular,
reversing one vector of the framing reverses the degree, and a change of framing preserving the
orientation of $`\mathbb{R}^k` leaves it unchanged. For instance, the collapse of a framed point of
a compact oriented $`k`-manifold has degree $`\pm1`
({name}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_one_or_eq_neg_one`), and reversing
one vector of its framing exchanges the two signs.

## Main results

* {forward}`TauCeti.degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const`: changing the
  framing by $`A` multiplies the degree of the collapse along a map by
  $`\operatorname{sign}(\det A)`.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia,
  1965, §7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remark 9.2.4 (the orientation of
  a framed submanifold and of its normal bundle).
-/

public section

noncomputable section

open Metric OnePoint Set Topology

namespace TauCeti

variable {S Q : Type*} [TopologicalSpace S] [TopologicalSpace Q] {k : ℕ} [CompactSpace S]
  [T2Space Q] {τ : S × (Fin k → ℝ) → Q}

/-- *The degree of the collapse depends on the framing only through its orientation.* Let
$`\tau : S \times \mathbb{R}^k \to Q` be a tube around a compact core and $`\sigma : M \to Q` a map
from a compact oriented {lean}`k`-manifold. Changing the framing by a linear automorphism {lean}`A`
of $`\mathbb{R}^k`, to the tube $`(x, v) \mapsto \tau(x, A v)`, multiplies the degree of the
composite of {lean}`σ` with the collapse onto $`S^k` by $`\operatorname{sign}(\det A)`. -/
theorem degree_pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const {M E : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (o : HomologicalOrientation M E k)
    (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (EuclideanSpace ℝ (Fin k)) k)
    (hE : Module.finrank ℝ E = k) (hτ : IsOpenEmbedding τ) (A : ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ))ˣ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (σ : C(M, Q)) :
    o.degree o' hE ((pontryaginThomSphereMap
        (hτ.comp (prodUnitsHomeomorph (fun _ : S ↦ A) continuous_const).isOpenEmbedding) s₀).comp
        σ) =
      SignType.sign (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det *
        o.degree o' hE ((pontryaginThomSphereMap hτ s₀).comp σ) := by
  rw [pontryaginThomSphereMap_comp_prodUnitsHomeomorph_const hτ A s₀, ContinuousMap.comp_assoc,
    ContinuousLinearEquiv.degree_onePointSphereHomeomorph_comp o' o hE _ _
      (map_continuous _).isProperMap]
  -- The determinant of `A⁻¹` is the inverse of that of `A`, of the same sign.
  have hA : ((ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A⁻¹ : (Fin k → ℝ) ≃L[ℝ] _) :
      (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det = (A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).det⁻¹ := by
    -- In the group of continuous linear automorphisms, the inverse is `symm`.
    rw [map_inv]
    exact ContinuousLinearEquiv.det_coe_symm (ContinuousLinearEquiv.unitsEquiv ℝ (Fin k → ℝ) A)
  rw [hA]
  simp [sign_apply]

end TauCeti
