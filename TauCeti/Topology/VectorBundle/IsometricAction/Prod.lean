/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearIsometry.Prod
public import TauCeti.Topology.VectorBundle.IsometricAction
public import TauCeti.Topology.VectorBundle.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Isometric actions on Whitney sums

Two actions $`\Phi_1` and $`\Phi_2` of a group $`G` on vector bundles $`E_1 \to M` and $`E_2 \to M`
by fibrewise linear isometries, covering the same action of $`G` on $`M`, give the componentwise
action $`g \cdot (v, w) = (g \cdot v, g \cdot w)` on the Whitney sum $`E_1 \times^{\mathrm{b}} E_2`
({forward}`TauCeti.IsometricBundleAction.prod`). Its fibres $`E_1 x \times E_2 x` carry the supremum
norm, for which the componentwise maps are again isometries, and its fibre maps are continuous in
charts because those of $`\Phi_1` and $`\Phi_2` are ({name}`TauCeti.IsContinuousBundleMap.prodMap`).

For instance, the actions of $`G \times H` on external tensor products
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.IsometricAction")}`TauCeti.IsometricBundleAction.externalTensor`)
give the action on the graded sums $`E_0 \boxtimes F_0 \times^{\mathrm{b}} E_1 \boxtimes F_1` and
$`E_1 \boxtimes F_0 \times^{\mathrm{b}} E_0 \boxtimes F_1` between which the external product of two
elliptic symbols acts, so that operators between these sums can be averaged over $`G \times H`.

## Main definitions

* {forward}`TauCeti.IsometricBundleAction.prod`: the componentwise action on a Whitney sum.

## References

* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS 34 (1968), §1 (sums of $`G`-vector bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti

namespace IsometricBundleAction

variable {𝕜 M F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedSpace 𝕜 (E₁ x)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, NormedSpace 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {G : Type*} [Group G] [MulAction G M]
  (Φ₁ : IsometricBundleAction 𝕜 F₁ E₁ G) (Φ₂ : IsometricBundleAction 𝕜 F₂ E₂ G)

/-- *The isometric action on a Whitney sum.* Actions of {lean}`G` on {lean}`E₁` and {lean}`E₂` by
fibrewise linear isometries covering the same action on the base give the componentwise action
$`g \cdot (v, w) = (g \cdot v, g \cdot w)` on the Whitney sum {lean}`E₁ ×ᵇ E₂`, whose fibres carry
the supremum norm. -/
def prod : IsometricBundleAction 𝕜 (F₁ × F₂) (E₁ ×ᵇ E₂) G where
  toFun g y := (Φ₁ g y).prodMap (Φ₂ g y)
  map_one' s y := by
    simp only [LinearIsometry.prodMap_apply]
    exact Prod.ext (Φ₁.map_one (fun x ↦ (s x).1) y) (Φ₂.map_one (fun x ↦ (s x).2) y)
  map_mul' g h s y := by
    simp only [LinearIsometry.prodMap_apply]
    exact Prod.ext (Φ₁.map_mul g h (fun x ↦ (s x).1) y) (Φ₂.map_mul g h (fun x ↦ (s x).2) y)
  isContinuousBundleMap' g := by
    simpa only [LinearIsometry.toContinuousLinearMap_prodMap] using
      (Φ₁.isContinuousBundleMap g).prodMap (Φ₂.isContinuousBundleMap g)

/-- The action on a Whitney sum is componentwise. -/
@[simp]
theorem prod_apply (g : G) (y : M) (v : E₁ (g⁻¹ • y) × E₂ (g⁻¹ • y)) :
    Φ₁.prod Φ₂ g y v = (Φ₁ g y v.1, Φ₂ g y v.2) :=
  LinearIsometry.prodMap_apply _ _ v

end IsometricBundleAction

end TauCeti
