/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers of the continuous dual as continuous alternating forms

Let $`W` be a finite-dimensional Hausdorff topological vector space over a complete nontrivially
normed field $`\mathbb{k}`. Every linear functional on $`W` and every alternating map on $`W` is
continuous, so Tau Ceti's perfect pairing $`\bigwedge^n (W^*) \simeq (\bigwedge^n W)^*` becomes an
identification of the $`n`th exterior power of the continuous dual (the continuous
$`\mathbb{k}`-linear maps from $`W` to $`\mathbb{k}`) with the continuous alternating $`n`-forms on
$`W`:

the $`\mathbb{k}`-linear equivalence {forward}`exteriorPower.continuousPairingDualEquiv`
$`\mathbb{k}` $`W` $`\sigma` from $`\bigwedge^n` of the continuous dual of $`W` onto the continuous
alternating $`\mathbb{k}`-valued forms on $`W` with arguments indexed by $`\iota`,

sending $`\varphi_1 \land \cdots \land \varphi_n` to the form
$`v \mapsto \det(\varphi_j(v(\sigma(i))))`
({forward}`exteriorPower.continuousPairingDualEquiv_ιMulti_apply`). The equivalence
$`\sigma : \operatorname{Fin}(n) \simeq \iota` labels the arguments of the forms; for instance in
top degree the exterior power is indexed by the dimension of the dual, while forms are usually
indexed by the dimension of $`W` itself.

The identification is natural: pulling a form back along a continuous linear map $`f : W' \to L W`
corresponds to the map $`\bigwedge^n (f^*)` induced by precomposition with $`f`
({forward}`exteriorPower.continuousPairingDualEquiv_map_precomp`). In top degree this is the
identification $`\det(W^*) \simeq (\det W)^*` of the determinant line of the dual with the line of
top-degree forms, which identifies the determinant line of a cotangent bundle with its bundle of
top-degree forms.

## References

* N. Bourbaki, _Algebra I_, Chapter III, §11 (duality in the exterior algebra).
-/

public section

noncomputable section

open Module

namespace exteriorPower

variable (𝕜 W : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup W]
  [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] [T2Space W]
  [FiniteDimensional 𝕜 W] {n : ℕ} {ι : Type*} [Finite ι]

/-- *The exterior powers of the continuous dual are the continuous alternating forms.* On a
finite-dimensional Hausdorff topological vector space {lean}`W`, the pairing
{name}`exteriorPower.pairingDualEquiv` identifies $`\bigwedge^n` of the continuous dual of $`W` with
the continuous alternating {lean}`n`-forms on {lean}`W`, whose arguments are labelled through
{lean}`σ : Fin n ≃ ι`: $`\varphi_1 \land \cdots \land \varphi_n` is sent to
$`v \mapsto \det(\varphi_j(v(\sigma(i))))`
({forward}`exteriorPower.continuousPairingDualEquiv_ιMulti_apply`). -/
def continuousPairingDualEquiv (σ : Fin n ≃ ι) :
    ⋀[𝕜]^n (W →L[𝕜] 𝕜) ≃ₗ[𝕜] W [⋀^ι]→L[𝕜] 𝕜 :=
  (LinearMap.toContinuousLinearMap : Dual 𝕜 W ≃ₗ[𝕜] W →L[𝕜] 𝕜).symm.exteriorPower n ≪≫ₗ
    pairingDualEquiv 𝕜 W n ≪≫ₗ alternatingMapLinearEquiv.symm ≪≫ₗ
    AlternatingMap.domDomCongrₗ 𝕜 σ ≪≫ₗ AlternatingMap.toContinuousAlternatingMap

variable {𝕜 W}

/-- {name}`exteriorPower.continuousPairingDualEquiv` sends $`\varphi_1 \land \cdots \land \varphi_n`
to the form $`v \mapsto \det(\varphi_j(v(\sigma(i))))`. -/
@[simp]
theorem continuousPairingDualEquiv_ιMulti_apply (σ : Fin n ≃ ι) (φ : Fin n → W →L[𝕜] 𝕜)
    (v : ι → W) :
    continuousPairingDualEquiv 𝕜 W σ (ιMulti 𝕜 n φ) v =
      (Matrix.of fun i j ↦ φ j (v (σ i))).det := by
  simp [continuousPairingDualEquiv, alternatingMapLinearEquiv_symm_apply, Function.comp_def]

variable {W' : Type*} [AddCommGroup W'] [Module 𝕜 W'] [TopologicalSpace W']
  [IsTopologicalAddGroup W'] [ContinuousSMul 𝕜 W'] [T2Space W'] [FiniteDimensional 𝕜 W']

/-- *Naturality of {name}`exteriorPower.continuousPairingDualEquiv`.* For {lean}`f : W' →L[𝕜] W`,
the form paired with $`\bigwedge^n (f^*)(\xi)`, where $`f^*` is precomposition with {lean}`f`, is
the pullback along {lean}`f` of the form paired with {lean}`ξ`. -/
theorem continuousPairingDualEquiv_map_precomp (σ : Fin n ≃ ι) (f : W' →L[𝕜] W)
    (ξ : ⋀[𝕜]^n (W →L[𝕜] 𝕜)) :
    continuousPairingDualEquiv 𝕜 W' σ
        (map n (ContinuousLinearMap.precomp 𝕜 f : (W →L[𝕜] 𝕜) →L[𝕜] W' →L[𝕜] 𝕜).toLinearMap ξ) =
      (continuousPairingDualEquiv 𝕜 W σ ξ).compContinuousLinearMap f := by
  refine LinearMap.congr_fun (f := (continuousPairingDualEquiv 𝕜 W' σ).toLinearMap ∘ₗ map n _)
    (g := ContinuousAlternatingMap.compContinuousLinearMapₗ f ∘ₗ
      (continuousPairingDualEquiv 𝕜 W σ).toLinearMap)
    (linearMap_ext (AlternatingMap.ext fun φ ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)) ξ
  simp

end exteriorPower
