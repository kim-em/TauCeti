/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
import TauCeti.Topology.Order.Interval.LocallyCompact

set_option doc.verso true

/-!
# Cones and suspensions as minimal tensor products

The cone and the suspension of a C⋆-algebra $`A` are minimal tensor products with the cone and
the suspension of $`\mathbb{C}` (Blackadar, _Operator Algebras_, II.5.5.10 and II.9.4.4):

* {forward}`TauCeti.CStarCone.minTensorEquiv`, a $`\mathbb{C}`-linear ⋆-algebra isomorphism
  $`C\mathbb{C} \otimes_{\min} A \simeq_{\star} CA`, $`f \otimes a \mapsto f(\cdot)\, a`;
* {forward}`TauCeti.CStarSuspension.minTensorEquiv`, a $`\mathbb{C}`-linear ⋆-algebra
  isomorphism $`S\mathbb{C} \otimes_{\min} A \simeq_{\star} SA`.

Both are instances of {name}`TauCeti.MinTensorProduct.zeroAtInftyEquiv`. They are natural in $`A`
({forward}`TauCeti.CStarCone.minTensorEquiv_comp_map_right`,
{forward}`TauCeti.CStarSuspension.minTensorEquiv_comp_map_right`), and they carry the cone
extension $`0 \to S\mathbb{C} \to C\mathbb{C} \to \mathbb{C} \to 0`, tensored with $`A`, to
the cone extension $`0 \to SA \to CA \to A \to 0` of $`A`: the inclusion by
{forward}`TauCeti.CStarCone.minTensorEquiv_comp_map_toCone` and the quotient map by
{forward}`TauCeti.CStarCone.evalOne_minTensorEquiv`, where $`\mathbb{C} \otimes_{\min} A` is
identified with $`A` by {name}`TauCeti.MinTensorProduct.lidCLM`.

## References

* Bruce Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_,
  II.5.5.10 and II.9.4.4.
-/

public section

noncomputable section

open Set
open scoped TensorProduct ZeroAtInfty

namespace TauCeti

namespace CStarCone

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- *The cone as a minimal tensor product*, $`C_0((0, 1]) \otimes\min A \cong C_0((0, 1], A)`,
$`f \otimes a \mapsto (t \mapsto f t \cdot a)`. -/
def minTensorEquiv : MinTensorProduct (CStarCone ℂ) A ≃⋆ₐ[ℂ] CStarCone A :=
  MinTensorProduct.zeroAtInftyEquiv (Ioc (0 : ℝ) 1) A

variable {A}

@[simp]
theorem minTensorEquiv_of_tmul_apply (f : CStarCone ℂ) (a : A) (t : Ioc (0 : ℝ) 1) :
    minTensorEquiv A (CStarTensorProduct.of (minCStarTensorNorm (CStarCone ℂ) A) (f ⊗ₜ a)) t =
      f t • a :=
  MinTensorProduct.zeroAtInftyEquiv_of_tmul_apply f a t

/-- Naturality of {name}`CStarCone.minTensorEquiv` in {lean}`A`. -/
theorem minTensorEquiv_comp_map_right {B : Type*} [NonUnitalCStarAlgebra B]
    (ψ : A →⋆ₙₐ[ℂ] B) :
    (minTensorEquiv B).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (.id ℂ (CStarCone ℂ)) ψ) =
      (map ψ).comp (minTensorEquiv A).toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun u ↦ ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa [map_apply, minTensorEquiv] using MinTensorProduct.zeroAtInftyEquiv_map_right ψ u t

/-- The cone quotient map {name}`CStarCone.evalOne`, transported along
{name}`CStarCone.minTensorEquiv`, is $`\operatorname{evalOne} \otimes \operatorname{id}` followed by
the identification $`\mathbb{C} \otimes\min A \cong A`. -/
theorem evalOne_minTensorEquiv (u : MinTensorProduct (CStarCone ℂ) A) :
    evalOne (minTensorEquiv A u) =
      MinTensorProduct.lidCLM A (MinTensorProduct.map evalOne (.id ℂ A) u) := by
  let f : MinTensorProduct (CStarCone ℂ) A →L[ℂ] A :=
    (evalOne (A := A)).toContinuousLinearMap.comp
      (minTensorEquiv A).toNonUnitalStarAlgHom.toContinuousLinearMap
  let g : MinTensorProduct (CStarCone ℂ) A →L[ℂ] A :=
    (MinTensorProduct.lidCLM A).comp
      (MinTensorProduct.map (evalOne (A := ℂ)) (.id ℂ A)).toContinuousLinearMap
  have hfg : f = g := CStarTensorProduct.continuousLinearMap_ext fun h a ↦ by
    simp [f, g, minTensorEquiv_of_tmul_apply]
  simpa [f, g] using DFunLike.congr_fun hfg u

end CStarCone

namespace CStarSuspension

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- *The suspension as a minimal tensor product*, $`C_0((0, 1)) \otimes\min A \cong C_0((0, 1), A)`,
$`f \otimes a \mapsto (t \mapsto f t \cdot a)`. -/
def minTensorEquiv : MinTensorProduct (CStarSuspension ℂ) A ≃⋆ₐ[ℂ] CStarSuspension A :=
  MinTensorProduct.zeroAtInftyEquiv (Ioo (0 : ℝ) 1) A

variable {A}

@[simp]
theorem minTensorEquiv_of_tmul_apply (f : CStarSuspension ℂ) (a : A) (t : Ioo (0 : ℝ) 1) :
    minTensorEquiv A
        (CStarTensorProduct.of (minCStarTensorNorm (CStarSuspension ℂ) A) (f ⊗ₜ a)) t =
      f t • a :=
  MinTensorProduct.zeroAtInftyEquiv_of_tmul_apply f a t

/-- Naturality of {name}`CStarSuspension.minTensorEquiv` in {lean}`A`. -/
theorem minTensorEquiv_comp_map_right {B : Type*} [NonUnitalCStarAlgebra B]
    (ψ : A →⋆ₙₐ[ℂ] B) :
    (minTensorEquiv B).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (.id ℂ (CStarSuspension ℂ)) ψ) =
      (map ψ).comp (minTensorEquiv A).toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun u ↦ ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa [map_apply, minTensorEquiv] using MinTensorProduct.zeroAtInftyEquiv_map_right ψ u t

end CStarSuspension

namespace CStarCone

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The inclusion {name}`CStarSuspension.toCone` of the suspension into the cone, transported along
the tensor identifications, is $`\operatorname{toCone} \otimes \operatorname{id}`. -/
theorem minTensorEquiv_comp_map_toCone :
    (minTensorEquiv A).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (CStarSuspension.toCone (A := ℂ)) (.id ℂ A)) =
      CStarSuspension.toCone.comp (CStarSuspension.minTensorEquiv A).toNonUnitalStarAlgHom := by
  rw [CStarSuspension.toCone_eq_extendZeroNonUnitalStarAlgHom,
    CStarSuspension.toCone_eq_extendZeroNonUnitalStarAlgHom]
  exact MinTensorProduct.zeroAtInftyEquiv_comp_map_extendZeroNonUnitalStarAlgHom _

end CStarCone

end TauCeti
