/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Basic
public import TauCeti.RepresentationTheory.Tensor.External
import scripts.DocRoles

set_option doc.verso true

/-!
# The tensor product of continuous representations

The tensor product of two continuous representations of the same monoid acts by
$`g \mapsto (\pi g) \otimes (\rho g)`, that is, by Mathlib's {name}`TensorProduct.mapL`. This file
builds it and proves the three facts its use requires: the operator-valued action stays continuous,
unitarity is preserved, and the matrix coefficients *multiply*,
$`(\pi \otimes \rho)_{v \otimes v', w \otimes w'} = \pi_{v,w} \cdot \rho_{v',w'}`.

The last identity is the reason the construction is here: it is what makes the span of the matrix
coefficients of all finite-dimensional representations of $`G` closed under multiplication, hence a
subalgebra of $`C(G, \mathbb{k})` rather than only a subspace.

The _external_ tensor product $`\sigma \boxtimes \tau` of a representation $`\sigma` of $`G` and a
representation $`\tau` of another monoid $`H` is the representation of $`G \times H` on
$`V \otimes_{\mathbb{k}} W` in which $`(g, h)` acts by $`\sigma g \otimes \tau h`. Forgetting
continuity, it is {name}`Representation.externalTensor`. It is again continuous, respectively
unitary, when $`\sigma` and $`\tau` are. Applied to finite-dimensional kernels and cokernels, it
computes the equivariant index of an external product of operators.

Mathlib's inner product on $`V \otimes_{\mathbb{k}} W` ({name}`TensorProduct.instInnerProductSpace`)
is the one for which
$`\langle v \otimes v', w \otimes w' \rangle = \langle v, w \rangle \cdot \langle v', w' \rangle`,
so no choice is being made here; the same file supplies {name}`TensorProduct.mapL` with its
multiplicativity {name}`TensorProduct.mapL_mul` and its norm bound.

## Main definitions

* {forward}`ContRepresentation.tprod`: the tensor product $`\pi \otimes \rho` of two continuous
  representations.
* {forward}`ContRepresentation.externalTensor`: the external tensor product $`\sigma \boxtimes \tau`
  of continuous representations of two monoids.

## Main statements

* {forward}`ContRepresentation.continuous_tprod` and
  {forward}`ContRepresentation.IsUnitary.tprod`: the tensor product of continuous representations is
  continuous, and of unitary ones is unitary.
* {forward}`ContRepresentation.matrixCoeff_tprod`: matrix coefficients of a tensor product at pure
  tensors are products of matrix coefficients.
* {forward}`ContRepresentation.toRepresentation_externalTensor`: forgetting continuity takes the
  external tensor product to {name}`Representation.externalTensor`.
* {forward}`ContRepresentation.continuous_externalTensor` and
  {forward}`ContRepresentation.IsUnitary.externalTensor`: the external tensor product of continuous
  representations is continuous, and of unitary ones is unitary.

The mathematical development follows Daniel Bump, _Lie Groups_, second edition, Chapter 2.
-/

public section

open TauCeti

open scoped InnerProductSpace TensorProduct

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- *The tensor product of two continuous representations*, acting by
$`g \mapsto (\pi g) \otimes (\rho g)`. -/
noncomputable def tprod (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W) :
    ContRepresentation 𝕜 G (V ⊗[𝕜] W) :=
  .ofMonoidHom
    { toFun g := TensorProduct.mapL (π g) (ρ g)
      map_one' := by simp [ContinuousLinearMap.one_def]
      map_mul' g h := by rw [map_mul, map_mul, TensorProduct.mapL_mul] }

variable (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)

omit [TopologicalSpace G] in
/-- The action operators of a tensor product of representations. -/
@[simp]
theorem tprod_apply (g : G) : (tprod π ρ) g = TensorProduct.mapL (π g) (ρ g) :=
  (rfl)

/-- The tensor product of two continuous representations has a continuous operator-valued action:
{name (full := TensorProduct.mapL)}`mapL` is the composition of two contractions of the separate
actions. -/
theorem continuous_tprod (hπ : Continuous π) (hρ : Continuous ρ) :
    Continuous (tprod π ρ) :=
  (lipschitzWith_one_rTensor.continuous.comp hπ).clm_comp
    (lipschitzWith_one_lTensor.continuous.comp hρ)

omit [TopologicalSpace G] in
/-- The tensor product of two unitary representations is unitary: the tensor product of two linear
isometries is a linear isometry. -/
theorem IsUnitary.tprod {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}
    (hπ : IsUnitary π) (hρ : IsUnitary ρ) : IsUnitary (tprod π ρ) :=
  (isUnitary_iff_norm_map _).mpr fun g x ↦ by
    simpa using TensorProduct.norm_map
      (((π g) : V →ₗ[𝕜] V).isometryOfInner (hπ.inner_map_map g))
      (((ρ g) : W →ₗ[𝕜] W).isometryOfInner (hρ.inner_map_map g)) x

/-- *Matrix coefficients multiply under tensor product.* The matrix coefficient of
$`\pi \otimes \rho` at a pair of pure tensors is the product of the matrix coefficients of {lean}`π`
and of {lean}`ρ`. -/
@[simp]
theorem matrixCoeff_tprod (hπ : Continuous π) (hρ : Continuous ρ) (v w : V) (v' w' : W) :
    matrixCoeff (tprod π ρ) (continuous_tprod π ρ hπ hρ) (v ⊗ₜ[𝕜] v') (w ⊗ₜ[𝕜] w') =
      matrixCoeff π hπ v w * matrixCoeff ρ hρ v' w' := by
  ext g
  simp

end ContRepresentation

namespace ContRepresentation

section External

variable {𝕜 G H V W : Type*} [RCLike 𝕜] [Monoid G] [Monoid H]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- *The external tensor product* $`\sigma \boxtimes \tau` of a continuous representation {lean}`σ`
of {lean}`G` on {lean}`V` and a continuous representation {lean}`τ` of {lean}`H` on {lean}`W`: the
pair $`(g, h)` acts on $`V \otimes_{\mathbb{k}} W` by $`\sigma g \otimes \tau h`
({name}`TensorProduct.mapL`). It is the tensor product {name}`tprod` of the restrictions of
{lean}`σ` and {lean}`τ` along the two projections of $`G \times H`. -/
noncomputable def externalTensor (σ : ContRepresentation 𝕜 G V) (τ : ContRepresentation 𝕜 H W) :
    ContRepresentation 𝕜 (G × H) (V ⊗[𝕜] W) :=
  (σ.restrict (MonoidHom.fst G H)).tprod (τ.restrict (MonoidHom.snd G H))

variable (σ : ContRepresentation 𝕜 G V) (τ : ContRepresentation 𝕜 H W)

/-- The pair $`(g, h)` acts on the external tensor product by $`\sigma g \otimes \tau h`. -/
@[simp]
theorem externalTensor_apply (g : G × H) :
    σ.externalTensor τ g = TensorProduct.mapL (σ g.1) (τ g.2) :=
  (rfl)

/-- Forgetting continuity takes the external tensor product of continuous representations to the
external tensor product {name}`Representation.externalTensor` of the underlying representations. -/
@[simp]
theorem toRepresentation_externalTensor :
    (σ.externalTensor τ).toRepresentation =
      σ.toRepresentation.externalTensor τ.toRepresentation := by
  ext g : 1
  refine TensorProduct.ext' fun v w ↦ ?_
  simp [toMonoidHom_apply]

/-- The external tensor product of two continuous representations has a continuous operator-valued
action. -/
theorem continuous_externalTensor [TopologicalSpace G] [TopologicalSpace H] (hσ : Continuous σ)
    (hτ : Continuous τ) : Continuous (σ.externalTensor τ) :=
  continuous_tprod _ _ (hσ.comp continuous_fst) (hτ.comp continuous_snd)

/-- The external tensor product of two unitary representations is unitary: the tensor product of
two linear isometries is a linear isometry. -/
theorem IsUnitary.externalTensor {σ : ContRepresentation 𝕜 G V} {τ : ContRepresentation 𝕜 H W}
    (hσ : IsUnitary σ) (hτ : IsUnitary τ) : IsUnitary (σ.externalTensor τ) :=
  (hσ.restrict _).tprod (hτ.restrict _)

end External

end ContRepresentation
