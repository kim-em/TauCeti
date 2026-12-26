/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.MatrixFactorization
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import scripts.DocRoles

set_option doc.verso true

/-!
# The cokernel presentation of the section ideal of a pointed node

Let $`A` be a commutative ring, $`\gamma \delta s t : A`,
$`q = x^2 + \gamma \cdot x \cdot y + \delta \cdot y^2` and $`R = A[Y][X] / (q(X, Y) - q(s, t))` the
pointed node ring {name}`TauCeti.PointedNodeRing` of $`\gamma`, $`\delta`, $`s`, $`t`, with
coordinates $`u`, $`v` and section ideal $`J = (c, d)`, where $`c = u - s` and $`d = v - t`.
Write $`\Phi` for the node-section matrix and $`\Psi` for its adjugate.
Knudsen presents $`J` as the cokernel of $`\Psi`: the ordered surjection

  $`P : R^2 \to J`, $`z \mapsto c \cdot z_0 - d \cdot z_1`

has kernel exactly the image of $`\Psi`, so $`R^2 / im \Psi \simeq J`. Since $`P` is surjective,
right exactness of the tensor product then gives
$`(R^2 \otimes_{A} N) / im (\Psi \otimes N) \simeq J \otimes_{A} N` for every $`A`-module $`N`, with
no flatness of $`N`. This is the form in which the presentation enters the comparison of
$`\operatorname{Hom}_R(J, -)` with changes of coefficients.

The kernel computation rests on two facts. First, $`d` is a nonzerodivisor of $`R`
({name}`TauCeti.PointedNodeRing.isRegular_coordY_sub`): it is the monic polynomial $`Y - t` of
$`A[Y]`, and $`R` is free over $`A[Y]`. Second, $`\det \Phi = a \cdot d + b \cdot c` vanishes on
$`R`, where $`(a, b)` is the first row of $`\Phi`. So if $`c \cdot z_0 = d \cdot z_1`, multiplying
the first coordinate $`a \cdot z_0 + b \cdot z_1` of $`\Phi z` by $`d` gives
$`(a \cdot d + b \cdot c) \cdot z_0 = 0`, and $`\Phi z = 0`. Hence the kernel of $`P` is the kernel
of $`\Phi`, which is the image of $`\Psi` by the exactness of the node-section complex
({name}`TauCeti.PointedNodeRing.exact_adjugate_sectionMatrix`, the case of coefficients $`A` of
{name}`TauCeti.PointedNodeRing.exact_rTensor_adjugate_sectionMatrix`).

No Noetherian, nontriviality or discriminant hypothesis is made: $`A` may be the zero ring, and
$`q` may be degenerate.

## Main declarations

* {forward}`TauCeti.PointedNodeRing.sectionIdealPresentation`: the ordered surjection
  $`P : R^2 \to J`.
* {forward}`TauCeti.PointedNodeRing.ker_sectionIdealPresentation`: $`\ker P = im \Psi`.
* {forward}`TauCeti.PointedNodeRing.sectionIdealCokernelEquiv`: $`R^2 / \operatorname{im} \Psi` is
  $`R`-linearly isomorphic to $`J`.
* {forward}`TauCeti.PointedNodeRing.exact_rTensor_adjugate_sectionIdealPresentation`:
  $`\ker (P \otimes N)` is $`im (\Psi \otimes N)` for every $`A`-module $`N`.
* {forward}`TauCeti.PointedNodeRing.sectionIdealCokernelRTensorEquiv`:
  $`(R^2 \otimes_A N) / \operatorname{im} (\Psi \otimes N)` is $`A`-linearly isomorphic to
  $`J \otimes_A N`.

## References

* F. F. Knudsen, _A closer look at the stacks of stable pointed curves_, arXiv:1106.1588v2
  (2012), §3, Key Example and the proof of Proposition 3.1.
-/

public section

noncomputable section

namespace TauCeti

open Matrix Polynomial TensorProduct

variable {A : Type*} [CommRing A] (γ δ s t : A)

namespace PointedNodeRing

private theorem sectionCoord_mem_sectionIdeal (z : Fin 2 → PointedNodeRing γ δ s t) :
    (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 ∈
      sectionIdeal γ δ s t :=
  sub_mem (Ideal.mul_mem_right _ _ (coordX_sub_mem_sectionIdeal γ δ s t))
    (Ideal.mul_mem_right _ _ (coordY_sub_mem_sectionIdeal γ δ s t))

/-- The ordered presentation $`P : R^2 \to J`, $`z \mapsto (u - s) \cdot z_0 - (v - t) \cdot z_1`,
of the section ideal. Its kernel is the image of the adjugate $`\Psi` of the node-section matrix
({forward}`TauCeti.PointedNodeRing.ker_sectionIdealPresentation`). -/
def sectionIdealPresentation :
    (Fin 2 → PointedNodeRing γ δ s t) →ₗ[PointedNodeRing γ δ s t] sectionIdeal γ δ s t where
  toFun z := ⟨_, sectionCoord_mem_sectionIdeal γ δ s t z⟩
  map_add' z w := by
    ext
    simp only [Pi.add_apply, Submodule.coe_add]
    ring
  map_smul' r z := by
    ext
    simp only [Pi.smul_apply, smul_eq_mul, SetLike.val_smul, RingHom.id_apply]
    ring

@[simp]
theorem coe_sectionIdealPresentation (z : Fin 2 → PointedNodeRing γ δ s t) :
    (sectionIdealPresentation γ δ s t z : PointedNodeRing γ δ s t) =
      (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 :=
  (rfl)

/-- The first basis vector of $`R^2` maps to the first section coordinate $`u - s`. -/
theorem sectionIdealPresentation_single_zero :
    (sectionIdealPresentation γ δ s t (Pi.single 0 1) : PointedNodeRing γ δ s t) =
      coordX γ δ s t - algebraMap A _ s := by
  simp

/-- The second basis vector of $`R^2` maps to $`-(v - t)`, the negated second section coordinate. -/
theorem sectionIdealPresentation_single_one :
    (sectionIdealPresentation γ δ s t (Pi.single 1 1) : PointedNodeRing γ δ s t) =
      -(coordY γ δ s t - algebraMap A _ t) := by
  simp

/-- The ordered presentation of the section ideal is surjective, since $`J = (u - s, v - t)`. -/
theorem sectionIdealPresentation_surjective :
    Function.Surjective (sectionIdealPresentation γ δ s t) := by
  rintro ⟨j, hj⟩
  rw [sectionIdeal_def] at hj
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.mp hj
  exact ⟨![x, -y], Subtype.ext (by simp; ring)⟩

/-- An element of $`R^2` lies in the kernel of the ordered presentation exactly when the
node-section matrix $`\Phi` kills it. The first coordinate of $`\Phi z` vanishes once its second one
does, because $`d` times it is $`\det \Phi \cdot z_0 = 0` and $`d` is a nonzerodivisor. -/
private theorem sectionIdealPresentation_eq_zero_iff (z : Fin 2 → PointedNodeRing γ δ s t) :
    sectionIdealPresentation γ δ s t z = 0 ↔ sectionMatrix γ δ s t *ᵥ z = 0 := by
  set Φ := sectionMatrix γ δ s t with hΦ
  have hdet : Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 1 0 = 0 := by
    rw [← Matrix.det_fin_two]
    exact det_sectionMatrix γ δ s t
  have h10 : Φ 1 0 = -(coordX γ δ s t - algebraMap A _ s) := by simp [hΦ, sectionMatrix_def]
  have h11 : Φ 1 1 = coordY γ δ s t - algebraMap A _ t := by simp [hΦ, sectionMatrix_def]
  have hmul (i : Fin 2) : (Φ *ᵥ z) i = Φ i 0 * z 0 + Φ i 1 * z 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← Submodule.coe_eq_zero, coe_sectionIdealPresentation]
  have h1 : (Φ *ᵥ z) 1 = -((coordX γ δ s t - algebraMap A _ s) * z 0 -
      (coordY γ δ s t - algebraMap A _ t) * z 1) := by
    rw [hmul, h10, h11]
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ neg_eq_zero.mp (h1 ▸ congrFun h 1)⟩
  -- The second coordinate of `Φ z` is `-P z`; `d` times the first is `det Φ * z₀ - b * P z`.
  have h0 : (Φ *ᵥ z) 0 = 0 := (isRegular_coordY_sub γ δ s t).left <| by
    simp only [hmul, mul_zero]
    rw [h10, h11] at hdet
    linear_combination z 0 * hdet - Φ 0 1 * h
  ext i
  fin_cases i
  · exact h0
  · exact h1.trans (neg_eq_zero.mpr h)

/-- *The relations of the section ideal presentation.* The kernel of the ordered presentation
$`P : R^2 \to J` is the image of the adjugate $`\Psi` of the node-section matrix. -/
theorem exact_adjugate_sectionIdealPresentation :
    Function.Exact (sectionMatrix γ δ s t).adjugate.mulVecLin (sectionIdealPresentation γ δ s t) :=
  fun z ↦ (sectionIdealPresentation_eq_zero_iff γ δ s t z).trans
    (exact_adjugate_sectionMatrix γ δ s t z)

/-- The kernel of the ordered presentation $`P : R^2 \to J` of the section ideal is the image of the
adjugate $`\Psi` of the node-section matrix. -/
theorem ker_sectionIdealPresentation :
    LinearMap.ker (sectionIdealPresentation γ δ s t) =
      LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin :=
  (exact_adjugate_sectionIdealPresentation γ δ s t).linearMap_ker_eq

/-- *The cokernel presentation of the section ideal.* The section ideal $`J` is the cokernel of the
adjugate $`\Psi` of the node-section matrix: $`R^2 / \operatorname{im} \Psi` is $`R`-linearly
isomorphic to $`J`, sending the class of $`z` to $`(u - s) \cdot z_0 - (v - t) \cdot z_1`. -/
def sectionIdealCokernelEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⧸
        LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin) ≃ₗ[PointedNodeRing γ δ s t]
      sectionIdeal γ δ s t :=
  (Submodule.quotEquivOfEq _ _ (ker_sectionIdealPresentation γ δ s t).symm).trans
    ((sectionIdealPresentation γ δ s t).quotKerEquivOfSurjective
      (sectionIdealPresentation_surjective γ δ s t))

@[simp]
theorem sectionIdealCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    sectionIdealCokernelEquiv γ δ s t (Submodule.Quotient.mk z) =
      sectionIdealPresentation γ δ s t z := by
  simp [sectionIdealCokernelEquiv]

@[simp]
theorem sectionIdealCokernelEquiv_symm_apply (z : Fin 2 → PointedNodeRing γ δ s t) :
    (sectionIdealCokernelEquiv γ δ s t).symm (sectionIdealPresentation γ δ s t z) =
      Submodule.Quotient.mk z := by
  rw [LinearEquiv.symm_apply_eq, sectionIdealCokernelEquiv_mk]

variable (N : Type*) [AddCommGroup N] [Module A N]

/-- *Tensor exactness of the section ideal presentation.* For every {lean}`A`-module {lean}`N`, the
kernel of $`P \otimes N : R^2 \otimes_{A} N \to J \otimes_{A} N` is the image of $`\Psi \otimes N`;
{lean}`N` need not be flat, since $`P` is surjective. -/
theorem exact_rTensor_adjugate_sectionIdealPresentation :
    Function.Exact (((sectionMatrix γ δ s t).adjugate.mulVecLin.restrictScalars A).rTensor N)
      (((sectionIdealPresentation γ δ s t).restrictScalars A).rTensor N) :=
  rTensor_exact N (exact_adjugate_sectionIdealPresentation γ δ s t)
    (sectionIdealPresentation_surjective γ δ s t)

/-- *The tensorized cokernel presentation of the section ideal.* For every {lean}`A`-module
{lean}`N`, $`(R^2 \otimes_A N) / \operatorname{im} (\Psi \otimes N)` is $`A`-linearly isomorphic to
$`J \otimes_A N`, sending the class of $`z` to $`(P \otimes N) z`. No flatness of {lean}`N` is
needed. -/
def sectionIdealCokernelRTensorEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⊗[A] N ⧸
        LinearMap.range (((sectionMatrix γ δ s t).adjugate.mulVecLin.restrictScalars A).rTensor N))
      ≃ₗ[A] sectionIdeal γ δ s t ⊗[A] N :=
  rTensor.equiv (f := (sectionMatrix γ δ s t).adjugate.mulVecLin.restrictScalars A)
    (g := (sectionIdealPresentation γ δ s t).restrictScalars A) N
    (exact_adjugate_sectionIdealPresentation γ δ s t)
    (sectionIdealPresentation_surjective γ δ s t)

@[simp]
theorem sectionIdealCokernelRTensorEquiv_mk (z : (Fin 2 → PointedNodeRing γ δ s t) ⊗[A] N) :
    sectionIdealCokernelRTensorEquiv γ δ s t N (Submodule.Quotient.mk z) =
      ((sectionIdealPresentation γ δ s t).restrictScalars A).rTensor N z :=
  LinearMap.rTensor.equiv_mk _ _ _ z

@[simp]
theorem sectionIdealCokernelRTensorEquiv_symm_apply
    (z : (Fin 2 → PointedNodeRing γ δ s t) ⊗[A] N) :
    (sectionIdealCokernelRTensorEquiv γ δ s t N).symm
        (((sectionIdealPresentation γ δ s t).restrictScalars A).rTensor N z) =
      Submodule.Quotient.mk z := by
  rw [LinearEquiv.symm_apply_eq, sectionIdealCokernelRTensorEquiv_mk]

end PointedNodeRing

end TauCeti
