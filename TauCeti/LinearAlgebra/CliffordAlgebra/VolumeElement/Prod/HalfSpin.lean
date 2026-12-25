/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Prod.Orientation
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Eigenspace
public import TauCeti.LinearAlgebra.Eigenspace.TensorProduct.Involution
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Prod.Bijective
import TauCeti.LinearAlgebra.QuadraticForm.WithLp.L2
import scripts.DocRoles

set_option doc.verso true

/-!
# Half-spin decomposition of graded Clifford tensor products

Decomposes the $`\pm1`-eigenspaces of the product chirality $`\Gamma_{V \oplus W}` on $`E \otimes F`
as $`(E \otimes F)^{\mu} \simeq (E^+ \otimes F^{\mu}) \times (E^- \otimes F^{-\mu})`, and proves the
corresponding complex dimension formulas
$`\dim (E \otimes F)^{\mu} = \dim E^+ \cdot \dim F^{\mu} + \dim E^- \cdot \dim F^{-\mu}`, and
$`2^{(n + m) / 2 - 1}` for spinor modules in positive dimension $`n + m \ne 0`.

## Main definitions and results

* {forward}`CliffordAlgebra.complexProdTensorComplexVolumeEigenspaceEquiv`: half-spin decomposition
  of the $`\mu`-eigenspace of $`\Gamma_{V \oplus W}`.
* {forward}`CliffordAlgebra.complexProdTensorComplexVolumeEigenspaceEquiv_apply` and
  {forward}`CliffordAlgebra.coe_complexProdTensorComplexVolumeEigenspaceEquiv_symm_apply`: forward
  and inverse maps of the half-spin equivalence.
* {forward}`CliffordAlgebra.finrank_eigenspace_complexProdTensor_complexVolume`: dimension formula
  in terms of the factors' eigenspaces.
* {forward}`CliffordAlgebra.finrank_eigenspace_complexProdTensor_complexVolume_of_bijective`:
  half-spin dimension $`2^{(n + m) / 2 - 1}` for tensor products of spinor modules in positive
  dimension $`n + m \ne 0`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §1 and §5.
* M. F. Atiyah, R. Bott and A. Shapiro, _Clifford modules_, Topology 3 (1964), §1.
* L. Nicolaescu, _Lectures on the Geometry of Manifolds_, Chapter 2, §2.2.
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace CliffordAlgebra

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Q₁ : QuadraticForm ℝ V} {Q₂ : QuadraticForm ℝ W} {Q : QuadraticForm ℝ (WithLp 2 (V × W))}
  (hQ : ∀ x, Q x = Q₁ (WithLp.ofLp x).1 + Q₂ (WithLp.ofLp x).2)
  [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n)] (o₁ : Orientation ℝ V (Fin n))
  (hQ₁ : ∀ v, Q₁ v = -‖v‖ ^ 2) (hn : Even n)
  {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  (ρ₁ : CliffordAlgebra (Q₁.baseChange ℂ) →ₐ[ℂ] Module.End ℂ E)
  (ρ₂ : CliffordAlgebra (Q₂.baseChange ℂ) →ₐ[ℂ] Module.End ℂ F)

/-! ### Half-spin eigenspace decomposition -/

section HalfSpin

variable [FiniteDimensional ℝ W] {m : ℕ} [Fact (finrank ℝ W = m)] (o₂ : Orientation ℝ W (Fin m))
  [Fact (finrank ℝ (WithLp 2 (V × W)) = n + m)]
  (o : Orientation ℝ (WithLp 2 (V × W)) (Fin (n + m)))

section Eigenspace

variable (hm : Even m) (hQ₂ : ∀ w, Q₂ w = -‖w‖ ^ 2)
  (ho : (o₁.prod o₂ Fact.out Fact.out).map (Fin (n + m))
    (WithLp.linearEquiv 2 ℝ (V × W)).symm = o)
  {μ : ℂ} (hμ : μ * μ = 1)

/-- *Half-spin decomposition of the graded tensor product.* For even-dimensional $`(V, o_1)` and
$`(W, o_2)` with $`Q_1(v) = -\|v\|^2` and $`Q_2(w) = -\|w\|^2`, the {lean}`μ`-eigenspace
($`\mu \cdot \mu = 1`) of $`\Gamma_{V \oplus W}` on $`E \otimes F` is linearly isomorphic to
$`(E^+ \otimes F^{\mu}) \times (E^- \otimes F^{-\mu})`. -/
def complexProdTensorComplexVolumeEigenspaceEquiv :
    (complexProdTensor hQ o₁ hQ₁ hn ρ₁ ρ₂ (complexVolume Q o)).eigenspace μ ≃ₗ[ℂ]
      ((ρ₁ (complexVolume Q₁ o₁)).eigenspace 1 ⊗[ℂ]
          (ρ₂ (complexVolume Q₂ o₂)).eigenspace μ) ×
        ((ρ₁ (complexVolume Q₁ o₁)).eigenspace (-1) ⊗[ℂ]
          (ρ₂ (complexVolume Q₂ o₂)).eigenspace (-μ)) :=
  (LinearEquiv.ofEq _ _
      (congrArg (fun f ↦ Module.End.eigenspace f μ)
        (complexProdTensor_complexVolume_of_map_prod hQ o₁ hQ₁ hn ρ₁ ρ₂ o₂ o hm ho))).trans
    (Module.End.eigenspaceTensorMapEquiv
      (ρ₁ (complexVolume Q₁ o₁)) (ρ₂ (complexVolume Q₂ o₂))
      (ρ₁.involutive_complexVolume o₁ hQ₁) (ρ₂.involutive_complexVolume o₂ hQ₂) hμ)

/-- Forward map of {name}`complexProdTensorComplexVolumeEigenspaceEquiv`. -/
@[simp]
theorem complexProdTensorComplexVolumeEigenspaceEquiv_apply
    (z : (complexProdTensor hQ o₁ hQ₁ hn ρ₁ ρ₂ (complexVolume Q o)).eigenspace μ) :
    complexProdTensorComplexVolumeEigenspaceEquiv hQ o₁ hQ₁ hn ρ₁ ρ₂ o₂ o hm hQ₂ ho hμ z =
      (TensorProduct.map
          (Module.End.eigenProjOfInvolutive (ρ₁.involutive_complexVolume o₁ hQ₁)
            (one_mul 1))
          (Module.End.eigenProjOfInvolutive (ρ₂.involutive_complexVolume o₂ hQ₂) hμ) z.val,
        TensorProduct.map
          (Module.End.eigenProjOfInvolutive (ρ₁.involutive_complexVolume o₁ hQ₁)
            ((neg_mul_neg (1 : ℂ) 1).trans (one_mul 1)))
          (Module.End.eigenProjOfInvolutive (ρ₂.involutive_complexVolume o₂ hQ₂)
            ((neg_mul_neg μ μ).trans hμ)) z.val) := by
  rw [complexProdTensorComplexVolumeEigenspaceEquiv, LinearEquiv.trans_apply,
    Module.End.eigenspaceTensorMapEquiv_apply, LinearEquiv.coe_ofEq_apply]

/-- Inverse of {name}`complexProdTensorComplexVolumeEigenspaceEquiv`. -/
@[simp]
theorem coe_complexProdTensorComplexVolumeEigenspaceEquiv_symm_apply
    (p : ((ρ₁ (complexVolume Q₁ o₁)).eigenspace 1 ⊗[ℂ]
            (ρ₂ (complexVolume Q₂ o₂)).eigenspace μ) ×
          ((ρ₁ (complexVolume Q₁ o₁)).eigenspace (-1) ⊗[ℂ]
            (ρ₂ (complexVolume Q₂ o₂)).eigenspace (-μ))) :
    ((complexProdTensorComplexVolumeEigenspaceEquiv hQ o₁ hQ₁ hn ρ₁ ρ₂ o₂ o hm hQ₂ ho hμ).symm p :
        E ⊗[ℂ] F) =
      TensorProduct.map ((ρ₁ (complexVolume Q₁ o₁)).eigenspace 1).subtype
          ((ρ₂ (complexVolume Q₂ o₂)).eigenspace μ).subtype p.fst +
        TensorProduct.map ((ρ₁ (complexVolume Q₁ o₁)).eigenspace (-1)).subtype
          ((ρ₂ (complexVolume Q₂ o₂)).eigenspace (-μ)).subtype p.snd := by
  rw [complexProdTensorComplexVolumeEigenspaceEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
    Module.End.coe_eigenspaceTensorMapEquiv_symm_apply]

include hm hQ₂ ho hμ in
/-- Dimension of the {lean}`μ`-eigenspace ($`\mu \cdot \mu = 1`) of $`\Gamma_{V \oplus W}` on
$`E \otimes F`:
$`\dim (E \otimes F)^{\mu} = \dim E^+ \cdot \dim F^{\mu} + \dim E^- \cdot \dim F^{-\mu}`. -/
theorem finrank_eigenspace_complexProdTensor_complexVolume
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    finrank ℂ ((complexProdTensor hQ o₁ hQ₁ hn ρ₁ ρ₂ (complexVolume Q o)).eigenspace μ) =
      finrank ℂ ((ρ₁ (complexVolume Q₁ o₁)).eigenspace 1) *
          finrank ℂ ((ρ₂ (complexVolume Q₂ o₂)).eigenspace μ) +
        finrank ℂ ((ρ₁ (complexVolume Q₁ o₁)).eigenspace (-1)) *
          finrank ℂ ((ρ₂ (complexVolume Q₂ o₂)).eigenspace (-μ)) := by
  rw [(complexProdTensorComplexVolumeEigenspaceEquiv hQ o₁ hQ₁ hn ρ₁ ρ₂ o₂ o hm hQ₂ ho
      hμ).finrank_eq,
    Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct]

end Eigenspace

omit [Fact (finrank ℝ W = m)] in
/-- *Half-spin dimension of $`S_V \otimes S_W`.* When {lean}`E` and {lean}`F` are spinor modules
({lean}`ρ₁`, {lean}`ρ₂` bijective) and $`n + m \ne 0`, both the $`\pm1`-eigenspaces of
$`\Gamma_{V \oplus W}` on $`E \otimes F` have complex dimension $`2^{(n + m) / 2 - 1}`. -/
theorem finrank_eigenspace_complexProdTensor_complexVolume_of_bijective
    (hQ₂ : ∀ w, Q₂ w = -‖w‖ ^ 2) (hnm : n + m ≠ 0)
    (hρ₁ : Function.Bijective ρ₁) (hρ₂ : Function.Bijective ρ₂)
    {μ : ℂ} (hμ : μ = 1 ∨ μ = -1) :
    finrank ℂ ((complexProdTensor hQ o₁ hQ₁ hn ρ₁ ρ₂ (complexVolume Q o)).eigenspace μ) =
      2 ^ ((n + m) / 2 - 1) :=
  (complexProdTensor hQ o₁ hQ₁ hn ρ₁ ρ₂).finrank_eigenspace_complexVolume_of_bijective o
    (QuadraticForm.withLpProd_eq_neg_norm_sq hQ hQ₁ hQ₂)
    (complexProdTensor_bijective hQ o₁ hQ₁ hn ρ₁ ρ₂ hρ₁ hρ₂) hnm hμ

end HalfSpin

end CliffordAlgebra
