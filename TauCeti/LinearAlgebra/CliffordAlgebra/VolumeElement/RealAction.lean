/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Geometric
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The chirality operator of a real Clifford action

Let $`V` be an oriented real inner product space of dimension $`n`, $`Q` a quadratic form on $`V`
and $`\rho : \operatorname{C\ell}(V, Q) \to \operatorname{End}_{\mathbb{C}}(S)` a real algebra map
into the complex endomorphisms of a complex vector space $`S`, with Clifford multiplication
$`c(v) = \rho(\iota_Q(v))`. (The formulas for $`\rho_{\mathbb{C}}(\Gamma)` and its anticommutation
with $`c(v)` hold for real algebra maps into any complex algebra.) Its complex-linear extension
$`\rho_{\mathbb{C}}`, given by {name}`CliffordAlgebra.liftBaseChange` applied to $`\mathbb{C}`, $`Q`
and $`\rho`, makes $`S` a module over the complexified Clifford algebra
$`\operatorname{C\ell}(\mathbb{C} \otimes V, Q_{\mathbb{C}})`, on which the vector $`1 \otimes v`
acts by $`c(v)` ({name}`CliffordAlgebra.liftBaseChange_ι_tmul`). The normalized complex volume
element $`\Gamma` ({name}`CliffordAlgebra.complexVolume`) of that algebra therefore acts on $`S`, by

  $`\rho_{\mathbb{C}}(\Gamma) = i^{\lfloor (n + 1) / 2 \rfloor} \rho(\operatorname{vol}) = i^{\lfloor (n + 1) / 2 \rfloor} c(e_1) \cdots c(e_n)`

for the real volume element $`\operatorname{vol}` ({name}`CliffordAlgebra.volumeElement`) and every
positively oriented orthonormal basis $`e` that is orthogonal for $`Q`. In even dimension
$`n = 2\mathcal{l}` the factor is $`i^{\mathcal{l}}`, and for $`Q(v) = -\|v\|^2` this operator is an
involution anticommuting with every $`c(v)`: its $`\pm1` eigenspaces are the half-spinor spaces
$`S^+` and $`S^-` of $`S`, exchanged by Clifford multiplication. They are complementary by
{name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Eigenspace")}`AlgHom.isCompl_eigenspace_complexVolume`
applied to $`\rho_{\mathbb{C}}`, as the instance of that lemma for $`\rho_{\mathbb{C}}`
({name}`CliffordAlgebra.liftBaseChange` applied to $`\mathbb{C}`, $`Q` and $`\rho`), the orientation
$`o` and the hypothesis hQ on $`Q`.

On a complex inner product space, $`\rho_{\mathbb{C}}` is a $`*`-representation for the
conjugate-linear Clifford involution {name}`CliffordAlgebra.conjStar` exactly when the real
generators act skew-Hermitianly
({name}`CliffordAlgebra.adjoint_liftBaseChange_eq_liftBaseChange_conjStar_iff`), the second clause
of the geometric convention {name}`AlgHom.IsGeometricClifford`
({name}`AlgHom.IsGeometricClifford.inner_liftBaseChange_apply_left`). Since $`\Gamma` is fixed by
{name (full := CliffordAlgebra.conjStar)}`conjStar`, under the geometric convention
$`\rho_{\mathbb{C}}(\Gamma)` is self-adjoint and the half-spinor spaces are orthogonal. These are
the forms of $`\Gamma` and $`S^{\pm}` used for Clifford-module bundles, whose fibres carry real
Clifford actions.

## Main results

* {forward}`CliffordAlgebra.liftBaseChange_complexVolume`:
  $`\rho_{\mathbb{C}}(\Gamma) = i^{\lfloor (n + 1) / 2 \rfloor} \rho(\operatorname{vol})`, and
  {forward}`CliffordAlgebra.liftBaseChange_complexVolume_eq`: its frame formula
  $`\rho_{\mathbb{C}}(\Gamma) = i^{\lfloor (n + 1) / 2 \rfloor} c(e_1) \cdots c(e_n)`.
* {forward}`CliffordAlgebra.liftBaseChange_complexVolume_mul_map_ι`: in even dimension
  $`\rho_{\mathbb{C}}(\Gamma)` anticommutes with every $`c(v)`, and
  {forward}`CliffordAlgebra.map_ι_apply_mem_eigenspace_liftBaseChange_complexVolume_neg`: $`c(v)`
  maps the $`\mu`-eigenspace of $`\rho_{\mathbb{C}}(\Gamma)` into its $`-\mu`-eigenspace.
* {forward}`AlgHom.IsGeometricClifford.isSymmetric_liftBaseChange_complexVolume`: under the
  geometric convention $`\rho_{\mathbb{C}}(\Gamma)` is self-adjoint, and
  {forward}`AlgHom.IsGeometricClifford.isOrtho_eigenspace_liftBaseChange_complexVolume`:
  $`S^+ \perp S^-`.

## References

* L. Nicolaescu, _Lectures on the Geometry of Manifolds_, §12.1, pp. 632–633, for the chirality
  operator $`\Gamma = i^{\mathcal{l}} c(e_1) \cdots c(e_2\mathcal{l})` of a Clifford module.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §5.
-/

public section

open Module Module.End
open scoped InnerProductSpace TensorProduct

namespace CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin n))

section Algebra

variable {B : Type*} [Ring B] [Algebra ℂ B] [Algebra ℝ B] [IsScalarTower ℝ ℂ B]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] B)

/-- *The chirality operator of a real Clifford action*: the complex-linear extension of {lean}`ρ`
sends the normalized complex volume element $`\Gamma` to
$`i^{\lfloor (n + 1) / 2 \rfloor} \rho(\operatorname{vol})`, for the real volume element
$`\operatorname{vol}`. In dimension $`2\mathcal{l}` the factor is $`i^{\mathcal{l}}`.
-/
theorem liftBaseChange_complexVolume :
    liftBaseChange ℂ Q ρ (complexVolume Q o) =
      Complex.I ^ ((n + 1) / 2) • ρ (volumeElement Q o) := by
  rw [complexVolume_def, map_smul, liftBaseChange_ofBaseChangeAux]

/-- *Frame formula for the chirality operator*:
$`\rho_{\mathbb{C}}(\Gamma) = i^{\lfloor (n + 1) / 2 \rfloor} c(e_1) \cdots c(e_n)` for every
positively oriented orthonormal basis $`e` that is orthogonal for {lean}`Q`, for instance for
$`Q(v) = -\|v\|^2` ({name}`OrthonormalBasis.isOrthoᵢ_associated`). -/
theorem liftBaseChange_complexVolume_eq (b : OrthonormalBasis (Fin n) ℝ V)
    (hb : b.toBasis.orientation = o) (hQb : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis) :
    liftBaseChange ℂ Q ρ (complexVolume Q o) =
      Complex.I ^ ((n + 1) / 2) • (((List.finRange n).map b).map fun v ↦ ρ (ι Q v)).prod := by
  rw [liftBaseChange_complexVolume, volumeElement_eq o b hb hQb, map_list_prod, List.map_map,
    Function.comp_def]

/-- *In even dimension the chirality operator anticommutes with Clifford multiplication*:
$`\rho_{\mathbb{C}}(\Gamma) c(v) = -c(v) \rho_{\mathbb{C}}(\Gamma)`. -/
theorem liftBaseChange_complexVolume_mul_map_ι (hn : Even n) (v : V) :
    liftBaseChange ℂ Q ρ (complexVolume Q o) * ρ (ι Q v) =
      -(ρ (ι Q v) * liftBaseChange ℂ Q ρ (complexVolume Q o)) := by
  simpa only [liftBaseChange_ι_tmul, one_smul] using
    map_complexVolume_mul_map_ι o hn (liftBaseChange ℂ Q ρ) (1 ⊗ₜ v)

end Algebra

section Module

variable {S : Type*} [AddCommGroup S] [Module ℂ S] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ S)

/-- *Clifford multiplication exchanges the half-spinors*: in even dimension, $`c(v)` maps the
{lean}`μ`-eigenspace of $`\rho_{\mathbb{C}}(\Gamma)` into its $`-\mu`-eigenspace. -/
theorem map_ι_apply_mem_eigenspace_liftBaseChange_complexVolume_neg (hn : Even n) (v : V)
    {μ : ℂ} {ψ : S} (hψ : ψ ∈ (liftBaseChange ℂ Q ρ (complexVolume Q o)).eigenspace μ) :
    ρ (ι Q v) ψ ∈ (liftBaseChange ℂ Q ρ (complexVolume Q o)).eigenspace (-μ) := by
  rw [mem_eigenspace_iff] at hψ ⊢
  rw [← mul_apply_eq_comp, liftBaseChange_complexVolume_mul_map_ι o ρ hn, LinearMap.neg_apply,
    mul_apply_eq_comp, hψ, map_smul, neg_smul]

end Module

end CliffordAlgebra

namespace AlgHom.IsGeometricClifford

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Q : QuadraticForm ℝ V}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ S} (hρ : ρ.IsGeometricClifford)
  [FiniteDimensional ℝ V] {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))
include hρ

/-- *The chirality operator of a geometric action is self-adjoint*: $`\rho_{\mathbb{C}}(\Gamma)` is
symmetric, since $`\Gamma` is fixed by {name}`conjStar`. -/
theorem isSymmetric_liftBaseChange_complexVolume :
    (liftBaseChange ℂ Q ρ (complexVolume Q o)).IsSymmetric := fun s t ↦ by
  rw [hρ.inner_liftBaseChange_apply_left, conjStar_complexVolume]

/-- *The half-spinor spaces of a geometric action are orthogonal*: $`S^+ \perp S^-`. -/
theorem isOrtho_eigenspace_liftBaseChange_complexVolume :
    (liftBaseChange ℂ Q ρ (complexVolume Q o)).eigenspace 1 ⟂
      (liftBaseChange ℂ Q ρ (complexVolume Q o)).eigenspace (-1) :=
  (hρ.isSymmetric_liftBaseChange_complexVolume o).orthogonalFamily_eigenspaces.isOrtho
    (by norm_num)

end AlgHom.IsGeometricClifford
