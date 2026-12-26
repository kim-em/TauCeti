/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints and Hermitian dilations of equivariant operators

Let a group $`G` act on Hilbert spaces $`E` and $`F` by unitary representations $`\pi` and $`\rho`,
and let $`T`, a partial $`\Bbbk`-linear map from $`E` to $`F`, be a densely defined operator
commuting with the actions ({name}`LinearPMap.IsEquivariant`). Since the adjoint of each $`\pi g` is
$`\pi g^{-1}`, the adjoint $`T^\dagger` commutes with the actions as well
({forward}`LinearPMap.IsEquivariant.adjoint`), and hence so does the Hermitian dilation
$`D_T = \begin{pmatrix} 0 & T^\dagger \\ T & 0 \end{pmatrix}` ({name}`LinearPMap.hermitianDilation`)
for the direct sum $`\pi \oplus \rho` on $`E \oplus F`
({forward}`LinearPMap.IsEquivariant.hermitianDilation`).

For an equivariant elliptic operator $`P` between bundles over a compact manifold, realized in
$`L^2` with its Sobolev domain, this makes the self-adjoint operator $`[[0, P^*], [P, 0]]`
equivariant: it is the operator $`D_P` from which the graded product
$`D_P \otimes 1 + \Gamma \otimes D_Q` of two equivariant elliptic operators is built.

## Main results

* {forward}`LinearPMap.IsEquivariant.adjoint`: the adjoint of an equivariant operator between
  unitary representations is equivariant.
* {forward}`LinearPMap.IsEquivariant.hermitianDilation`: so is its Hermitian dilation.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F} {T : E →ₗ.[𝕜] F}

/-- *The adjoint of an equivariant operator is equivariant.* If a densely defined operator {lean}`T`
commutes with unitary representations {lean}`π` and {lean}`ρ` of a group, then its adjoint
{lean}`T†` commutes with {lean}`ρ` and {lean}`π`: the adjoint of {lean}`π g` is {lean}`π g⁻¹`. -/
theorem IsEquivariant.adjoint (hT : T.IsEquivariant π ρ) (hd : Dense (T.domain : Set E))
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) : T†.IsEquivariant ρ π := by
  refine isEquivariant_iff.2 fun g y x hyx ↦ ?_
  rw [mem_graph_adjoint_iff hd] at hyx ⊢
  intro z
  calc ⟪π g x, (z : E)⟫_𝕜 = ⟪x, π g⁻¹ z⟫_𝕜 := hπ.inner_map_left g x z
    _ = ⟪y, T ⟨π g⁻¹ z, hT.apply_mem_domain g⁻¹ z⟩⟫_𝕜 := hyx ⟨_, hT.apply_mem_domain g⁻¹ z⟩
    _ = ⟪y, ρ g⁻¹ (T z)⟫_𝕜 := by rw [hT.map_apply]
    _ = ⟪ρ g y, T z⟫_𝕜 := (hρ.inner_map_left g y (T z)).symm

/-- *The Hermitian dilation of an equivariant operator is equivariant.* If a densely defined
operator {lean}`T` commutes with unitary representations {lean}`π` and {lean}`ρ` of a group, then
its Hermitian dilation $`D_T = \begin{pmatrix} 0 & T^\dagger \\ T & 0 \end{pmatrix}` commutes with
the direct sum $`\pi \oplus \rho` on $`E \oplus F`. -/
theorem IsEquivariant.hermitianDilation (hT : T.IsEquivariant π ρ) (hd : Dense (T.domain : Set E))
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    T.hermitianDilation.IsEquivariant (π.withLpProd 2 ρ) (π.withLpProd 2 ρ) := by
  refine isEquivariant_iff.2 fun g u v huv ↦ ?_
  rw [mem_graph_hermitianDilation_iff] at huv ⊢
  simp only [ContRepresentation.withLpProd_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨isEquivariant_iff.1 hT g _ _ huv.1, isEquivariant_iff.1 (hT.adjoint hd hπ hρ) g _ _ huv.2⟩

end LinearPMap
