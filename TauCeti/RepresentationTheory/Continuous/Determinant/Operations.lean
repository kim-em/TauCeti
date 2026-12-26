/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.LinearAlgebra.Determinant.ConstantRank
public import TauCeti.LinearAlgebra.Determinant.Projective.Operations
public import TauCeti.LinearAlgebra.Determinant.Projective.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant characters of restrictions, sums, twists, duals and tensor products

For continuous representations on finite projective modules, the determinant character
{name}`TauCeti.ContinuousRep.det` satisfies:

* $`\det(\operatorname{Res}_{\varphi} \rho) = \det \rho \circ \varphi`
  ({forward (full := TauCeti.ContinuousRep.det_res)}`ContinuousRep.det_res`);
* $`\det (\rho \times \sigma) = \det \rho \cdot \det \sigma`
  ({forward (full := TauCeti.ContinuousRep.det_prod)}`ContinuousRep.det_prod`);
* $`\det (\rho(\chi)) = \det \rho \cdot \chi^d` when $`M` has constant rank $`d`
  ({forward (full := TauCeti.ContinuousRep.det_twist)}`ContinuousRep.det_twist`);
* $`\det (\rho^\vee) = (\det \rho)^{-1}`
  ({forward (full := TauCeti.ContinuousRep.det_dual)}`ContinuousRep.det_dual`);
* $`\det (\rho \otimes \sigma) = (\det \rho)^n \cdot (\det \sigma)^m` when $`M` and $`N` have
  constant ranks $`m` and $`n`
  ({forward (full := TauCeti.ContinuousRep.det_tprod)}`ContinuousRep.det_tprod`).

The determinant of a product uses {name}`LinearMap.projectiveDet_prodMap`, that of a dual
{name}`LinearMap.projectiveDet_dualMap`, that of a twist {name}`LinearMap.projectiveDet_smul`, and
that of a tensor product {name}`LinearMap.projectiveDet_tensorProductMap`.
-/

public section

open Module TensorProduct

namespace TauCeti.ContinuousRep

variable {Γ A M N : Type*} [Group Γ] [TopologicalSpace Γ] [CommRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [Module.Finite A M] [Module.Projective A M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N] [Module.Finite A N] [Module.Projective A N]

/-- *The determinant of a restriction* is the restriction of the determinant. -/
@[simp]
theorem det_res {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ'] (ρ : ContinuousRep Γ A M)
    (φ : Γ' →ₜ* Γ) : (ρ.res φ).det = ρ.det.comp φ.toMonoidHom := by
  ext g
  simp

/-- *The determinant of a direct sum* is the product of the determinants. -/
@[simp]
theorem det_prod (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    (ρ.prod σ).det = ρ.det * σ.det := by
  ext g
  simp [prod_apply_eq_prodMap]

/-- *The determinant of a twist*: on a module of constant rank {lean}`d`, twisting by {lean}`χ`
multiplies the determinant character by $`\chi^d`. -/
theorem det_twist [TopologicalSpace A] [ContinuousSMul A M] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := A) M p = d) (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) :
    (ρ.twist χ).det = ρ.det * (χ : Γ →* Aˣ) ^ d := by
  ext g
  simp [twist_apply_eq_smul, LinearMap.projectiveDet_smul hd, mul_comm]

/-- *The determinant of the contragredient* is the inverse of the determinant character. -/
@[simp]
theorem det_dual [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology A M]
    [ContinuousInv Γ] [TopologicalSpace (Module.Dual A M)] [IsModuleTopology A (Module.Dual A M)]
    (ρ : ContinuousRep Γ A M) : ρ.dual.det = ρ.det⁻¹ := by
  ext g
  simp [dual_apply, ← LinearMap.dualMap_def, ← map_inv]

/-- *The determinant of a tensor product*: for {lean}`M` and {lean}`N` of constant ranks {lean}`m`
and {lean}`n`, $`\det (\rho \otimes \sigma) = (\det \rho)^n \cdot (\det \sigma)^m`. -/
theorem det_tprod [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology A M]
    [IsModuleTopology A N] [TopologicalSpace (M ⊗[A] N)] [IsModuleTopology A (M ⊗[A] N)]
    {m n : ℕ} (hM : ∀ p, rankAtStalk (R := A) M p = m) (hN : ∀ p, rankAtStalk (R := A) N p = n)
    (ρ : ContinuousRep Γ A M) (σ : ContinuousRep Γ A N) :
    (ρ.tprod σ).det = ρ.det ^ n * σ.det ^ m := by
  ext g
  simp [tprod_apply, LinearMap.projectiveDet_tensorProductMap hM hN]

end TauCeti.ContinuousRep
