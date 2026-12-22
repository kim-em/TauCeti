/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion as the kernel of multiplication on $`M \otimes R`

For an element $`r` of a commutative semiring $`R` and an $`R`-module $`M`, the right unitor
$`M \otimes_{R} R \simeq M` carries multiplication by $`r` on the right factor to multiplication by
$`r` on $`M`. So the kernel of $`\mathrm{id}_M \otimes (r \cdot -)` on $`M \otimes_{R} R` (the
{name}`LinearMap.lTensor` of {name}`LinearMap.lsmul`) is the $`r`-torsion $`M[r]`
({forward}`TauCeti.kerLTensorLsmulEquiv`). This identifies the cycles of the complex
$`M \otimes R \to M \otimes R`, which computes $`\operatorname{Tor}_1^R(M, R / (r))` when $`r` is
regular on $`R`.
-/

public section

open Submodule TensorProduct

namespace TauCeti

variable {R : Type*} [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M] (r : R)

/-- The right unitor $`M \otimes_{R} R \simeq M` intertwines
{lean}`(LinearMap.lsmul R R r).lTensor M` with multiplication by {lean}`r` on {lean}`M`. -/
theorem lTensor_lsmul_comp_rid_symm :
    (LinearMap.lsmul R R r).lTensor M ∘ₗ (TensorProduct.rid R M).symm.toLinearMap =
      (TensorProduct.rid R M).symm.toLinearMap ∘ₗ LinearMap.lsmul R M r :=
  LinearMap.ext fun x => by simpa using tmul_smul (R := R) r x (1 : R)

/-- The kernel of $`x \otimes s \mapsto x \otimes r s` on $`M \otimes_{R} R` is the
{lean}`r`-torsion $`M[r]` of {lean}`M`, through the right unitor $`M \otimes_{R} R \simeq M`. -/
noncomputable def kerLTensorLsmulEquiv :
    LinearMap.ker ((LinearMap.lsmul R R r).lTensor M) ≃ₗ[R] torsionBy R M r :=
  (TensorProduct.rid R M).ofSubmodules _ _ <| by
    rw [map_equiv_eq_comap_symm, ← LinearMap.ker_comp, lTensor_lsmul_comp_rid_symm,
      LinearEquiv.ker_comp, torsionBy_eq_ker_lsmul]

@[simp]
theorem coe_kerLTensorLsmulEquiv_apply (x : LinearMap.ker ((LinearMap.lsmul R R r).lTensor M)) :
    (kerLTensorLsmulEquiv M r x : M) = TensorProduct.rid R M x :=
  LinearEquiv.ofSubmodules_apply _ _ x

@[simp]
theorem coe_kerLTensorLsmulEquiv_symm_apply (x : torsionBy R M r) :
    ((kerLTensorLsmulEquiv M r).symm x : M ⊗[R] R) = (x : M) ⊗ₜ 1 :=
  (LinearEquiv.ofSubmodules_symm_apply _ _ x).trans (TensorProduct.rid_symm_apply _)

end TauCeti
