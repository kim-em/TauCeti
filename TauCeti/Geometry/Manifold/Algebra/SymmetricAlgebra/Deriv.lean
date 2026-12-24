/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.SymmetricAlgebra
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Geometry.Manifold.Algebra.SymmetricAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fréchet and directional derivatives of smooth symmetric-algebra evaluations

Combining {name}`SymmetricAlgebra.contMDiffEval_apply` with the manifold-free derivative formulas in
{module}`TauCeti.Analysis.Calculus.SymmetricAlgebra` identifies the Fréchet derivative of
$`\operatorname{contMDiffEval}(\mathbb{k}, E, n, p)` at $`\xi` in
{forward_lean (ns := SymmetricAlgebra)}`StrongDual 𝕜 E` with evaluation at the gradient vector
$`\operatorname{gradient}(\xi.\mathrm{toLinearMap}, p)`, and its directional derivative along
$`t \mapsto \xi + t \cdot \eta` at $`t = 0` with
$`\eta(\operatorname{gradient}(\xi.\mathrm{toLinearMap}, p))`.

When $`\mathbb{k}` is complete and $`E` is finite-dimensional, transporting
$`\operatorname{fderiv}_{\mathbb{k}}(\operatorname{contMDiffEval}(\mathbb{k}, E, n, p))(\xi)` back
to $`E` via finite-dimensional continuous biduality ({name}`TauCeti.inclusionInDoubleDualEquiv`)
recovers $`\operatorname{gradient}(\xi.\mathrm{toLinearMap}, p)`.

## Main results

* {forward}`SymmetricAlgebra.hasFDerivAt_contMDiffEval`,
  {forward}`SymmetricAlgebra.fderiv_contMDiffEval`,
  {forward}`SymmetricAlgebra.fderiv_contMDiffEval_apply`,
  {forward}`SymmetricAlgebra.hasDerivAt_contMDiffEval_add_smul_zero`: Fréchet and directional
  derivatives of smooth polynomial evaluation on $`\operatorname{StrongDual}(\mathbb{k}, E)`,
  identified via {name}`ContinuousLinearMap.apply` with {name}`SymmetricAlgebra.gradient`.
* {forward}`SymmetricAlgebra.inclusionInDoubleDualEquiv_symm_fderiv_contMDiffEval`: transporting the
  Fréchet derivative back to $`E` through continuous biduality yields
  {name}`SymmetricAlgebra.gradient`.

## References

* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Springer
  (1999), §10.1 (smooth polynomial functions and functional derivatives on the dual of a Lie
  algebra).
-/

public section

open scoped ContDiff Manifold

namespace SymmetricAlgebra

section FDeriv

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- *Fréchet derivative of {name}`SymmetricAlgebra.contMDiffEval`.* -/
theorem hasFDerivAt_contMDiffEval (n : ℕ∞ω) (p : SymmetricAlgebra 𝕜 E)
    (ξ : StrongDual 𝕜 E) :
    HasFDerivAt (⇑(contMDiffEval 𝕜 E n p))
      (ContinuousLinearMap.apply 𝕜 𝕜 (gradient ξ.toLinearMap p)) ξ := by
  rw [coe_contMDiffEval]
  exact hasFDerivAt_lift p ξ

/-- The Fréchet derivative of {lean}`SymmetricAlgebra.contMDiffEval 𝕜 E n p` at {lean}`ξ` is
{lean}`ContinuousLinearMap.apply 𝕜 𝕜 (gradient ξ.toLinearMap p)`. -/
theorem fderiv_contMDiffEval (n : ℕ∞ω) (p : SymmetricAlgebra 𝕜 E)
    (ξ : StrongDual 𝕜 E) :
    fderiv 𝕜 (⇑(contMDiffEval 𝕜 E n p)) ξ =
      ContinuousLinearMap.apply 𝕜 𝕜 (gradient ξ.toLinearMap p) :=
  (hasFDerivAt_contMDiffEval n p ξ).fderiv

/-- Applying the Fréchet derivative of {lean}`SymmetricAlgebra.contMDiffEval 𝕜 E n p` at {lean}`ξ`
to {lean}`η` gives {lean}`η (gradient ξ.toLinearMap p)`. -/
theorem fderiv_contMDiffEval_apply (n : ℕ∞ω) (p : SymmetricAlgebra 𝕜 E)
    (ξ η : StrongDual 𝕜 E) :
    fderiv 𝕜 (⇑(contMDiffEval 𝕜 E n p)) ξ η =
      η (gradient ξ.toLinearMap p) := by
  rw [fderiv_contMDiffEval, ContinuousLinearMap.apply_apply]

/-- At $`t = 0`, the directional derivative of
{lean}`fun t : 𝕜 ↦ SymmetricAlgebra.contMDiffEval 𝕜 E n p (ξ + t • η)` is
{lean}`η (gradient ξ.toLinearMap p)`. -/
theorem hasDerivAt_contMDiffEval_add_smul_zero (n : ℕ∞ω)
    (p : SymmetricAlgebra 𝕜 E) (ξ η : StrongDual 𝕜 E) :
    HasDerivAt (fun t : 𝕜 ↦ contMDiffEval 𝕜 E n p (ξ + t • η))
      (η (gradient ξ.toLinearMap p)) 0 := by
  simpa [contMDiffEval_apply, ContinuousLinearMap.toLinearMap_add,
    FunLike.coe_smul] using hasDerivAt_lift_add_smul_zero p ξ.toLinearMap η.toLinearMap

/-- Transporting the Fréchet derivative of {lean}`SymmetricAlgebra.contMDiffEval 𝕜 E n p` at
{lean}`ξ` back to {lean}`E` through finite-dimensional continuous biduality recovers
{lean}`gradient ξ.toLinearMap p`. -/
theorem inclusionInDoubleDualEquiv_symm_fderiv_contMDiffEval
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
    (n : ℕ∞ω) (p : SymmetricAlgebra 𝕜 E) (ξ : StrongDual 𝕜 E) :
    (TauCeti.inclusionInDoubleDualEquiv 𝕜 E).symm
      (fderiv 𝕜 (⇑(contMDiffEval 𝕜 E n p)) ξ) =
      gradient ξ.toLinearMap p := by
  rw [fderiv_contMDiffEval]
  have h : ContinuousLinearMap.apply 𝕜 𝕜 (gradient ξ.toLinearMap p) =
      TauCeti.inclusionInDoubleDualEquiv 𝕜 E (gradient ξ.toLinearMap p) := by
    ext η
    simp [TauCeti.inclusionInDoubleDualEquiv_apply]
  rw [h, ContinuousLinearEquiv.symm_apply_apply]

end FDeriv

end SymmetricAlgebra
