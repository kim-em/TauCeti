/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FunctionField
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight-zero weak forms as meromorphic functions on $`X_H`

Let $`H` be a finite-index subgroup of $`\operatorname{SL}(2, \mathbb{Z})`. A weak form $`F` of
weight $`0` on $`H` is a holomorphic $`H`-invariant function on $`\mathbb{H}` of at most exponential
growth at every cusp, so it extends to a meromorphic function on the compactified modular curve
$`X_H` ({forward}`TauCeti.IsWeakForm.meromorphicFunction`, by
{name}`Subgroup.meromorphicFunctionOfInvariant`). Its value at the orbit of $`\tau` is $`F \tau`, so
it has no pole on the image of $`\mathbb{H}`.

Conversely, the pullback to $`\mathbb{H}` of a meromorphic function $`\Psi` on $`X_H` without poles
on the image of $`\mathbb{H}` is a weak form of weight $`0` on $`H`
({forward}`TauCeti.isWeakForm_finitePart_ofQuotient_mk`). At the cusp of $`\gamma \cdot \infty`,
read in a cusp datum with scaling $`\gamma^{-1}`, the function $`\tau \mapsto \Psi(\gamma \tau)` is
periodic and its cusp function is meromorphic at $`q = 0`, so it grows at most exponentially as
$`\operatorname{Im} \tau \to \infty`. Extending this weak form to $`X_H` gives back $`\Psi`
({forward}`TauCeti.meromorphicFunction_isWeakForm_finitePart_ofQuotient_mk`).

## Main declarations

* {forward}`TauCeti.IsWeakForm.meromorphicFunction`: a weight-zero weak form on $`H` as a
  meromorphic function on $`X_H`, with value $`F \tau` at the orbit of $`\tau`
  ({forward}`TauCeti.IsWeakForm.meromorphicFunction_ofQuotient_mk`).
* {forward}`TauCeti.isWeakForm_finitePart_ofQuotient_mk`: a function on $`X_H` without poles on the
  image of $`\mathbb{H}` pulls back to a weight-zero weak form on $`H`.
* {forward}`TauCeti.meromorphicFunction_isWeakForm_finitePart_ofQuotient_mk`: extending that weak
  form to $`X_H` gives back the function.
-/

public noncomputable section

open UpperHalfPlane OnePoint
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped MatrixGroups ModularForm

namespace TauCeti

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]

/-- A weight-zero weak form on a finite-index subgroup {lean}`H` of
$`\operatorname{SL}(2, \mathbb{Z})` as a meromorphic function on the compactified modular curve
$`X_H`. It has no pole on the image of $`\mathbb{H}`
({forward}`TauCeti.IsWeakForm.meromorphicFunction_ofQuotient_mk`). -/
def IsWeakForm.meromorphicFunction {F : ℍ → ℂ} (hF : IsWeakForm H 0 F) :
    MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  H.meromorphicFunctionOfInvariant F hF.mdifferentiable
    (fun γ hγ τ ↦ by rw [← congrFun (ModularForm.SL_slash_zero F γ) τ, hF.slash_eq γ hγ])
    (fun γ ↦ by
      obtain ⟨c, hc⟩ := hF.exists_isBigO_exp γ
      exact ⟨c, by rwa [ModularForm.SL_slash_zero] at hc⟩)

/-- The meromorphic function on $`X_H` of a weight-zero weak form {lean}`F` takes the value
{lean}`F τ` at the orbit of {lean}`τ`. -/
@[simp]
theorem IsWeakForm.meromorphicFunction_ofQuotient_mk {F : ℍ → ℂ} (hF : IsWeakForm H 0 F)
    (τ : ℍ) : hF.meromorphicFunction (ofQuotient (Quotient.mk _ τ)) = F τ :=
  Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk _ _ _ _ τ

/-- The finite part of the meromorphic function on $`X_H` of a weight-zero weak form {lean}`F` at
the orbit of {lean}`τ` is {lean}`F τ`. -/
@[simp]
theorem IsWeakForm.finitePart_meromorphicFunction_ofQuotient_mk {F : ℍ → ℂ}
    (hF : IsWeakForm H 0 F) (τ : ℍ) :
    hF.meromorphicFunction.finitePart (ofQuotient (Quotient.mk _ τ)) = F τ :=
  finitePart_of_eq_coe (hF.meromorphicFunction_ofQuotient_mk τ)

/-- *Functions on $`X_H` without poles on $`\mathbb{H}` are weak forms.* The pullback to
$`\mathbb{H}` of a meromorphic function on $`X_H` without poles on the image of $`\mathbb{H}` is a
weak form of weight $`0` on {lean}`H`. -/
theorem isWeakForm_finitePart_ofQuotient_mk
    {Ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient}
    (hΨ : ∀ τ : ℍ, Ψ (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    IsWeakForm H 0 fun τ ↦ Ψ.finitePart (ofQuotient (Quotient.mk _ τ)) where
  mdifferentiable τ := (mdifferentiableAt_finitePart (hΨ τ)).comp τ
    ((mdifferentiable_ofQuotient _).comp τ (Subgroup.mdifferentiable_quotientMk _ τ))
  slash_eq γ hγ := by
    rw [ModularForm.SL_slash_zero]
    funext τ
    rw [← UpperHalfPlane.sl2zToPSL2R_smul]
    exact apply_smul_of_forall_eq (F := Ψ.finitePart) (fun _ ↦ rfl)
      ⟨_, Subgroup.mem_map_of_mem _ hγ⟩ τ
  exists_isBigO_exp γ := by
    obtain ⟨D, -, hσ⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
      (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
    simpa only [ModularForm.SL_slash_zero, hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using
      UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction D.width_pos
        (periodic_finitePart D Ψ) (meromorphicAt_cuspFunction_finitePart D Ψ)

/-- Extending to $`X_H` the weak form pulled back from a meromorphic function {lean}`Ψ` on $`X_H`
without poles on the image of $`\mathbb{H}` gives back {lean}`Ψ`. -/
@[simp]
theorem meromorphicFunction_isWeakForm_finitePart_ofQuotient_mk
    {Ψ : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient}
    (hΨ : ∀ τ : ℍ, Ψ (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    (isWeakForm_finitePart_ofQuotient_mk hΨ).meromorphicFunction = Ψ :=
  meromorphicFunction_ext fun τ ↦
    ((isWeakForm_finitePart_ofQuotient_mk hΨ).meromorphicFunction_ofQuotient_mk τ).trans
      (coe_finitePart (hΨ τ))

end TauCeti
