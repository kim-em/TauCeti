/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Descend
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Modular functions from invariant functions on the upper half-plane

Let $`H` be a finite-index subgroup of $`\operatorname{SL}(2, \mathbb{Z})`. A holomorphic function
$`f` on the upper half-plane that is invariant under $`H` is a function on the open modular curve
$`H \backslash \mathbb{H}`. It extends to a meromorphic function on the compactified modular curve
$`X_H` as soon as it has at most exponential growth at every cusp. The cusps of $`H` are the orbits
of the points $`\gamma \cdot \infty` for $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`, and at the
cusp of $`\gamma \cdot \infty` the function is read through $`\tau \mapsto f (\gamma \cdot \tau)`,
so the condition is that each $`\tau \mapsto f (\gamma \cdot \tau)` is
$`O(\exp(c \operatorname{Im} \tau))` at $`i\infty` for some real $`c`. Such a bound forces at most a
pole at the cusp, since $`\exp(c \operatorname{Im} \tau)` is a power of $`|q_w|^{-1}` up to a
bounded factor, for $`w` the width of the cusp.

This file packages the extension ({forward}`Subgroup.meromorphicFunctionOfInvariant`), so that a
modular function for $`H` can be produced from its formula on the upper half-plane, its
transformation law under $`H` and its growth at $`i\infty`.

## Main declarations

* {forward}`Subgroup.meromorphicFunctionOfInvariant`: the meromorphic function on $`X_H` defined by
  a holomorphic $`H`-invariant function of exponential growth at every cusp.
* {forward}`Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk`: its value at the orbit of
  $`\tau` is $`f \tau`.
-/

public noncomputable section

open Filter UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace TauCeti

variable {f : ℍ → ℂ}

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

/-- The descent of {lean}`f` to $`X_H` is meromorphic. At the cusp of $`\gamma \cdot \infty` it is
read in a cusp datum with scaling $`\gamma^{-1}`, where it is $`\tau \mapsto f (\gamma \cdot \tau)`.
-/
private theorem _root_.Subgroup.meromorphicAt_descend (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im))
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    RiemannSurface.MeromorphicAt (descend f) x := by
  refine Fuchsian.meromorphicAt_of_forall_isBigO
    (descend_ofQuotient_mk (H.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff.2 hinv))
    (fun τ ↦ meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hf)) (fun C ↦ ?_) x
  obtain ⟨γ, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
  obtain ⟨D, hD, hσ⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum
    (σ := (sl2zToPSL2R γ)⁻¹) (inv_smul_smul _ _)
  obtain ⟨c, hc⟩ := hgrowth γ
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_isBigO_exp_div D.width_pos hc
  refine ⟨D, k, Subtype.ext ?_, .of_forall fun τ ↦ hf _, ?_⟩
  · rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hD]
  · simpa only [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using hk

/-- *A modular function from its values on the upper half-plane.* For a finite-index subgroup
{lean}`H` of $`\operatorname{SL}(2, \mathbb{Z})`, a holomorphic {lean}`H`-invariant function
{lean}`f` on $`\mathbb{H}` such that $`\tau \mapsto f (\gamma \cdot \tau)` is
$`O(\exp(c \operatorname{Im} \tau))` at $`i\infty` for every
$`\gamma \in \operatorname{SL}(2, \mathbb{Z})` and some real $`c` defines a meromorphic function on
the compactified modular curve $`X_H` whose value at the orbit of $`\tau` is $`f \tau`
({forward}`Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk`). -/
def _root_.Subgroup.meromorphicFunctionOfInvariant (f : ℍ → ℂ) (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) :
    MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  MeromorphicFunction.ofMeromorphic (H.meromorphicAt_descend hf hinv hgrowth)

/-- The value of {lean}`H.meromorphicFunctionOfInvariant f` at the orbit of {lean}`τ` is
{lean}`f τ`. -/
@[simp]
theorem _root_.Subgroup.meromorphicFunctionOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    H.meromorphicFunctionOfInvariant f hf hinv hgrowth (ofQuotient (Quotient.mk _ τ)) = f τ := by
  have hinv' := H.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff.2 hinv
  rw [Subgroup.meromorphicFunctionOfInvariant,
    MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
      (continuousAt_descend hinv' (hf τ).continuousAt), descend_ofQuotient_mk hinv']

/-- The finite part of {lean}`H.meromorphicFunctionOfInvariant f` at the orbit of {lean}`τ` is
{lean}`f τ`. -/
@[simp]
theorem _root_.Subgroup.finitePart_meromorphicFunctionOfInvariant_ofQuotient_mk (hf : MDiff f)
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ c : ℝ,
      (fun τ : ℍ ↦ f (γ • τ)) =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) (τ : ℍ) :
    (H.meromorphicFunctionOfInvariant f hf hinv hgrowth).finitePart
      (ofQuotient (Quotient.mk _ τ)) = f τ :=
  MeromorphicFunction.finitePart_of_eq_coe
    (H.meromorphicFunctionOfInvariant_ofQuotient_mk hf hinv hgrowth τ)

end TauCeti
