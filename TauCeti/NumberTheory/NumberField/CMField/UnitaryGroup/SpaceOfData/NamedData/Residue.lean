/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
import scripts.DocRoles

set_option doc.verso true

/-!
# The datum named by a function of residues

Let $`S` be a set of finite places disjoint from its conjugate and $`N` a nonzero ideal of
$`\mathcal{O}_E`. A function $`\Psi` of residues modulo $`N \hat{\mathcal{O}}` on $`n` coordinates
lifts to a function $`\operatorname{lift}(\Psi)` on $`\mathbb{A}_f^n`
({name}`TauCeti.integralBoxResidueLift`), which is Schwartz–Bruhat above $`S`. Hence
$`\operatorname{lift}(\Psi)` names an operator on the space of data. Since the lift is linear, so is
$`\Psi \mapsto \operatorname{lift}(\Psi)` as a map into the Schwartz–Bruhat combinations that name
operators.

## Main definitions

* {forward}`TauCeti.WeilData.integralBoxResidueLiftRange`: the complex linear map
  $`\Psi \mapsto \operatorname{lift}(\Psi)` into the range of
  {name}`TauCeti.WeilData.schrodingerCombination`.

## Main results

* {forward}`TauCeti.WeilData.integralBoxResidueLift_mem_range_schrodingerCombination`: the lift of
  any function of residues modulo $`N \hat{\mathcal{O}}` names a datum.
* {forward}`TauCeti.WeilData.coe_integralBoxResidueLiftRange`: the value of
  {forward}`TauCeti.WeilData.integralBoxResidueLiftRange` at $`\Psi` is
  $`\operatorname{lift}(\Psi)`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] {S : Set (HeightOneSpectrum (𝓞 E))}

/-- The lift of a function {lean}`Ψ` of residues modulo $`N \hat{\mathcal{O}}` always names a datum:
it is Schwartz–Bruhat above {lean}`S`. -/
theorem integralBoxResidueLift_mem_range_schrodingerCombination
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) (Ψ : (n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ) :
    integralBoxResidueLift S N Ψ ∈ LinearMap.range (W.schrodingerCombination S) :=
  W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBoxResidueLift S hN Ψ)

/-- The lift $`\Psi \mapsto \operatorname{lift}(\Psi)` of functions of residues modulo
$`N \hat{\mathcal{O}}`, for {lean}`S` disjoint from its conjugate and $`N \ne 0`, as a complex
linear map into the range of {lean}`W.schrodingerCombination (n := n) S`, where
$`\operatorname{lift}(\Psi)` lies by
{name}`integralBoxResidueLift_mem_range_schrodingerCombination`. -/
def integralBoxResidueLiftRange (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) :
    ((n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ) →ₗ[ℂ]
      LinearMap.range (W.schrodingerCombination (n := n) S) where
  toFun Ψ := ⟨_, W.integralBoxResidueLift_mem_range_schrodingerCombination hc hN Ψ⟩
  map_add' Ψ Ψ' := Subtype.ext (integralBoxResidueLift_add _ _ Ψ Ψ')
  map_smul' c Ψ := Subtype.ext (integralBoxResidueLift_smul _ _ c Ψ)

/-- The value of {name}`integralBoxResidueLiftRange` at {lean}`Ψ` is the lift of {lean}`Ψ`. -/
@[simp]
theorem coe_integralBoxResidueLiftRange
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) {N : Ideal (𝓞 E)}
    (hN : N ≠ ⊥) (Ψ : (n → integralAdeles (𝓞 E) E ⧸ completedIdeal E N) → ℂ) :
    (W.integralBoxResidueLiftRange hc hN Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ) =
      integralBoxResidueLift S N Ψ :=
  (rfl)

end TauCeti.WeilData
