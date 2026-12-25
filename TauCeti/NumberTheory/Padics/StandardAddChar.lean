/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocalAddChar
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.AdicCompletion
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard additive character of $`\mathbb{Q}_p`

The standard character $`\psi_p` of $`\mathbb{Q}_p` is the standard character
{forward_lean}`TauCeti.GlobalNumberFields.adicCompletionAddChar ℚ v` of the completion of
$`\mathbb{Q}` at the place $`v` of $`p`, transported to $`\mathbb{Q}_p` along Mathlib's
{name}`Padic.adicCompletionEquiv`. It follows Tate's sign convention: on a rational number
$`a / p^k` it is $`\exp(2\pi i a / p^k)`, so $`\psi_p (x)` is $`\exp(2\pi i \{x\})` for the class
$`\{x\}` of $`x` in $`\mathbb{Q}_p/\mathbb{Z}_p`. The opposite convention $`\exp(-2\pi i \{x\})` is
the inverse of {forward}`TauCeti.padicAddChar` at $`p`.

## Main definitions

* {forward}`TauCeti.padicAddChar` at $`p`: the standard additive character of $`\mathbb{Q}_p`.

## Main results

* {forward}`TauCeti.isLocallyConstant_padicAddChar`, {forward}`TauCeti.continuous_padicAddChar`,
  {forward}`TauCeti.padicAddChar_ne_one`: $`\psi_p` is locally constant, continuous and nontrivial.
* {forward}`TauCeti.padicAddChar_apply_of_norm_le_one`: $`\psi_p` is trivial on $`\mathbb{Z}_p`.
* {forward}`TauCeti.forall_padicAddChar_mul_eq_one_iff`: the annihilator of $`\mathbb{Z}_p` under
  $`(x, y) \mapsto \psi_p(x y)` is $`\mathbb{Z}_p`.
* {forward}`TauCeti.padicAddChar_intCast_div_pow`: $`\psi_p(a / p^k) = \exp(2\pi i a / p^k)`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Rat.HeightOneSpectrum
open TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- *The standard additive character $`\psi_p` of $`\mathbb{Q}_p`*: the standard character of the
completion of $`\mathbb{Q}` at the place of {lean}`p`, transported to $`\mathbb{Q}_p`. Its value at
$`a / p^k` is $`\exp(2\pi i a / p^k)` ({forward}`padicAddChar_intCast_div_pow`). -/
def padicAddChar : AddChar ℚ_[p] Circle :=
  (adicCompletionAddChar ℚ (primesEquiv.symm ⟨p, Fact.out⟩)).compAddMonoidHom
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ : ℚ_[p] →+ _)

/-- $`\psi_p` is the standard character of the completion of $`\mathbb{Q}` at {lean}`p`, through the
transport. -/
theorem padicAddChar_apply (x : ℚ_[p]) :
    padicAddChar p x = adicCompletionAddChar ℚ (primesEquiv.symm ⟨p, Fact.out⟩)
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x) :=
  (rfl)

variable {p}

/-- $`\psi_p` is trivial on $`\mathbb{Z}_p`. -/
theorem padicAddChar_apply_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : padicAddChar p x = 1 := by
  rw [padicAddChar_apply]
  exact adicCompletionAddChar_apply_of_mem
    (Padic.adicCompletionEquiv_mem_adicCompletionIntegers_iff.mpr hx)

/-- $`\psi_p` is locally constant, being trivial on the open subgroup $`\mathbb{Z}_p`. -/
theorem isLocallyConstant_padicAddChar : IsLocallyConstant (padicAddChar p) :=
  isLocallyConstant_adicCompletionAddChar.comp_continuous
    (map_continuous (Padic.adicCompletionEquiv (𝓞 ℚ) _))

/-- $`\psi_p` is continuous. -/
theorem continuous_padicAddChar : Continuous (padicAddChar p) :=
  isLocallyConstant_padicAddChar.continuous

/-- *The annihilator of $`\mathbb{Z}_p` is $`\mathbb{Z}_p`.* For $`y \in \mathbb{Q}_p`,
$`\psi_p(x y) = 1` for every $`x \in \mathbb{Z}_p` exactly when $`y \in \mathbb{Z}_p`, because the
different of $`\mathbb{Q}` is trivial. -/
theorem forall_padicAddChar_mul_eq_one_iff (y : ℚ_[p]) :
    (∀ x : ℚ_[p], ‖x‖ ≤ 1 → padicAddChar p (x * y) = 1) ↔ ‖y‖ ≤ 1 := by
  set e := Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩
  have hd : differentIdeal ℤ (𝓞 ℚ) = ⊤ :=
    differentIdeal_ringOfIntegers_rat_eq_int.symm.trans differentIdeal_self
  have hc : FractionalIdeal.count ℚ (primesEquiv.symm ⟨p, Fact.out⟩)
      (differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 0 := by
    rw [hd, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  have key := forall_adicCompletionAddChar_mul_eq_one_iff (e y)
  rw [hc, WithZero.exp_zero, ← HeightOneSpectrum.mem_adicCompletionIntegers,
    Padic.adicCompletionEquiv_mem_adicCompletionIntegers_iff] at key
  rw [← key]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x
    have := h x (Padic.adicCompletionEquiv_mem_adicCompletionIntegers_iff.mp hx)
    rwa [padicAddChar_apply, map_mul] at this
  · rw [padicAddChar_apply, map_mul]
    exact h _ (Padic.adicCompletionEquiv_mem_adicCompletionIntegers_iff.mpr hx)

/-- $`\psi_p` is nontrivial: it is not trivial on $`p^{-1} \mathbb{Z}_p`. -/
theorem padicAddChar_ne_one : padicAddChar p ≠ 1 := fun h ↦ by
  have := (forall_padicAddChar_mul_eq_one_iff (p := p) (p : ℚ_[p])⁻¹).mp fun _ _ ↦ by
    rw [h, _root_.one_apply]
  simp only [norm_inv, Padic.norm_p, inv_inv, Nat.cast_le_one] at this
  exact (Fact.out : p.Prime).one_lt.not_ge this

/-- *$`\psi_p(a / p^k) = \exp(2\pi i a / p^k)`* for $`a \in \mathbb{Z}`: the rational number
$`a / p^k` is integral at every other prime
({name}`Rat.HeightOneSpectrum.valuation_intCast_div_pow_le_one`), so the standard character of the
finite adeles takes the value $`\exp(2\pi i a / p^k)` on it. -/
theorem padicAddChar_intCast_div_pow (a : ℤ) (k : ℕ) :
    padicAddChar p (a / p ^ k) = Real.fourierChar (a / p ^ k : ℝ) := by
  set q : ℚ := a / p ^ k
  have hq : (a / p ^ k : ℚ_[p]) = algebraMap ℚ ℚ_[p] q := by simp [q]
  rw [hq, padicAddChar_apply, AlgHomClass.commutes, adicCompletionAddChar_apply,
    finiteAdeleAddChar_apply_of_sub_mem (x := q)]
  · simp [numberFieldTraceChar_apply, q]
  refine mem_integralAdeles.mpr fun w ↦ ?_
  rw [FiniteAdeleRing.sub_apply]
  by_cases hw : w = primesEquiv.symm ⟨p, Fact.out⟩
  · rw [hw, single_apply_self]
    rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.algebraMap_adicCompletion,
      Function.comp_apply, Algebra.algebraMap_self_apply, sub_self]
    exact zero_mem _
  · rw [single_apply_of_ne hw, zero_sub, neg_mem_iff, FiniteAdeleRing.algebraMap_apply,
      HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact valuation_intCast_div_pow_le_one a k hw

end TauCeti
