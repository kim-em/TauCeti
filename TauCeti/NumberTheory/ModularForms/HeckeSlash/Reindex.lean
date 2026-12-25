/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reindexing the slash sum: slashing by any element of a double coset

{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` sums $`f \mid[k] (\delta \tau_v^{-1})` over the
decomposition of $`\Gamma_1 \delta \Gamma_2` into right cosets $`\Gamma_1 a_v`. To show that sum is
unchanged by right multiplication — the statement that turns the sum into an operator, and the proof
of Shimura's Proposition 3.37 — one needs to know that the summand depends only on the _coset_, not
on the representative chosen, once $`f` is slash-invariant.

That is what this file proves. For $`h_1 \in \Gamma_1` and $`h_2 \in \Gamma_2`,

$`f \mid[k] (h_1 \delta h_2^{-1}) = f \mid[k] \operatorname{rightCosetRep}(D, [h_2])`,

so an arbitrary element $`h_1 \delta h_2^{-1}` of the double coset slashes exactly like the chosen
representative of $`h_2`'s class. Every element of $`\Gamma_1 \delta \Gamma_2` has this shape,
$`\Gamma_2` being a group.

## Why slash-invariance of $`f` is needed, and where

Two representatives of the same right coset differ by a factor of $`\Gamma_1` on the *left*.
Slashing is a right action, so that factor does not simply cancel: it survives as
$`f \mid[k] \gamma_1`, and only vanishes because $`f` is invariant under $`\Gamma_1` — which is
exactly the hypothesis hf of {forward}`HeckeRing.GL2.slash_rightCosetRep_of_mem` (the invariance of
$`f` under $`\Gamma_1`) below, used once, in the last step.

Concretely, if $`u` is the chosen representative of {forward_lean}`⟦h₂⟧` then
$`\delta (u^{-1} h_2) \delta^{-1} \in \Gamma_1` ({name}`DoubleCoset.conj_mem_of_mk_eq`, the
conjugation criterion for the stabiliser $`\Gamma_2 \cap \delta^{-1}\Gamma_1\delta` indexing the
quotient), and

$`h_1 \delta h_2^{-1} = (h_1 \cdot (\delta (u^{-1} h_2) \delta^{-1})^{-1}) \cdot (\delta u^{-1})`

exhibits the left factor as an element of $`\Gamma_1` and the right one as
$`\operatorname{rightCosetRep}(D, [h_2])`.

## Main results

* {forward}`HeckeRing.GL2.slash_rightCosetRep_of_mem`: the displayed identity.
* {forward}`HeckeRing.GL2.slash_rightCosetRep_of_mem_right`: its $`h_1 = 1` case, the form the
  invariance proof consumes.

## Provenance

The statement corresponds to the lemma on slashing by a transposed left factor, the transpose
decomposition lemma and the slash lemma for transposed representatives in the AINTLIB
LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean](https://github.com/CBirkbeck/AINTLIB), commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck), lines
154–196. No code is transcribed: those declarations reindex a sum over _left_ cosets and pay for it
with a transpose, which confines them to $`\operatorname{SL}_2(\mathbb{Z})`, whereas the identity
below is Shimura's own right-coset step and holds at an arbitrary triple. AINTLIB's coset-membership
lemma has no counterpart either: this repository already owns exactly that statement as
{name}`DoubleCoset.conj_mem_of_mk_eq`, which is what the proof below calls.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4 _Action of double cosets on automorphic forms_, Proposition 3.37.

Shimura states the result this file supports inside the proof of Proposition 3.37: "Let
$`\alpha \in \Gamma_2`. Then $`\{\Gamma_1 a_v \alpha\}` coincides with $`\{\Gamma_1 a_v\}` as a
whole", from which $`g \mid[\alpha]_k = g` for $`g = f \mid[\Gamma_1 \alpha \Gamma_2]_k`. Knowing
that a given element of the double coset slashes like the chosen representative of its coset is what
makes that comparison of _sets_ into a comparison of _sums_.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix UpperHalfPlane DoubleCoset HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂)

/-- *An arbitrary element $`h_1 \delta h_2^{-1}` of the double coset slashes like the representative
attached to {lean}`h₂`'s class.* For $`h_1 \in \Gamma_1`, $`h_2 \in \Gamma_2` and {lean}`f`
invariant under the weight-{lean}`k` slash action of {lean}`Γ₁`,
$`f \mid[k] (h_1 \delta h_2^{-1}) = f \mid[k] \operatorname{rightCosetRep}(D, [h_2])`, where
$`\delta` is {lean}`D.out`.

{lean}`hh₂` is part of the statement rather than a side condition: the right-hand side slashes by
{lean}`rightCosetRep D ⟦⟨h₂, hh₂⟩⟧`, a class built from {lean}`hh₂`. Membership is a {lean}`Prop`,
so any proof of $`h_2 \in \Gamma_2` names the same class. Note that {lean}`hf` is invariance under
the _rational_ slash action, not one routed through a real subgroup.

This is the per-summand step behind Shimura's Proposition 3.37 (§3.4). The statement that right
multiplication permutes the summands of {name}`heckeSlashSum` without changing the sum is a separate
argument, in {Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance`.
Mathlib's {name}`SlashInvariantForm.quotientFunc_mk` is the single-subgroup analogue, with no double
coset. -/
lemma slash_rightCosetRep_of_mem {h₁ h₂ : GL (Fin 2) ℚ} (hh₁ : h₁ ∈ Γ₁) (hh₂ : h₂ ∈ Γ₂)
    (f : ℍ → ℂ) (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    f ∣[k] (h₁ * (D.out : GL (Fin 2) ℚ) * h₂⁻¹) =
      f ∣[k] rightCosetRep D ⟦⟨h₂, hh₂⟩⟧ := by
  -- Make the chosen representative `u` of `⟦h₂⟧` visible, then name it.
  rw [rightCosetRep_def]
  set u : GL (Fin 2) ℚ :=
    (((⟦⟨h₂, hh₂⟩⟧ : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹).out :
      Γ₂) : GL (Fin 2) ℚ) with hu
  -- `u` and `h₂` have the same class, so `δ (u⁻¹ h₂) δ⁻¹` lies in `Γ₁`.
  have hconj : (D.out : GL (Fin 2) ℚ) * (u⁻¹ * h₂) * (D.out : GL (Fin 2) ℚ)⁻¹ ∈ Γ₁ := by
    rw [hu]
    simpa using conj_mem_of_mk_eq ((D.out : GL (Fin 2) ℚ)⁻¹) (Quotient.out_eq _)
  -- Split off that factor on the left; what is left is the chosen representative.
  have hsplit : h₁ * (D.out : GL (Fin 2) ℚ) * h₂⁻¹ =
      (h₁ * ((D.out : GL (Fin 2) ℚ) * (u⁻¹ * h₂) * (D.out : GL (Fin 2) ℚ)⁻¹)⁻¹) *
        ((D.out : GL (Fin 2) ℚ) * u⁻¹) := by group
  rw [hsplit, SlashAction.slash_mul, hf _ (mul_mem hh₁ (inv_mem hconj))]

/-- The $`h_1 = 1` case of {name}`slash_rightCosetRep_of_mem`: slashing by $`\delta h_2^{-1}` agrees
with slashing by the chosen representative of {lean}`h₂`'s class. This is the form the invariance
proof consumes, where the element being compared already arises as
$`\delta \tau_v^{-1} \gamma = \delta (\gamma^{-1} \tau_v)^{-1}`. -/
lemma slash_rightCosetRep_of_mem_right {h₂ : GL (Fin 2) ℚ} (hh₂ : h₂ ∈ Γ₂) (f : ℍ → ℂ)
    (hf : ∀ γ ∈ Γ₁, f ∣[k] γ = f) :
    f ∣[k] ((D.out : GL (Fin 2) ℚ) * h₂⁻¹) = f ∣[k] rightCosetRep D ⟦⟨h₂, hh₂⟩⟧ := by
  simpa using slash_rightCosetRep_of_mem k D (one_mem Γ₁) hh₂ f hf

end HeckeRing.GL2
