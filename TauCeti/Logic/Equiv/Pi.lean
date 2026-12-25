/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Logic.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting dependent functions along composite equivalences

{name}`Equiv.piCongrLeft` $`P` $`e`, of type $`(\forall a, P(e(a))) \simeq \forall b, P(b)`,
transports dependent functions along an equivalence $`e : \alpha \simeq \beta` of the index types.
Transporting along $`e_1 : \alpha \simeq \beta` and then along $`e_2 : \beta \simeq \gamma` is
transporting along the composite $`e_2 \circ e_1` ({name}`Equiv.trans`)
({forward}`Equiv.piCongrLeft_trans`), so relabelling the factors of a product along two bijections
in turn is relabelling them along the composite bijection. For non-dependent functions, transporting
along $`e` with {name}`Equiv.arrowCongr`, leaving the codomain fixed, is precomposition with
$`e^{-1}` ({name}`Equiv.symm`) ({forward}`Equiv.arrowCongr_refl_right_apply`).

If {name}`Sum.elim` $`e` $`f : \alpha \oplus \beta \to \gamma` is bijective, a family indexed by
$`\alpha` with values in $`P(e(i))` and a family indexed by $`\beta` with values in $`P(f(j))`
combine into one dependent family on $`\gamma`, {forward}`Function.Bijective.sumElimCases`. Its
value at $`e(i)` is the first family at $`i`, its value at $`f(j)` is the second at $`j`
({forward}`Function.Bijective.sumElimCases_left`, {forward}`Function.Bijective.sumElimCases_right`),
and a family on $`\gamma` is this combination exactly when its values at $`e(i)` and $`f(j)` agree
with the two families
({forward}`Function.Bijective.eq_sumElimCases_iff`). For example, the steps of a refined flag
combine the retained steps and the inserted steps in this way.

## Source

{forward}`Function.Bijective.sumElimCases` is adapted from the merging of retained and inserted
steps in Richard Eager's unpublished Lean formalization of Grassmannians
(its GapShape module).
-/

public section

namespace Equiv

/-- Transporting dependent functions along $`e_1 : \alpha \simeq \beta` and then along
$`e_2 : \beta \simeq \gamma` is transporting them along the composite {lean}`e₁.trans e₂`. -/
theorem piCongrLeft_trans {α β γ : Sort*} (P : γ → Sort*) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (piCongrLeft (fun b ↦ P (e₂ b)) e₁).trans (piCongrLeft P e₂) =
      piCongrLeft P (e₁.trans e₂) :=
  symm_bijective.injective <| Equiv.ext fun _ ↦ funext fun _ ↦ (rfl)

/-- Transporting functions along an equivalence $`e : \alpha \simeq \beta` of their domains, leaving
the codomain fixed, is precomposition with {lean}`e.symm`. -/
theorem arrowCongr_refl_right_apply {α β γ : Sort*} (e : α ≃ β) (f : α → γ) :
    e.arrowCongr (Equiv.refl γ) f = f ∘ e.symm :=
  rfl

end Equiv

namespace Function.Bijective

variable {α β γ : Type*} {e : α → γ} {f : β → γ} (h : Bijective (Sum.elim e f))
  (P : γ → Type*) (L : ∀ i, P (e i)) (R : ∀ j, P (f j))

/-- Combine a family on {lean}`α` and a family on {lean}`β` into a dependent family on {lean}`γ`
along the bijection {lean}`Sum.elim e f`: the value at $`e(i)` is $`L(i)` and the value at $`f(j)`
is $`R(j)`. This is {name}`Equiv.piCongrLeft` along {lean}`Equiv.ofBijective (Sum.elim e f) h`. -/
noncomputable def sumElimCases : ∀ k, P k :=
  -- `Equiv.ofBijective_apply` and `Sum.elim_inl` are `rfl`, so the index `σ (.inl i)` is `e i`
  -- and `σ (.inr j)` is `f j` by definition. This is how `L` and `R` fit the family below.
  let σ := Equiv.ofBijective (Sum.elim e f) h
  Equiv.piCongrLeft P σ ((Equiv.sumPiEquivProdPi (fun x ↦ P (σ x))).symm (L, R))

/-- The combined family takes the value {lean}`L i` at {lean}`e i`. -/
@[simp] theorem sumElimCases_left (i : α) : h.sumElimCases P L R (e i) = L i :=
  -- The index `Equiv.ofBijective (Sum.elim e f) h (.inl i)` of this lemma is `e i` by
  -- `Equiv.ofBijective_apply` and `Sum.elim_inl`, both `rfl`.
  Equiv.piCongrLeft_sumInl P (Equiv.ofBijective _ h) L R i

/-- The combined family takes the value {lean}`R j` at {lean}`f j`. -/
@[simp] theorem sumElimCases_right (j : β) : h.sumElimCases P L R (f j) = R j :=
  -- As in `sumElimCases_left`, the index of this lemma is `f j` by `Sum.elim_inr`.
  Equiv.piCongrLeft_sumInr P (Equiv.ofBijective _ h) L R j

/-- A family on {lean}`γ` is the combination of {lean}`L` and {lean}`R` exactly when it agrees with
{lean}`L` at each $`e(i)` and with {lean}`R` at each $`f(j)`. -/
theorem eq_sumElimCases_iff (F : ∀ k, P k) :
    F = h.sumElimCases P L R ↔ (∀ i, F (e i) = L i) ∧ ∀ j, F (f j) = R j := by
  refine ⟨?_, fun ⟨hL, hR⟩ ↦ funext fun k ↦ ?_⟩
  · rintro rfl
    exact ⟨sumElimCases_left h P L R, sumElimCases_right h P L R⟩
  obtain ⟨i | j, rfl⟩ := h.2 k
  · rw [Sum.elim_inl, hL, sumElimCases_left]
  · rw [Sum.elim_inr, hR, sumElimCases_right]

/-- Combining the values of a family at the points $`e(i)` and $`f(j)` recovers the family. -/
@[simp] theorem sumElimCases_eta (F : ∀ k, P k) :
    h.sumElimCases P (fun i ↦ F (e i)) (fun j ↦ F (f j)) = F :=
  ((eq_sumElimCases_iff h P _ _ F).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm

end Function.Bijective
