/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds of sublevel sets of order embeddings

Let $`f : \beta \hookrightarrow o \alpha` be an order embedding and $`x : \alpha`. If $`x` is the
least upper bound of the values of $`f` below it, then the upper bounds of $`\{y \mid f(y) \le x\}`
are exactly the $`y` with $`x \le f y`, and dually. These are the two polar identities that make
$`\{y \mid f(y) \le x\}` and $`\{y \mid x \le f(y)\}` the two sides of a Dedekind cut of $`\beta`.

In a complete linear order, the hypothesis holds at every $`x` as soon as every half-open interval
$`(a, b]` with $`a < b` contains some $`f(y)`, and dually with $`[a, b)`. In particular it holds
when the values of $`f` are order-dense, every open interval $`(a, b)` with $`a < b` containing some
$`f(y)`.

## Main results

* {forward}`OrderEmbedding.upperBounds_setOfPred_apply_le`:
  $`\operatorname{upperBounds}(\{y \mid f(y) \le x\}) = \{y \mid x \le f(y)\}`.
* {forward}`OrderEmbedding.lowerBounds_setOfPred_le_apply`:
  $`\operatorname{lowerBounds}(\{y \mid x \le f(y)\}) = \{y \mid f(y) \le x\}`.
* {forward}`OrderEmbedding.sSup_image_setOfPred_apply_le`:
  $`\operatorname{sSup}(f(\{y \mid f(y) \le x\})) = x` in a complete linear order when every
  interval $`(a, b]` with $`a < b` contains a value of $`f`, and the dual
  {forward}`OrderEmbedding.sInf_image_setOfPred_le_apply` for intervals $`[a, b)`;
  {forward}`OrderEmbedding.sSup_image_setOfPred_apply_le_of_forall_lt` and
  {forward}`OrderEmbedding.sInf_image_setOfPred_le_apply_of_forall_lt` are the forms for values of
  $`f` that are order-dense, meeting every open interval $`(a, b)` with $`a < b`.

## References

* The polar identities generalise Mathlib's
  {name (scope := "Mathlib.Data.EReal.DedekindCut")}`EReal.upperBounds_setOfPred_ratCast_le` and
  {name (scope := "Mathlib.Data.EReal.DedekindCut")}`EReal.lowerBounds_setOfPred_le_ratCast`
  ({module -checked}`Mathlib.Data.EReal.DedekindCut`, by Eric Paul and Violeta Hernández Palacios),
  the case of the rationals inside the extended reals.
-/

public section

open Set

namespace OrderEmbedding

variable {α β : Type*}

section Preorder

variable [Preorder α] [Preorder β]

/-- If {lean}`x` is the least upper bound of the values of {lean}`f` below it, the upper bounds of
{lean}`{y | f y ≤ x}` are exactly the $`y` with $`x \le f y`. -/
theorem upperBounds_setOfPred_apply_le (f : β ↪o α) {x : α}
    (hx : IsLUB (f '' {y | f y ≤ x}) x) :
    upperBounds {y | f y ≤ x} = {y | x ≤ f y} := by
  ext y
  refine ⟨fun h ↦ hx.2 ?_, fun h z hz ↦ f.le_iff_le.1 (le_trans hz h)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact f.le_iff_le.2 (h hz)

/-- The dual of {name}`OrderEmbedding.upperBounds_setOfPred_apply_le`: if {lean}`x` is the greatest
lower bound of the values of {lean}`f` above it, the lower bounds of {lean}`{y | x ≤ f y}` are
exactly the $`y` with $`f y \le x`. -/
theorem lowerBounds_setOfPred_le_apply (f : β ↪o α) {x : α}
    (hx : IsGLB (f '' {y | x ≤ f y}) x) :
    lowerBounds {y | x ≤ f y} = {y | f y ≤ x} :=
  upperBounds_setOfPred_apply_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual hx

end Preorder

section CompleteLinearOrder

variable [CompleteLinearOrder α] [Preorder β]

/-- If every interval $`(a, b]` of a complete linear order with $`a < b` contains a value of
{lean}`f`, then every {lean}`x` is the supremum of the values of {lean}`f` below it. -/
theorem sSup_image_setOfPred_apply_le (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y ≤ b) (x : α) :
    sSup (f '' {y | f y ≤ x}) = x := by
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · obtain ⟨y, hcy, hyx⟩ := hf c x hc
    exact hcy.trans_le (le_sSup ⟨y, hyx, rfl⟩)

/-- The dual of {name}`OrderEmbedding.sSup_image_setOfPred_apply_le`: if every interval $`[a, b)` of
a complete linear order with $`a < b` contains a value of {lean}`f`, then every {lean}`x` is the
infimum of the values of {lean}`f` above it. -/
theorem sInf_image_setOfPred_le_apply (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a ≤ f y ∧ f y < b) (x : α) :
    sInf (f '' {y | x ≤ f y}) = x :=
  sSup_image_setOfPred_apply_le (α := αᵒᵈ) (β := βᵒᵈ) f.dual
    (fun a b hab ↦ let ⟨y, hby, hya⟩ := hf b a hab; ⟨y, hya, hby⟩) x

/-- If the values of {lean}`f` are order-dense in a complete linear order, every interval $`(a, b)`
with $`a < b` containing some $`f(y)`, then every {lean}`x` is the supremum of the values of
{lean}`f` below it. -/
theorem sSup_image_setOfPred_apply_le_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    sSup (f '' {y | f y ≤ x}) = x :=
  f.sSup_image_setOfPred_apply_le (fun a b hab ↦ (hf a b hab).imp fun _ h ↦ ⟨h.1, h.2.le⟩) x

/-- If the values of {lean}`f` are order-dense in a complete linear order, every interval $`(a, b)`
with $`a < b` containing some $`f(y)`, then every {lean}`x` is the infimum of the values of
{lean}`f` above it. -/
theorem sInf_image_setOfPred_le_apply_of_forall_lt (f : β ↪o α)
    (hf : ∀ a b, a < b → ∃ y, a < f y ∧ f y < b) (x : α) :
    sInf (f '' {y | x ≤ f y}) = x :=
  f.sInf_image_setOfPred_le_apply (fun a b hab ↦ (hf a b hab).imp fun _ h ↦ ⟨h.1.le, h.2⟩) x

end CompleteLinearOrder

end OrderEmbedding
