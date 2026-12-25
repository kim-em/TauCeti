/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Order structure of binary products

For the componentwise order on $`\alpha \times \beta`, {forward}`Prod.exists_le_le_iff` says that
two pairs have a common lower bound exactly when their first components do and their second
components do.

For the lexicographic order on {forward_lean}`α ×ₗ β`, {forward}`TauCeti.monotone_toLex_mk_iff` says
that a map $`x \mapsto (f x, u x)` is monotone exactly when $`f` is monotone and $`u` is weakly
increasing on every level set of $`f`. {forward}`Monotone.toLex_mk_comp` applies this to
$`x \mapsto (f(x), g(w(x)))` for monotone $`f` and $`g` and a map $`w` that is weakly increasing on
every level set of $`f`.
-/

public section

/-- Two pairs have a common lower bound exactly when their first components do and their second
components do. -/
theorem Prod.exists_le_le_iff {α β : Type*} [LE α] [LE β] {x y : α × β} :
    (∃ r, r ≤ x ∧ r ≤ y) ↔ (∃ p, p ≤ x.1 ∧ p ≤ y.1) ∧ ∃ q, q ≤ x.2 ∧ q ≤ y.2 :=
  ⟨fun ⟨r, hrx, hry⟩ ↦ ⟨⟨r.1, hrx.1, hry.1⟩, r.2, hrx.2, hry.2⟩,
    fun ⟨⟨p, hpx, hpy⟩, q, hqx, hqy⟩ ↦ ⟨(p, q), ⟨hpx, hqx⟩, ⟨hpy, hqy⟩⟩⟩

/-- A map $`x \mapsto (f x, u x)` into a lexicographic product is monotone exactly when {lean}`f` is
monotone and {lean}`u` is weakly increasing on every level set of {lean}`f`. -/
theorem TauCeti.monotone_toLex_mk_iff {ι α β : Type*} [Preorder ι] [PartialOrder α] [Preorder β]
    {f : ι → α} {u : ι → β} :
    Monotone (fun x ↦ toLex (f x, u x)) ↔
      Monotone f ∧ ∀ ⦃a b⦄, a ≤ b → f a = f b → u a ≤ u b := by
  simp only [Monotone, Prod.Lex.toLex_le_toLex', forall_and]

/-- If {lean}`f` and {lean}`g` are monotone and {lean}`w` is weakly increasing on every level set of
{lean}`f`, then $`x \mapsto (f(x), g(w(x)))` is monotone in the lexicographic order. -/
theorem Monotone.toLex_mk_comp {ι α β γ : Type*} [PartialOrder ι] [PartialOrder α]
    [Preorder β] [Preorder γ] {f : ι → α} {g : β → γ} {w : ι → β} (hf : Monotone f)
    (hg : Monotone g) (hw : ∀ ⦃a b⦄, a < b → f a = f b → w a ≤ w b) :
    Monotone (fun x ↦ toLex (f x, g (w x))) :=
  TauCeti.monotone_toLex_mk_iff.2 ⟨hf, fun _ _ hab heq ↦
    hg (hab.eq_or_lt.elim (fun h ↦ (congrArg w h).le) fun hlt ↦ hw hlt heq)⟩
