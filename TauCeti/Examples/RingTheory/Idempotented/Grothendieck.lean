/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.Data.Finsupp.Pointwise
public import TauCeti.RingTheory.Idempotented.Grothendieck

set_option doc.verso true

/-!
# Checks for the Grothendieck property of nondegenerate modules

* For $`H = \bigoplus_{n \in \mathbb{N}} \mathbb{Q}` = {lean}`ℕ →₀ ℚ` with the componentwise
  product, which has no identity element, $`\operatorname{NondegMod}(\mathbb{Q}, H)` is Grothendieck
  abelian, so it has enough injectives (Mathlib's
  {name (full := CategoryTheory.IsGrothendieckAbelian.enoughInjectives)}`IsGrothendieckAbelian.enoughInjectives`).
* For a unital $`H = A`, the separator $`H \cdot (A \oplus A)` is nonzero when $`A` is: it contains
  the image of $`1 \in H`.
-/

public section

open CategoryTheory TauCeti

/-- Nondegenerate modules over `⊕_n ℚ` form a Grothendieck abelian category. -/
example : IsGrothendieckAbelian.{0} (NondegMod.{0} ℚ (ℕ →₀ ℚ)) := inferInstance

/-- Nondegenerate modules over `⊕_n ℚ` have enough injectives. -/
example : EnoughInjectives (NondegMod.{0} ℚ (ℕ →₀ ℚ)) := inferInstance

/-- For `H = ℚ`, the separator `H • (ℚ ⊕ ℚ)` is not the zero module: it contains `1 • 1`. -/
example : Nontrivial (NondegMod.nondegeneratePartRegular.{0} ℚ ℚ).obj := by
  rw [NondegMod.nondegeneratePartRegular_obj]
  refine ⟨⟨⟨((1 : ℚ) : Unitization ℚ ℚ) • equivShrink _ 1, inr_smul_mem_nondegeneratePart _ _⟩,
    0, fun h ↦ ?_⟩⟩
  have h' : ((1 : ℚ) : Unitization ℚ ℚ) • equivShrink _ 1 = (0 : Shrink.{0} (Unitization ℚ ℚ)) :=
    congrArg Subtype.val h
  have := congrArg (fun x ↦ (Shrink.linearEquiv (Unitization ℚ ℚ) (Unitization ℚ ℚ) x).snd) h'
  simp at this
