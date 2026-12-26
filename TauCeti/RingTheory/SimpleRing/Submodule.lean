/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Subspaces of a simple algebra stable under a spanning set

Let $`A` be a simple algebra over a commutative ring $`K` and $`S \subseteq A` a set spanning $`A`
over $`K`. A $`K`-submodule $`N` of $`A` with $`s \cdot a \cdot t \in N` for all $`s, t \in S` and
$`a \in N` is stable under multiplication by all of $`A` on either side, hence a two-sided ideal,
and so is $`\bot` or $`\top`.

For $`A = \operatorname{End}_K(V)` and $`S` the operators by which a group acts on an absolutely
irreducible representation $`V`, this says that a subspace of $`V \otimes V^*` stable under
$`T \mapsto \rho(g_2) \circ T \circ \rho(g_1)` for all $`g_1, g_2 \in G` is $`0` or everything:
$`V \otimes V^*` is irreducible under the action of $`G \times G` by
$`T \mapsto \rho(g_2) \circ T \circ \rho(g_1)^{-1}`.

## Main results

* {forward}`IsSimpleRing.eq_bot_or_eq_top_of_mul_mul_mem`: a submodule of a simple algebra stable
  under two-sided multiplication by a spanning set is $`\bot` or $`\top`.
-/

public section

namespace IsSimpleRing

variable {K A : Type*} [CommRing K] [Ring A] [Module K A] [IsScalarTower K A A]
  [SMulCommClass K A A]
  [IsSimpleRing A]

/-- *Subspaces of a simple algebra stable under a spanning set.* In a simple {lean}`K`-algebra
{lean}`A`, a {lean}`K`-submodule {lean}`N` with $`s \cdot a \cdot t \in N` for all $`a \in N` and
all $`s, t` in a set {lean}`S` spanning {lean}`A` over {lean}`K` is {lean}`(⊥ : Submodule K A)` or
{lean}`(⊤ : Submodule K A)`. -/
theorem eq_bot_or_eq_top_of_mul_mul_mem {S : Set A} (hS : Submodule.span K S = ⊤)
    (N : Submodule K A) (hN : ∀ s ∈ S, ∀ t ∈ S, ∀ a ∈ N, s * a * t ∈ N) : N = ⊥ ∨ N = ⊤ := by
  -- First let the left factor range over the span of `S`, then the right factor.
  have hleft (x : A) : ∀ t ∈ S, ∀ a ∈ N, x * a * t ∈ N := by
    induction (hS ▸ Submodule.mem_top : x ∈ Submodule.span K S) using Submodule.span_induction with
    | mem s hs => exact hN s hs
    | zero => simp
    | add x y _ _ hx hy =>
      intro t ht a ha
      rw [add_mul, add_mul]
      exact N.add_mem (hx t ht a ha) (hy t ht a ha)
    | smul c x _ hx =>
      intro t ht a ha
      rw [smul_mul_assoc, smul_mul_assoc]
      exact N.smul_mem c (hx t ht a ha)
  have hmul (x y : A) {a : A} (ha : a ∈ N) : x * a * y ∈ N := by
    induction (hS ▸ Submodule.mem_top : y ∈ Submodule.span K S) using Submodule.span_induction with
    | mem t ht => exact hleft x t ht a ha
    | zero => simp
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact N.add_mem hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact N.smul_mem c hy
  let I : TwoSidedIdeal A := .mk' N N.zero_mem N.add_mem N.neg_mem
    (fun {x y} hy ↦ by simpa using hmul x 1 hy) (fun {x y} hx ↦ by simpa using hmul 1 y hx)
  have hI (a : A) : a ∈ I ↔ a ∈ N := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a
  rcases IsSimpleOrder.eq_bot_or_eq_top I with h | h
  · refine Or.inl ((Submodule.eq_bot_iff N).mpr fun a ha ↦ ?_)
    rw [← TwoSidedIdeal.mem_bot, ← h, hI]
    exact ha
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun a ↦ ?_)
    rw [← hI, h]
    exact TwoSidedIdeal.mem_top A

end IsSimpleRing
