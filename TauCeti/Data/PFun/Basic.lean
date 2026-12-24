/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PFun
import scripts.DocRoles

set_option doc.verso true

/-!
# Binding a defined value into a partial function

A partial function $`f` of type {forward_lean}`α →. β` is a function {forward_lean}`α → Part β`, but
{forward_lean}`α →. β` is a definition that {tactic}`simp` does not unfold, so
{name}`Part.bind_some` does not rewrite {forward_lean}`Part.some a >>= f`. This file states that
rewrite for partial functions. It computes compositions of partial functions with defined inputs,
such as evaluations of programs relative to an oracle, and provides range lemmas for
domain-restricted identity maps.

## Main results

* {forward}`PFun.some_bind`: {forward_lean}`Part.some a >>= f = f a` for a partial function $`f`.
* {forward}`PFun.ran_res`: the range of {forward_lean}`PFun.res h S` is $`h '' S`.
* {forward}`PFun.res_le_some`: a total function extends its restriction to any set.
* {forward}`PFun.ran_comp`: the range of {forward_lean}`(g : β →. γ).comp (f : α →. β)` is
  {forward_lean}`(g : β →. γ).image (f : α →. β).ran`.
* {forward}`PFun.ran_map_const`: the range of
  {forward_lean}`fun x => ((f : α →. β) x).map fun _ => x` is {forward_lean}`(f : α →. β).Dom`.
-/

public section

universe u v w

namespace PFun

/-- Binding a defined value {lean}`a` into a partial function {lean}`f` applies {lean}`f` to
{lean}`a`. -/
@[simp]
theorem some_bind {α β : Type u} (f : α →. β) (a : α) : Part.some a >>= f = f a :=
  Part.bind_some a f

/-- The range of a total function restricted to a set {lean}`S` is $`h '' S`. -/
@[simp]
theorem ran_res {α : Type u} {β : Type v} (h : α → β) (S : Set α) :
    (PFun.res h S).ran = h '' S := by
  ext y
  simp [ran, mem_res]

/-- A total function extends its restriction to any set: every value of {lean}`PFun.res h S a` is
{lean}`h a`. -/
theorem res_le_some {α : Type u} {β : Type v} (h : α → β) (S : Set α) (a : α) :
    res h S a ≤ Part.some (h a) :=
  fun _ hb => Part.mem_some_iff.2 ((mem_res _ _ _ _).1 hb).2.symm

/-- The range of a partial-function composition {lean}`g.comp f` is the image of {lean}`f.ran` under
{lean}`g`. -/
@[simp]
theorem ran_comp {α : Type u} {β : Type v} {γ : Type w} (g : β →. γ) (f : α →. β) :
    (g.comp f).ran = g.image f.ran := by
  ext z
  simp only [ran, Set.mem_ofPred_eq, comp_apply, mem_image]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.1 hx
    exact ⟨y, ⟨x, hy⟩, hz⟩
  · rintro ⟨y, ⟨x, hy⟩, hz⟩
    exact ⟨x, Part.mem_bind_iff.2 ⟨y, hy, hz⟩⟩

/-- Restricting the identity to the domain of {lean}`f` has range equal to {lean}`f.Dom`. -/
@[simp]
theorem ran_map_const {α : Type u} {β : Type v} (f : α →. β) :
    PFun.ran (fun x => (f x).map fun _ => x) = f.Dom := by
  have hres : (fun x => (f x).map fun _ => x) = PFun.res id f.Dom := by
    ext x y
    simp [mem_res, Part.mem_map_iff, mem_dom]
  rw [hres, ran_res, Set.image_id]

end PFun
