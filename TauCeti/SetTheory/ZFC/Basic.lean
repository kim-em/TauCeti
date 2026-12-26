/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements of ZFC sets

Membership facts about ZFC sets that complement Mathlib's {name}`ZFSet.coe_pair`,
{name}`ZFSet.IsTransitive.mem_trans` and {name}`PSet.func_mem`.

## Main declarations

* {forward}`ZFSet.singleton_mem_pair`, {forward}`ZFSet.pair_mem_pair`: the singleton
  {forward_lean}`({x} : ZFSet)` and the unordered pair {forward_lean}`({x, y} : ZFSet)` are elements
  of the Kuratowski pair {forward_lean}`ZFSet.pair x y`.
* {forward}`ZFSet.IsTransitive.mem_of_pair_mem_left`,
  {forward}`ZFSet.IsTransitive.mem_of_pair_mem_right`: the entries of an ordered pair belonging to a
  transitive set belong to it.
* {forward}`ZFSet.mk_func_out_mem`: each child of the chosen representative
  {forward_lean}`(x : ZFSet).out` of a ZFC set $`x` represents an element of $`x`.
* {forward}`ZFSet.finite_coe_prod`: the set of ordered pairs of elements of two finite sets is
  finite.
-/

public section

universe u

namespace ZFSet

/-- The singleton of the first entry of an ordered pair is an element of the pair. -/
theorem singleton_mem_pair (x y : ZFSet.{u}) : ({x} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inl rfl

/-- The unordered pair of the two entries of an ordered pair is an element of the pair. -/
theorem pair_mem_pair (x y : ZFSet.{u}) : ({x, y} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inr rfl

/-- The first entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_left {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : x ∈ M :=
  hM.mem_trans (mem_singleton.2 rfl) (hM.mem_trans (singleton_mem_pair x y) h)

/-- The second entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_right {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : y ∈ M :=
  hM.mem_trans (mem_pair.2 (.inr rfl)) (hM.mem_trans (pair_mem_pair x y) h)

/-- The set represented by a child of the pre-set {lean}`x.out` is an element of {lean}`x`. -/
theorem mk_func_out_mem (x : ZFSet.{u}) (i : x.out.Type) : ZFSet.mk (x.out.Func i) ∈ x := by
  have h := mk_mem_iff.2 (PSet.func_mem x.out i)
  rwa [mk_out] at h

/-- The set of ordered pairs of elements of two finite sets is finite. -/
theorem finite_coe_prod {x y : ZFSet.{u}} (hx : (x : Set ZFSet.{u}).Finite)
    (hy : (y : Set ZFSet.{u}).Finite) :
    (prod x y : Set ZFSet.{u}).Finite :=
  ((hx.prod hy).image fun p ↦ pair p.1 p.2).subset fun z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

end ZFSet
