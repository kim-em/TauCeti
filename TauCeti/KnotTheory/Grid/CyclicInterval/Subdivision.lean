/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Subdivision and nesting of cyclic intervals

This file records cutting, recutting, nesting, covering, and closed-arc exclusion lemmas for the
clockwise open and half-open cyclic intervals {name}`TauCeti.Grid.cIoo` and
{name}`TauCeti.Grid.cIco` on {forward_lean}`Fin n`, together with their indicator-function
({name}`ite`) counting forms in $`\mathbb{N}`.

## Main results

* {forward}`TauCeti.Grid.cIco_union_cIco_eq_cIco_of_mem_cIoo`,
  {forward}`TauCeti.Grid.disjoint_cIco_cIco_of_mem_cIoo`: an interior point cuts a half-open arc
  into two disjoint adjacent half-open arcs.
* {forward}`TauCeti.Grid.cIoo_union_insert_cIoo_eq_cIoo_of_mem_cIoo`: an interior point cuts an open
  arc into two open arcs and the cutting point itself.
* {forward}`TauCeti.Grid.cIoo_subset_cIoo_right_of_mem_cIoo`,
  {forward}`TauCeti.Grid.cIoo_subset_cIoo_left_of_mem_cIoo`: the two pieces of that cut are
  contained in the arc they cut; {forward}`TauCeti.Grid.cIoo_subset_cIoo_left_of_mem_cIco` allows
  the cutting point to be the initial endpoint.
* {forward}`TauCeti.Grid.ite_eq_or_mem_cIoo_eq_add_add`: a cut at two points partitions a closed-end
  cyclic-order test into three disjoint cases, counted in $`\mathbb{N}`.
* {forward}`TauCeti.Grid.cIco_subset_of_mem_cIoo`,
  {forward}`TauCeti.Grid.mem_cIco_of_mem_cIco_of_mem_cIoo`: a half-open arc starting or ending
  strictly inside another is contained in it.
* {forward}`TauCeti.Grid.notMem_cIco_of_cIco_union`: a point missing both halves of a half-open arc
  cut at any point misses the whole arc.
* {forward}`TauCeti.Grid.notMem_cIoo_and_notMem_cIco_of_mem_insert_cIco_of_notMem_cIco`,
  {forward}`TauCeti.Grid.notMem_cIoo_and_notMem_cIco_of_mem_insert_cIco_of_mem_cIoo`,
  {forward}`TauCeti.Grid.notMem_cIco_of_mem_insert_cIco_of_notMem_cIco`,
  {forward}`TauCeti.Grid.notMem_cIoo_of_mem_insert_cIco_of_notMem_cIco`: a point of the closed arc
  between two points of an arc misses the pieces of that arc outside them.
* {forward}`TauCeti.Grid.mem_cIco_of_mem_insert_cIco`,
  {forward}`TauCeti.Grid.notMem_cIoo_of_mem_insert_cIco`,
  {forward}`TauCeti.Grid.notMem_cIco_of_mem_insert_cIco`: the cyclic order of points on the two
  closed arcs between $`a` and $`b`.
-/

public section

namespace TauCeti

namespace Grid

variable {n : ℕ}

/-- A point strictly between two endpoints cuts their half-open cyclic interval into two
adjacent half-open intervals. -/
theorem cIco_union_cIco_eq_cIco_of_mem_cIoo {a b c : Fin n} (h : b ∈ cIoo a c) :
    cIco a b ∪ cIco b c = cIco a c := by
  ext x
  rw [Finset.mem_union, mem_cIco, mem_cIco, mem_cIco]
  rw [mem_cIoo] at h
  split_ifs at h ⊢ <;> omega

/-- The two pieces obtained by cutting a half-open cyclic interval at an interior point are
disjoint. -/
theorem disjoint_cIco_cIco_of_mem_cIoo {a b c : Fin n} (h : b ∈ cIoo a c) :
    Disjoint (cIco a b) (cIco b c) := by
  rw [Finset.disjoint_left]
  intro x hxab hxbc
  rw [mem_cIco] at hxab hxbc
  rw [mem_cIoo] at h
  split_ifs at h hxab hxbc <;> omega

/-- Of two distinct points of arcs with a common start, one lies in the arc of the other, and the
other lies strictly between it and the end of that arc. -/
theorem mem_cIco_and_mem_cIoo_or_mem_cIco_and_mem_cIoo_of_ne {a b c x y : Fin n}
    (hx : x ∈ cIco a b) (hy : y ∈ cIco a c) (hxy : x ≠ y) :
    (x ∈ cIco a c ∧ y ∈ cIoo x c) ∨ (y ∈ cIco a b ∧ x ∈ cIoo y b) := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hx hy hxy ⊢
  split_ifs at * <;> omega

/-- Of two distinct points of arcs with a common end, one lies strictly between the other and that
end. -/
theorem mem_cIoo_or_mem_cIoo_of_ne {a b c x y : Fin n}
    (hx : x ∈ cIco a c) (hy : y ∈ cIco b c) (hxy : x ≠ y) :
    y ∈ cIoo x c ∨ x ∈ cIoo y c := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hx hy hxy ⊢
  split_ifs at * <;> omega

/-- Removing the closed arc from {lean}`s` to {lean}`t` inside the half-open arc from {lean}`B` to
{lean}`T` leaves the arcs {lean}`cIco B s` and {lean}`cIoo t T`. -/
theorem cIco_union_cIoo_eq_sdiff_of_mem_cIoo {B T s t : Fin n}
    (hs : s ∈ cIco B T) (ht : t ∈ cIoo s T) :
    cIco B s ∪ cIoo t T = cIco B T \ insert t (cIco s t) := by
  ext r
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- The arcs before and after a closed subarc of a half-open cyclic interval are disjoint. -/
theorem disjoint_cIco_cIoo_of_mem_cIoo {B T s t : Fin n}
    (hs : s ∈ cIco B T) (ht : t ∈ cIoo s T) :
    Disjoint (cIco B s) (cIoo t T) := by
  rw [Finset.disjoint_left]
  intro r hr hs'
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- Recutting the overlapping arcs {lean}`cIoo s T` and {lean}`cIco B t` at {lean}`t` preserves
their union. -/
theorem cIoo_union_cIco_eq_union_of_mem_cIoo {B T s t : Fin n}
    (ht : t ∈ cIco B T) (hst : t ∈ cIoo s T) :
    cIoo s T ∪ cIco B t = cIoo s t ∪ cIco B T := by
  ext r
  simp only [Finset.mem_union, mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- Recutting the overlapping arcs {lean}`cIoo s T` and {lean}`cIco B t` at {lean}`t` preserves
their intersection. -/
theorem cIoo_inter_cIco_eq_inter_of_mem_cIoo {B T s t : Fin n}
    (ht : t ∈ cIco B T) (hst : t ∈ cIoo s T) :
    cIoo s T ∩ cIco B t = cIoo s t ∩ cIco B T := by
  ext r
  simp only [Finset.mem_inter, mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- An interior point cuts a clockwise open arc into two open arcs and the cutting point. -/
theorem cIoo_union_insert_cIoo_eq_cIoo_of_mem_cIoo {a b c : Fin n} (h : b ∈ cIoo a c) :
    cIoo a b ∪ insert b (cIoo b c) = cIoo a c := by
  ext x
  rw [mem_cIoo] at h
  simp only [Finset.mem_union, Finset.mem_insert, mem_cIoo, ne_eq, Fin.ext_iff]
  split_ifs at h ⊢ <;> omega

/-- The initial piece of a cut open arc is contained in the whole arc. -/
theorem cIoo_subset_cIoo_right_of_mem_cIoo {a b c : Fin n} (h : b ∈ cIoo a c) :
    cIoo a b ⊆ cIoo a c := by
  rw [← cIoo_union_insert_cIoo_eq_cIoo_of_mem_cIoo h]
  exact Finset.subset_union_left

/-- The terminal piece of a cut open arc is contained in the whole arc. -/
theorem cIoo_subset_cIoo_left_of_mem_cIoo {a b c : Fin n} (h : b ∈ cIoo a c) :
    cIoo b c ⊆ cIoo a c := by
  rw [← cIoo_union_insert_cIoo_eq_cIoo_of_mem_cIoo h]
  exact Finset.subset_union_right.trans' (Finset.subset_insert _ _)

/-- The open arc from a point of a half-open arc to its terminal endpoint is contained in the open
arc with the same endpoints; the point may be the initial endpoint itself. -/
theorem cIoo_subset_cIoo_left_of_mem_cIco {a b c : Fin n} (h : b ∈ cIco a c) :
    cIoo b c ⊆ cIoo a c := by
  rcases eq_or_ne b a with rfl | hba
  · exact subset_rfl
  · exact cIoo_subset_cIoo_left_of_mem_cIoo (mem_cIoo_of_mem_cIco h hba)

/-- A point {lean}`v` strictly inside the arc from {lean}`u` to {lean}`w` cuts every arc from
{lean}`u` to a point {lean}`s` of the arc from {lean}`v` to {lean}`w`, counted. -/
theorem ite_mem_cIco_eq_add_of_mem_cIoo {u v w s : Fin n} (hv : v ∈ cIoo u w)
    (hs : s ∈ cIco v w) (t : Fin n) :
    (if t ∈ cIco u s then 1 else 0 : ℕ) =
      (if t ∈ cIco u v then 1 else 0) + if t ∈ cIco v s then 1 else 0 := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hv hs ⊢
  split_ifs at hv hs ⊢ <;> omega

/-- A point {lean}`v` strictly inside the arc from {lean}`u` to {lean}`w` cuts the open arc from a
point {lean}`s` of the arc from {lean}`u` to {lean}`v` to {lean}`w` into the open arc from {lean}`s`
to {lean}`v` and the arc from {lean}`v` to {lean}`w`, counted. -/
theorem ite_mem_cIoo_eq_add_of_mem_cIoo {u v w s : Fin n} (hv : v ∈ cIoo u w)
    (hs : s ∈ cIco u v) (t : Fin n) :
    (if t ∈ cIoo s w then 1 else 0 : ℕ) =
      (if t ∈ cIoo s v then 1 else 0) + if t ∈ cIco v w then 1 else 0 := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hv hs ⊢
  split_ifs at hv hs ⊢ <;> omega

/-- A point {lean}`s` of the arc from {lean}`u` to {lean}`w` cuts it into the arc before {lean}`s`,
the point {lean}`s` and the open arc after {lean}`s`, counted. -/
theorem ite_mem_cIco_eq_add_add {u w s : Fin n} (hs : s ∈ cIco u w) (t : Fin n) :
    (if t ∈ cIco u w then 1 else 0 : ℕ) =
      (if t ∈ cIco u s then 1 else 0) + (if t = s then 1 else 0) +
        if t ∈ cIoo s w then 1 else 0 := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hs ⊢
  split_ifs at hs ⊢ <;> omega

/-- Cutting the circle at distinct points {lean}`u` and {lean}`v` splits the event that {lean}`v`
lies after {lean}`s` and at or before {lean}`t` into three disjoint cyclic orders. The first two
place both {lean}`t` and {lean}`s` on one side of the cut, with {lean}`t` before {lean}`s`; the
third separates them across the cut. -/
theorem ite_eq_or_mem_cIoo_eq_add_add {u v s t : Fin n} (huv : u ≠ v) (hst : s ≠ t) :
    (if v = t ∨ v ∈ cIoo s t then 1 else 0 : ℕ) =
      (if t ∈ cIco u v ∧ s ∈ cIoo t v then 1 else 0) +
      (if t ∈ cIco v u ∧ s ∈ cIoo t u then 1 else 0) +
      (if s ∈ cIco u v ∧ t ∈ cIco v u then 1 else 0) := by
  simp only [mem_cIco, mem_cIoo, Fin.ext_iff] at *
  split_ifs <;> omega

/-- A half-open cyclic interval starting strictly inside another is contained in it. -/
theorem cIco_subset_of_mem_cIoo {a b r : Fin n}
    (h : b ∈ cIoo a r) : cIco b r ⊆ cIco a r := by
  have hunion := cIco_union_cIco_eq_cIco_of_mem_cIoo h
  intro x hx
  rw [← hunion]
  exact Finset.mem_union.mpr (Or.inr hx)

/-- Moving the initial endpoint of a half-open cyclic interval covers it by the interval from the
new initial endpoint and the interval between the two initial endpoints: every point of
{lean}`cIco t u` lies in {lean}`cIco w u ∪ cIco t w`. With no hypothesis on {lean}`w` the two
intervals may overlap, so this is a covering by a union, not a partition; the strict cut is
{name}`cIco_union_cIco_eq_cIco_of_mem_cIoo`. -/
theorem cIco_subset_cIco_union_cIco {t w u : Fin n} :
    cIco t u ⊆ cIco w u ∪ cIco t w := by
  intro x h
  by_cases htu : t = u
  · rw [htu] at h
    simp at h
  by_cases hwu : w = u
  · exact Finset.mem_union.mpr (Or.inr (by rw [hwu]; exact h))
  by_cases htw : t = w
  · exact Finset.mem_union.mpr (Or.inl (by rw [← htw]; exact h))
  simp only [Finset.mem_union, mem_cIco] at ⊢
  simp only [mem_cIco] at h
  split_ifs at h ⊢ <;> omega

/-- Interval nesting: a point in {lean}`cIco A B` with {lean}`B` strictly inside {lean}`cIco A C`
lies in {lean}`cIco A C`. This is the {name}`cIco`-membership version of
{name}`cIco_subset_of_mem_cIoo`. -/
theorem mem_cIco_of_mem_cIco_of_mem_cIoo {A B C s : Fin n}
    (hmem : s ∈ cIco A B) (hB : B ∈ cIoo A C) :
    s ∈ cIco A C := by
  have hunion := cIco_union_cIco_eq_cIco_of_mem_cIoo hB
  rw [← hunion]
  exact Finset.mem_union.mpr (Or.inl hmem)

/-- If {lean}`s` lies in the half-open cyclic interval from {lean}`A` to {lean}`C` and {lean}`s'`
lies strictly between {lean}`s` and {lean}`C`, then the closed cyclic interval from {lean}`s` to
{lean}`s'` lies in the one from {lean}`A` to {lean}`C`. -/
theorem insert_cIco_subset_cIco {A C s s' : Fin n} (hs : s ∈ cIco A C) (hs' : s' ∈ cIoo s C) :
    insert s' (cIco s s') ⊆ cIco A C := by
  intro r hr
  have hr' : r = s' ∨ r ∈ cIco s s' := Finset.mem_insert.mp hr
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hs hs' hr' ⊢
  split_ifs at hs hs' hr' ⊢ <;> omega

/-- A point strictly between {lean}`s` and an interior point {lean}`b` of {lean}`cIoo a c`, where
{lean}`s` lies in the initial piece {lean}`cIco a b`, also lies strictly between {lean}`s` and
{lean}`c`. -/
theorem mem_cIoo_of_mem_cIco_of_mem_cIoo {a b c s s' : Fin n} (hb : b ∈ cIoo a c)
    (hs : s ∈ cIco a b) (hs' : s' ∈ cIoo s b) : s' ∈ cIoo s c := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hb hs hs' ⊢
  split_ifs at hb hs hs' ⊢ <;> omega

/-- A point missing both halves of a half-open cyclic interval cut at any point misses the whole
interval. -/
theorem notMem_cIco_of_cIco_union {p r₀ r₁ s : Fin n}
    (h₁ : p ∉ cIco r₀ r₁) (h₂ : p ∉ cIco r₁ s) : p ∉ cIco r₀ s := by
  -- Cover the interval by the two halves, then case on the union.
  intro hmem
  rcases Finset.mem_union.mp (cIco_subset_cIco_union_cIco hmem) with h | h
  · exact h₂ h
  · exact h₁ h

/-- A point of a half-open cyclic interval that misses its initial piece up to {lean}`b` lies in the
final piece from {lean}`b`. -/
theorem mem_cIco_of_mem_cIco_of_notMem_cIco_left {a b c s : Fin n} (hs : s ∈ cIco a c)
    (h : s ∉ cIco a b) : s ∈ cIco b c :=
  (Finset.mem_union.mp (cIco_subset_cIco_union_cIco hs)).resolve_right h

/-- A point of a half-open cyclic interval that misses its final piece from {lean}`b` lies in the
initial piece up to {lean}`b`. -/
theorem mem_cIco_of_mem_cIco_of_notMem_cIco_right {a b c s : Fin n} (hs : s ∈ cIco a c)
    (h : s ∉ cIco b c) : s ∈ cIco a b :=
  (Finset.mem_union.mp (cIco_subset_cIco_union_cIco hs)).resolve_left h

/-- The half-open cyclic interval from {lean}`a` to a point {lean}`s` of the interval from {lean}`a`
to {lean}`b` is contained in it. -/
theorem cIco_subset_cIco_of_mem_cIco {a b s : Fin n} (hs : s ∈ cIco a b) :
    cIco a s ⊆ cIco a b := by
  intro x hx
  simp only [mem_cIco, ne_eq, ← Fin.val_inj] at hs hx ⊢
  split_ifs at hs hx ⊢ <;> omega

/-- The open cyclic interval from a point {lean}`s` of the half-open interval from {lean}`a` to
{lean}`b` up to {lean}`b` is contained in that interval. -/
theorem cIoo_subset_cIco_of_mem_cIco {a b s : Fin n} (hs : s ∈ cIco a b) :
    cIoo s b ⊆ cIco a b := by
  intro x hx
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hs hx ⊢
  split_ifs at hs hx ⊢ <;> omega

/-- Two points {lean}`s` and then {lean}`s'` of the half-open cyclic interval from {lean}`a` to
{lean}`c` lie, in the same order, in every initial piece of it containing {lean}`s'`. -/
theorem mem_cIco_and_mem_cIoo_of_mem_cIoo_of_mem_cIco {a b c s s' : Fin n} (hs : s ∈ cIco a c)
    (hs' : s' ∈ cIoo s c) (h : s' ∈ cIco a b) : s ∈ cIco a b ∧ s' ∈ cIoo s b := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at hs hs' h ⊢
  split_ifs at hs hs' h ⊢ <;> omega

/-- Let {lean}`m` lie strictly between {lean}`a` and {lean}`c`, let {lean}`s` lie in the half-open
cyclic interval from {lean}`a` to {lean}`m` and {lean}`s'` in the one from {lean}`m` to {lean}`c`.
Then {lean}`s` lies in the half-open interval from {lean}`a` to {lean}`c` and {lean}`s'` strictly
between {lean}`s` and {lean}`c`. -/
theorem mem_cIco_and_mem_cIoo_of_mem_cIco_of_mem_cIco {a m c s s' : Fin n} (hm : m ∈ cIoo a c)
    (hs : s ∈ cIco a m) (hs' : s' ∈ cIco m c) : s ∈ cIco a c ∧ s' ∈ cIoo s c := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- Let {lean}`m` lie strictly between {lean}`a` and {lean}`c`, let {lean}`s` lie in the half-open
cyclic interval from {lean}`a` to {lean}`m` and {lean}`s'` in the one from {lean}`m` to {lean}`c`. A
point lies in the half-open interval from {lean}`a` to {lean}`s` or strictly between {lean}`s'` and
{lean}`c` exactly when it lies in the half-open interval from {lean}`a` to {lean}`c` outside the
closed interval from {lean}`s` to {lean}`s'`, and it never lies in both. -/
theorem mem_cIco_or_mem_cIoo_iff_mem_cIco_and_notMem_insert_cIco {a m c s s' r : Fin n}
    (hm : m ∈ cIoo a c) (hs : s ∈ cIco a m) (hs' : s' ∈ cIco m c) :
    (r ∈ cIco a s ∨ r ∈ cIoo s' c ↔ r ∈ cIco a c ∧ r ∉ insert s' (cIco s s')) ∧
      ¬(r ∈ cIco a s ∧ r ∈ cIoo s' c) := by
  simp only [mem_cIco, mem_cIoo, Finset.mem_insert, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- Let {lean}`m` lie strictly between {lean}`a` and {lean}`c`, let {lean}`s` lie in the half-open
cyclic interval from {lean}`a` to {lean}`m` and {lean}`s'` in the one from {lean}`m` to {lean}`c`. A
point lies strictly between {lean}`s` and {lean}`m` or in the half-open interval from {lean}`m` to
{lean}`s'` exactly when it lies strictly between {lean}`s` and {lean}`s'`, and it never lies in
both. -/
theorem mem_cIoo_or_mem_cIco_iff_mem_cIoo {a m c s s' r : Fin n} (hm : m ∈ cIoo a c)
    (hs : s ∈ cIco a m) (hs' : s' ∈ cIco m c) :
    (r ∈ cIoo s m ∨ r ∈ cIco m s' ↔ r ∈ cIoo s s') ∧ ¬(r ∈ cIoo s m ∧ r ∈ cIco m s') := by
  simp only [mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- A point of the closed arc from {lean}`s'` to {lean}`s` misses the open arc from {lean}`s` to
{lean}`b`, and a point of the closed arc from {lean}`s` to {lean}`s'` misses the arc from {lean}`a`
to {lean}`s`, when {lean}`s` but not {lean}`s'` lies in the arc from {lean}`a` to {lean}`b`. -/
theorem notMem_cIoo_and_notMem_cIco_of_mem_insert_cIco_of_notMem_cIco {a b s s' r r' : Fin n}
    (hs : s ∈ cIco a b) (hs' : s' ∉ cIco a b) (hr : r ∈ insert s (cIco s' s))
    (hr' : r' ∈ insert s' (cIco s s')) : r ∉ cIoo s b ∧ r' ∉ cIco a s := by
  simp only [mem_cIco, mem_cIoo, Finset.mem_insert, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- A point of the closed arc between two points {lean}`s` and then {lean}`s'` of the arc from
{lean}`a` to {lean}`b` misses the arc after the second point and the arc before the first. -/
theorem notMem_cIoo_and_notMem_cIco_of_mem_insert_cIco_of_mem_cIoo {a b s s' r : Fin n}
    (hs : s ∈ cIco a b) (hs' : s' ∈ cIoo s b) (hr : r ∈ insert s' (cIco s s')) :
    r ∉ cIoo s' b ∧ r ∉ cIco a s := by
  simp only [mem_cIco, mem_cIoo, Finset.mem_insert, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- A point of the closed arc from {lean}`s` to {lean}`s'` misses the arc from {lean}`a` to
{lean}`s` when it misses an arc from {lean}`a` containing {lean}`s'`. -/
theorem notMem_cIco_of_mem_insert_cIco_of_notMem_cIco {a m s s' r : Fin n}
    (hm : s' ∈ cIco a m)
    (hr : r ∈ insert s' (cIco s s')) (hrm : r ∉ cIco a m) : r ∉ cIco a s := by
  simp only [mem_cIco, Finset.mem_insert, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- A point of the closed arc from {lean}`s'` to {lean}`s` misses the open arc from {lean}`s` to
{lean}`b` when it misses an arc ending at {lean}`b` containing {lean}`s'`. -/
theorem notMem_cIoo_of_mem_insert_cIco_of_notMem_cIco {b m s s' r : Fin n}
    (hm : s' ∈ cIco m b) (hr : r ∈ insert s (cIco s' s))
    (hrm : r ∉ cIco m b) : r ∉ cIoo s b := by
  simp only [mem_cIco, mem_cIoo, Finset.mem_insert, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- If {lean}`c` lies on the closed arc from {lean}`b` to {lean}`a` and {lean}`d` lies on the closed
arc from {lean}`a` to {lean}`b`, with $`c \ne d`, then {lean}`a` lies on the half-open arc from
{lean}`c` to {lean}`d` unless $`a = d`. -/
theorem mem_cIco_of_mem_insert_cIco {a b c d : Fin n}
    (hc : c ∈ insert a (cIco b a)) (hd : d ∈ insert b (cIco a b))
    (hcd : c ≠ d) (ha : a ≠ d) : a ∈ cIco c d := by
  simp only [Finset.mem_insert, mem_cIco, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- A point {lean}`c` of the closed arc from {lean}`b` to {lean}`a` is not strictly between
{lean}`a` and any point {lean}`d` of the closed arc from {lean}`a` to {lean}`b`. -/
theorem notMem_cIoo_of_mem_insert_cIco {a b c d : Fin n} (hc : c ∈ insert a (cIco b a))
    (hd : d ∈ insert b (cIco a b)) : c ∉ cIoo a d := by
  simp only [Finset.mem_insert, mem_cIco, mem_cIoo, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

/-- If {lean}`c` lies on the closed arc from {lean}`b` to {lean}`a` and $`d \ne c` lies on the
closed arc from {lean}`a` to {lean}`b`, then {lean}`d` is not on the half-open arc from {lean}`c` to
{lean}`a`. -/
theorem notMem_cIco_of_mem_insert_cIco {a b c d : Fin n} (hc : c ∈ insert a (cIco b a))
    (hd : d ∈ insert b (cIco a b)) (h : c ≠ d) : d ∉ cIco c a := by
  simp only [Finset.mem_insert, mem_cIco, ne_eq, ← Fin.val_inj] at *
  split_ifs at * <;> omega

end Grid

end TauCeti
