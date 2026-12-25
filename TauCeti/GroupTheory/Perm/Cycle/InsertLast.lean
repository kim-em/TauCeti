/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import TauCeti.GroupTheory.Perm.ComputedCycleType
import Mathlib.Dynamics.PeriodicPts.Lemmas
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Cycles of a permutation with a last point inserted

A permutation $`\tau` of {forward_lean}`Fin (n + 1)` restricts to a permutation $`\sigma` of
{forward_lean}`Fin n` by deleting the last point {forward_lean}`Fin.last n` from its cycle. Either
that point is fixed by $`\tau`, so that
{forward_lean}`(τ : Equiv.Perm (Fin (n + 1))) (i : Fin n).castSucc = ((σ : Equiv.Perm (Fin n)) i).castSucc`
for all $`i`, or it sits in the cycle of $`\sigma` just before some $`k`, so that
{forward_lean}`(τ : Equiv.Perm (Fin (n + 1))) (Fin.last n) = (k : Fin n).castSucc` and
{forward_lean}`(τ : Equiv.Perm (Fin (n + 1))) (i : Fin n).castSucc` is {forward_lean}`Fin.last n`
when $`\sigma i = k` and {forward_lean}`((σ : Equiv.Perm (Fin n)) (i : Fin n)).castSucc` otherwise.
This file compares the orbits, minimal periods, cycles and cycle minima of $`\tau` and $`\sigma` in
both cases.

## Main declarations

* {forward}`Equiv.Perm.pow_apply_castSucc_of_forall`,
  {forward}`Equiv.Perm.minimalPeriod_castSucc_of_forall`,
  {forward}`Equiv.Perm.sameCycle_castSucc_iff_of_forall`: if $`\tau` follows $`\sigma` along the
  orbit of $`i`, the orbit, minimal period and cycle of {forward_lean}`(i : Fin n).castSucc` under
  $`\tau` are those of $`i` under $`\sigma`.
* {forward}`Equiv.Perm.pow_succ_apply_last_of_insert`,
  {forward}`Equiv.Perm.minimalPeriod_last_of_insert`,
  {forward}`Equiv.Perm.sameCycle_last_castSucc_iff_of_insert`: if the last point is inserted just
  before $`k`, its orbit runs through the orbit of $`k`, and its cycle is that of $`k` with one more
  point.
* {forward}`Equiv.Perm.sameCycle_castSucc_castSucc_iff_of_insert`,
  {forward}`Equiv.Perm.filter_isCycleMin_of_insert`, {forward}`Equiv.Perm.filter_isCycleMin_of_fix`:
  the points of {forward_lean}`Fin n` lie in the same cycle of $`\tau` exactly when they do for
  $`\sigma`, and the cycle minima of $`\tau` are those of $`\sigma`, together with the last point
  when it is fixed.
-/

public section

open Equiv Function

namespace Equiv.Perm

variable {n : ℕ} {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))} {k : Fin n}

/-! ### Following $`\sigma` along an orbit -/

/-- If {lean}`τ` follows {lean}`σ` along the orbit of {lean}`i`, read through {name}`Fin.castSucc`,
then so do its powers. -/
theorem pow_apply_castSucc_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) (j : ℕ) :
    (τ ^ j) i.castSucc = ((σ ^ j) i).castSucc := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply, ih, h]

/-- If {lean}`τ` follows {lean}`σ` along the orbit of {lean}`i`, then {lean}`i.castSucc` has the
same minimal period under {lean}`τ` as {lean}`i` under {lean}`σ`. -/
theorem minimalPeriod_castSucc_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) :
    minimalPeriod τ i.castSucc = minimalPeriod σ i :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun j ↦ by
    simp only [IsPeriodicPt, IsFixedPt, iterate_eq_pow, pow_apply_castSucc_of_forall h,
      Fin.castSucc_inj]

/-- If {lean}`τ` follows {lean}`σ` along the orbit of {lean}`i`, then the cycle of
{lean}`i.castSucc` under {lean}`τ` is the image of the orbit of {lean}`i` under {lean}`σ`. -/
theorem sameCycle_castSucc_iff_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc)
    (u : Fin (n + 1)) : τ.SameCycle i.castSucc u ↔ ∃ j : ℕ, ((σ ^ j) i).castSucc = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j, by simp [pow_apply_castSucc_of_forall h, hj]⟩⟩
  obtain ⟨j, hj⟩ := hu.exists_nat_pow_eq
  exact ⟨j, by rw [← hj, pow_apply_castSucc_of_forall h]⟩

/-- If {lean}`τ` follows {lean}`σ` along the orbit of {lean}`i`, then {lean}`i.castSucc` and
{lean}`j.castSucc` lie in the same cycle of {lean}`τ` exactly when {lean}`i` and {lean}`j` lie in
the same cycle of {lean}`σ`. -/
theorem sameCycle_castSucc_castSucc_iff_of_forall {i : Fin n}
    (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) (j : Fin n) :
    τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  rw [sameCycle_castSucc_iff_of_forall h]
  simp only [Fin.castSucc_inj]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simp [hm]⟩, fun h ↦ h.exists_nat_pow_eq⟩

/-- If {lean}`τ` agrees with {lean}`σ` on {lean}`Fin n`, read through {name}`Fin.castSucc`, then
{lean}`τ` follows {lean}`σ` along every orbit. -/
theorem apply_castSucc_pow_apply_of_fix (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (i : Fin n)
    (j : ℕ) : τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc := by
  rw [hc, pow_succ', mul_apply]

/-! ### Inserting the last point just before $`k` -/

/-- If the last point is inserted just before {lean}`k`, then {lean}`τ` follows {lean}`σ` along
every orbit that does not contain {lean}`k`. -/
theorem apply_castSucc_pow_apply_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    {i : Fin n} (hi : ¬ σ.SameCycle k i) (j : ℕ) :
    τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc := by
  rw [hc, ite_eq_right fun h ↦ hi (SameCycle.symm ⟨((j + 1 : ℕ) : ℤ), by
    rw [zpow_natCast, pow_succ', mul_apply, h]⟩), pow_succ', mul_apply]

/-- If the last point is inserted just before {lean}`k`, then before returning, the orbit of the
last point under {lean}`τ` runs through the orbit of {lean}`k` under {lean}`σ`. -/
theorem pow_succ_apply_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) {j : ℕ} (hj : j < minimalPeriod σ k) :
    (τ ^ (j + 1)) (Fin.last n) = ((σ ^ j) k).castSucc := by
  induction j with
  | zero => simp [hl]
  | succ j ih =>
    rw [pow_succ', mul_apply, ih (by omega), hc, ← mul_apply, ← pow_succ',
      ite_eq_right (pow_apply_ne_self_of_pos_of_lt_minimalPeriod j.succ_ne_zero hj)]

/-- If the last point is inserted just before {lean}`k`, it returns to itself after one more step
than {lean}`k` does under {lean}`σ`. -/
theorem pow_minimalPeriod_add_one_apply_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    (τ ^ (minimalPeriod σ k + 1)) (Fin.last n) = Fin.last n := by
  obtain ⟨p, hp⟩ := σ.exists_minimalPeriod_eq_succ k
  have h : (σ ^ (p + 1)) k = k := by
    rw [← hp, ← iterate_eq_pow]
    exact isPeriodicPt_minimalPeriod σ k
  rw [hp, pow_succ', mul_apply, pow_succ_apply_last_of_insert hc hl (by omega), hc,
    ← mul_apply, ← pow_succ', h]
  simp

/-- If the last point is inserted just before {lean}`k`, its minimal period under {lean}`τ` is one
more than that of {lean}`k` under {lean}`σ`. -/
theorem minimalPeriod_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    minimalPeriod τ (Fin.last n) = minimalPeriod σ k + 1 := by
  have hper : IsPeriodicPt τ (minimalPeriod σ k + 1) (Fin.last n) := by
    rw [IsPeriodicPt, IsFixedPt, iterate_eq_pow]
    exact pow_minimalPeriod_add_one_apply_last_of_insert hc hl
  refine le_antisymm (hper.minimalPeriod_le (Nat.succ_pos _)) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := τ.exists_minimalPeriod_eq_succ (Fin.last n)
  have h := isPeriodicPt_minimalPeriod τ (Fin.last n)
  rw [hj, IsPeriodicPt, IsFixedPt, iterate_eq_pow,
    pow_succ_apply_last_of_insert hc hl (by omega)] at h
  exact Fin.castSucc_ne_last _ h

/-- If the last point is inserted just before {lean}`k`, it lies in the same cycle of {lean}`τ` as
{lean}`i.castSucc` exactly when {lean}`k` and {lean}`i` lie in the same cycle of {lean}`σ`. -/
theorem sameCycle_last_castSucc_iff_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (i : Fin n) :
    τ.SameCycle (Fin.last n) i.castSucc ↔ σ.SameCycle k i := by
  have hp := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts k)
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    have hm' : (τ ^ (m % (minimalPeriod σ k + 1))) (Fin.last n) = i.castSucc := by
      rw [← minimalPeriod_last_of_insert hc hl, ← iterate_eq_pow,
        iterate_mod_minimalPeriod_eq, iterate_eq_pow, hm]
    obtain ⟨j, hj⟩ : ∃ j, m % (minimalPeriod σ k + 1) = j + 1 := by
      refine Nat.exists_eq_add_one_of_ne_zero fun h0 ↦ ?_
      rw [h0, pow_zero, one_apply] at hm'
      exact Fin.castSucc_ne_last i hm'.symm
    have hjlt : j < minimalPeriod σ k := by
      have := Nat.mod_lt m (Nat.succ_pos (minimalPeriod σ k))
      rw [hj] at this
      omega
    rw [hj, pow_succ_apply_last_of_insert hc hl hjlt, Fin.castSucc_inj] at hm'
    exact ⟨j, by simpa using hm'⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    refine ⟨((m % minimalPeriod σ k + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ_apply_last_of_insert hc hl (Nat.mod_lt _ hp),
      ← iterate_eq_pow, iterate_mod_minimalPeriod_eq, iterate_eq_pow, hm]

/-- If the last point is inserted just before {lean}`k`, then {lean}`i.castSucc` and
{lean}`j.castSucc` lie in the same cycle of {lean}`τ` exactly when {lean}`i` and {lean}`j` lie in
the same cycle of {lean}`σ`. -/
theorem sameCycle_castSucc_castSucc_iff_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (i j : Fin n) :
    τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  by_cases hki : σ.SameCycle k i
  · have h := (sameCycle_last_castSucc_iff_of_insert hc hl i).mpr hki
    refine Iff.trans ⟨fun hij ↦ h.trans hij, fun hj ↦ h.symm.trans hj⟩ ?_
    rw [sameCycle_last_castSucc_iff_of_insert hc hl j]
    exact ⟨fun hj ↦ hki.symm.trans hj, fun hij ↦ hki.trans hij⟩
  · exact sameCycle_castSucc_castSucc_iff_of_forall
      (apply_castSucc_pow_apply_of_insert hc hki) j

/-! ### Cycle minima -/

/-- If {lean}`τ` and {lean}`σ` have the same cycles on {lean}`Fin n`, read through
{name}`Fin.castSucc`, then {lean}`i.castSucc` is a cycle minimum of {lean}`τ` exactly when {lean}`i`
is a cycle minimum of {lean}`σ`. -/
theorem isCycleMin_castSucc_iff
    (h : ∀ i j : Fin n, τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j) (i : Fin n) :
    τ.IsCycleMin i.castSucc ↔ σ.IsCycleMin i := by
  refine ⟨fun hi j hij ↦ ?_, fun hi u hu ↦ ?_⟩
  · exact Fin.castSucc_le_castSucc_iff.mp (hi _ ((h i j).mpr hij))
  · induction u using Fin.lastCases with
    | last => exact (Fin.castSucc_lt_last i).le
    | cast j => exact Fin.castSucc_le_castSucc_iff.mpr (hi j ((h i j).mp hu))

/-- If the last point is inserted just before {lean}`k`, the cycle minima of {lean}`τ` are those of
{lean}`σ`. -/
theorem filter_isCycleMin_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    Finset.univ.filter τ.IsCycleMin =
      (Finset.univ.filter σ.IsCycleMin).map Fin.castSuccEmb := by
  ext u
  induction u using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
    exact fun h ↦ (Fin.castSucc_lt_last k).not_ge (h _ ⟨1, by simp [hl]⟩)
  | cast i =>
    simp [isCycleMin_castSucc_iff (sameCycle_castSucc_castSucc_iff_of_insert hc hl)]

/-- If {lean}`τ` fixes the last point and agrees with {lean}`σ` elsewhere, the cycle minima of
{lean}`τ` are those of {lean}`σ` together with the last point. -/
theorem filter_isCycleMin_of_fix
    (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (hl : τ (Fin.last n) = Fin.last n) :
    Finset.univ.filter τ.IsCycleMin =
      insert (Fin.last n) ((Finset.univ.filter σ.IsCycleMin).map Fin.castSuccEmb) := by
  ext u
  induction u using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
      iff_true]
    intro u hu
    rw [← hu.eq_of_left hl]
  | cast i =>
    simp [isCycleMin_castSucc_iff fun i j ↦
      sameCycle_castSucc_castSucc_iff_of_forall (apply_castSucc_pow_apply_of_fix hc i) j,
      (Fin.castSucc_ne_last i)]

end Equiv.Perm
