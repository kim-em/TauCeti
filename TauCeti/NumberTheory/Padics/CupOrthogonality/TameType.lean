/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import scripts.DocRoles

set_option doc.verso true

/-!
# Tame types for cup-orthogonality lifting over $`\mathbb{Z}_p`

For $`p, r : \mathbb{N}`, let
$`\operatorname{lcmPowSubOne}(p, r) = \operatorname{lcm}_{1 \le i \le r} (p^i - 1)`. A predicate
$`K` on polynomials over a commutative $`\mathbb{Z}_p`-algebra $`O` is a *tame type*
({forward}`TauCeti.Padics.CupOrthogonality.IsTameType` applied to $`p`, $`r`, $`N`, $`K`) if $`K`
holds for
{forward_lean (ns := TauCeti.Padics.CupOrthogonality.IsTameType)}`X ^ lcmPowSubOne p r - 1` and for
the image in $`O[X]` of some monic polynomial in $`\mathbb{Z}_p[X]` of degree at most $`N`.

For constructing tame types from finite sets of roots of unity in the algebraic closure
$`\operatorname{PadicAlgCl}(p)`, see
{module -checked}`TauCeti.NumberTheory.Padics.CupOrthogonality.Roots`.

## Main definitions and results

* {forward}`TauCeti.Padics.CupOrthogonality.lcmPowSubOne`:
  $`\operatorname{lcm}_{1 \le i \le r} (p^i - 1)`, with
  {forward (full := TauCeti.Padics.CupOrthogonality.lcmPowSubOne_def)}`lcmPowSubOne_def`,
  {forward (full := TauCeti.Padics.CupOrthogonality.lcmPowSubOne_zero)}`lcmPowSubOne_zero`,
  {forward (full := TauCeti.Padics.CupOrthogonality.dvd_lcmPowSubOne)}`dvd_lcmPowSubOne`,
  {forward (full := TauCeti.Padics.CupOrthogonality.lcmPowSubOne_dvd_iff)}`lcmPowSubOne_dvd_iff`,
  {forward (full := TauCeti.Padics.CupOrthogonality.lcmPowSubOne_ne_zero)}`lcmPowSubOne_ne_zero`,
  {forward (full := TauCeti.Padics.CupOrthogonality.lcmPowSubOne_pos)}`lcmPowSubOne_pos`,
  {forward (full := TauCeti.Padics.CupOrthogonality.lcmPowSubOne_dvd_lcmPowSubOne)}`lcmPowSubOne_dvd_lcmPowSubOne`,
  and
  {forward (full := TauCeti.Padics.CupOrthogonality.pow_lcmPowSubOne_eq_one)}`pow_lcmPowSubOne_eq_one`
  (for any monoid).
* {forward}`TauCeti.Padics.CupOrthogonality.IsTameType`: tame-type predicate on $`O[X]` for a
  $`\mathbb{Z}_p`-algebra $`O`, with
  {forward (full := TauCeti.Padics.CupOrthogonality.isTameType_iff)}`isTameType_iff`,
  {forward (full := TauCeti.Padics.CupOrthogonality.IsTameType.mono_right)}`IsTameType.mono_right`,
  and {forward (full := TauCeti.Padics.CupOrthogonality.IsTameType.mono)}`IsTameType.mono`.

## Provenance

{forward (full := TauCeti.Padics.CupOrthogonality.IsTameType)}`IsTameType` is adapted from
the source's tame-type predicate (New.Lift.IsTameType) in
[grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean][CupOrthogonalityBounds] of
[grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC).

[CupOrthogonalityBounds]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped Polynomial

namespace TauCeti.Padics.CupOrthogonality

/-- The least common multiple $`\operatorname{lcm}_{1 \le i \le r} (p^i - 1)`. -/
def lcmPowSubOne (p r : ℕ) : ℕ :=
  (Finset.Icc 1 r).lcm fun i ↦ p ^ i - 1

/-- Definitional formula for {lean}`lcmPowSubOne p r`. -/
theorem lcmPowSubOne_def (p r : ℕ) :
    lcmPowSubOne p r = (Finset.Icc 1 r).lcm fun i ↦ p ^ i - 1 := by
  simp [lcmPowSubOne]

/-- For $`r = 0`, {lean}`lcmPowSubOne p 0 = 1`. -/
@[simp]
theorem lcmPowSubOne_zero (p : ℕ) : lcmPowSubOne p 0 = 1 := by
  simp [lcmPowSubOne]

/-- For $`1 \le a \le r`, $`p^a - 1` divides {lean}`lcmPowSubOne p r`. -/
theorem dvd_lcmPowSubOne {p r a : ℕ} (ha : a ∈ Finset.Icc 1 r) :
    p ^ a - 1 ∣ lcmPowSubOne p r :=
  Finset.dvd_lcm (f := fun i ↦ p ^ i - 1) ha

/-- Universal property of {lean}`lcmPowSubOne p r`. -/
theorem lcmPowSubOne_dvd_iff {p r n : ℕ} :
    lcmPowSubOne p r ∣ n ↔ ∀ a ∈ Finset.Icc 1 r, p ^ a - 1 ∣ n := by
  rw [lcmPowSubOne_def, Finset.lcm_dvd_iff]

/-- For $`1 < p`, {lean}`lcmPowSubOne p r` is nonzero. -/
theorem lcmPowSubOne_ne_zero {p : ℕ} (hp : 1 < p) (r : ℕ) : lcmPowSubOne p r ≠ 0 := by
  rw [lcmPowSubOne_def, ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨a, ha, ha0⟩
  have h1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hgt : 1 < p ^ a := one_lt_pow₀ hp (by omega)
  omega

/-- For $`1 < p`, {lean}`lcmPowSubOne p r` is positive. -/
theorem lcmPowSubOne_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < lcmPowSubOne p r :=
  Nat.pos_of_ne_zero (lcmPowSubOne_ne_zero hp r)

/-- Monotonicity of {lean}`lcmPowSubOne p r` in {lean}`r` under divisibility. -/
theorem lcmPowSubOne_dvd_lcmPowSubOne {p r s : ℕ} (h : r ≤ s) :
    lcmPowSubOne p r ∣ lcmPowSubOne p s :=
  lcmPowSubOne_dvd_iff.mpr fun _ ha ↦
    dvd_lcmPowSubOne (Finset.Icc_subset_Icc_right h ha)

/-- In any monoid, every element satisfying $`\zeta^{p^a - 1} = 1` with $`1 \le a \le r` satisfies
{lean}`ζ ^ lcmPowSubOne p r = 1`. -/
theorem pow_lcmPowSubOne_eq_one {M : Type*} [Monoid M] {p r a : ℕ} (ha : a ∈ Finset.Icc 1 r)
    {ζ : M} (hζ : ζ ^ (p ^ a - 1) = 1) :
    ζ ^ lcmPowSubOne p r = 1 := by
  obtain ⟨m, hm⟩ := dvd_lcmPowSubOne (p := p) ha
  rw [hm, pow_mul, hζ, one_pow]

/-- A predicate {lean}`K` on polynomials over a $`\mathbb{Z}_p`-algebra {lean}`O` is a *tame type*
for $`(p, r, N)` if it holds for {forward_lean}`X ^ lcmPowSubOne p r - 1` and for the image in
$`O[X]` of some monic polynomial in $`\mathbb{Z}_p[X]` of degree at most {lean}`N`. -/
def IsTameType (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (r N : ℕ) (K : O[X] → Prop) : Prop :=
  K (Polynomial.X ^ lcmPowSubOne p r - 1) ∧
    ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O))

/-- Characterizing {lean}`IsTameType p r N K` by its two defining conditions. -/
theorem isTameType_iff (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (r N : ℕ) (K : O[X] → Prop) :
    IsTameType p r N K ↔
      K (Polynomial.X ^ lcmPowSubOne p r - 1) ∧
        ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O)) := by
  simp [IsTameType]

/-- Weakening the degree bound {lean}`N` in {name}`IsTameType`. -/
theorem IsTameType.mono_right {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    {r N N' : ℕ} {K : O[X] → Prop} (hK : IsTameType p r N K) (hN : N ≤ N') :
    IsTameType p r N' K := by
  rcases (isTameType_iff p r N K).mp hK with ⟨h1, q, hq_monic, hq_deg, hqK⟩
  exact (isTameType_iff p r N' K).mpr ⟨h1, q, hq_monic, hq_deg.trans hN, hqK⟩

/-- Weakening the polynomial predicate {lean}`K` in {name}`IsTameType`. -/
theorem IsTameType.mono {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    {r N : ℕ} {K K' : O[X] → Prop} (hK : IsTameType p r N K) (h : ∀ Q, K Q → K' Q) :
    IsTameType p r N K' := by
  rcases (isTameType_iff p r N K).mp hK with ⟨h1, q, hq_monic, hq_deg, hqK⟩
  exact (isTameType_iff p r N K').mpr ⟨h _ h1, q, hq_monic, hq_deg, h _ hqK⟩

end TauCeti.Padics.CupOrthogonality
