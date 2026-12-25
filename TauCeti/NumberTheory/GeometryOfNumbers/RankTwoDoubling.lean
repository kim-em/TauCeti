/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.Doubling
import scripts.DocRoles

set_option doc.verso true

/-!
# A concrete rank-two lattice exercising the geometry-of-numbers engine

The packing and doubling bounds in {module}`TauCeti.NumberTheory.GeometryOfNumbers.Doubling` apply
to an _arbitrary_ additive subgroup $`\Lambda \le (\iota \to \mathbb{C})`. This file computes the
bounds on a rank-two lattice in the plane $`\mathbb{C} \cong \mathbb{R}^2` (indexed by
{forward_lean}`ι = Fin 1`, so {lean}`Fin 1 → ℂ` is one copy of $`\mathbb{C}`) on which both bounds
become explicit numbers.

The lattice is the Gaussian lattice $`\mathbb{Z} + \mathbb{Z}\cdot i`, packaged as
{forward_lean (ns := TauCeti.GeometryOfNumbers)}`(gaussianLattice : AddSubgroup (Fin 1 → ℂ))`. Its
only nontrivial input to the engine is the separation hypothesis: a _nonzero_ Gaussian integer has
norm at least $`1`
({forward (full := TauCeti.GeometryOfNumbers.one_le_norm_of_mem_gaussianLattice_of_ne_zero)}`one_le_norm_of_mem_gaussianLattice_of_ne_zero`),
so the packing lemma applies with separation scale $`\rho = 1/2` and produces a finite intersection
with the box.

## Main results

* {forward (full := TauCeti.GeometryOfNumbers.one_le_norm_of_mem_gaussianLattice_of_ne_zero)}`one_le_norm_of_mem_gaussianLattice_of_ne_zero`:
  a nonzero point of the Gaussian lattice has norm at least $`1` (the lattice's minimal distance).
* {forward (full := TauCeti.GeometryOfNumbers.gaussianLattice_inter_pi_closedBall_two_finite)}`gaussianLattice_inter_pi_closedBall_two_finite`:
  the lattice points in the radius-two box form a finite set (the packing lemma discharges
  discreteness).
* {forward (full := TauCeti.GeometryOfNumbers.gaussianLattice_inter_pi_closedBall_two_ncard_le)}`gaussianLattice_inter_pi_closedBall_two_ncard_le`:
  at most $`256` of them, the explicit packing count $`(8/\rho)^{2\cdot\#\iota}` at $`\rho = 1/2`,
  $`\#\iota = 1`.
* {forward (full := TauCeti.GeometryOfNumbers.gaussianLattice_ncard_inter_pi_closedBall_two_le)}`gaussianLattice_ncard_inter_pi_closedBall_two_le`:
  the radius-two count is at most $`49` times the radius-one count, the engine's proved factor
  $`49^{\#\iota} = 49` at $`\#\iota = 1`.

These exercise both halves of the engine —
{name (full := TauCeti.GeometryOfNumbers.addSubgroup_inter_pi_closedBall_finite_and_ncard_le_of_separated)}`addSubgroup_inter_pi_closedBall_finite_and_ncard_le_of_separated`
and
{name (full := TauCeti.GeometryOfNumbers.ncard_inter_pi_closedBall_two_le_pow_mul)}`ncard_inter_pi_closedBall_two_le_pow_mul`
— on a genuine rank-two lattice, with no new analytic input beyond the elementary minimal-distance
bound.
-/

public section

namespace TauCeti.GeometryOfNumbers

open scoped Complex

/-- The Gaussian lattice $`\mathbb{Z} + \mathbb{Z}\cdot i`, realised as a rank-two additive subgroup
of the plane {lean}`Fin 1 → ℂ` (one copy of $`\mathbb{C} \cong \mathbb{R}^2`): the points whose
single coordinate is a Gaussian integer. -/
def gaussianLattice : AddSubgroup (Fin 1 → ℂ) where
  carrier := {x | ∃ m n : ℤ, x 0 = (m : ℂ) + (n : ℂ) * Complex.I}
  add_mem' := by
    rintro a b ⟨m, n, ha⟩ ⟨m', n', hb⟩
    exact ⟨m + m', n + n', by rw [Pi.add_apply, ha, hb]; push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨m, n, ha⟩
    exact ⟨-m, -n, by rw [Pi.neg_apply, ha]; push_cast; ring⟩

/-- Membership in the Gaussian lattice unfolds to the single coordinate being a Gaussian
integer. -/
@[simp]
theorem mem_gaussianLattice {x : Fin 1 → ℂ} :
    x ∈ gaussianLattice ↔ ∃ m n : ℤ, x 0 = (m : ℂ) + (n : ℂ) * Complex.I := Iff.rfl

/-- *Minimal distance of the Gaussian lattice.* A nonzero Gaussian integer has norm at
least $`1`, since its squared norm $`m^2 + n^2` is a positive integer. This is the separation
input the packing lemma needs. -/
theorem one_le_norm_of_mem_gaussianLattice_of_ne_zero {x : Fin 1 → ℂ}
    (hx : x ∈ gaussianLattice) (hne : x ≠ 0) : 1 ≤ ‖x 0‖ := by
  obtain ⟨m, n, hmn⟩ := hx
  -- A point of `Fin 1 → ℂ` is determined by its coordinate, so `x ≠ 0` forces `x 0 ≠ 0`.
  have hx0 : x 0 ≠ 0 := by
    intro h
    refine hne (funext fun i => ?_)
    rw [Subsingleton.elim i 0, Pi.zero_apply]
    exact h
  -- Hence not both integer parts vanish.
  have hmn0 : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (by rw [hmn, h.1, h.2]; simp)
  -- A nonzero integer has square at least one.
  have key : ∀ k : ℤ, k ≠ 0 → 1 ≤ k * k := fun k hk => by
    nlinarith [Int.one_le_abs hk, abs_mul_abs_self k, abs_nonneg k]
  have hz : (1 : ℤ) ≤ m * m + n * n := by
    rcases hmn0 with hm | hn
    · nlinarith [key m hm, mul_self_nonneg n]
    · nlinarith [key n hn, mul_self_nonneg m]
  -- The squared norm is exactly `m² + n²`.
  have hre : (x 0).re = (m : ℝ) := by rw [hmn]; simp
  have him : (x 0).im = (n : ℝ) := by rw [hmn]; simp
  have hsq : 1 ≤ ‖x 0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    exact_mod_cast hz
  by_contra hlt
  push Not at hlt
  nlinarith [hsq, hlt, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ‖x 0‖) (norm_nonneg (x 0))]

/-- The separation hypothesis the packing lemma consumes: every nonzero lattice point
escapes the box of scale $`1/2`. -/
private theorem gaussianLattice_separated :
    ∀ x ∈ gaussianLattice, x ≠ 0 →
      ∃ i, (1 / 2 : ℝ) * (fun _ : Fin 1 => (1 : ℝ)) i < ‖x i‖ :=
  fun x hx hne => ⟨0, by
    have h1 := one_le_norm_of_mem_gaussianLattice_of_ne_zero hx hne
    rw [show (fun _ : Fin 1 => (1 : ℝ)) 0 = 1 by rfl]
    linarith⟩

/-- *Discreteness via packing.* The Gaussian lattice meets the radius-two box in a finite
set: the engine's packing lemma discharges the finiteness hypothesis directly from the
minimal-distance bound. -/
theorem gaussianLattice_inter_pi_closedBall_two_finite :
    ((gaussianLattice : Set (Fin 1 → ℂ)) ∩ Set.pi Set.univ
        (fun _ ↦ Metric.closedBall (0 : ℂ) 2)).Finite := by
  simpa only [mul_one] using
    (addSubgroup_inter_pi_closedBall_finite_and_ncard_le_of_separated
      (fun _ => 1) (fun _ => one_pos) gaussianLattice (ρ := 1 / 2)
      (by norm_num) (by norm_num) gaussianLattice_separated).1

/-- *Explicit packing count.* At most $`256` Gaussian-lattice points lie in the radius-two box, the
engine's bound $`(8/\rho)^{2\cdot\#\iota}` evaluated at $`\rho = 1/2` and $`\#\iota = 1` (so
$`16^2 = 256`). -/
theorem gaussianLattice_inter_pi_closedBall_two_ncard_le :
    (((gaussianLattice : Set (Fin 1 → ℂ)) ∩ Set.pi Set.univ
        (fun _ ↦ Metric.closedBall (0 : ℂ) 2)).ncard : ℝ) ≤ 256 := by
  have h := (addSubgroup_inter_pi_closedBall_finite_and_ncard_le_of_separated
    (fun _ => 1) (fun _ => one_pos) gaussianLattice (ρ := 1 / 2)
    (by norm_num) (by norm_num) gaussianLattice_separated).2
  norm_num at h ⊢
  exact h

/-- *A concrete doubling instance.* Passing from the unit box to the double box multiplies the
Gaussian-lattice point count by at most the engine's proved factor $`49^{\#\iota} = 49` at
$`\#\iota = 1`: the radius-two count is at most $`49` times the radius-one count. -/
theorem gaussianLattice_ncard_inter_pi_closedBall_two_le :
    (((gaussianLattice : Set (Fin 1 → ℂ)) ∩ Set.pi Set.univ
        (fun _ ↦ Metric.closedBall (0 : ℂ) 2)).ncard : ℝ) ≤
      49 * (((gaussianLattice : Set (Fin 1 → ℂ)) ∩ Set.pi Set.univ
          (fun _ ↦ Metric.closedBall (0 : ℂ) 1)).ncard : ℝ) := by
  simpa [Fintype.card_fin, pow_one] using
    ncard_inter_pi_closedBall_two_le_pow_mul (ι := Fin 1) (fun _ => 1)
      (fun _ => one_pos) gaussianLattice
      (by simpa only [mul_one] using gaussianLattice_inter_pi_closedBall_two_finite)

end TauCeti.GeometryOfNumbers
