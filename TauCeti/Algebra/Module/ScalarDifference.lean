/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

set_option doc.verso true

/-!
# Scalar differences acting on modules

The commutation equation $`u + \Phi \cdot v = v + \Gamma \cdot u` gives an equality of scalar
differences. When the actions on $`v` have compatible slopes, the same equality annihilates
$`u - s \cdot v`.

## Provenance

Adapted from [src/New/Congruences/Selmer/Untied.lean][Untied] of https://github.com/lsernau/grh-lean
(commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC): the source's lemma on $`(g - 1) \cdot v` for commuting elements and
the source's lemma that $`(\operatorname{Frob} - 1)` kills the tie of tied primes on a Selmer line.

[Untied]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/Untied.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- From the cocycle commutation identity $`u + \Phi \cdot v = v + \Gamma \cdot u`, deduce
$`(\Phi - 1) \cdot v = (\Gamma - 1) \cdot u`. -/
theorem sub_one_smul_eq_of_cocycle_comm {Φ Γ : A} {u v : V} (h : u + Φ • v = v + Γ • u) :
    (Φ - 1) • v = (Γ - 1) • u := by
  rw [sub_smul, sub_smul, one_smul, one_smul]
  exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm _ u, h, add_comm])

/-- If $`(\Phi - 1) \cdot u = (\Gamma - 1) \cdot v`, $`\Gamma \cdot v = (1 + s \cdot y) \cdot v`,
and either $`s = 0` or $`\Phi \cdot v = (1 + y) \cdot v`, then
$`(\Phi - 1) \cdot (u - s \cdot v) = 0`. -/
theorem sub_one_smul_sub_smul_eq_zero {O : Type*} [CommSemiring O] [Algebra O A] [Module O V]
    [IsScalarTower O A V] {Φ Γ : A} {u v : V} {s y : O}
    (hrel : (Φ - 1) • u = (Γ - 1) • v) (hΓ : Γ • v = (1 + s * y) • v)
    (hΦ : s = 0 ∨ Φ • v = (1 + y) • v) :
    (Φ - 1) • (u - s • v) = 0 := by
  have hcomm : (Φ - 1) • u = (s * y) • v := by simp [hrel, hΓ, sub_smul, add_smul]
  have hslope : (s * y) • v = s • ((Φ - 1) • v) := by
    rcases hΦ with rfl | hΦ
    · simp
    · simp [hΦ, sub_smul, add_smul, mul_smul]
  rw [smul_sub, hcomm, smul_algebra_smul_comm, hslope, sub_self]


end TauCeti
