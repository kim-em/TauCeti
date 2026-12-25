/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Independent families with a prescribed first member

In a vector space of dimension greater than $`k`, every nonzero vector $`x` is the first member of a
linearly independent family of $`k + 1` vectors: there are $`v_1, \ldots, v_k` with
$`x, v_1, \ldots, v_k` linearly independent
({forward}`TauCeti.exists_linearIndependent_cons_of_ne_zero_of_lt_rank`, and
{forward}`TauCeti.exists_linearIndependent_cons_of_ne_zero_of_lt_finrank` for finite dimension). The
family is built from $`x` by appending one vector at a time with Mathlib's
{name}`exists_linearIndependent_snoc_of_lt_rank`.

Such families give nonzero decomposable elements $`x \land v_1 \land \cdots \land v_k` of exterior
powers which exterior multiplication by $`x` kills
({name (scope := "TauCeti.LinearAlgebra.ExteriorPower.Basic")}`TauCeti.ExteriorAlgebra.exists_ne_zero_wedgeLeft_eq_zero`).
-/

public section

open Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- *A nonzero vector starts an independent family of any length up to the dimension.* If $`x \ne 0`
and $`k < \dim V`, there are vectors $`v_1, \ldots, v_k` such that $`x, v_1, \ldots, v_k` are
linearly independent. -/
theorem exists_linearIndependent_cons_of_ne_zero_of_lt_rank {x : V} (hx : x ≠ 0) {k : ℕ}
    (hk : k < Module.rank K V) : ∃ v : Fin k → V, LinearIndependent K (Fin.cons x v) := by
  induction k with
  | zero => exact ⟨![], .of_subsingleton (ι := Fin 1) 0 hx⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih ((Nat.cast_le.2 k.le_succ).trans_lt hk)
    obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_rank hv hk
    exact ⟨Fin.snoc v y, by rwa [Fin.cons_snoc_eq_snoc_cons]⟩

/-- *A nonzero vector starts an independent family of any length up to the finite dimension.*
The {name}`finrank` form of {name}`TauCeti.exists_linearIndependent_cons_of_ne_zero_of_lt_rank`. -/
theorem exists_linearIndependent_cons_of_ne_zero_of_lt_finrank {x : V} (hx : x ≠ 0) {k : ℕ}
    (hk : k < finrank K V) : ∃ v : Fin k → V, LinearIndependent K (Fin.cons x v) :=
  exists_linearIndependent_cons_of_ne_zero_of_lt_rank hx (lt_rank_of_lt_finrank hk)

end TauCeti
