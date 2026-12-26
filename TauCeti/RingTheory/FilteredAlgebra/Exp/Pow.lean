/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.Exp.Basic
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

set_option doc.verso true

/-!
# Powers in exponential coordinates of a filtered completion

In the completion of a rational filtered algebra, the completed exponential turns natural
multiples into powers, $`\exp (r \cdot x) = (\exp x)^r`, and the completed logarithm turns powers of
elements congruent to one into natural multiples, $`\log (u^r) = r \cdot \log u`.

Adapted from [Mei/RingTheory/FilteredAlgebra/Exp/Pow.lean][Pow] in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
[a79c57178cc83666fc244ca6e6eeaa722e9b8bc7][Mei-a79c571] (Apache 2.0).

[Pow]: https://github.com/yuma-mizuno-lean/Mei/blob/a79c57178cc83666fc244ca6e6eeaa722e9b8bc7/Mei/RingTheory/FilteredAlgebra/Exp/Pow.lean
[Mei-a79c571]: https://github.com/yuma-mizuno-lean/Mei/tree/a79c57178cc83666fc244ca6e6eeaa722e9b8bc7
-/

public section

namespace TauCeti.AlgFiltration

variable {A : Type*} [Ring A] [Algebra ℚ A] (F : AlgFiltration A)

/-- The completed exponential turns natural multiples into powers. -/
@[simp]
theorem completedExp_nsmul (x : F.completionIdeal 1) (r : ℕ) :
    F.completedExp (r • x) = F.completedExp x ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, F.completedExp_add _ _ ((Commute.refl (x : F.completion)).smul_left r),
      ih, pow_succ]

/-- The completed logarithm turns powers of elements congruent to one into natural
multiples. -/
@[simp]
theorem completedLog_pow (u : {u : F.completion // u - 1 ∈ F.completionIdeal 1}) (r : ℕ) :
    F.completedLog ⟨(u : F.completion) ^ r,
      (F.completionIdeal 1).pow_sub_one_mem u.property r⟩ = r • F.completedLog u := by
  let x : F.completionIdeal 1 := r • ⟨F.completedLog u, F.completedLog_mem u⟩
  have hx : F.completedExp x = (u : F.completion) ^ r := by
    rw [completedExp_nsmul, completedExp_completedLog]
  calc F.completedLog ⟨(u : F.completion) ^ r, (F.completionIdeal 1).pow_sub_one_mem u.property r⟩
      = F.completedLog ⟨F.completedExp x, F.completedExp_sub_one_mem x⟩ := by
        simp only [hx]
    _ = r • F.completedLog u := by
        rw [F.completedLog_completedExp x]
        exact Submodule.coe_smul_of_tower r _

end TauCeti.AlgFiltration
