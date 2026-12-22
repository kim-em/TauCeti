/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Kostant
import scripts.DocRoles

set_option doc.verso true

/-!
# The Levi dominant cone of the Siegel parabolic of $`\operatorname{Sp}_4`

Write a character of the diagonal torus of $`\operatorname{Sp}_4` as $`a e_0 + b e_1`, with the base
of the simple roots $`\alpha_1 = e_0 - e_1` and $`\alpha_2 = 2 e_1`
({lean}`TauCeti.Symplectic.diagonalRootBase 2`), and let $`s_1`, $`s_2` be their reflections. The
Siegel parabolic has Levi subgroup $`\operatorname{GL}_2`, with the simple root $`\alpha_1`, and its
cone of weights dominant for $`\operatorname{GL}_2` is the half-space $`a \ge b`. The chambers of
$`1`, $`s_2`, $`s_2 s_1` and $`s_2 s_1 s_2` are

```
C₀ = {a ≥ b ≥ 0},  C₁ = {a ≥ -b ≥ 0},  C₂ = {-b ≥ a ≥ 0},  C₃ = {-b ≥ -a ≥ 0},
```

and they cover exactly the half-space $`a \ge b`.

## Main results

* {forward}`TauCeti.Symplectic.weylChamber_diagonalRootBase_two`: the chambers $`C_0`, $`C_1`,
  $`C_2`, $`C_3`.
* {forward}`TauCeti.Symplectic.leviDominantChamber_diagonalRootBase_two`: the half-space $`a \ge b`.
* {forward}`TauCeti.Symplectic.union_weylChamber_diagonalRootBase_two`: the four chambers cover it.

## References

* G. Boxer and V. Pilloni, _Higher Hida theory for Siegel modular forms_, §1.3.3.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, proof of Theorem 5.5, pp. 28–29: the four chambers $`C_0`, $`C_1`, $`C_2`,
  $`C_3`.
-/

public section

namespace TauCeti.Symplectic

open GLSymplecticFin RootPairing

universe u

/-! ### Coordinates on the characters of $`\operatorname{Sp}_4` -/

/-- The coroot of $`\alpha_1 = e_0 - e_1` pairs $`a e_0 + b e_1` to $`a - b`. -/
private theorem coroot'_zero (x : ULift.{u} (Fin 2) →₀ ℤ) :
    (diagonalRootDatum.{u} 2).coroot' (diagonalSimpleRootIndex 2 0) x =
      x (ULift.up 0) - x (ULift.up 1) := by
  simp [diagonalSimpleRootIndex_of_lt (0 : Fin 2) (by decide),
    diagonalRootDatum_coroot_difference, SplitTorus.dotPairing_apply, Finsupp.sum_fintype,
    Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

/-- The coroot of $`\alpha_2 = 2 e_1` pairs $`a e_0 + b e_1` to $`b`. -/
private theorem coroot'_one (x : ULift.{u} (Fin 2) →₀ ℤ) :
    (diagonalRootDatum.{u} 2).coroot' (diagonalSimpleRootIndex 2 1) x = x (ULift.up 1) := by
  simp [diagonalSimpleRootIndex_of_not_lt (1 : Fin 2) (by decide),
    diagonalRootDatum_coroot_positiveLong, SplitTorus.dotPairing_apply, Finsupp.sum_fintype,
    Pi.single_apply]

/-- The dominant chamber of $`\operatorname{Sp}_4` is $`a \ge b \ge 0`. -/
private theorem mem_dominantChamber_iff (x : ULift.{u} (Fin 2) →₀ ℤ) :
    x ∈ dominantChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2) ↔
      x (ULift.up 1) ≤ x (ULift.up 0) ∧ 0 ≤ x (ULift.up 1) := by
  rw [mem_dominantChamber, ← sub_nonneg, ← coroot'_zero, ← coroot'_one]
  refine ⟨fun h ↦ ⟨h _ ((mem_diagonalRootBase_support _).mpr ⟨0, rfl⟩),
    h _ ((mem_diagonalRootBase_support _).mpr ⟨1, rfl⟩)⟩, fun h i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (mem_diagonalRootBase_support _).mp hi
  fin_cases k
  exacts [h.1, h.2]

/-! ### The chambers covering the Levi dominant cone -/

/-- *The chambers of $`1`, $`s_2`, $`s_2 s_1` and $`s_2 s_1 s_2` in $`\operatorname{Sp}_4`.* Writing
a character as $`a e_0 + b e_1`, the chambers of $`1`, $`s_2`, $`s_2 s_1` and $`s_2 s_1 s_2` are
$`C_0 = \{a \ge b \ge 0\}`, $`C_1 = \{a \ge -b \ge 0\}`, $`C_2 = \{-b \ge a \ge 0\}` and
$`C_3 = \{-b \ge -a \ge 0\}`, where $`s_1` and $`s_2` are the reflections in $`\alpha_1 = e_0 - e_1`
and $`\alpha_2 = 2 e_1`. -/
theorem weylChamber_diagonalRootBase_two :
    weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2) 1 =
        {x | x (ULift.up 1) ≤ x (ULift.up 0) ∧ 0 ≤ x (ULift.up 1)} ∧
      weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) =
        {x | -x (ULift.up 1) ≤ x (ULift.up 0) ∧ 0 ≤ -x (ULift.up 1)} ∧
      weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0)) =
        {x | x (ULift.up 0) ≤ -x (ULift.up 1) ∧ 0 ≤ x (ULift.up 0)} ∧
      weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) =
        {x | -x (ULift.up 0) ≤ -x (ULift.up 1) ∧ 0 ≤ -x (ULift.up 0)} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [mem_weylChamber, Set.mem_ofPred_eq, inv_one, one_smul, mul_inv_rev,
      weylGroup.ofIdx_inv_eq, mul_smul, mem_dominantChamber_iff, weylGroup.ofIdx_smul,
      Equiv.reflection_smul, diagonalSimpleRootIndex_of_lt (0 : Fin 2) (by decide),
      diagonalSimpleRootIndex_of_not_lt (1 : Fin 2) (by decide),
      diagonalRootDatum_reflection_difference_apply,
      diagonalRootDatum_reflection_positiveLong_apply] <;>
    simp

/-- *The Levi dominant cone of the Siegel parabolic of $`\operatorname{Sp}_4`*, whose Levi subgroup
$`\operatorname{GL}_2` has the simple root $`\alpha_1 = e_0 - e_1`, is the half-space $`a \ge b`. -/
theorem leviDominantChamber_diagonalRootBase_two :
    leviDominantChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
        {i | (i : RootSubgroupIndex 2) = diagonalSimpleRootIndex 2 0} =
      {x | x (ULift.up 1) ≤ x (ULift.up 0)} := by
  ext x
  rw [mem_leviDominantChamber, Set.mem_ofPred_eq, ← sub_nonneg, ← coroot'_zero]
  refine ⟨fun h ↦ h ⟨_, (mem_diagonalRootBase_support _).mpr ⟨0, rfl⟩⟩ rfl, ?_⟩
  rintro h ⟨i, hi⟩ (rfl : i = _)
  exact h

/-- *Four chambers cover the Levi dominant cone of the Siegel parabolic of $`\operatorname{Sp}_4`*:
the chambers $`C_0 = \{a \ge b \ge 0\}`, $`C_1 = \{a \ge -b \ge 0\}`, $`C_2 = \{-b \ge a \ge 0\}`
and $`C_3 = \{-b \ge -a \ge 0\}` of $`1`, $`s_2`, $`s_2 s_1` and $`s_2 s_1 s_2` cover exactly the
half-space $`a \ge b`. -/
theorem union_weylChamber_diagonalRootBase_two :
    weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2) 1 ∪
        weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) ∪
        weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0)) ∪
        weylChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
          (weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 0) *
            weylGroup.ofIdx _ (diagonalSimpleRootIndex 2 1)) =
      leviDominantChamber (diagonalRootDatum.{u} 2) (diagonalRootBase 2)
        {i | (i : RootSubgroupIndex 2) = diagonalSimpleRootIndex 2 0} := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := weylChamber_diagonalRootBase_two.{u}
  rw [h₀, h₁, h₂, h₃, leviDominantChamber_diagonalRootBase_two]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  omega

end TauCeti.Symplectic
