/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.DiagonalLift.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Stabilization
import scripts.DocRoles

set_option doc.verso true

/-!
# The compact real diagonal Spin lift from $`\operatorname{SO}(k)` to $`\operatorname{Spin}(k + k)`
(a monoid homomorphism)

Specializing {name}`CliffordAlgebra.diagSpinLift` to the positive-definite real form
{forward_lean (ns := TauCeti)}`realCliffordForm k 0` and transporting along
{forward_lean (ns := TauCeti)}`(realCliffordSplitIsometry k k 0 0).symm` produces the compact real
diagonal Spin lift

{forward}`TauCeti.realCliffordSpinDiagonalLift` $`k`, a monoid homomorphism from
$`\operatorname{SO}(k)` to $`\operatorname{Spin}(k + k)`

lifting the diagonal block embedding
{forward_lean (ns := TauCeti)}`fun g => realCliffordSpecialOrthogonalBlockSum k k (g, g)`.

This module establishes the algebraic properties of
{forward (full := TauCeti.realCliffordSpinDiagonalLift)}`realCliffordSpinDiagonalLift`:
* Compatibility with {forward_lean (ns := TauCeti)}`realCliffordSpinBlockSum` and
  {name (full := CliffordAlgebra.spinToSpecialOrthogonal)}`spinToSpecialOrthogonal`, diagonal vector
  action on {forward_lean}`Fin.append u v`, and injectivity.
* Low-rank checks: in ranks $`0` and $`1`, $`\operatorname{SO}(k)` is trivial and
  {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift k` is constantly $`1`.
* Block-swap invariance and ordered direct-sum coherence:
  {forward_lean (ns := TauCeti)}`realCliffordBlockSwapIsometry k k` fixes
  {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift k g`, and the middle-block exchange
  {forward_lean}`TauCeti.realCliffordMiddleSwapIsometry p q` intertwines
  {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift (p + q)` applied to a block sum
  $`(g_1, g_2)` with the Spin block sum of
  {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift p g₁` and
  {forward_lean (ns := TauCeti)}`realCliffordSpinDiagonalLift q g₂`.

## Main definitions

* {forward}`TauCeti.realCliffordSpinDiagonalLift`: the canonical homomorphism from
  $`\operatorname{SO}(k)` to $`\operatorname{Spin}(k + k)` lifting
  $`g \mapsto \operatorname{diag}(g, g)`.

## Main results

* {forward}`TauCeti.realCliffordSpinDiagonalLift_spinToSpecialOrthogonal`,
  {forward}`TauCeti.eq_realCliffordSpinDiagonalLift_of_comp_spinToSpecialOrthogonal`,
  {forward}`TauCeti.spinToSpecialOrthogonal_realCliffordSpinDiagonalLift`,
  {forward}`TauCeti.spinVectorAction_realCliffordSpinDiagonalLift_append`, and
  {forward}`TauCeti.realCliffordSpinDiagonalLift_injective`: characterizing equations, algebraic
  descent uniqueness, and injectivity.
* {forward}`TauCeti.realCliffordSpinDiagonalLift_zero` and
  {forward}`TauCeti.realCliffordSpinDiagonalLift_one`: low-rank triviality in ranks $`0` and $`1`.
* {forward}`TauCeti.realCliffordSpinDiagonalLift_congr`,
  {forward}`TauCeti.spinGroupEquiv_realCliffordBlockSwapIsometry_realCliffordSpinDiagonalLift`, and
  {forward}`TauCeti.spinGroupEquiv_realCliffordMiddleSwapIsometry_realCliffordSpinDiagonalLift`:
  rank congruence, block-swap invariance, and ordered direct-sum coherence of
  {forward (full := TauCeti.realCliffordSpinDiagonalLift)}`realCliffordSpinDiagonalLift`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §§2 and 6.
-/

public section

open QuadraticMap

namespace TauCeti

open _root_.CliffordAlgebra TauCeti.QuadraticMap

noncomputable section

/-! ### The compact real diagonal Spin lift -/

/-- *The compact real diagonal Spin lift from $`\operatorname{SO}(k)` to
$`\operatorname{Spin}(k + k)` (a monoid homomorphism)*, lifting the diagonal block embedding
{forward_lean (ns := TauCeti)}`fun g => realCliffordSpecialOrthogonalBlockSum k k (g, g)`. -/
def realCliffordSpinDiagonalLift (k : ℕ) :
    specialOrthogonalGroup (realCliffordForm k 0) →* realCliffordSpinGroupZero (k + k) :=
  (realCliffordSplitIsometry k k 0 0).symm.spinGroupEquiv.toMonoidHom.comp
    (diagSpinLift (realCliffordForm k 0) (nondegenerate_realCliffordForm k 0)
      (spinToSpecialOrthogonal_surjective_of_posDef _ (posDef_realCliffordForm_zero k)))

/-- {name}`realCliffordSpinDiagonalLift` is {name}`diagSpinLift` transported along
{lean}`(realCliffordSplitIsometry k k 0 0).symm`. -/
theorem realCliffordSpinDiagonalLift_apply (k : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm k 0)) :
    realCliffordSpinDiagonalLift k g =
      (realCliffordSplitIsometry k k 0 0).symm.spinGroupEquiv
        (diagSpinLift (realCliffordForm k 0) (nondegenerate_realCliffordForm k 0)
          (spinToSpecialOrthogonal_surjective_of_posDef _ (posDef_realCliffordForm_zero k)) g) :=
  (rfl)

/-- Evaluating {name}`realCliffordSpinDiagonalLift` on the projection of
$`x \in \operatorname{Spin}(k)` gives the diagonal block sum
{lean}`realCliffordSpinBlockSum k k (x, x)`. -/
@[simp]
theorem realCliffordSpinDiagonalLift_spinToSpecialOrthogonal (k : ℕ)
    (x : realCliffordSpinGroupZero k) :
    realCliffordSpinDiagonalLift k (spinToSpecialOrthogonal (realCliffordForm k 0) x) =
      realCliffordSpinBlockSum k k (x, x) := by
  rw [realCliffordSpinDiagonalLift_apply, diagSpinLift_spinToSpecialOrthogonal,
    realCliffordSpinBlockSum_apply]

/-- *Algebraic descent uniqueness for {name}`realCliffordSpinDiagonalLift`*: any homomorphism from
$`\operatorname{SO}(k)` to $`\operatorname{Spin}(k + k)` agreeing with
{lean}`fun x => realCliffordSpinBlockSum k k (x, x)` after precomposition with
{name}`spinToSpecialOrthogonal` equals {lean}`realCliffordSpinDiagonalLift k`. -/
theorem eq_realCliffordSpinDiagonalLift_of_comp_spinToSpecialOrthogonal (k : ℕ)
    (f : specialOrthogonalGroup (realCliffordForm k 0) →* realCliffordSpinGroupZero (k + k))
    (hf : ∀ x : realCliffordSpinGroupZero k,
      f (spinToSpecialOrthogonal (realCliffordForm k 0) x) =
        realCliffordSpinBlockSum k k (x, x)) :
    f = realCliffordSpinDiagonalLift k := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨x, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm k 0) (posDef_realCliffordForm_zero k) g
  rw [hf, realCliffordSpinDiagonalLift_spinToSpecialOrthogonal]

/-- Evaluating {name}`realCliffordSpinDiagonalLift` on the projection of
$`x \in \operatorname{Spin}(k)` multiplies the left- and right-block Spin images of {lean}`x`. -/
theorem realCliffordSpinDiagonalLift_spinToSpecialOrthogonal_eq_mul (k : ℕ)
    (x : realCliffordSpinGroupZero k) :
    realCliffordSpinDiagonalLift k (spinToSpecialOrthogonal (realCliffordForm k 0) x) =
      (realCliffordSpinBlockInlIsometry k k).spinGroupMap x *
        (realCliffordSpinBlockInrIsometry k k).spinGroupMap x := by
  rw [realCliffordSpinDiagonalLift_spinToSpecialOrthogonal, realCliffordSpinBlockSum_eq_mul]

/-- *The projection of {name}`realCliffordSpinDiagonalLift` to $`\operatorname{SO}(k + k)`* is the
diagonal block embedding
{forward_lean (ns := TauCeti)}`fun g => realCliffordSpecialOrthogonalBlockSum k k (g, g)`. -/
@[simp]
theorem spinToSpecialOrthogonal_realCliffordSpinDiagonalLift (k : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm k 0)) :
    spinToSpecialOrthogonal (realCliffordForm (k + k) 0) (realCliffordSpinDiagonalLift k g) =
      realCliffordSpecialOrthogonalBlockSum k k (g, g) := by
  rw [realCliffordSpinDiagonalLift_apply,
    ← IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    spinToSpecialOrthogonal_diagSpinLift, realCliffordSpecialOrthogonalBlockSum_apply]

/-- *{name}`realCliffordSpinDiagonalLift` acts diagonally on {lean}`Fin.append u v`.* -/
@[simp]
theorem spinVectorAction_realCliffordSpinDiagonalLift_append (k : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm k 0)) (u v : Fin k → ℝ) :
    spinVectorAction (realCliffordForm (k + k) 0) (realCliffordSpinDiagonalLift k g)
        (Fin.append u v : Fin (k + k) → ℝ) =
      Fin.append ((g : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) u)
        ((g : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) v) := by
  obtain ⟨x, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm k 0) (posDef_realCliffordForm_zero k) g
  rw [realCliffordSpinDiagonalLift_spinToSpecialOrthogonal,
    spinVectorAction_realCliffordSpinBlockSum_append, coe_spinToSpecialOrthogonal_apply,
    coe_spinToSpecialOrthogonal_apply]

/-- *The compact real diagonal Spin lift from $`\operatorname{SO}(k)` to
$`\operatorname{Spin}(k + k)` (a monoid homomorphism) is injective.* -/
theorem realCliffordSpinDiagonalLift_injective (k : ℕ) :
    Function.Injective (realCliffordSpinDiagonalLift k) :=
  (realCliffordSplitIsometry k k 0 0).symm.spinGroupEquiv.injective.comp
    (diagSpinLift_injective _ _)

/-! ### Low-rank checks -/

/-- In rank zero, {lean}`realCliffordSpinDiagonalLift 0` is constantly $`1`. -/
@[simp]
theorem realCliffordSpinDiagonalLift_zero
    (g : specialOrthogonalGroup (realCliffordForm 0 0)) :
    realCliffordSpinDiagonalLift 0 g = 1 := by
  rw [realCliffordSpinDiagonalLift_apply,
    diagSpinLift_eq_one_of_finrank_le_one _ _ (by simp), map_one]

/-- In rank one, $`\operatorname{SO}(1)` is trivial and {lean}`realCliffordSpinDiagonalLift 1` is
constantly $`1` in $`\operatorname{Spin}(2)`. -/
@[simp]
theorem realCliffordSpinDiagonalLift_one
    (g : specialOrthogonalGroup (realCliffordForm 1 0)) :
    realCliffordSpinDiagonalLift 1 g = 1 := by
  rw [realCliffordSpinDiagonalLift_apply,
    diagSpinLift_eq_one_of_finrank_le_one _ _ (by simp), map_one]

/-! ### Block-swap invariance and ordered direct-sum coherence -/

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Rank-congruence naturality of {name}`realCliffordSpinDiagonalLift`*: transporting along an
equality $`hk : k_1 = k_2` via {name}`realCliffordFormCongr` on source and target commutes with
{name}`realCliffordSpinDiagonalLift`. -/
theorem realCliffordSpinDiagonalLift_congr {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (g : specialOrthogonalGroup (realCliffordForm k₁ 0)) :
    (realCliffordFormCongr (congrArg₂ (· + ·) hk hk) rfl).spinGroupEquiv
        (realCliffordSpinDiagonalLift k₁ g) =
      realCliffordSpinDiagonalLift k₂
        ((realCliffordFormCongr hk rfl).specialOrthogonalGroupCongr g) := by
  subst hk
  rw [realCliffordFormCongr_rfl, realCliffordFormCongr_rfl, IsometryEquiv.spinGroupEquiv_refl,
    IsometryEquiv.specialOrthogonalGroupCongr_refl, MulEquiv.refl_apply, MulEquiv.refl_apply]

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Block-swap invariance of {name}`realCliffordSpinDiagonalLift`*: swapping the two
{lean}`k`-blocks of $`\mathbb{R}^{k + k}` fixes {lean}`realCliffordSpinDiagonalLift k g`. -/
theorem spinGroupEquiv_realCliffordBlockSwapIsometry_realCliffordSpinDiagonalLift (k : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm k 0)) :
    (realCliffordBlockSwapIsometry k k).spinGroupEquiv (realCliffordSpinDiagonalLift k g) =
      realCliffordSpinDiagonalLift k g := by
  obtain ⟨x, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm k 0) (posDef_realCliffordForm_zero k) g
  rw [realCliffordSpinDiagonalLift_spinToSpecialOrthogonal,
    spinGroupEquiv_realCliffordBlockSwapIsometry_realCliffordSpinBlockSum, Prod.swap_prod_mk]

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Ordered direct-sum coherence of {name}`realCliffordSpinDiagonalLift`*: transporting the
diagonal Spin lift of a block sum $`(g_1, g_2) \in \operatorname{SO}(p) \times \operatorname{SO}(q)`
along {lean}`realCliffordMiddleSwapIsometry p q` gives the Spin block sum of
{lean}`realCliffordSpinDiagonalLift p g₁` and {lean}`realCliffordSpinDiagonalLift q g₂`, with no
sign. -/
theorem spinGroupEquiv_realCliffordMiddleSwapIsometry_realCliffordSpinDiagonalLift (p q : ℕ)
    (g₁ : specialOrthogonalGroup (realCliffordForm p 0))
    (g₂ : specialOrthogonalGroup (realCliffordForm q 0)) :
    (realCliffordMiddleSwapIsometry p q).spinGroupEquiv
        (realCliffordSpinDiagonalLift (p + q)
          (realCliffordSpecialOrthogonalBlockSum p q (g₁, g₂))) =
      realCliffordSpinBlockSum (p + p) (q + q)
        (realCliffordSpinDiagonalLift p g₁, realCliffordSpinDiagonalLift q g₂) := by
  obtain ⟨x₁, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm p 0) (posDef_realCliffordForm_zero p) g₁
  obtain ⟨x₂, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm q 0) (posDef_realCliffordForm_zero q) g₂
  rw [← spinToSpecialOrthogonal_realCliffordSpinBlockSum p q (x₁, x₂),
    realCliffordSpinDiagonalLift_spinToSpecialOrthogonal,
    realCliffordSpinDiagonalLift_spinToSpecialOrthogonal,
    realCliffordSpinDiagonalLift_spinToSpecialOrthogonal,
    spinGroupEquiv_realCliffordMiddleSwapIsometry_realCliffordSpinBlockSum]

end

end TauCeti
