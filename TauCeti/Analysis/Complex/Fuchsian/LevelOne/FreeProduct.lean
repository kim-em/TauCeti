/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.CoprodI
public import TauCeti.NumberTheory.Modular.Generators
import TauCeti.Algebra.Group.Submonoid.Torsion
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Group
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.Index.Torsion
import TauCeti.GroupTheory.TriangleGroup.FreeProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Free-product decomposition and subgroup index divisibility for
$`\operatorname{PSL}(2, \mathbb{Z})`

Combining Poincaré's triangle presentation
$`\operatorname{PSL}(2, \mathbb{Z}) \simeq_{*} \Delta(3, 2, \infty)`
({name}`TauCeti.ModularGroup.triangleGroupEquiv`) with the free-product decomposition of
$`\Delta(a, b, 0)` ({name}`TauCeti.TriangleGroup.equivCoprod`) identifies the projective modular
group with the free product $`\mathbb{Z}/2\mathbb{Z} * \mathbb{Z}/3\mathbb{Z}`, both in binary form
({name}`Monoid.Coprod`) and in indexed form ({name}`Monoid.CoprodI` over {lean}`Fin 2`), sending the
involution $`S` to the generator of $`\mathbb{Z}/2\mathbb{Z}` and $`R = S \cdot T` to the generator
of $`\mathbb{Z}/3\mathbb{Z}`.

Applying the general coset-action divisibility theorem
({name}`Subgroup.orderOf_dvd_index_of_forall_isOfFinOrder_eq_one`) to the torsion elements $`S` of
order $`2` and $`R` of order $`3` yields
{forward_lean}`6 ∣ (Γ : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)).index` for every
torsion-free subgroup $`\Gamma \le \operatorname{PSL}(2, \mathbb{Z})` (including infinite index,
encoded by $`0`).

## Main declarations

* {forward}`TauCeti.ModularGroup.psl2zEquivCoprod`:
  $`\operatorname{PSL}(2, \mathbb{Z}) \simeq_{*} \operatorname{Multiplicative}(\operatorname{ZMod}(2)) * \operatorname{Multiplicative}(\operatorname{ZMod}(3))`.
* {forward}`TauCeti.ModularGroup.psl2zEquivCoprodI`,
  {forward}`TauCeti.ModularGroup.finTwoEquivCoprod_psl2zEquivCoprodI`:
  $`\operatorname{PSL}(2, \mathbb{Z}) \simeq_{*} \mathop{\ast}_{i \in \operatorname{Fin}(2)} \operatorname{Multiplicative}(\operatorname{ZMod}(\operatorname{psl2zCoprodOrder}(i)))`,
  and its comparison with
  {forward (full := TauCeti.ModularGroup.psl2zEquivCoprod)}`psl2zEquivCoprod`.
* {forward}`Subgroup.six_dvd_index_of_forall_isOfFinOrder_eq_one_psl2z`,
  {forward}`Subgroup.six_dvd_index_of_isMulTorsionFree_psl2z`:
  {forward_lean}`6 ∣ (Γ : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ)).index` for
  torsion-free $`\Gamma`.

## References

* Jean-Pierre Serre, _A Course in Arithmetic_, Graduate Texts in Mathematics 7, Springer, 1973,
  Chapter VII, §1.
* Jean-Pierre Serre, _Trees_, Springer Monographs in Mathematics, Springer, 2003, §I.4.2, §I.5.3.
* Roger C. Lyndon and Paul E. Schupp, _Combinatorial Group Theory_, Springer, 1977, Chapter IV, §1.
-/

public section

noncomputable section

open Matrix
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-! ### Free-product decompositions of $`\operatorname{PSL}(2, \mathbb{Z})` -/

/-- *Free-product decomposition of $`\operatorname{PSL}(2, \mathbb{Z})`.* The projective modular
group is isomorphic to the free product
{lean}`Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))`, sending {name}`S` to
{lean}`(Monoid.Coprod.inl (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`
and $`R = S \cdot T` to
{lean}`(Monoid.Coprod.inr (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`.
-/
def psl2zEquivCoprod :
    PSL(2, ℤ) ≃* Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
  triangleGroupEquiv.symm.trans
    ((TriangleGroup.equivCoprod 3 2).trans (MulEquiv.coprodComm _ _))

/-- {name}`psl2zEquivCoprod` maps {name}`S` to the generator
{lean}`(Monoid.Coprod.inl (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`
of $`\mathbb{Z}/2\mathbb{Z}`. -/
@[simp]
theorem psl2zEquivCoprod_coe_S :
    psl2zEquivCoprod (S : PSL(2, ℤ)) = .inl (.ofAdd 1) := by
  simp [psl2zEquivCoprod, MulEquiv.trans_apply, triangleGroupEquiv_symm_coe_S]

/-- {name}`psl2zEquivCoprod` maps $`R = S \cdot T` to the generator
{lean}`(Monoid.Coprod.inr (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`
of $`\mathbb{Z}/3\mathbb{Z}`. -/
@[simp]
theorem psl2zEquivCoprod_coe_R :
    psl2zEquivCoprod (R : PSL(2, ℤ)) = .inr (.ofAdd 1) := by
  simp [psl2zEquivCoprod, MulEquiv.trans_apply, triangleGroupEquiv_symm_coe_R]

/-- {name}`psl2zEquivCoprod` maps the cusp translation {name}`T` to
{lean}`(Monoid.Coprod.inl (Multiplicative.ofAdd 1) * Monoid.Coprod.inr (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`.
-/
@[simp]
theorem psl2zEquivCoprod_coe_T :
    psl2zEquivCoprod (T : PSL(2, ℤ)) = .inl (.ofAdd 1) * .inr (.ofAdd 1) := by
  rw [← coe_S_mul_coe_R]
  simp [-coe_S_mul_coe_R]

/-- {name}`psl2zEquivCoprod` maps $`U = S \cdot T^{-1}` to
{lean}`(Monoid.Coprod.inl (Multiplicative.ofAdd 1) * Monoid.Coprod.inr (Multiplicative.ofAdd (-1)) * Monoid.Coprod.inl (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`.
-/
@[simp]
theorem psl2zEquivCoprod_coe_U :
    psl2zEquivCoprod (U : PSL(2, ℤ)) =
      .inl (.ofAdd 1) * .inr (.ofAdd (-1)) * .inl (.ofAdd 1) := by
  rw [← coe_S_mul_coe_R_inv_mul_coe_S_inv]
  simp

/-- The inverse of {name}`psl2zEquivCoprod` sends
{lean}`(Monoid.Coprod.inl (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`
to {name}`S`. -/
@[simp]
theorem psl2zEquivCoprod_symm_inl_ofAdd_one :
    psl2zEquivCoprod.symm (.inl (.ofAdd 1)) = (S : PSL(2, ℤ)) :=
  psl2zEquivCoprod.symm_apply_eq.mpr psl2zEquivCoprod_coe_S.symm

/-- The inverse of {name}`psl2zEquivCoprod` sends
{lean}`(Monoid.Coprod.inr (Multiplicative.ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`
to {name}`R`. -/
@[simp]
theorem psl2zEquivCoprod_symm_inr_ofAdd_one :
    psl2zEquivCoprod.symm (.inr (.ofAdd 1)) = (R : PSL(2, ℤ)) :=
  psl2zEquivCoprod.symm_apply_eq.mpr psl2zEquivCoprod_coe_R.symm

/-- The inverse of {name}`psl2zEquivCoprod` sends
{lean}`(Monoid.Coprod.inl (Multiplicative.ofAdd (k : ZMod 2)) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`
to $`S^k`. -/
@[simp]
theorem psl2zEquivCoprod_symm_inl_ofAdd_intCast (k : ℤ) :
    psl2zEquivCoprod.symm (.inl (.ofAdd (k : ZMod 2))) = (S : PSL(2, ℤ)) ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow, psl2zEquivCoprod_symm_inl_ofAdd_one]

/-- The inverse of {name}`psl2zEquivCoprod` sends
{lean}`(Monoid.Coprod.inr (Multiplicative.ofAdd (k : ZMod 3)) : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))`
to $`R^k`. -/
@[simp]
theorem psl2zEquivCoprod_symm_inr_ofAdd_intCast (k : ℤ) :
    psl2zEquivCoprod.symm (.inr (.ofAdd (k : ZMod 3))) = (R : PSL(2, ℤ)) ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow, psl2zEquivCoprod_symm_inr_ofAdd_one]

/-- The orders $`2` and $`3` of the cyclic free-product factors of
$`\operatorname{PSL}(2, \mathbb{Z})` indexed by {lean}`Fin 2`. -/
@[expose]
def psl2zCoprodOrder : Fin 2 → ℕ
  | 0 => 2
  | 1 => 3

/-- *Indexed free-product decomposition of $`\operatorname{PSL}(2, \mathbb{Z})`.* Identifies
$`\operatorname{PSL}(2, \mathbb{Z})` with the indexed coproduct {name}`Monoid.CoprodI` of
{lean}`Multiplicative (ZMod 2)` and {lean}`Multiplicative (ZMod 3)` over {lean}`Fin 2`. -/
def psl2zEquivCoprodI :
    PSL(2, ℤ) ≃* Monoid.CoprodI fun i : Fin 2 ↦ Multiplicative (ZMod (psl2zCoprodOrder i)) :=
  psl2zEquivCoprod.trans
    (Monoid.CoprodI.finTwoEquivCoprod
      fun i : Fin 2 ↦ Multiplicative (ZMod (psl2zCoprodOrder i))).symm

/-- Applying {name}`Monoid.CoprodI.finTwoEquivCoprod` to {lean}`psl2zEquivCoprodI g` yields
{lean}`psl2zEquivCoprod g`. -/
@[simp]
theorem finTwoEquivCoprod_psl2zEquivCoprodI (g : PSL(2, ℤ)) :
    Monoid.CoprodI.finTwoEquivCoprod
        (fun i : Fin 2 ↦ Multiplicative (ZMod (psl2zCoprodOrder i))) (psl2zEquivCoprodI g) =
      psl2zEquivCoprod g :=
  (Monoid.CoprodI.finTwoEquivCoprod _).apply_symm_apply _

/-- {name}`psl2zEquivCoprodI` maps {name}`S` to the generator of the factor at {lean}`0 : Fin 2`. -/
@[simp]
theorem psl2zEquivCoprodI_coe_S :
    psl2zEquivCoprodI (S : PSL(2, ℤ)) = Monoid.CoprodI.of (i := (0 : Fin 2)) (.ofAdd 1) := by
  apply (Monoid.CoprodI.finTwoEquivCoprod _).injective
  rw [finTwoEquivCoprod_psl2zEquivCoprodI, psl2zEquivCoprod_coe_S,
    Monoid.CoprodI.finTwoEquivCoprod_of_zero]
  -- `psl2zCoprodOrder 0 = 2` and `psl2zCoprodOrder 1 = 3` hold definitionally.
  rfl

/-- {name}`psl2zEquivCoprodI` maps {name}`R` to the generator of the factor at {lean}`1 : Fin 2`. -/
@[simp]
theorem psl2zEquivCoprodI_coe_R :
    psl2zEquivCoprodI (R : PSL(2, ℤ)) = Monoid.CoprodI.of (i := (1 : Fin 2)) (.ofAdd 1) := by
  apply (Monoid.CoprodI.finTwoEquivCoprod _).injective
  rw [finTwoEquivCoprod_psl2zEquivCoprodI, psl2zEquivCoprod_coe_R,
    Monoid.CoprodI.finTwoEquivCoprod_of_one]
  -- `psl2zCoprodOrder 0 = 2` and `psl2zCoprodOrder 1 = 3` hold definitionally.
  rfl

/-- {name}`psl2zEquivCoprodI` maps the cusp translation {name}`T` to
{lean}`(Monoid.CoprodI.of (i := (0 : Fin 2)) (Multiplicative.ofAdd 1) * Monoid.CoprodI.of (i := (1 : Fin 2)) (Multiplicative.ofAdd 1) : Monoid.CoprodI fun i : Fin 2 ↦ Multiplicative (ZMod (psl2zCoprodOrder i)))`.
-/
@[simp]
theorem psl2zEquivCoprodI_coe_T :
    psl2zEquivCoprodI (T : PSL(2, ℤ)) =
      Monoid.CoprodI.of (i := (0 : Fin 2)) (.ofAdd 1) *
        Monoid.CoprodI.of (i := (1 : Fin 2)) (.ofAdd 1) := by
  rw [← coe_S_mul_coe_R]
  simp [-coe_S_mul_coe_R]

/-- {name}`psl2zEquivCoprodI` maps $`U = S \cdot T^{-1}` to
{lean}`(Monoid.CoprodI.of (i := (0 : Fin 2)) (Multiplicative.ofAdd 1) * Monoid.CoprodI.of (i := (1 : Fin 2)) (Multiplicative.ofAdd (-1)) * Monoid.CoprodI.of (i := (0 : Fin 2)) (Multiplicative.ofAdd 1) : Monoid.CoprodI fun i : Fin 2 ↦ Multiplicative (ZMod (psl2zCoprodOrder i)))`.
-/
@[simp]
theorem psl2zEquivCoprodI_coe_U :
    psl2zEquivCoprodI (U : PSL(2, ℤ)) =
      Monoid.CoprodI.of (i := (0 : Fin 2)) (.ofAdd 1) *
        Monoid.CoprodI.of (i := (1 : Fin 2)) (.ofAdd (-1)) *
        Monoid.CoprodI.of (i := (0 : Fin 2)) (.ofAdd 1) := by
  rw [← coe_S_mul_coe_R_inv_mul_coe_S_inv]
  simp

/-- The inverse of {name}`psl2zEquivCoprodI` maps the generator at {lean}`0 : Fin 2` to {name}`S`.
-/
@[simp]
theorem psl2zEquivCoprodI_symm_of_zero_ofAdd_one :
    psl2zEquivCoprodI.symm (Monoid.CoprodI.of (i := (0 : Fin 2)) (.ofAdd 1)) =
      (S : PSL(2, ℤ)) :=
  psl2zEquivCoprodI.symm_apply_eq.mpr psl2zEquivCoprodI_coe_S.symm

/-- The inverse of {name}`psl2zEquivCoprodI` maps the generator at {lean}`1 : Fin 2` to {name}`R`.
-/
@[simp]
theorem psl2zEquivCoprodI_symm_of_one_ofAdd_one :
    psl2zEquivCoprodI.symm (Monoid.CoprodI.of (i := (1 : Fin 2)) (.ofAdd 1)) =
      (R : PSL(2, ℤ)) :=
  psl2zEquivCoprodI.symm_apply_eq.mpr psl2zEquivCoprodI_coe_R.symm

/-- The inverse of {name}`psl2zEquivCoprodI` maps
{lean}`Multiplicative.ofAdd (k : ZMod (psl2zCoprodOrder 0))` at {lean}`0 : Fin 2` to $`S^k`. -/
@[simp]
theorem psl2zEquivCoprodI_symm_of_zero_ofAdd_intCast (k : ℤ) :
    psl2zEquivCoprodI.symm
        (Monoid.CoprodI.of (i := (0 : Fin 2)) (.ofAdd (k : ZMod (psl2zCoprodOrder 0)))) =
      (S : PSL(2, ℤ)) ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow,
    psl2zEquivCoprodI_symm_of_zero_ofAdd_one]

/-- The inverse of {name}`psl2zEquivCoprodI` maps
{lean}`Multiplicative.ofAdd (k : ZMod (psl2zCoprodOrder 1))` at {lean}`1 : Fin 2` to $`R^k`. -/
@[simp]
theorem psl2zEquivCoprodI_symm_of_one_ofAdd_intCast (k : ℤ) :
    psl2zEquivCoprodI.symm
        (Monoid.CoprodI.of (i := (1 : Fin 2)) (.ofAdd (k : ZMod (psl2zCoprodOrder 1)))) =
      (R : PSL(2, ℤ)) ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow,
    psl2zEquivCoprodI_symm_of_one_ofAdd_one]

/-! ### Subgroup index divisibility for torsion-free subgroups -/

/-- If $`\Gamma \le \operatorname{PSL}(2, \mathbb{Z})` contains no nontrivial element of finite
order, then {lean}`6 ∣ Γ.index` (including when {lean}`Γ` has infinite index, where
{lean}`Γ.index = 0`). -/
theorem _root_.Subgroup.six_dvd_index_of_forall_isOfFinOrder_eq_one_psl2z (Γ : Subgroup PSL(2, ℤ))
    (hΓ : ∀ g ∈ Γ, IsOfFinOrder g → g = 1) :
    6 ∣ Γ.index := by
  have h2 : 2 ∣ Γ.index := by
    have h := Γ.orderOf_dvd_index_of_forall_isOfFinOrder_eq_one hΓ isOfFinOrder_coe_S
    rwa [orderOf_coe_S] at h
  have h3 : 3 ∣ Γ.index := by
    have h := Γ.orderOf_dvd_index_of_forall_isOfFinOrder_eq_one hΓ isOfFinOrder_coe_R
    rwa [orderOf_coe_R] at h
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3

/-- If $`\Gamma \le \operatorname{PSL}(2, \mathbb{Z})` is torsion-free, then {lean}`6 ∣ Γ.index`. -/
theorem _root_.Subgroup.six_dvd_index_of_isMulTorsionFree_psl2z (Γ : Subgroup PSL(2, ℤ))
    [IsMulTorsionFree Γ] :
    6 ∣ Γ.index :=
  Γ.six_dvd_index_of_forall_isOfFinOrder_eq_one_psl2z
    fun _ hg hg_fin ↦ Γ.toSubmonoid.eq_one_of_isOfFinOrder_mem hg hg_fin

end TauCeti.ModularGroup
