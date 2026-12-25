/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.Perm.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric group on three points is the dihedral group of order six

The transposition $`\sigma = (0 1)` and the cycle $`\tau = (0 1 2) = \operatorname{finRotate}(3)`
generate $`S_3` ({name}`TauCeti.closure_finRotate_swap_eq_top`). The two involutions $`\sigma` and
$`\sigma \tau` therefore generate it too, and their product is $`\tau`, of order three, so the
recognition criterion {name}`TauCeti.dihedralGroupMulEquiv` identifies $`S_3` with
{lean}`DihedralGroup 3`: the rotation $`r(i)` goes to $`\tau^i` and the reflection
$`\operatorname{sr}(i)` to $`\sigma \tau^i`. This is the identification under which character tables
computed for {lean}`DihedralGroup 3` are read as character tables of $`S_3`.

## Main definitions

* {forward}`TauCeti.dihedralGroupThreeMulEquivPerm`: the isomorphism
  {lean}`DihedralGroup 3 ≃* Equiv.Perm (Fin 3)` sending {lean}`DihedralGroup.r (1 : ZMod 3)` to
  $`\tau` and $`\operatorname{sr}(0)` to $`\sigma`.

## Main results

* {forward}`TauCeti.dihedralGroupThreeMulEquivPerm_r` and
  {forward}`TauCeti.dihedralGroupThreeMulEquivPerm_sr`: the images of the rotations and reflections.
* {forward}`TauCeti.dihedralGroupThreeMulEquivPerm_r_two` and
  {forward}`TauCeti.dihedralGroupThreeMulEquivPerm_sr_two`: the images of
  {lean}`DihedralGroup.r (2 : ZMod 3)` and $`\operatorname{sr}(2)`, written as conjugates of $`\tau`
  and $`\sigma`.
-/

public section

namespace TauCeti

/-- The two involutions $`\sigma` and $`\sigma \tau` generate $`S_3`. -/
private theorem closure_swap_swap_mul_finRotate :
    Subgroup.closure {Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 1 * finRotate 3} = ⊤ := by
  rw [eq_top_iff, ← closure_finRotate_swap_eq_top, Subgroup.closure_le]
  have hσ : Equiv.swap (0 : Fin 3) 1 ∈
      Subgroup.closure {Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 1 * finRotate 3} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hστ : Equiv.swap (0 : Fin 3) 1 * finRotate 3 ∈
      Subgroup.closure {Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 1 * finRotate 3} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  rintro g (rfl | rfl)
  · have h := mul_mem hσ hστ
    rwa [Equiv.swap_mul_self_mul] at h
  · exact hσ

/-- *The dihedral group of order six is $`S_3`*: the isomorphism sending the rotation
{lean}`DihedralGroup.r (1 : ZMod 3)` to $`\tau = (0 1 2)` and the reflection $`\operatorname{sr}(0)`
to $`\sigma = (0 1)`, so that $`r i \mapsto \tau^i` and $`sr i \mapsto \sigma \tau^i`. -/
noncomputable def dihedralGroupThreeMulEquivPerm : DihedralGroup 3 ≃* Equiv.Perm (Fin 3) :=
  dihedralGroupMulEquiv (s := Equiv.swap 0 1) (t := Equiv.swap 0 1 * finRotate 3)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [Equiv.swap_mul_self_mul]; exact orderOf_eq_prime (by decide) (by decide))
    closure_swap_swap_mul_finRotate

/-- The rotation $`r(i)` goes to $`\tau^i`. -/
@[simp]
theorem dihedralGroupThreeMulEquivPerm_r (i : ZMod 3) :
    dihedralGroupThreeMulEquivPerm (.r i) = finRotate 3 ^ (i.cast : ℤ) := by
  rw [dihedralGroupThreeMulEquivPerm, dihedralGroupMulEquiv_apply, dihedralHom_r,
    Equiv.swap_mul_self_mul]

/-- The reflection $`\operatorname{sr}(i)` goes to $`\sigma \tau^i`. -/
@[simp]
theorem dihedralGroupThreeMulEquivPerm_sr (i : ZMod 3) :
    dihedralGroupThreeMulEquivPerm (.sr i) = Equiv.swap 0 1 * finRotate 3 ^ (i.cast : ℤ) := by
  rw [dihedralGroupThreeMulEquivPerm, dihedralGroupMulEquiv_apply, dihedralHom_sr,
    Equiv.swap_mul_self_mul]

/-- The rotation {lean}`DihedralGroup.r (2 : ZMod 3)` goes to the conjugate
$`\sigma \tau \sigma^{-1}` of $`\tau`. -/
theorem dihedralGroupThreeMulEquivPerm_r_two :
    dihedralGroupThreeMulEquivPerm (.r 2) =
      Equiv.swap 0 1 * finRotate 3 * (Equiv.swap 0 1)⁻¹ := by
  rw [dihedralGroupThreeMulEquivPerm_r]
  decide

/-- The reflection $`\operatorname{sr}(2)` goes to the conjugate $`(1 2) \sigma (1 2)^{-1}` of
$`\sigma`. -/
theorem dihedralGroupThreeMulEquivPerm_sr_two :
    dihedralGroupThreeMulEquivPerm (.sr 2) =
      Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ := by
  rw [dihedralGroupThreeMulEquivPerm_sr]
  decide

end TauCeti
