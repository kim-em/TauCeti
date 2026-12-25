/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Iwasawa
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Iwasawa
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Perfect
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Primitive
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Projective
import TauCeti.GroupTheory.NormalSubgroup.Perfect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Simplicity of the projective symplectic groups

The projective symplectic group $`\operatorname{PSp}_{2m}(K)` is the quotient of the standard
symplectic group $`\operatorname{Sp}_{2m}(K)` ({name}`TauCeti.GLSymplecticFin` applied to $`m` and
$`K`) by its centre. This file proves Iwasawa's theorem for it: in positive rank,
$`\operatorname{PSp}_{2m}(K)` is simple as soon as $`\operatorname{Sp}_{2m}(K)` is perfect.

The inputs are the action of $`\operatorname{Sp}_{2m}(K)` on the projective space
$`\mathbb{P}_K(\operatorname{Fin}(m + m) \to K)`: it is primitive
({name}`TauCeti.GLSymplecticFin.isPreprimitive`), its kernel is the centre
({name}`TauCeti.GLSymplecticFin.forall_projective_smul_eq_iff_mem_center`), and the groups of
symplectic transvections along the points form an Iwasawa structure
({name}`TauCeti.GLSymplecticFin.iwasawaStructure`). When $`\operatorname{Sp}_{2m}(K)` is perfect,
the generic central-quotient criterion
{name}`MulAction.IwasawaStructure.isSimpleGroup_quotient_center` then shows that the quotient by the
centre is simple. The group is nontrivial in positive rank because its central quotient is
({name}`TauCeti.GLSymplecticFin.instNontrivialQuotientCenter`).

Combined with the perfectness results of
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Perfect`, this gives the
classical cases: $`\operatorname{PSp}_{2m}(K)` is simple for $`m \ge 2` unless $`m = 2` and
$`K = \mathbb{F}_2`, and $`\operatorname{PSp}_2(K) = \operatorname{PSL}_2(K)` is simple over a field
with a nonzero element whose square is not one.

## Main results

* {forward}`TauCeti.GLSymplecticFin.le_center_of_normal_of_ne_top` shows that every proper normal
  subgroup of a perfect symplectic group is central.
* {forward}`TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center`: $`\operatorname{PSp}_{2m}(K)` is
  simple when $`\operatorname{Sp}_{2m}(K)` is perfect and $`m \ne 0`.
* {forward}`TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center_of_two_le` and
  {forward}`TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center_of_sq_ne_one`: the classical
  cases.

## References

* K. Iwasawa, _Über die Einfachheit der speziellen projektiven Gruppen_, Proc. Imp. Acad. Tokyo
  *17* (1941), 57--59.
* E. Artin, _Geometric Algebra_ (1957), Chapter III, §§4--6, and Chapter IV, §1.
* D. E. Taylor, _The Geometry of the Classical Groups_ (1992), Chapter 8.
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace TauCeti.GLSymplecticFin

universe u

variable {K : Type u} [Field K] {m : ℕ}

/-- *Iwasawa's theorem for the projective symplectic group.* In positive rank, the quotient
$`\operatorname{PSp}_{2m}(K)` of the symplectic group by its centre is simple as soon as
$`\operatorname{Sp}_{2m}(K)` is perfect. -/
theorem isSimpleGroup_quotient_center [NeZero m] (h : commutator (GLSymplecticFin m K) = ⊤) :
    IsSimpleGroup (GLSymplecticFin m K ⧸ Subgroup.center (GLSymplecticFin m K)) :=
  have : Group.IsPerfect (GLSymplecticFin m K) := ⟨h⟩
  have : Nontrivial (GLSymplecticFin m K) :=
    (QuotientGroup.mk'_surjective (Subgroup.center (GLSymplecticFin m K))).nontrivial
  iwasawaStructure.isSimpleGroup_quotient_center fun g hg ↦
    (forall_projective_smul_eq_iff_mem_center g).mp hg

/-- Every proper normal subgroup of a perfect symplectic group is contained in its centre. -/
theorem le_center_of_normal_of_ne_top (hperfect : commutator (GLSymplecticFin m K) = ⊤)
    (N : Subgroup (GLSymplecticFin m K)) [N.Normal] (hN : N ≠ ⊤) :
    N ≤ Subgroup.center (GLSymplecticFin m K) := by
  by_cases hm : m = 0
  · subst m
    have := subsingleton_zero K
    exact (hN (Subsingleton.elim _ _)).elim
  have : NeZero m := ⟨hm⟩
  have : Group.IsPerfect (GLSymplecticFin m K) := ⟨hperfect⟩
  have := isSimpleGroup_quotient_center hperfect
  by_contra h
  exact hN (Subgroup.Normal.eq_top_of_not_le_center N h)

/-- *$`\operatorname{PSp}_{2m}(K)` is simple for $`m \ge 2` unless $`m = 2` and
$`K = \mathbb{F}_2`.* The second hypothesis says that the rank is at least three or the field has an
element other than $`0` and $`1`. -/
theorem isSimpleGroup_quotient_center_of_two_le (hm : 2 ≤ m)
    (hK : 3 ≤ m ∨ ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    IsSimpleGroup (GLSymplecticFin m K ⧸ Subgroup.center (GLSymplecticFin m K)) :=
  have : NeZero m := ⟨by omega⟩
  isSimpleGroup_quotient_center (commutator_eq_top_of_two_le hm hK)

/-- *$`\operatorname{PSp}_{2m}(K)` is simple in every positive rank* over a field with a nonzero
element whose square is not one, for example a field with at least four elements. -/
theorem isSimpleGroup_quotient_center_of_sq_ne_one [NeZero m] {a : K} (ha : a ≠ 0)
    (hasq : a ^ 2 ≠ 1) :
    IsSimpleGroup (GLSymplecticFin m K ⧸ Subgroup.center (GLSymplecticFin m K)) :=
  isSimpleGroup_quotient_center (commutator_eq_top ha hasq)

end TauCeti.GLSymplecticFin
