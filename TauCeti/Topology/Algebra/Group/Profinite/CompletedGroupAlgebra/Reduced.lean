/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduced completed group algebras

The completed group algebra $`R[[\Gamma]] = \lim_U R[\Gamma / U]` is an inverse limit of group
algebras of finite-level quotients, and an element of it is zero once all of its projections are. A
nilpotent element has nilpotent projections, so $`R[[\Gamma]]` is reduced as soon as every level
$`R[\Gamma / U]` is ({forward}`TauCeti.completedGroupAlgebra.isReduced_of_isReduced_monoidAlgebra`).

The group algebra of a commutative group over a domain of characteristic zero is reduced
({name}`MonoidAlgebra.isReduced_iff_forall_pow_eq_one_imp_eq_one`). So for a commutative topological
group $`\Gamma` and a domain $`O` of characteristic zero, such as $`\mathbb{Z}_p` or the ring of
integers of a finite extension of $`\mathbb{Q}_p`, the completed group algebra $`O[[\Gamma]]` is
reduced ({forward}`TauCeti.completedGroupAlgebra.instIsReduced`). This holds whatever the torsion of
$`\Gamma`: for a profinite abelian group $`\Gamma` with nontrivial finite torsion subgroup
$`\Delta`, $`O[[\Gamma]]` is not a domain, but it has no nonzero nilpotents. It fails in positive
characteristic, where $`\mathbb{F}_p[\mathbb{Z}/p] \cong \mathbb{F}_p[T] / (T^p)` is not reduced.
Commutativity of $`\Gamma` cannot be dropped in general either:
$`\mathbb{Q}[S_3] \cong \mathbb{Q} \times \mathbb{Q} \times M_2(\mathbb{Q})` has nonzero nilpotents
(although some noncommutative finite groups, such as the quaternion group, do have reduced rational
group algebras).

## Main results

* {forward}`TauCeti.completedGroupAlgebra.isReduced_of_isReduced_monoidAlgebra`: $`R[[\Gamma]]` is
  reduced when every $`R[\Gamma / U]` is.
* {forward}`TauCeti.completedGroupAlgebra.instIsReduced`: $`O[[\Gamma]]` is reduced for a
  commutative $`\Gamma` and a domain $`O` of characteristic zero.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, §2.1.1, p. 3.
-/

public section

namespace TauCeti.completedGroupAlgebra

variable (R : Type*) [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- *A completed group algebra is reduced when its finite levels are.* If every group algebra
$`R[\Gamma / U]` of an open normal quotient is reduced, then so is $`R[[\Gamma]]`. -/
theorem isReduced_of_isReduced_monoidAlgebra
    (h : ∀ U : OpenNormalSubgroup Γ, IsReduced (MonoidAlgebra R (Γ ⧸ U.toSubgroup))) :
    IsReduced (completedGroupAlgebra R Γ) := by
  -- `R[[Γ]]` embeds in the product of its levels, which is reduced.
  exact isReduced_of_injective (AlgHom.pi fun U ↦ proj R Γ U)
    fun _ _ hxy ↦ ext fun U ↦ congrFun hxy U

open scoped IsMulCommutative in
/-- *The completed group algebra of a commutative group over a domain of characteristic zero is
reduced.* -/
instance instIsReduced [IsDomain R] [CharZero R] [IsMulCommutative Γ] :
    IsReduced (completedGroupAlgebra R Γ) :=
  isReduced_of_isReduced_monoidAlgebra R fun U ↦ by
    have := (QuotientGroup.mk'_surjective U.toSubgroup).isMulCommutative
    exact (MonoidAlgebra.isReduced_iff_forall_pow_eq_one_imp_eq_one R _ 1).mpr fun g hg ↦ by
      rwa [pow_one] at hg

end TauCeti.completedGroupAlgebra
