/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.NatCast
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.Topology.Algebra.Group.Profinite.Order
import Mathlib.Data.Nat.Factorial.NatCast
import scripts.DocRoles

set_option doc.verso true

/-!
# Indices of open subgroups of pro-order prime to $`\mathcal{l}` are units

Let $`K` be a compact group, such as a profinite group, and $`\mathcal{l}` a prime whose exponent in
the supernatural order $`\operatorname{profiniteOrder}(K)` is zero. Every open subgroup $`U` of $`K`
has finite index, and that index divides the order of the finite continuous quotient $`K / N` by the
normal core $`N` of $`U`, so it is prime to $`\mathcal{l}`. Consequently, for a commutative ring
$`\Lambda` in which $`\mathcal{l}` is nilpotent (that is, $`\mathcal{l}^m \Lambda = 0` for some
$`m`, an $`\mathcal{l}`-power-torsion ring), the index of every open subgroup is a unit of
$`\Lambda`. The same holds for the relative index $`[L : U]` of $`U` in any subgroup
$`L \supseteq U`, which divides $`[K : U]`. For an open normal subgroup the index is the order
{name}`Nat.card` of the finite quotient $`K / U` ({name}`Subgroup.index_eq_card`).

Over a nonzero commutative ring in which $`\mathcal{l}` is nilpotent the converse also holds: if
every open subgroup has invertible index, then $`\mathcal{l}` has exponent zero in the supernatural
order.

These are the normalising constants of finite-level averaging with coefficients in $`\Lambda`: the
normalised Haar measure on $`K` gives a coset of an open subgroup $`U` the volume $`[K : U]^{-1}`.

## Main results

* {forward}`TauCeti.profiniteOrder_apply_eq_zero_iff_forall_openSubgroup`: $`\mathcal{l}` has
  exponent zero in the supernatural order of a compact group exactly when it divides the index of no
  open subgroup.
* {forward}`OpenSubgroup.not_dvd_relIndex_of_profiniteOrder_apply_eq_zero`: the same for the
  relative index of an open subgroup in an overgroup.
* {forward}`OpenSubgroup.isUnit_index_of_profiniteOrder_apply_eq_zero` and
  {forward}`OpenSubgroup.isUnit_relIndex_of_profiniteOrder_apply_eq_zero`: these indices are units
  of every commutative ring in which $`\mathcal{l}` is nilpotent.
* {forward}`TauCeti.profiniteOrder_apply_eq_zero_iff_forall_isUnit_index`: over a nonzero
  commutative ring in which $`\mathcal{l}` is nilpotent, the indices of all open subgroups are units
  exactly when $`\mathcal{l}` has exponent zero.

## References

* P. Scholze, _Étale cohomology of diamonds_, Proposition 24.2 and its proof.
-/

public section

namespace TauCeti

variable {K : Type*} [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K]
  {ℓ : Nat.Primes}

/-- A prime {lean}`ℓ` has exponent zero in the supernatural order of a compact group exactly when it
divides the index of no open subgroup. -/
theorem profiniteOrder_apply_eq_zero_iff_forall_openSubgroup :
    profiniteOrder K ℓ = 0 ↔ ∀ U : OpenSubgroup K, ¬ (ℓ : ℕ) ∣ U.toSubgroup.index := by
  rw [profiniteOrder_apply_eq_zero_iff]
  refine ⟨fun h U hdvd ↦ ?_, fun h N ↦ h N.toOpenSubgroup⟩
  obtain ⟨N, hNU, -⟩ := U.exists_openNormalSubgroup_le
  exact h N (hdvd.trans (Subgroup.index_dvd_of_le hNU))

/-- If a prime {lean}`ℓ` has exponent zero in the supernatural order of a compact group, it does not
divide the relative index of an open subgroup {lean}`U` in any subgroup containing {lean}`U`. -/
theorem _root_.OpenSubgroup.not_dvd_relIndex_of_profiniteOrder_apply_eq_zero (U : OpenSubgroup K)
    (h : profiniteOrder K ℓ = 0) {L : Subgroup K} (hUL : U.toSubgroup ≤ L) :
    ¬ (ℓ : ℕ) ∣ U.toSubgroup.relIndex L := fun hdvd ↦
  profiniteOrder_apply_eq_zero_iff_forall_openSubgroup.mp h U
    (hdvd.trans (Subgroup.relIndex_dvd_index_of_le hUL))

variable {Λ : Type*} [CommRing Λ]

/-- *Indices of open subgroups of pro-order prime to {lean}`ℓ` are units.* If a prime {lean}`ℓ` has
exponent zero in the supernatural order of a compact group {lean}`K` and {lean}`ℓ` is nilpotent in
{lean}`Λ`, the index of every open subgroup of {lean}`K` is a unit of {lean}`Λ`. -/
theorem _root_.OpenSubgroup.isUnit_index_of_profiniteOrder_apply_eq_zero (U : OpenSubgroup K)
    (h : profiniteOrder K ℓ = 0) (hΛ : IsNilpotent ((ℓ : ℕ) : Λ)) :
    IsUnit (U.toSubgroup.index : Λ) :=
  IsUnit.natCast_of_isNilpotent_of_coprime hΛ
    (ℓ.prop.coprime_iff_not_dvd.mpr (profiniteOrder_apply_eq_zero_iff_forall_openSubgroup.mp h U))

/-- If a prime {lean}`ℓ` has exponent zero in the supernatural order of a compact group {lean}`K`
and {lean}`ℓ` is nilpotent in {lean}`Λ`, the relative index of an open subgroup {lean}`U` in any
subgroup containing {lean}`U` is a unit of {lean}`Λ`. -/
theorem _root_.OpenSubgroup.isUnit_relIndex_of_profiniteOrder_apply_eq_zero (U : OpenSubgroup K)
    (h : profiniteOrder K ℓ = 0) (hΛ : IsNilpotent ((ℓ : ℕ) : Λ)) {L : Subgroup K}
    (hUL : U.toSubgroup ≤ L) : IsUnit (U.toSubgroup.relIndex L : Λ) :=
  IsUnit.natCast_of_isNilpotent_of_coprime hΛ
    (ℓ.prop.coprime_iff_not_dvd.mpr (U.not_dvd_relIndex_of_profiniteOrder_apply_eq_zero h hUL))

/-- Over a nonzero commutative ring {lean}`Λ` in which a prime {lean}`ℓ` is nilpotent, the indices
of all open subgroups of a compact group {lean}`K` are units of {lean}`Λ` exactly when {lean}`ℓ` has
exponent zero in the supernatural order of {lean}`K`. -/
theorem profiniteOrder_apply_eq_zero_iff_forall_isUnit_index [Nontrivial Λ]
    (hΛ : IsNilpotent ((ℓ : ℕ) : Λ)) :
    profiniteOrder K ℓ = 0 ↔ ∀ U : OpenSubgroup K, IsUnit (U.toSubgroup.index : Λ) := by
  simp only [hΛ.isUnit_natCast_iff_not_dvd ℓ.prop]
  exact profiniteOrder_apply_eq_zero_iff_forall_openSubgroup

end TauCeti
