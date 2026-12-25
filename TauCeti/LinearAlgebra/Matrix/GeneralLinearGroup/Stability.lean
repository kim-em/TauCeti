/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Injective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Surjective
import Mathlib.LinearAlgebra.Matrix.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# General linear stability theorems and finite-rank descriptions of $`K_1`

Over a possibly noncommutative ring $`R` of Bass stable range at most $`s`
({name}`TauCeti.HasStableRangeLE` $`R` $`s`), Bass's surjective stability
({name}`TauCeti.surjective_stability`) and Vaserstein's injective stability
({name}`TauCeti.injective_stability`) capture algebraic $`K_1(R)` and the commutator subgroup
$`[\operatorname{GL}_n(R), \operatorname{GL}_n(R)]` already in finite rank:

* *Surjective $`K_1`-stability ($`s \le n`).* The canonical homomorphism
  {name (full := TauCeti.AlgebraicK1.mk)}`AlgebraicK1.mk` $`R` $`n` :
  $`\operatorname{GL}(n, R) \to_{*} K_1(R)` is surjective, yielding
  $`\operatorname{GL}(n, R) / \ker(\operatorname{AlgebraicK1.mk}(R, n)) \simeq_{*} K_1(R)`
  already at the boundary $`n = s` where injective stability need not yet hold.
  In stable range at most $`1` this says that every class of $`K_1(R)` is the class of an
  invertible $`1 \times 1` matrix.
* *Injective $`K_1`-stability ($`s + 1 \le n`).* The kernel of
  {name (full := TauCeti.AlgebraicK1.mk)}`AlgebraicK1.mk` $`R` $`n` equals
  $`\operatorname{elementarySubgroup}(n, R)`, yielding
  $`\operatorname{GL}(n, R) / \operatorname{elementarySubgroup}(n, R) \simeq_{*} K_1(R)` and
  $`\operatorname{commutator}(\operatorname{GL}(n, R)) \le \operatorname{elementarySubgroup}(n, R)`.
* *Commutator and abelianization identification ($`\max 3 (s + 1) \le n`).* Combining with
  {name (full := TauCeti.elementarySubgroup_le_commutator)}`elementarySubgroup_le_commutator` gives
  $`\operatorname{elementarySubgroup}(n, R) = \operatorname{commutator}(\operatorname{GL}(n, R))`
  and $`\operatorname{Abelianization}(\operatorname{GL}(n, R)) \simeq_{*} K_1(R)`.

## Main definitions

* {forward}`TauCeti.AlgebraicK1.quotientKerMkEquiv`:
  $`\operatorname{GL}(n, R) / \ker(\operatorname{AlgebraicK1.mk}(R, n)) \simeq_{*} K_1(R)`
  for $`s \le n`.
* {forward}`TauCeti.AlgebraicK1.quotientFinElementarySubgroupEquiv`:
  $`\operatorname{GL}(n, R) / \operatorname{elementarySubgroup}(n, R) \simeq_{*} K_1(R)` for
  $`s + 1 \le n`.
* {forward}`TauCeti.AlgebraicK1.abelianizationFinEquiv`:
  $`\operatorname{Abelianization}(\operatorname{GL}(n, R)) \simeq_{*} K_1(R)`
  for $`\max 3 (s + 1) \le n`.

## Main results

* {forward}`TauCeti.AlgebraicK1.mk_surjective`,
  {forward}`TauCeti.AlgebraicK1.ker_mk_eq_elementarySubgroup`: finite-rank surjectivity and kernel
  identification for {name (full := TauCeti.AlgebraicK1.mk)}`AlgebraicK1.mk` in the stable range.
* {forward}`TauCeti.AlgebraicK1.ofUnits_surjective`: if $`R` has stable range at most $`1`, every
  class in $`K_1(R)` is represented by a unit of $`R`.
* {forward}`TauCeti.commutator_le_elementarySubgroup_of_hasStableRangeLE`,
  {forward}`TauCeti.elementarySubgroup_eq_commutator_of_hasStableRangeLE`: finite-rank commutator
  descriptions in the stable range.

## References

* H. Bass, _Algebraic K-Theory_, W. A. Benjamin (1968), Chapter V, §3–§4.
* L. N. Vaserstein, _On the stabilization of the general linear group over a ring_, Mathematics of
  the USSR-Sbornik 8 (1969), 383–400.
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Remark 1.2.5 and Exercise 1.3.
-/

public section

noncomputable section

open Matrix

open scoped commutatorElement

namespace TauCeti

/-! ## Finite-rank descriptions of $`K_1` and commutator subgroups -/

namespace AlgebraicK1

/-- *Surjective $`K_1`-stability:* if {lean}`R` has Bass stable range at most {lean}`s` and
$`s \le n`, the canonical homomorphism {lean}`AlgebraicK1.mk R n : GL (Fin n) R →* AlgebraicK1 R` is
surjective. -/
theorem mk_surjective {R : Type*} [Ring R] {s n : ℕ} (hR : HasStableRangeLE R s) (hn : s ≤ n) :
    Function.Surjective (mk R n) := by
  intro x
  obtain ⟨m, u, rfl⟩ := exists_mk x
  rcases le_total m n with hmn | hnm
  · exact ⟨stabilizeGL R hmn u, mk_stabilizeGL hmn u⟩
  · let φ := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hnm))
    obtain ⟨h, e, he, hge⟩ := surjective_stability s hR (Fin n) (Fin (m - n)) (by simpa using hn)
      (φ.symm.reindexGL R u)
    have hge' : φ.symm.reindexGL R u = fromBlocksGL (h, (1 : GL (Fin (m - n)) R)) * e :=
      Units.ext (by simpa using hge)
    have hu : u = stabilizeGL R hnm h * φ.reindexGL R e := by
      calc u = φ.reindexGL R (φ.symm.reindexGL R u) := by simp
        _ = φ.reindexGL R (fromBlocksGL (h, 1)) * φ.reindexGL R e := by rw [hge', map_mul]
        _ = stabilizeGL R hnm h * φ.reindexGL R e := by rw [← stabilizeGL_apply]
    refine ⟨h, ?_⟩
    rw [hu, map_mul, mk_stabilizeGL hnm h,
      elementarySubgroup_le_ker_mk m ((φ.reindexGL_mem_elementarySubgroup_iff).mpr he), mul_one]

/-- Over a ring of Bass stable range at most one, every algebraic $`K_1` class comes from a unit.
This is the size-one case of surjective stability (Weibel, Chapter III, Remark 1.2.5). -/
theorem ofUnits_surjective {R : Type*} [Ring R] (hR : HasStableRangeLE R 1) :
    Function.Surjective (ofUnits R) := by
  intro x
  obtain ⟨g, hg⟩ := mk_surjective hR (n := 1) le_rfl x
  let e := Matrix.uniqueRingEquiv (m := Fin 1) (A := R)
  refine ⟨Units.map e.toMonoidHom g, ?_⟩
  rw [ofUnits_apply, ← hg]
  congr 1
  apply Units.ext
  ext i j
  have hi : i = default := Subsingleton.elim _ _
  have hj : j = default := Subsingleton.elim _ _
  simp only [hi, hj, Matrix.GeneralLinearGroup.coe_scalar, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Matrix.scalar_apply]
  exact Matrix.uniqueRingEquiv_apply _

/-- When {lean}`R` has Bass stable range at most {lean}`s` and $`s \le n` (including at the boundary
$`n = s` where injective stability need not yet hold), $`K_1(R)` is the quotient of
{lean}`GL (Fin n) R` by the actual kernel {lean}`(AlgebraicK1.mk R n).ker`. -/
def quotientKerMkEquiv {R : Type*} [Ring R] {s n : ℕ} (hR : HasStableRangeLE R s) (hn : s ≤ n) :
    GL (Fin n) R ⧸ (mk R n).ker ≃* AlgebraicK1 R :=
  QuotientGroup.quotientKerEquivOfSurjective (mk R n) (mk_surjective hR hn)

/-- {name}`AlgebraicK1.quotientKerMkEquiv` sends the coset of {lean}`u` to
{lean}`AlgebraicK1.mk R n u`. -/
@[simp]
theorem quotientKerMkEquiv_mk {R : Type*} [Ring R] {s n : ℕ} (hR : HasStableRangeLE R s)
    (hn : s ≤ n) (u : GL (Fin n) R) :
    quotientKerMkEquiv hR hn (QuotientGroup.mk u) = mk R n u :=
  (rfl)

/-- *Injective $`K_1`-stability:* if {lean}`R` has Bass stable range at most {lean}`s` and
$`s + 1 \le n`, the kernel of {lean}`AlgebraicK1.mk R n` equals
{lean}`elementarySubgroup (Fin n) R`. -/
theorem ker_mk_eq_elementarySubgroup {R : Type*} [Ring R] {s n : ℕ} (hR : HasStableRangeLE R s)
    (hn : s + 1 ≤ n) :
    (mk R n).ker = TauCeti.elementarySubgroup (Fin n) R := by
  refine le_antisymm (fun u hu ↦ ?_) (elementarySubgroup_le_ker_mk n)
  rw [MonoidHom.mem_ker, mk_eq_one_iff] at hu
  obtain ⟨k, hnk, hu⟩ := hu
  let φ := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hnk))
  have hU : φ.symm.reindexGL R (stabilizeGL R hnk u) =
      fromBlocksGL (u, (1 : GL (Fin (k - n)) R)) := by
    rw [stabilizeGL_apply hnk u]
    exact Equiv.reindexGL_symm_apply_reindexGL φ R _
  exact injective_stability s hR (Fin n) (Fin (k - n)) (by simpa using hn) u
    (φ.symm.reindexGL R (stabilizeGL R hnk u)) (by simp [hU])
    ((φ.symm.reindexGL_mem_elementarySubgroup_iff).mpr hu)

/-- When {lean}`R` has Bass stable range at most {lean}`s` and $`s + 1 \le n`, algebraic $`K_1(R)`
is canonically isomorphic to {lean}`GL (Fin n) R ⧸ elementarySubgroup (Fin n) R` (with normality
provided by {name}`TauCeti.elementarySubgroup_normal_of_hasStableRangeLE`). -/
def quotientFinElementarySubgroupEquiv {R : Type*} [Ring R] {s n : ℕ}
    [(TauCeti.elementarySubgroup (Fin n) R).Normal]
    (hR : HasStableRangeLE R s) (hn : s + 1 ≤ n) :
    GL (Fin n) R ⧸ TauCeti.elementarySubgroup (Fin n) R ≃* AlgebraicK1 R :=
  (QuotientGroup.quotientMulEquivOfEq (ker_mk_eq_elementarySubgroup hR hn).symm).trans
    (quotientKerMkEquiv hR (Nat.le_of_succ_le hn))

/-- {name}`AlgebraicK1.quotientFinElementarySubgroupEquiv` sends the coset of {lean}`u` to
{lean}`AlgebraicK1.mk R n u`. -/
@[simp]
theorem quotientFinElementarySubgroupEquiv_mk {R : Type*} [Ring R] {s n : ℕ}
    [(TauCeti.elementarySubgroup (Fin n) R).Normal]
    (hR : HasStableRangeLE R s) (hn : s + 1 ≤ n) (u : GL (Fin n) R) :
    quotientFinElementarySubgroupEquiv hR hn (QuotientGroup.mk u) = mk R n u :=
  (rfl)

end AlgebraicK1

/-- When {lean}`R` has Bass stable range at most {lean}`s` and {lean}`s + 1 ≤ Fintype.card n`, the
commutator subgroup of {lean}`GL n R` is contained in {lean}`elementarySubgroup n R`. -/
theorem commutator_le_elementarySubgroup_of_hasStableRangeLE {R n : Type*} [Ring R] [Fintype n]
    [DecidableEq n] {s : ℕ} (hR : HasStableRangeLE R s) (hn : s + 1 ≤ Fintype.card n) :
    commutator (GL n R) ≤ elementarySubgroup n R :=
  Subgroup.commutator_le.mpr fun u _ v _ ↦
    injective_stability s hR n n hn ⁅u, v⁆ (fromBlocksGL (⁅u, v⁆, 1)) (by simp)
      (fromBlocksGL_commutatorElement_mem_elementarySubgroup u v)

/-- When {lean}`R` has Bass stable range at most {lean}`s` and
{lean}`max 3 (s + 1) ≤ Fintype.card n`, the elementary subgroup {lean}`elementarySubgroup n R`
equals the commutator subgroup of {lean}`GL n R`. -/
theorem elementarySubgroup_eq_commutator_of_hasStableRangeLE {R n : Type*} [Ring R] [Fintype n]
    [DecidableEq n] {s : ℕ} (hR : HasStableRangeLE R s)
    (hn : max 3 (s + 1) ≤ Fintype.card n) :
    elementarySubgroup n R = commutator (GL n R) :=
  le_antisymm (elementarySubgroup_le_commutator (le_of_max_le_left hn))
    (commutator_le_elementarySubgroup_of_hasStableRangeLE hR (le_of_max_le_right hn))

namespace AlgebraicK1

/-- When {lean}`R` has Bass stable range at most {lean}`s` and {lean}`max 3 (s + 1) ≤ n`, algebraic
$`K_1(R)` is canonically isomorphic to the abelianization of {lean}`GL (Fin n) R`. -/
def abelianizationFinEquiv {R : Type*} [Ring R] {s n : ℕ} (hR : HasStableRangeLE R s)
    (hn : max 3 (s + 1) ≤ n) :
    Group.Abelianization (GL (Fin n) R) ≃* AlgebraicK1 R :=
  have hker : commutator (GL (Fin n) R) = (mk R n).ker := by
    rw [ker_mk_eq_elementarySubgroup hR (le_of_max_le_right hn),
      elementarySubgroup_eq_commutator_of_hasStableRangeLE hR (by simpa using hn)]
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (quotientKerMkEquiv hR (Nat.le_of_succ_le (le_of_max_le_right hn)))

/-- {name}`AlgebraicK1.abelianizationFinEquiv` sends the abelianization class of {lean}`u` to
{lean}`AlgebraicK1.mk R n u`. -/
@[simp]
theorem abelianizationFinEquiv_of {R : Type*} [Ring R] {s n : ℕ} (hR : HasStableRangeLE R s)
    (hn : max 3 (s + 1) ≤ n) (u : GL (Fin n) R) :
    abelianizationFinEquiv hR hn (Group.Abelianization.of u) = mk R n u :=
  (rfl)

end AlgebraicK1

end TauCeti
