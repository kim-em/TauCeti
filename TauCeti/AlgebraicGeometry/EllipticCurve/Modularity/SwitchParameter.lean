/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.Algebra.Group.NodupMultiples
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import scripts.DocRoles

set_option doc.verso true

/-!
# The parameters of the elliptic prime switch

Let $`E` be a Weierstrass curve over a field $`K` of characteristic other than $`2` and $`n` a
natural number. For $`t \in K` with $`\Psi_2\mathrm{Sq}(t) \ne 0` let $`B_t`, the twist
{name}`WeierstrassCurve.quadraticTwistAt` of $`E` at $`t`, be the quadratic twist of $`E` on which
the abscissa $`t` is rational, with its marked point $`R_t`
({name}`WeierstrassCurve.quadraticTwistAtPoint` of $`E`), and put $`S_t = n R_t`. For
$`E : y^2 = h(x)` this is the twist $`h(t) y^2 = h(x)` with $`R_t = (t, 1)`.

The _switch parameters_ are the $`t` with $`\Psi_2\mathrm{Sq}(t) \ne 0` at which the five points
$`O, R_t, -R_t, S_t, -S_t` of $`B_t` are pairwise distinct
({forward}`WeierstrassCurve.switchParameterSet`). These are the $`K`-points of the open subset of
the affine line over which the cyclic covers $`Y^m = f_t` of $`B_t`, with $`f_t` the function of
divisor $`(S_t) - (-S_t) - n(R_t) + n(-R_t)`, are built. The distinctness conditions say exactly
that $`R_t` is killed by none of $`2n`, $`n - 1` and $`n + 1`
({forward (full := WeierstrassCurve.mem_switchParameterSet_iff_nsmul_ne_zero)}`mem_switchParameterSet_iff_nsmul_ne_zero`).
The conditions do not change under field extension
({forward (full := WeierstrassCurve.algebraMap_mem_switchParameterSet_iff)}`algebraMap_mem_switchParameterSet_iff`),
so for $`F \supseteq K` the switch parameters of $`E/F` lying in $`K` are those of $`E`.

For $`E` elliptic and $`n \ge 2` only finitely many $`t` are excluded
({forward (full := WeierstrassCurve.finite_compl_switchParameterSet)}`finite_compl_switchParameterSet`),
so over an infinite field there are infinitely many switch parameters
({forward (full := WeierstrassCurve.infinite_switchParameterSet)}`infinite_switchParameterSet`).
Indeed over an algebraic closure, $`R_t` becomes a point of $`E` of abscissa $`t`
({name (full := WeierstrassCurve.quadraticTwistAtPointHom_quadraticTwistAtPoint)}`quadraticTwistAtPointHom_quadraticTwistAtPoint`).
An excluded $`t` is either a root of {name}`WeierstrassCurve.Ψ₂Sq`, of which there are at most
three, or has $`\Psi_2\mathrm{Sq}(t) \ne 0` with $`R_t` killed by $`N = 2n(n - 1)(n + 1) \ne 0`; in
that case $`t` is the abscissa of a point of the finite group $`E[N]`.

## Main definitions and results

* {forward}`WeierstrassCurve.switchParameterSet`: the switch parameters of $`E` and $`n`.
* {forward}`WeierstrassCurve.mem_switchParameterSet_iff_nsmul_ne_zero`: membership through the
  torsion of $`R_t`.
* {forward}`WeierstrassCurve.algebraMap_mem_switchParameterSet_iff`: stability under field
  extension.
* {forward}`WeierstrassCurve.finite_compl_switchParameterSet`: for $`E` elliptic and $`n \ge 2`, all
  but finitely many $`t` are switch parameters.
* {forward}`WeierstrassCurve.infinite_switchParameterSet` and
  {forward}`WeierstrassCurve.nonempty_switchParameterSet`: over an infinite field there are
  infinitely many switch parameters.

## References

* OpenAI, _Modularity of elliptic curves over imaginary quadratic fields_, 4 October 2026, §3,
  before Lemma 3.1, p. 5.
* B. V. Le Hung, _A geometric prime switch for elliptic curves over totally real and CM fields_,
  7 October 2026, §3.2, p. 6.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] (E : WeierstrassCurve K) (n : ℕ)

/-- *The switch parameters* of {lean}`E` and {lean}`n`: the $`t \in K` with
$`\Psi_2\mathrm{Sq}(t) \ne 0` such that the five points $`O, R_t, -R_t, n R_t, -(n R_t)` of the
twist {name}`WeierstrassCurve.quadraticTwistAt` of {lean}`E` at $`t` are pairwise distinct, where
$`R_t` is its marked point {lean}`E.quadraticTwistAtPoint`. For $`E : y^2 = h(x)` the twist is
$`h(t) y^2 = h(x)` and $`R_t = (t, 1)`. -/
def switchParameterSet : Set K :=
  {t | ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
    [0, E.quadraticTwistAtPoint ht, -E.quadraticTwistAtPoint ht, n • E.quadraticTwistAtPoint ht,
      -(n • E.quadraticTwistAtPoint ht)].Nodup}

variable {E n}

/-- Unfolding {name}`switchParameterSet`. -/
theorem mem_switchParameterSet_iff {t : K} :
    t ∈ E.switchParameterSet n ↔ ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
      [0, E.quadraticTwistAtPoint ht, -E.quadraticTwistAtPoint ht, n • E.quadraticTwistAtPoint ht,
        -(n • E.quadraticTwistAtPoint ht)].Nodup :=
  Iff.rfl

/-- *Membership through torsion*: {lean}`t` is a switch parameter exactly when
$`\Psi_2\mathrm{Sq}(t) \ne 0` and the marked point $`R_t` of the twist is killed by none of $`2n`,
$`n - 1` and $`n + 1`. -/
theorem mem_switchParameterSet_iff_nsmul_ne_zero {t : K} :
    t ∈ E.switchParameterSet n ↔ ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
      (2 * n) • E.quadraticTwistAtPoint ht ≠ 0 ∧ (n - 1) • E.quadraticTwistAtPoint ht ≠ 0 ∧
        (n + 1) • E.quadraticTwistAtPoint ht ≠ 0 := by
  rw [mem_switchParameterSet_iff]
  exact exists_congr fun _ ↦ TauCeti.nodup_zero_self_neg_nsmul_neg_nsmul_iff n

section BaseChange

variable {F : Type*} [Field F] [DecidableEq F] [Algebra K F]

/-- *Switch parameters are stable under field extension*: for a field {lean}`F` over {lean}`K`, the
image of {lean}`t` is a switch parameter of {lean}`E⁄F` exactly when {lean}`t` is one of {lean}`E`.
-/
theorem algebraMap_mem_switchParameterSet_iff [NeZero (2 : F)] {t : K} :
    algebraMap K F t ∈ (E.baseChange F).switchParameterSet n ↔ t ∈ E.switchParameterSet n := by
  have hψ : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0 ↔ E.Ψ₂Sq.eval t ≠ 0 := by
    rw [eval_baseChange_Ψ₂Sq, ne_eq, map_eq_zero]
  have hR (ht : E.Ψ₂Sq.eval t ≠ 0) (ht' : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0)
      (m : ℕ) :
      m • (E.baseChange F).quadraticTwistAtPoint ht' ≠ 0 ↔ m • E.quadraticTwistAtPoint ht ≠ 0 := by
    rw [← quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint ht ht', ← map_nsmul,
      map_ne_zero_iff _ quadraticTwistAtBaseChangeHom_injective]
  simp only [mem_switchParameterSet_iff_nsmul_ne_zero]
  exact ⟨fun ⟨ht', h⟩ ↦ ⟨hψ.mp ht', by simpa only [hR (hψ.mp ht') ht'] using h⟩,
    fun ⟨ht, h⟩ ↦ ⟨hψ.mpr ht, by simpa only [hR ht (hψ.mpr ht)] using h⟩⟩

end BaseChange

/-- The parameters at which the marked point is killed by a fixed positive integer {lean}`N` have
finitely many abscissas: over an algebraic closure the marked point becomes a point of $`E[N]` of
abscissa $`t`. -/
private theorem finite_setOf_nsmul_quadraticTwistAtPoint_eq_zero [E.IsElliptic] {N : ℕ}
    (hN : N ≠ 0) :
    {t : K | ∃ ht : E.Ψ₂Sq.eval t ≠ 0, N • E.quadraticTwistAtPoint ht = 0}.Finite := by
  classical
  have hT := (E.baseChange (AlgebraicClosure K)).finite_torsionBy (n := (N : ℤ))
    (by exact_mod_cast hN)
  refine (((Set.toFinite ((AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure K)).toAffine.Point
    (N : ℤ) : Set (E.baseChange (AlgebraicClosure K)).toAffine.Point))).image
      Affine.Point.xCoord).preimage
    (algebraMap K (AlgebraicClosure K)).injective.injOn).subset ?_
  rintro t ⟨ht, htor⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) (E.Ψ₂Sq.eval t)) two_pos
  refine ⟨E.quadraticTwistAtPointHom t ht hs (E.quadraticTwistAtPoint ht),
    AddSubgroup.torsionBy.nsmul_iff.mpr ?_, ?_⟩
  · rw [← map_nsmul, htor, map_zero]
  · rw [quadraticTwistAtPointHom_quadraticTwistAtPoint ht hs, Affine.Point.xCoord_some]

/-- *All but finitely many $`t` are switch parameters*, for {lean}`E` elliptic and $`n \ge 2`. -/
theorem finite_compl_switchParameterSet [E.IsElliptic] (hn : 2 ≤ n) :
    (E.switchParameterSet n)ᶜ.Finite := by
  have hN : 2 * n * (n - 1) * (n + 1) ≠ 0 := by
    have : n - 1 ≠ 0 := by omega
    positivity
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero two_ne_zero two_ne_zero
  refine ((Polynomial.finite_setOfPred_isRoot (E.Ψ₂Sq_ne_zero h4)).union
    (finite_setOf_nsmul_quadraticTwistAtPoint_eq_zero (E := E) hN)).subset ?_
  intro t ht
  simp only [Set.mem_compl_iff, mem_switchParameterSet_iff_nsmul_ne_zero, not_exists,
    not_and_or, not_not] at ht
  by_cases hψ : E.Ψ₂Sq.eval t = 0
  · exact Or.inl hψ
  · refine Or.inr ⟨hψ, ?_⟩
    rcases ht hψ with h | h | h
    · rw [mul_assoc, mul_nsmul, h, nsmul_zero]
    · rw [mul_comm (2 * n), mul_assoc, mul_nsmul, h, nsmul_zero]
    · rw [mul_nsmul', h, nsmul_zero]

/-- *There are infinitely many switch parameters* over an infinite field, for {lean}`E` elliptic and
$`n \ge 2`. -/
theorem infinite_switchParameterSet [Infinite K] [E.IsElliptic] (hn : 2 ≤ n) :
    (E.switchParameterSet n).Infinite := by
  simpa using (finite_compl_switchParameterSet hn).infinite_compl

/-- *Switch parameters exist* over an infinite field, for {lean}`E` elliptic and $`n \ge 2`. -/
theorem nonempty_switchParameterSet [Infinite K] [E.IsElliptic] (hn : 2 ≤ n) :
    (E.switchParameterSet n).Nonempty :=
  (infinite_switchParameterSet hn).nonempty

end WeierstrassCurve
