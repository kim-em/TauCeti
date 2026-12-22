/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
public import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted stabilizers of the Frobenius are finite

Let $`K` be a finite field with $`q` elements, $`H` a Hopf algebra of finite type over $`K`, the
coordinate ring of an affine group scheme $`G_0` of finite type over $`\mathbb{F}_q`, and $`A` a
domain algebraic over $`K`, for instance an algebraic closure of $`K`. Write $`F` for the
$`q^n`-Frobenius {name}`TauCeti.FiniteField.frobeniusPoints` applied to $`K` and $`n` on the group
$`G_0(A)` of $`A`-valued points, with $`n \ne 0`.

The group $`G_0(A)` acts on itself by $`F`-twisted conjugation,
$`g \bullet x = g \cdot x \cdot F(g)^{-1}`. This file proves that the stabilizer of every point $`x`
is finite, equivalently that the inner twist $`g \mapsto x \cdot F(g) \cdot x^{-1}` of $`F` has
finitely many fixed points, and that the orbit map $`g \mapsto g^{-1} \cdot x \cdot F(g)` has finite
fibres. The reason is that $`x` is fixed by a positive power of $`F`, because its finitely many
coordinates are algebraic over $`K`, and that each positive power of $`F` has finitely many fixed
points.

This is the input to the step of the orbit proof of Lang's theorem which shows that every orbit
of twisted conjugation has the dimension of the group; the orbit map of $`x = 1` is the Lang map
$`g \mapsto g^{-1} \cdot F(g)`. No smoothness or connectedness of $`G_0` is needed for it.

## Main results

* {forward}`TauCeti.FiniteField.finite_fixedSubgroup_conj_comp_frobeniusPoints`: the inner twist
  $`g \mapsto x \cdot F(g) \cdot x^{-1}` of the Frobenius has finitely many fixed points.
* {forward}`TauCeti.FiniteField.finite_stabilizer_twistedConjAction_frobeniusPoints`: the stabilizer
  of $`x` under $`F`-twisted conjugation is finite.
* {forward}`TauCeti.FiniteField.finite_preimage_twistedConjugate_frobeniusPoints`: the orbit map
  $`g \mapsto g^{-1} \cdot x \cdot F(g)` has finite fibres.

## References

* J. S. Milne, _Algebraic Groups_, Theorem 17.96.
* R. Steinberg, _Endomorphisms of Linear Algebraic Groups_, Memoirs AMS 80 (1968).
-/

public section

namespace TauCeti.FiniteField

variable {K : Type*} [Field K] [Fintype K]
variable {H : Type*} [Semiring H] [_root_.HopfAlgebra K H] [Algebra.FiniteType K H]
variable {A : Type*} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.IsAlgebraic K A]

/-- *The inner twists of the Frobenius have finitely many fixed points.* For a Hopf algebra
{lean}`H` of finite type over a finite field {lean}`K`, a domain {lean}`A` algebraic over {lean}`K`
and a point {lean}`x : H →ₐ[K] A`, only finitely many points $`g` satisfy
$`x \cdot F(g) \cdot x^{-1} = g`, where $`F` is the $`q^n`-Frobenius with $`n \ne 0`. -/
theorem finite_fixedSubgroup_conj_comp_frobeniusPoints {n : ℕ} (hn : n ≠ 0)
    (x : WithConv (H →ₐ[K] A)) :
    Finite (fixedSubgroup ((MulAut.conj x).toMonoidHom.comp (frobeniusPoints K n))) := by
  let F : Monoid.End (WithConv (H →ₐ[K] A)) := frobeniusPoints K n
  -- The powers of the `q ^ n`-Frobenius are the `q ^ (n * k)`-Frobenius maps.
  have hpow (k : ℕ) : F ^ k = frobeniusPoints K (n * k) :=
    DFunLike.coe_injective ((Monoid.End.coe_pow _ F k).trans (coe_frobeniusPoints_iterate K n k))
  obtain ⟨m, hm, hx⟩ := exists_frobeniusPoints_eq_self x
  refine F.finite_fixedSubgroup_conj_comp (fun k hk ↦ ?_) hm (x := x) ?_
  · rw [hpow]
    exact finite_fixedSubgroup_frobeniusPoints (mul_ne_zero hn hk)
  · -- A point fixed by the `q ^ m`-Frobenius is fixed by its `n`-th iterate.
    rw [hpow, mul_comm]
    exact (congrFun (coe_frobeniusPoints_iterate K m n) x).symm.trans
      (Function.iterate_fixed hx n)

/-- *Twisted stabilizers of the Frobenius are finite.* For a Hopf algebra {lean}`H` of finite type
over a finite field {lean}`K` and a domain {lean}`A` algebraic over {lean}`K`, the stabilizer of
every point {lean}`x : H →ₐ[K] A` under twisted conjugation
$`g \bullet x = g \cdot x \cdot F(g)^{-1}` by the $`q^n`-Frobenius $`F`, $`n \ne 0`, is finite. -/
theorem finite_stabilizer_twistedConjAction_frobeniusPoints {n : ℕ} (hn : n ≠ 0)
    (x : WithConv (H →ₐ[K] A)) :
    Finite (@MulAction.stabilizer _ _ _ (frobeniusPoints K n).twistedConjAction x) := by
  rw [MonoidHom.stabilizer_twistedConjAction]
  exact finite_fixedSubgroup_conj_comp_frobeniusPoints hn x

/-- *The orbit maps of twisted conjugation by the Frobenius have finite fibres.* For a Hopf algebra
{lean}`H` of finite type over a finite field {lean}`K`, a domain {lean}`A` algebraic over {lean}`K`
and points {lean}`x : H →ₐ[K] A` and {lean}`z : H →ₐ[K] A`, only finitely many points $`g` satisfy
$`g^{-1} \cdot x \cdot F(g) = z`, where $`F` is the $`q^n`-Frobenius with $`n \ne 0`. For $`x = 1`
this is the Lang map $`g \mapsto g^{-1} \cdot F(g)`. -/
theorem finite_preimage_twistedConjugate_frobeniusPoints {n : ℕ} (hn : n ≠ 0)
    (x z : WithConv (H →ₐ[K] A)) :
    ((frobeniusPoints K n).twistedConjugate x ⁻¹' {z}).Finite :=
  have := finite_fixedSubgroup_conj_comp_frobeniusPoints hn x
  (frobeniusPoints K n).finite_preimage_twistedConjugate x z

end TauCeti.FiniteField
