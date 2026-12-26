/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.Localization.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverting $`X` in $`O[[X]] / ((1 + X)^p - 1)`

Let $`p` be a prime and $`O` a commutative ring which is $`I`-adically complete for an ideal $`I`
containing $`p`, for instance $`\mathbb{Z}_p`. Let $`K = O[1/p]`. This file proves that inverting
$`X` in $`O[[X]] / ((1 + X)^p - 1)` gives the ring $`K[\zeta] = K[X] / (\Phi_p)` obtained by
adjoining a root of the $`p`-th cyclotomic polynomial to $`K`, with the class of $`X` going to
$`\zeta - 1` ({forward}`TauCeti.awayQuotientEquivAdjoinRootCyclotomic`).

For $`O = \mathbb{Z}_p` the ring $`O[[X]] / ((1 + X)^p - 1)` is the degree-zero $`p`-complete
complex K-theory $`KU^0(BC_p)` of the classifying space of the cyclic group of order $`p`, with $`X`
the Euler class $`[L] - 1` of a faithful line bundle $`L`, and inverting $`X` computes the
coefficient ring of the Tate construction of $`KU` with trivial action. The $`\mathbb{Z}_p` case,
where the result is the field $`\mathbb{Q}_p(\zeta_p)`, is in
{module -checked}`TauCeti.NumberTheory.Padics.PadicInt.CyclotomicAway`.

The argument: $`(1 + X)^p - 1 = X \cdot \Phi_p(1 + X)`, so after inverting $`X` only the factor
$`\Phi_p(1 + X)` survives. This polynomial is distinguished at $`I`, so by Weierstrass division
$`O[[X]] / (\Phi_p(1 + X)) = O[X] / (\Phi_p(1 + X))`, and power series are evaluated at $`\zeta - 1`
through their Weierstrass remainders ({name}`Polynomial.IsDistinguishedAt.aevalRoot`). Finally, at a
root $`z` of $`\Phi_p` the element $`z - 1` is a unit exactly when $`p` is
({name}`Polynomial.isUnit_sub_one_iff_of_isRoot_cyclotomic`), so inverting $`X` is the same as
inverting $`p`.

Completeness cannot be dropped. For $`O = \mathbb{Z}` and $`p = 2` we have
$`(1 + X)^2 - 1 = X (X + 2)`, and $`\mathbb{Z}[[X]] / (X + 2)` is the ring of $`2`-adic integers
(with $`X \mapsto -2`), so inverting $`X` gives $`\mathbb{Q}_2` rather than
$`K[X] / (\Phi_2) = \mathbb{Z}[1/2][X] / (X + 1) \cong \mathbb{Z}[1/2]`. Nor can $`p \in I` be
dropped: for $`O = \mathbb{Q}` and $`I = 0`, the series $`(1 + X)^p - 1` is $`X` times a unit, so
inverting $`X` gives the zero ring.

## Main definitions

* {forward}`TauCeti.awayQuotientEquivAdjoinRootCyclotomic`: the isomorphism
  $`(O[[X]] / ((1 + X)^p - 1))[1/X] \simeq_{O} K[X] / (\Phi_p)` of $`O`-algebras.

## References

* J. P. C. Greenlees and H. Sadofsky, *The Tate spectrum of $`v_n`-periodic complex oriented
  theories*, Math. Z. 222 (1996), Corollary 2.4.
* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., GTM 83, Proposition 7.2.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (O : Type*) [CommRing O] (p : ℕ) [Fact p.Prime]

/-- The ring $`O[[X]] / ((1 + X)^p - 1)`. -/
private abbrev QuotRing : Type _ :=
  PowerSeries O ⧸ Ideal.span {((1 + PowerSeries.X) ^ p - 1 : PowerSeries O)}

/-- The class of {name}`X` in $`O[[X]] / ((1 + X)^p - 1)`. -/
private abbrev quotX : QuotRing O p := Ideal.Quotient.mk _ PowerSeries.X

/-- The ring $`(O[[X]] / ((1 + X)^p - 1))[1/X]`. -/
private abbrev AwayRing : Type _ := Localization.Away (quotX O p)

/-- The class of {name}`X` in $`(O[[X]] / ((1 + X)^p - 1))[1/X]`. -/
private abbrev awayX : AwayRing O p := algebraMap (QuotRing O p) (AwayRing O p) (quotX O p)

variable {O p}

omit [Fact p.Prime] in
/-- Over an {lean}`O`-algebra {lean}`B`, evaluating $`\Phi_p(X + 1)` at {lean}`y` is evaluating
$`\Phi_p` at $`y + 1`. -/
private theorem aeval_cyclotomic_comp {B : Type*} [CommRing B] [Algebra O B] (y : B) :
    aeval y ((cyclotomic p O).comp (X + 1)) = (cyclotomic p B).eval (y + 1) := by
  rw [aeval_comp, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  simp

variable (p) in
omit [Fact p.Prime] in
/-- The adjoined root of $`\Phi_p` is a root of $`\Phi_p` over the extension. -/
private theorem isRoot_root (K : Type*) [CommRing K] :
    (cyclotomic p (AdjoinRoot (cyclotomic p K))).IsRoot (AdjoinRoot.root (cyclotomic p K)) := by
  simpa [IsRoot, eval₂_eq_eval_map, map_cyclotomic] using AdjoinRoot.eval₂_root (cyclotomic p K)

/-- $`\Phi_p(X + 1)` is distinguished at every ideal containing {lean}`p`. -/
private theorem isDistinguishedAt {I : Ideal O} (hpI : (p : O) ∈ I) :
    ((cyclotomic p O).comp (X + 1)).IsDistinguishedAt I := by
  simpa using cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hpI 1

section Forward

variable (K : Type*) [CommRing K] [Algebra O K] [IsLocalization.Away (p : O) K]

variable (O) in
include O in
omit [Fact p.Prime] in
/-- {lean}`p` is a unit of $`K = O[1/p]`. -/
private theorem isUnit_natCast : IsUnit (p : K) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (p : O) (S := K)

variable (O) in
include O in
/-- In $`K[\zeta]`, the element $`\zeta - 1` is a unit, because {lean}`p` is. -/
private theorem isUnit_root_sub_one : IsUnit (AdjoinRoot.root (cyclotomic p K) - 1) :=
  (isUnit_sub_one_iff_of_isRoot_cyclotomic (k := 0) (by simpa using isRoot_root p K)).mpr <| by
    simpa using (isUnit_natCast O K).map (algebraMap K (AdjoinRoot (cyclotomic p K)))

variable {I : Ideal O} [IsAdicComplete I O] (hpI : (p : O) ∈ I)

/-- Evaluation of power series at $`\zeta - 1 \in K[\zeta]`, through Weierstrass division by
$`\Phi_p(X + 1)`. -/
private def evalRoot : PowerSeries O →ₐ[O] AdjoinRoot (cyclotomic p K) :=
  (isDistinguishedAt hpI).aevalRoot (s := AdjoinRoot.root (cyclotomic p K) - 1)
    (by simpa [aeval_cyclotomic_comp] using isRoot_root p K)

omit [IsLocalization.Away (p : O) K] in
private theorem evalRoot_X :
    evalRoot K hpI PowerSeries.X = AdjoinRoot.root (cyclotomic p K) - 1 :=
  Polynomial.IsDistinguishedAt.aevalRoot_X ..

/-- Evaluation at $`\zeta - 1` factors through $`O[[X]] / ((1 + X)^p - 1)`, since $`\zeta^p = 1`. -/
private def quotEval : QuotRing O p →ₐ[O] AdjoinRoot (cyclotomic p K) :=
  Ideal.Quotient.liftₐ _ (evalRoot K hpI) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hζ : AdjoinRoot.root (cyclotomic p K) ^ p = 1 :=
      isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors_self p (Fact.out : p.Prime).ne_zero)
        (isRoot_root p K)
    simp [evalRoot_X, hζ]

omit [IsLocalization.Away (p : O) K] in
private theorem quotEval_mk (f : PowerSeries O) :
    quotEval K hpI (Ideal.Quotient.mk _ f) = evalRoot K hpI f :=
  rfl

/-- The map $`(O[[X]] / ((1 + X)^p - 1))[1/X] \to K[\zeta]` sending {name}`X` to $`\zeta - 1`. -/
private def awayToAdjoinRoot : AwayRing O p →ₐ[O] AdjoinRoot (cyclotomic p K) :=
  IsLocalization.Away.liftAlgHom (quotX O p) (f := quotEval K hpI) (by
    simpa [quotEval_mk, evalRoot_X] using isUnit_root_sub_one O K)

private theorem awayToAdjoinRoot_algebraMap (a : QuotRing O p) :
    awayToAdjoinRoot K hpI (algebraMap _ _ a) = quotEval K hpI a := by
  simp [awayToAdjoinRoot]

end Forward

section Inverse

variable (O p) in
/-- In $`(O[[X]] / ((1 + X)^p - 1))[1/X]`, the element $`1 + X` is a root of $`\Phi_p`. -/
private theorem isRoot_one_add_awayX : (cyclotomic p (AwayRing O p)).IsRoot (1 + awayX O p) := by
  refine isRoot_cyclotomic_of_isUnit_pow_sub_one (Fact.out : p.Prime).ne_zero ?_ ?_
  · have h : Ideal.Quotient.mk (Ideal.span {((1 + PowerSeries.X) ^ p - 1 : PowerSeries O)})
        ((1 + PowerSeries.X) ^ p - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have h' := congrArg (algebraMap (QuotRing O p) (AwayRing O p)) h
    simp only [map_sub, map_pow, map_add, map_one, map_zero] at h'
    exact sub_eq_zero.mp h'
  · simpa [(Fact.out : p.Prime).properDivisors] using
      IsLocalization.Away.algebraMap_isUnit (quotX O p) (S := AwayRing O p)

variable (O p) in
/-- {lean}`p` is a unit of $`(O[[X]] / ((1 + X)^p - 1))[1/X]`. -/
private theorem isUnit_natCast_away : IsUnit (p : AwayRing O p) :=
  (isUnit_sub_one_iff_of_isRoot_cyclotomic (k := 0)
    (by simpa using isRoot_one_add_awayX O p)).mp <| by
    simpa using IsLocalization.Away.algebraMap_isUnit (quotX O p) (S := AwayRing O p)

variable (K : Type*) [CommRing K] [Algebra O K] [IsLocalization.Away (p : O) K]

/-- The inverse map $`K[\zeta] \to (O[[X]] / ((1 + X)^p - 1))[1/X]` sending $`\zeta` to $`1 + X`. -/
private def adjoinRootToAway : AdjoinRoot (cyclotomic p K) →ₐ[O] AwayRing O p :=
  AdjoinRoot.liftAlgHom (cyclotomic p K)
    (IsLocalization.Away.liftAlgHom (p : O) (f := Algebra.ofId O (AwayRing O p))
      (by simpa using isUnit_natCast_away O p))
    (1 + awayX O p) (by
      rw [eval₂_eq_eval_map, map_cyclotomic]
      exact isRoot_one_add_awayX O p)

private theorem adjoinRootToAway_root :
    adjoinRootToAway K (AdjoinRoot.root (cyclotomic p K)) = 1 + awayX O p :=
  AdjoinRoot.liftAlgHom_root ..

end Inverse

variable (p) (K : Type*) [CommRing K] [Algebra O K] [IsLocalization.Away (p : O) K]
  {I : Ideal O} [IsAdicComplete I O] (hpI : (p : O) ∈ I)

/-- *Inverting {name}`X` in $`O[[X]] / ((1 + X)^p - 1)` adjoins a root of $`\Phi_p` to $`O[1/p]`.*
Let {lean}`O` be complete for an ideal containing the prime {lean}`p` and let $`K = O[1/p]`. Then
$`(O[[X]] / ((1 + X)^p - 1))[1/X]` is isomorphic to $`K[X] / (\Phi_p)`, with the class of {name}`X`
corresponding to $`\zeta - 1`, where $`\zeta` is the adjoined root of $`\Phi_p`. -/
def awayQuotientEquivAdjoinRootCyclotomic :
    Localization.Away (Ideal.Quotient.mk (Ideal.span {(1 + PowerSeries.X) ^ p - 1})
      (PowerSeries.X : PowerSeries O)) ≃ₐ[O] AdjoinRoot (cyclotomic p K) :=
  AlgEquiv.ofAlgHom (awayToAdjoinRoot K hpI) (adjoinRootToAway K)
    (by
      have h : ((awayToAdjoinRoot K hpI).comp (adjoinRootToAway K)).extendScalarsOfIsLocalization
          K (Submonoid.powers (p : O)) = AlgHom.id K _ :=
        AdjoinRoot.algHom_ext (by
          simp [adjoinRootToAway_root, awayToAdjoinRoot_algebraMap, quotEval_mk, evalRoot_X])
      exact AlgHom.ext fun m ↦ by simpa using DFunLike.congr_fun h m)
    (by
      -- Both sides kill `Φ_p(1 + X)` on `O⟦X⟧`, and agree on `X`.
      let ι := (IsScalarTower.toAlgHom O (QuotRing O p) (AwayRing O p)).comp
        (Ideal.Quotient.mkₐ O _)
      have hι : ι PowerSeries.X = awayX O p := by simp [ι]
      have key : ((adjoinRootToAway K).comp (awayToAdjoinRoot K hpI)).comp ι = ι := by
        refine ((isDistinguishedAt hpI).algHom_ext ?_ ?_).symm
        · rw [PowerSeries.algHom_coe_eq_aeval, aeval_cyclotomic_comp, hι, add_comm (awayX O p)]
          exact isRoot_one_add_awayX O p
        · simp [hι, awayToAdjoinRoot_algebraMap, quotEval_mk, evalRoot_X, adjoinRootToAway_root]
      exact Localization.algHom_ext _ (Ideal.Quotient.algHom_ext O key))

/-- The isomorphism sends the class of {name}`X` to $`\zeta - 1`. -/
@[simp]
theorem awayQuotientEquivAdjoinRootCyclotomic_algebraMap_mk_X :
    awayQuotientEquivAdjoinRootCyclotomic p K hpI (algebraMap _ _ (Ideal.Quotient.mk
      (Ideal.span {(1 + PowerSeries.X) ^ p - 1}) (PowerSeries.X : PowerSeries O))) =
      AdjoinRoot.root (cyclotomic p K) - 1 := by
  simp [awayQuotientEquivAdjoinRootCyclotomic, awayToAdjoinRoot_algebraMap, quotEval_mk,
    evalRoot_X]

/-- The isomorphism sends the class of a polynomial {lean}`q` to $`q(\zeta - 1)`. By Weierstrass
division by $`\Phi_p(1 + X)`, every element of the localization has the form $`q(X) / X^n` for a
polynomial {lean}`q`, so these images, together with the invertibility of {name}`X`, determine the
isomorphism. -/
@[simp]
theorem awayQuotientEquivAdjoinRootCyclotomic_algebraMap_mk_coe (q : O[X]) :
    awayQuotientEquivAdjoinRootCyclotomic p K hpI (algebraMap _ _ (Ideal.Quotient.mk
      (Ideal.span {(1 + PowerSeries.X) ^ p - 1}) (q : PowerSeries O))) =
      aeval (AdjoinRoot.root (cyclotomic p K) - 1) q := by
  simp [awayQuotientEquivAdjoinRootCyclotomic, awayToAdjoinRoot_algebraMap, quotEval_mk,
    evalRoot, IsDistinguishedAt.aevalRoot_coe]

/-- The inverse isomorphism sends $`\zeta` to $`1 + X`. -/
@[simp]
theorem awayQuotientEquivAdjoinRootCyclotomic_symm_root :
    (awayQuotientEquivAdjoinRootCyclotomic p K hpI).symm (AdjoinRoot.root (cyclotomic p K)) =
      1 + algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {(1 + PowerSeries.X) ^ p - 1})
        (PowerSeries.X : PowerSeries O)) := by
  simp [awayQuotientEquivAdjoinRootCyclotomic, adjoinRootToAway_root]

end TauCeti
