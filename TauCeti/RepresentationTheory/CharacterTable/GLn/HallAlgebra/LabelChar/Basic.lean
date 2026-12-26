/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Green's class functions $`\Xi_c` attached to polynomials

Let $`k` be a finite field, $`K` a field extension of $`k` and
$`T : \operatorname{MulChar}(K, \mathbb{C})` a multiplicative character. *Green's class function*
$`\Xi_c \in` {forward_lean (ns := TauCeti)}`HallAlgebra k` of a polynomial $`c \in k[X]` is the
product, under parabolic induction, of Green's cuspidal functions $`\tau_P`
({name}`TauCeti.HallAlgebra.greenTau`) over the monic irreducible factors $`P` of $`c`, counted with
multiplicity, with $`\Xi_0 = 0`. This is meaningful when $`K` is algebraically closed so that each
$`\tau_P` is well defined ({name}`TauCeti.HallAlgebra.greenTau_eq`). When in addition $`T` is
injective on $`K^x` and $`c` is a label (a monic squarefree polynomial with nonzero constant term),
the restriction of $`\Xi_c` to $`\operatorname{GL}_{\deg c}(k)` is an irreducible character. Since
$`\tau_P` lives in dimension $`\deg P`, the function $`\Xi_c` lives in dimension $`\deg c`.

## Main definitions

* {forward}`TauCeti.HallAlgebra.labelChar`: the monoid homomorphism $`c \mapsto \Xi_c` from $`k[X]`
  to {name}`TauCeti.HallAlgebra` $`k`.

## Main results

* {forward}`TauCeti.HallAlgebra.labelChar_apply_of_ne_zero`,
  {forward}`TauCeti.HallAlgebra.labelChar_zero`: unfolding of $`\Xi_c` for $`c \ne 0` and $`c = 0`.
* {forward}`TauCeti.HallAlgebra.labelChar_C`, {forward}`TauCeti.HallAlgebra.labelChar_C_mul`,
  {forward}`TauCeti.HallAlgebra.labelChar_normalize`: $`\Xi_c` sends nonzero constants to $`1` and
  is invariant under nonzero scalar multiples and normalization.
* {forward}`TauCeti.HallAlgebra.labelChar_eq_greenTau`: for irreducible $`P`, $`\Xi_P = \tau_P`.
* {forward}`TauCeti.HallAlgebra.rankPart_labelChar`,
  {forward}`TauCeti.HallAlgebra.labelChar_eq_zero_of_dim_ne`: $`\Xi_c` is supported on the classes
  of dimension $`\deg c` and vanishes off that dimension.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from
  [src/Lib/LocalGL/Green/TauFunctions.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/TauFunctions.lean)
  and
  [src/Lib/LocalGL/Green/LabelCharacters.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/LabelCharacters.lean)
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): the
  source's New.labelChar, the source's New.labelChar_eq_greenTau, and the source's lemma that
  $`\Xi_c` lives in dimension $`\deg c`, the last two generalised by dropping the monicity and
  label hypotheses.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace TauCeti.HallAlgebra

open TauCeti.SimilarityClass

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

open scoped Classical in
/-- Green's class function $`\Xi_c` of a polynomial $`c \in k[X]`: the product in
{lean}`HallAlgebra k` of $`\operatorname{greenTau}(T, P)` over the monic irreducible factors $`P` of
$`c` with multiplicity, and $`0` for $`c = 0`. Meaningful when {lean}`K` is algebraically closed (so
each $`\tau_P` is well defined by {name}`greenTau_eq`); when {lean}`T` is also injective on $`K^x`
and $`c` is a label (monic, squarefree, with nonzero constant term), its restriction to
$`\operatorname{GL}_{\deg c}(k)` is an irreducible character. -/
noncomputable def labelChar (T : MulChar K ℂ) : k[X] →* HallAlgebra k where
  toFun c := if c = 0 then 0 else ((normalizedFactors c).map (greenTau T)).prod
  map_one' := by simp
  map_mul' c d := by
    by_cases hc : c = 0
    · simp [hc]
    by_cases hd : d = 0
    · simp [hd]
    simp [hc, hd, normalizedFactors_mul hc hd]

variable (T : MulChar K ℂ)

open scoped Classical in
/-- For $`c \ne 0`, $`\Xi_c` is the product of $`\tau_P` over {lean}`normalizedFactors c`. -/
theorem labelChar_apply_of_ne_zero {c : k[X]} (hc : c ≠ 0) :
    labelChar T c = ((normalizedFactors c).map (greenTau T)).prod :=
  by simp [labelChar, hc]

/-- For $`c = 0`, $`\Xi_0 = 0`. -/
@[simp]
theorem labelChar_zero : labelChar T (0 : k[X]) = 0 :=
  by simp [labelChar]

/-- On a nonzero constant polynomial, $`\Xi_{C a} = 1`. -/
@[simp]
theorem labelChar_C {a : k} (ha : a ≠ 0) : labelChar T (C a) = 1 := by
  classical
  have h : IsUnit (C a) := isUnit_C.mpr ha.isUnit
  simp [labelChar_apply_of_ne_zero T h.ne_zero, normalizedFactors_of_isUnit h]

/-- Scaling a polynomial by a nonzero constant does not change $`\Xi_c`. -/
theorem labelChar_C_mul {a : k} (ha : a ≠ 0) (c : k[X]) :
    labelChar T (C a * c) = labelChar T c := by
  rw [map_mul, labelChar_C T ha, one_mul]

/-- Normalizing a polynomial does not change $`\Xi_c`. -/
@[simp]
theorem labelChar_normalize [DecidableEq k] (c : k[X]) :
    labelChar T (normalize c) = labelChar T c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [normalize_apply, Polynomial.coe_normUnit, mul_comm, labelChar_C_mul T (by simp [hc])]

/-- For an irreducible polynomial $`P \in k[X]`, Green's class function $`\Xi_P` equals $`\tau_P`.
-/
@[simp]
theorem labelChar_eq_greenTau {P : k[X]} (hP : Irreducible P) :
    labelChar T P = greenTau T P := by
  classical
  simp [labelChar_apply_of_ne_zero T hP.ne_zero, normalizedFactors_irreducible hP]

/-- Green's class function $`\Xi_c` of a polynomial {lean}`c` is supported on the classes of
dimension $`\deg c`. -/
@[simp]
theorem rankPart_labelChar (c : k[X]) : rankPart c.natDegree (labelChar T c) = labelChar T c := by
  classical
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have h_prod (s : Multiset k[X]) :
      rankPart (s.map natDegree).sum ((s.map (greenTau T)).prod) = (s.map (greenTau T)).prod := by
    induction s using Multiset.induction with
    | empty =>
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero]
      rw [one_eq_rankPart, rankPart_rankPart_self]
    | cons a s ih =>
      simpa [rankPart_greenTau_self, ih] using
        rankPart_mul_rankPart a.natDegree (s.map natDegree).sum (greenTau T a)
          ((s.map (greenTau T)).prod)
  rw [labelChar_apply_of_ne_zero T hc, ← sum_natDegree_normalizedFactors c]
  exact h_prod _

/-- Green's class function $`\Xi_c` vanishes on classes whose dimension differs from $`\deg c`. -/
@[simp]
theorem labelChar_eq_zero_of_dim_ne (c : k[X]) {x : SimilarityClass k}
    (hx : x.dim ≠ c.natDegree) : labelChar T c x = 0 :=
  (rankPart_eq_self_iff _ _).mp (rankPart_labelChar T c) x hx

end TauCeti.HallAlgebra
