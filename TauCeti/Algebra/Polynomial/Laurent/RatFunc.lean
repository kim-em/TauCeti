/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational function field as fraction field of Laurent polynomials

Let $`K` be an integral domain. Since {name}`RatFunc.X` is nonzero in the rational function field
$`\operatorname{RatFunc}(K)`, evaluating Laurent polynomials at {name}`RatFunc.X` yields a
$`K`-algebra embedding {forward}`TauCeti.laurentToRatFunc` from $`K[T;T^{-1}]` to
$`\operatorname{RatFunc}(K)` extending $`K[X] \to \operatorname{RatFunc}(K)`. Because
$`K[T;T^{-1}]` is the localization of $`K[X]` away from $`X` and
$`\operatorname{RatFunc}(K)` is the fraction field of $`K[X]`, $`\operatorname{RatFunc}(K)` is
also a fraction field of $`K[T;T^{-1}]` ({forward}`TauCeti.isFractionRing_ratFunc_of_laurent`).

## Main definitions

* {forward}`TauCeti.laurentToRatFunc`: the $`K`-algebra map from $`K[T;T^{-1}]` to
  $`\operatorname{RatFunc}(K)` sending $`T` to {name}`RatFunc.X`.

## Main results

* {forward}`TauCeti.laurentToRatFunc_T`: $`\operatorname{laurentToRatFunc}(K)(T(n)) = X^n`.
* {forward}`TauCeti.laurentToRatFunc_toLaurent`: {forward}`TauCeti.laurentToRatFunc` $`K` extends
  {name}`algebraMap` from $`K[X]` to $`\operatorname{RatFunc}(K)` along
  {name}`Polynomial.toLaurent`.
* {forward}`TauCeti.isFractionRing_ratFunc_of_laurent`: equipped with
  {forward}`TauCeti.laurentToRatFunc` $`K`, $`\operatorname{RatFunc}(K)` is a fraction field of
  $`K[T;T^{-1}]`.
* {forward}`TauCeti.laurentToRatFunc_injective`: {forward}`TauCeti.laurentToRatFunc` $`K` is
  injective.
-/

public section

open Polynomial
open scoped LaurentPolynomial

namespace TauCeti

variable (K : Type*) [CommRing K] [IsDomain K]

/-- The {lean}`K`-algebra map {lean}`K[T;T⁻¹] → RatFunc K` sending $`T` to {name}`RatFunc.X`. -/
noncomputable def laurentToRatFunc : K[T;T⁻¹] →ₐ[K] RatFunc K :=
  laurentEval (Units.mk0 (RatFunc.X : RatFunc K)
    (RatFunc.algebraMap_X (K := K) ▸ RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero))

/-- {lean}`laurentToRatFunc K` sends the Laurent monomial {lean}`(LaurentPolynomial.T n : K[T;T⁻¹])`
to {lean}`(RatFunc.X : RatFunc K) ^ n`. -/
@[simp]
theorem laurentToRatFunc_T (n : ℤ) :
    laurentToRatFunc K (LaurentPolynomial.T n) = (RatFunc.X : RatFunc K) ^ n := by
  rw [laurentToRatFunc, laurentEval_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- {lean}`laurentToRatFunc K` extends {lean}`algebraMap K[X] (RatFunc K)` along
{name}`Polynomial.toLaurent`. -/
@[simp]
theorem laurentToRatFunc_toLaurent (p : K[X]) :
    laurentToRatFunc K p.toLaurent = algebraMap K[X] (RatFunc K) p := by
  rw [laurentToRatFunc, laurentEval_eq_eval₂, LaurentPolynomial.eval₂_toLaurent, Units.val_mk0,
    ← Polynomial.aeval_def, RatFunc.aeval_X_left_eq_algebraMap]

/-- Equipped with {lean}`laurentToRatFunc K`, {lean}`RatFunc K` is a fraction field of
{lean}`K[T;T⁻¹]`. -/
theorem isFractionRing_ratFunc_of_laurent :
    letI : Algebra K[T;T⁻¹] (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
    IsFractionRing K[T;T⁻¹] (RatFunc K) := by
  let _ : Algebra K[T;T⁻¹] (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  have : IsScalarTower K[X] K[T;T⁻¹] (RatFunc K) :=
    .of_algebraMap_eq fun p ↦ (laurentToRatFunc_toLaurent K p).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (X : K[X])) K[T;T⁻¹] (RatFunc K)

/-- {lean}`laurentToRatFunc K` is injective. -/
theorem laurentToRatFunc_injective : Function.Injective (laurentToRatFunc K) :=
  letI : Algebra K[T;T⁻¹] (RatFunc K) := (laurentToRatFunc K).toRingHom.toAlgebra
  haveI : IsFractionRing K[T;T⁻¹] (RatFunc K) := isFractionRing_ratFunc_of_laurent K
  IsFractionRing.injective K[T;T⁻¹] (RatFunc K)

end TauCeti
