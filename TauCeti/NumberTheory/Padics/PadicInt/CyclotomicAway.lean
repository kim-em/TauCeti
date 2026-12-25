/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.PowerSeries.Weierstrass.CyclotomicAway

import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Padics.FractionField
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverting $`X` in $`\mathbb{Z}_p[[X]] / ((1 + X)^p - 1)` gives $`\mathbb{Q}_p(\zeta_p)`

For a prime $`p`, the ring $`\mathbb{Z}_p[[X]] / ((1 + X)^p - 1)` is the completed group ring of the
cyclic group of order $`p` over $`\mathbb{Z}_p`. It is also the degree-zero $`p`-complete complex
K-theory $`\mathrm{KU}^0(BC_p)`, with $`X` the Euler class $`[L] - 1` of a faithful complex line
bundle $`L`, and the coefficient ring of the Tate construction of $`\mathrm{KU}` with trivial
$`C_p`-action is obtained from it by inverting $`X`. This file identifies the result with the
cyclotomic field $`\mathbb{Q}_p(\zeta_p)`, the class of $`X` going to $`\zeta_p - 1`
({forward}`TauCeti.awayQuotientEquivCyclotomicField`). In particular it is a field, so it is
nonzero, and its degree over $`\mathbb{Q}_p` is $`p - 1`. For $`p = 2` the relation reads
$`X(2 + X) = 0`, so $`X = -2` after inverting $`X`, and the result is $`\mathbb{Q}_2`.

This is the case $`O = \mathbb{Z}_p`, $`K = \mathbb{Q}_p` of
{name}`TauCeti.awayQuotientEquivAdjoinRootCyclotomic`, combined with the irreducibility of $`\Phi_p`
over $`\mathbb{Q}_p` ({name}`TauCeti.irreducible_cyclotomic_prime_pow_ratPadic`), which identifies
$`\mathbb{Q}_p[X] / (\Phi_p)` with $`\mathbb{Q}_p(\zeta_p)`
({name}`IsPrimitiveRoot.adjoinRootCyclotomicEquiv`).

## Main definitions

* {forward}`TauCeti.awayQuotientEquivCyclotomicField`: the isomorphism
  $`(\mathbb{Z}_p[[X]] / ((1 + X)^p - 1))[1/X] \simeq_{\mathbb{Z}_p\text{-alg}} \mathbb{Q}_p(\zeta_p)`,
  an isomorphism of $`\mathbb{Z}_p`-algebras.

## References

* J. P. C. Greenlees and H. Sadofsky, *The Tate spectrum of $`v_n`-periodic complex oriented
  theories*, Math. Z. 222 (1996), Corollary 2.4.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- *Inverting {name}`X` in $`\mathbb{Z}_p[[X]] / ((1 + X)^p - 1)` gives the cyclotomic field
$`\mathbb{Q}_p(\zeta_p)`*, the class of {name}`X` corresponding to $`\zeta_p - 1`. -/
def awayQuotientEquivCyclotomicField :
    Localization.Away (Ideal.Quotient.mk (Ideal.span {((1 + PowerSeries.X) ^ p - 1 :
      PowerSeries ℤ_[p])}) PowerSeries.X) ≃ₐ[ℤ_[p]] CyclotomicField p ℚ_[p] :=
  (awayQuotientEquivAdjoinRootCyclotomic p ℚ_[p]
    (by simp [PadicInt.maximalIdeal_eq_span_p] :
      (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p])).trans
    (((IsCyclotomicExtension.zeta_spec p ℚ_[p] (CyclotomicField p ℚ_[p])).adjoinRootCyclotomicEquiv
      (by simpa using irreducible_cyclotomic_prime_pow_ratPadic p 1)).restrictScalars ℤ_[p])

/-- The isomorphism sends the class of {name}`X` to $`\zeta_p - 1`. -/
@[simp]
theorem awayQuotientEquivCyclotomicField_algebraMap_mk_X :
    awayQuotientEquivCyclotomicField p (algebraMap _ _ (Ideal.Quotient.mk
      (Ideal.span {(1 + PowerSeries.X) ^ p - 1}) (PowerSeries.X : PowerSeries ℤ_[p]))) =
      IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p]) - 1 := by
  simp [awayQuotientEquivCyclotomicField]

/-- The isomorphism sends the class of a polynomial {lean}`q` to $`q(\zeta_p - 1)`. By Weierstrass
division by $`\Phi_p(1 + X)`, every element of the localization has the form $`q(X) / X^n` for a
polynomial {lean}`q`, so these images, together with the invertibility of {name}`X`, determine the
isomorphism. -/
@[simp]
theorem awayQuotientEquivCyclotomicField_algebraMap_mk_coe (q : ℤ_[p][X]) :
    awayQuotientEquivCyclotomicField p (algebraMap _ _ (Ideal.Quotient.mk
      (Ideal.span {(1 + PowerSeries.X) ^ p - 1}) (q : PowerSeries ℤ_[p]))) =
      aeval (IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p]) - 1) q := by
  simp [awayQuotientEquivCyclotomicField, ← aeval_algHom_apply]

/-- The inverse isomorphism sends $`\zeta_p` to $`1 + X`. -/
@[simp]
theorem awayQuotientEquivCyclotomicField_symm_zeta :
    (awayQuotientEquivCyclotomicField p).symm
      (IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p])) =
      1 + algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {(1 + PowerSeries.X) ^ p - 1})
        (PowerSeries.X : PowerSeries ℤ_[p])) := by
  simp [awayQuotientEquivCyclotomicField]

end TauCeti
