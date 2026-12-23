/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Zeta
-- Proof-only: powers of Frobenius commute with every morphism.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
-- Proof-only: the local polynomial at good reduction, read through the Frobenius trace.
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
-- Proof-only: `deg (1 - π) = #E(𝔽_q)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# Isogenous elliptic curves over a finite field have the same number of points

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a finite field $`F` with $`q`
elements, and let $`\pi_1`, $`\pi_2` be their $`q`-power Frobenius endomorphisms. Frobenius commutes
with every isogeny defined over $`F`, so $`\varphi \circ \pi_1^n = \pi_2^n \circ \varphi`, and
composition is biadditive, so

$`\varphi \circ (1 - \pi_1^n) = (1 - \pi_2^n) \circ \varphi`.

The degree is multiplicative and $`\deg \varphi \ne 0`, hence
$`\deg (1 - \pi_1^n) = \deg (1 - \pi_2^n)` for every $`n`. For $`n = 1` both sides are point counts,
$`\deg (1 - \pi) = \#E(\mathbb{F}_q)`, which gives the classical statement that isogenous curves
over $`\mathbb{F}_q` have the same number of points. For general $`n` both sides are point counts
over an extension of $`F` of degree $`n`, and they are the coefficients of the logarithm of the zeta
function, so isogenous curves have the same zeta function.

Over the fraction field of a discrete valuation ring with finite residue field, the local
polynomial of a curve with good reduction (Mathlib's {name}`WeierstrassCurve.localPolynomial`, the
local factor of the $`L`-function) is $`1 - a T + q T^2`, with $`a` the Frobenius trace of the
reduction. So two curves with good reduction whose reductions are isogenous have the same local
polynomial. The reduction of an isogeny defined over the fraction field to an isogeny of the
reduced curves is not constructed here; it is supplied as the isogeny of reductions.

## Main results

* {forward}`TauCeti.Isogeny.degree_one_sub_frobenius_pow_eq`:
  $`\deg (1 - \pi_1^n) = \deg (1 - \pi_2^n)`.
* {forward}`TauCeti.Isogeny.pointCount_eq`: isogenous curves over a finite field have the same
  number of points, the point at infinity included.
* {forward}`TauCeti.Isogeny.frobeniusTrace_eq`: they have the same Frobenius trace $`a_q`.
* {forward}`TauCeti.Isogeny.frobeniusPowTrace_eq`: they have the same traces of the powers of
  Frobenius.
* {forward}`TauCeti.Isogeny.pointCount_baseChange_eq`: they have the same number of points over
  every finite extension of $`F`.
* {forward}`TauCeti.Isogeny.zetaFunction_eq`: they have the same zeta function.
* {forward}`TauCeti.Isogeny.localPolynomial_eq`: two curves with good reduction whose reductions are
  isogenous have the same local polynomial.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], V.1–2.
-/

public section

open WeierstrassCurve

namespace TauCeti.Isogeny

section FiniteField

variable {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]

/-- *Isogenous curves have the same $`\deg (1 - \pi^n)`*: if $`\varphi : W_1 \to W_2` is an isogeny
over a finite field, then $`\deg (1 - \pi_1^n) = \deg (1 - \pi_2^n)` for the Frobenius endomorphisms
$`\pi_1` of {lean}`W₁` and $`\pi_2` of {lean}`W₂`. -/
theorem degree_one_sub_frobenius_pow_eq (φ : Isogeny W₁ W₂) (n : ℕ) :
    (1 - Hom.ofIsogeny (frobeniusIsogeny W₁) ^ n).degree =
      (1 - Hom.ofIsogeny (frobeniusIsogeny W₂) ^ n).degree := by
  -- `(1 - π₂ ^ n) ∘ φ = φ ∘ (1 - π₁ ^ n)`, and `deg φ` cancels from the degrees of both sides
  have h := congrArg Hom.degree <| show
      (1 - Hom.ofIsogeny (frobeniusIsogeny W₂) ^ n).comp (Hom.ofIsogeny φ) =
        (Hom.ofIsogeny φ).comp (1 - Hom.ofIsogeny (frobeniusIsogeny W₁) ^ n) by
    rw [Hom.sub_comp, Hom.comp_sub, Hom.frobenius_pow_comp, Hom.one_def, Hom.one_def,
      Hom.id_comp, Hom.comp_id]
  rw [Hom.degree_comp, Hom.degree_comp, Hom.degree_ofIsogeny, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left φ.degree_pos h).symm

/-- *Isogenous curves over a finite field have the same number of points*, the point at infinity
included. -/
theorem pointCount_eq (φ : Isogeny W₁ W₂) : W₁.pointCount = W₂.pointCount := by
  simpa only [pow_one, ← ofIsogeny_oneSubFrobeniusIsogeny, Hom.degree_ofIsogeny,
    degree_oneSubFrobeniusIsogeny_eq_pointCount] using φ.degree_one_sub_frobenius_pow_eq 1

/-- *Isogenous curves over a finite field have the same Frobenius trace*
$`a_q = q + 1 - \#E(\mathbb{F}_q)`.
-/
theorem frobeniusTrace_eq (φ : Isogeny W₁ W₂) : W₁.frobeniusTrace = W₂.frobeniusTrace := by
  rw [frobeniusTrace_def, frobeniusTrace_def, φ.pointCount_eq]

/-- *Isogenous curves over a finite field have the same traces of the powers of Frobenius*
$`q^n + 1 - \deg (1 - \pi^n)`. -/
theorem frobeniusPowTrace_eq (φ : Isogeny W₁ W₂) (n : ℕ) :
    W₁.frobeniusPowTrace n = W₂.frobeniusPowTrace n := by
  rw [frobeniusPowTrace_def, frobeniusPowTrace_def, φ.degree_one_sub_frobenius_pow_eq]

/-- *Isogenous curves over a finite field have the same number of points over every finite
extension* {lean}`E` of the base, the point at infinity included. -/
theorem pointCount_baseChange_eq (φ : Isogeny W₁ W₂) (E : Type*) [Field E] [Finite E]
    [Algebra F E] : (W₁⁄E).pointCount = (W₂⁄E).pointCount := by
  -- over `E` both Frobenius traces are the trace of the `[E : F]`th power of Frobenius
  have h := (W₁.frobeniusPowTrace_finrank E).symm.trans
    ((φ.frobeniusPowTrace_eq _).trans (W₂.frobeniusPowTrace_finrank E))
  rw [frobeniusTrace_def, frobeniusTrace_def] at h
  have h' : ((W₁⁄E).pointCount : ℤ) = (W₂⁄E).pointCount := by linarith
  exact_mod_cast h'

/-- *Isogenous curves over a finite field have the same zeta function*
$`Z(W/F, T) = \exp\left(\sum_{n \ge 1} \#W(\mathbb{F}_{q^n}) T^n / n\right)`. -/
theorem zetaFunction_eq (φ : Isogeny W₁ W₂) : W₁.zetaFunction = W₂.zetaFunction := by
  simp only [zetaFunction_def, φ.degree_one_sub_frobenius_pow_eq]

end FiniteField

section LocalPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W₁ W₂ : WeierstrassCurve K}

/-- *Curves with good reduction and isogenous reductions have the same local polynomial*: over the
fraction field of a discrete valuation ring with finite residue field, if {lean}`W₁` and {lean}`W₂`
have good reduction and there is an isogeny between their reductions, then their local factors
$`1 - a T + q T^2` (Mathlib's {name}`WeierstrassCurve.localPolynomial`) agree. -/
theorem localPolynomial_eq
    (φ : Isogeny ((W₁.minimal R).reduction R).toAffine ((W₂.minimal R).reduction R).toAffine)
    (h₁ : (W₁.minimal R).HasGoodReduction R) (h₂ : (W₂.minimal R).HasGoodReduction R) :
    W₁.localPolynomial R = W₂.localPolynomial R := by
  have := (hasGoodReduction_iff_isElliptic_reduction R).1 h₁
  have := (hasGoodReduction_iff_isElliptic_reduction R).1 h₂
  rw [localPolynomial_eq_of_hasGoodReduction R W₁ h₁,
    localPolynomial_eq_of_hasGoodReduction R W₂ h₂, φ.frobeniusTrace_eq]

end LocalPolynomial

end TauCeti.Isogeny

end
