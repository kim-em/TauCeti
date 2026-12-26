/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal strict coordinate

For a commutative ring $`A`, the strict formal coordinate

  $`X + \sum_{i \ge 1} b_i X^{i + 1}`

over the polynomial ring $`A[b_1, b_2, \ldots] = \operatorname{MvPolynomial}(\mathbb{N}_+, A)`,
whose coefficients are the variables, is universal among strict coordinates over $`A`-algebras: a
ring homomorphism from $`A[b_1, b_2, \ldots]` to $`R` is the same as a ring homomorphism from $`A`
to $`R` together with a strict coordinate over $`R`, and it specializes the universal strict
coordinate to that coordinate.

Taking for $`A` a ring classifying formal group laws of some kind, such as the Lazard ring, this
makes the strict isomorphisms between such formal group laws representable by
$`A[b_1, b_2, \ldots]`.

## Main definitions

* {forward}`TauCeti.FormalCoordinate.universalStrictCoordinate`: the strict coordinate
  $`X + \sum b_i X^{i + 1}` over $`A[b_1, b_2, \ldots]`.
* {forward}`TauCeti.FormalCoordinate.strictLift`: the bijection between pairs of a ring homomorphism
  from $`A` to $`R` and a strict coordinate over $`R` and ring homomorphisms from
  $`A[b_1, b_2, \ldots]` to $`R`.

## Main results

* {forward}`TauCeti.FormalCoordinate.map_strictLift_universalStrictCoordinate`: the homomorphism
  attached to $`(f, \varphi)` specializes the universal strict coordinate to $`\varphi`.
* {forward}`TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate`: a ring homomorphism out
  of $`A[b_1, b_2, \ldots]` is determined by its restriction to $`A` and by its base change of the
  universal strict coordinate.

## References

* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A2.1.
-/

public section

noncomputable section

namespace TauCeti.FormalCoordinate

open MvPolynomial

variable {A R : Type*} [CommRing A] [CommRing R]

/-- The universal strict coordinate $`X + \sum_{i \ge 1} b_i X^{i + 1}` over $`A[b_1, b_2, \ldots]`,
whose coefficients are the variables $`b_i`. -/
def universalStrictCoordinate : FormalCoordinate (MvPolynomial ℕ+ A) :=
  ofStrictCoeffs X

/-- The strict coordinate {name}`universalStrictCoordinate` has the variable $`b_i` as its
coefficient of $`X^{i + 1}`. -/
@[simp]
theorem coeff_succ_universalStrictCoordinate (i : ℕ+) :
    PowerSeries.coeff (i + 1) (universalStrictCoordinate (A := A)).toPowerSeries = X i :=
  coeff_succ_ofStrictCoeffs X i

/-- The base change of the universal strict coordinate along {lean}`f` is the strict coordinate
$`X + \sum f(b_i) X^{i + 1}`. -/
theorem map_universalStrictCoordinate (f : MvPolynomial ℕ+ A →+* R) :
    map f universalStrictCoordinate = ofStrictCoeffs (f ∘ X) :=
  map_ofStrictCoeffs f X

/-- Base change of the universal strict coordinate is strict. -/
theorem map_universalStrictCoordinate_mem_ker (f : MvPolynomial ℕ+ A →+* R) :
    map f universalStrictCoordinate ∈ (linearCoeff (R := R)).ker := by
  rw [map_universalStrictCoordinate]
  exact ofStrictCoeffs_mem_ker_linearCoeff _

/-- Applying {lean}`f : A →+* B` to the coefficients of $`A[b_1, b_2, \ldots]` carries the universal
strict coordinate over $`A[b_1, b_2, \ldots]` to the universal strict coordinate over
$`B[b_1, b_2, \ldots]`. -/
@[simp]
theorem map_map_universalStrictCoordinate {B : Type*} [CommRing B] (f : A →+* B) :
    map (MvPolynomial.map f) (universalStrictCoordinate (A := A)) = universalStrictCoordinate := by
  rw [map_universalStrictCoordinate, universalStrictCoordinate]
  congr 1
  funext i
  simp

/-- A ring homomorphism out of $`A[b_1, b_2, \ldots]` is determined by its restriction to {lean}`A`
and by its base change of the universal strict coordinate. -/
theorem ringHom_ext_universalStrictCoordinate {f g : MvPolynomial ℕ+ A →+* R}
    (hC : f.comp C = g.comp C)
    (hφ : map f universalStrictCoordinate = map g universalStrictCoordinate) : f = g :=
  ringHom_ext' hC fun i ↦ by
    simpa using congrArg (fun φ ↦ PowerSeries.coeff (i + 1) φ.toPowerSeries) hφ

/-- *$`A[b_1, b_2, \ldots]` represents strict coordinates over {lean}`A`-algebras*: pairs of a ring
homomorphism $`f` from $`A` to $`R` and a strict coordinate $`\varphi` over {lean}`R` correspond to
ring homomorphisms from $`A[b_1, b_2, \ldots]` to $`R`. The homomorphism attached to $`(f, \varphi)`
restricts to $`f` and sends $`b_i` to the coefficient of $`X^{i + 1}` in $`\varphi`. -/
def strictLift : (A →+* R) × (linearCoeff (R := R)).ker ≃ (MvPolynomial ℕ+ A →+* R) where
  toFun p := eval₂Hom p.1 (strictCoeffsEquiv.symm p.2)
  invFun f := (f.comp C, strictCoeffsEquiv (f ∘ X))
  left_inv p := by
    have h : ⇑(eval₂Hom p.1 (strictCoeffsEquiv.symm p.2)) ∘ X = strictCoeffsEquiv.symm p.2 :=
      funext fun i ↦ eval₂Hom_X' _ _ i
    refine Prod.ext (RingHom.ext (eval₂Hom_C _ _)) ?_
    dsimp only
    rw [h, Equiv.apply_symm_apply]
  right_inv f := ringHom_ext' (RingHom.ext fun r ↦ by simp) fun i ↦ by simp

/-- The ring homomorphism out of {lean}`A` attached to a ring homomorphism {lean}`f` from
$`A[b_1, b_2, \ldots]` to $`R` is its restriction. -/
@[simp]
theorem strictLift_symm_apply_fst (f : MvPolynomial ℕ+ A →+* R) :
    (strictLift.symm f).1 = f.comp C :=
  (rfl)

/-- The strict coordinate attached to a ring homomorphism {lean}`f` from $`A[b_1, b_2, \ldots]`
to $`R` has coefficients $`f (b_i)`. -/
@[simp]
theorem strictLift_symm_apply_snd (f : MvPolynomial ℕ+ A →+* R) :
    (strictLift.symm f).2 = strictCoeffsEquiv (f ∘ X) :=
  (rfl)

/-- The homomorphism attached to $`(f, \varphi)` restricts along {name}`C` to $`f`. -/
@[simp]
theorem strictLift_comp_C (p : (A →+* R) × (linearCoeff (R := R)).ker) :
    (strictLift p).comp C = p.1 :=
  RingHom.ext (eval₂Hom_C _ _)

/-- The homomorphism attached to $`(f, \varphi)` agrees with $`f` on constants. -/
@[simp]
theorem strictLift_C (p : (A →+* R) × (linearCoeff (R := R)).ker) (r : A) :
    strictLift p (C r) = p.1 r :=
  eval₂Hom_C _ _ r

/-- The homomorphism attached to $`(f, \varphi)` sends $`b_i` to the coefficient of $`X^{i + 1}` in
$`\varphi`. -/
@[simp]
theorem strictLift_X (p : (A →+* R) × (linearCoeff (R := R)).ker) (i : ℕ+) :
    strictLift p (X i) = PowerSeries.coeff (i + 1) p.2.val.toPowerSeries :=
  (eval₂Hom_X' _ _ _).trans (strictCoeffsEquiv_symm_apply p.2 i)

/-- The homomorphism attached to $`(f, \varphi)` specializes the universal strict coordinate to
$`\varphi`. -/
@[simp]
theorem map_strictLift_universalStrictCoordinate (p : (A →+* R) × (linearCoeff (R := R)).ker) :
    map (strictLift p) universalStrictCoordinate = p.2.val := by
  have h : ⇑(strictLift p) ∘ X = strictCoeffsEquiv.symm p.2 := funext fun i ↦ by simp
  rw [map_universalStrictCoordinate, h, ← coe_strictCoeffsEquiv_apply, Equiv.apply_symm_apply]

end TauCeti.FormalCoordinate
