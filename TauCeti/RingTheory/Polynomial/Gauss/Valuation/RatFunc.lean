/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.ResidueField
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gauss valuation on a rational function field

Let $`v` be a valuation on a field $`K` with values in a linearly ordered commutative group with
zero $`\Gamma_0`, and let $`r` be a unit of $`\Gamma_0`. The Gauss valuation
{name}`Valuation.gauss` of $`v` at radius $`r` on $`K[X]` extends to the rational function field
$`K(X)`, giving {forward}`Valuation.gaussRatFunc` of $`v` at radius $`r`, under which $`p / q` has
value {name}`Polynomial.gaussValuation` of $`p` (for $`v` and $`r`) divided by that of $`q`. It
extends $`v`, and $`X` has value $`r`.

At radius $`1` this is the _Gauss extension_ of $`v` to $`K(X)`. Its residue field is the rational
function field over the residue field $`k` of $`v`, generated over $`k` by the residue of $`X`,
which is transcendental over $`k`. In particular this residue field is infinite, even when $`k` is
finite, and so is the valuation ring of the Gauss extension modulo any element of valuation $`< 1`.

## Main definitions

* {forward}`Valuation.gaussRatFunc` of $`v` at radius $`r`: the Gauss valuation of $`v` at radius
  $`r` on $`K(X)`.
* {forward}`Valuation.gaussRatFuncResidueFieldEquiv` of $`v`: for radius $`1`, the isomorphism of
  $`k`-algebras from $`k(X)` to the residue field of the Gauss extension, sending $`X` to the
  residue of $`X`.

## Main results

* {forward}`Valuation.gaussRatFunc_algebraMap`, {forward}`Valuation.gaussRatFunc_C`,
  {forward}`Valuation.gaussRatFunc_X`: the values on polynomials, constants and the variable.
* {forward}`Valuation.gaussRatFunc_comap_algebraMap` and {forward}`Valuation.eq_gaussRatFunc_iff`:
  the Gauss valuation on $`K(X)` restricts to {name}`Valuation.gauss` of $`v` at radius $`r` on
  $`K[X]`, and is the only valuation that does.
* {forward}`Valuation.gaussRatFunc_comap_C` and the instance {name}`Valuation.HasExtension` for $`v`
  and {forward}`Valuation.gaussRatFunc` of $`v` at radius $`r`: the Gauss valuation extends $`v`.
* {forward}`Valuation.gaussRatFuncResidueFieldEquiv_X`,
  {forward}`Valuation.gaussRatFuncResidueFieldEquiv_C`: the isomorphism sends $`X` to the residue of
  $`X` and is the identity on $`k`.
* {forward}`Valuation.infinite_residueField_gaussRatFunc`: the residue field of the Gauss extension
  is infinite.
* {forward}`Valuation.infinite_quotient_span_natCast_gaussRatFunc`,
  {forward}`Valuation.natCard_quotient_span_natCast_gaussRatFunc`: if $`v(p) < 1`, the valuation
  ring of the Gauss extension modulo $`p` is infinite, so its {name}`Nat.card` is $`0`.

## References

* S. Bosch, U. Güntzer, and R. Remmert, _Non-Archimedean Analysis_, §5.1.
* A. J. Engler and A. Prestel, _Valued Fields_, Springer, 2005, §2.2.
-/

public section

open Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- At a nonzero radius, nonzero polynomials have nonzero Gauss valuation. -/
private theorem nonZeroDivisors_le_primeCompl_supp_gauss (r : Γ₀ˣ) :
    K[X]⁰ ≤ (v.gauss r).supp.primeCompl := fun p hp ↦ by
  rw [Ideal.mem_primeCompl_iff, supp_gauss v r.ne_zero, Ideal.eq_bot_of_prime v.supp, Ideal.map_bot,
    Ideal.mem_bot]
  exact nonZeroDivisors.ne_zero hp

/-- The Gauss valuation of {lean}`v` at radius {lean}`r` on the rational function field $`K(X)`: the
extension of the Gauss valuation {lean}`v.gauss r` of $`K[X]` to its fraction field, given by
Mathlib's {name}`Valuation.extendToLocalization`. At radius $`1` it is the Gauss extension of
{lean}`v` to $`K(X)`. -/
noncomputable def gaussRatFunc (r : Γ₀ˣ) : Valuation (RatFunc K) Γ₀ :=
  (v.gauss r).extendToLocalization (v.nonZeroDivisors_le_primeCompl_supp_gauss r) (RatFunc K)

variable (r : Γ₀ˣ)

/-- The Gauss valuation of a polynomial, viewed as a rational function, is its Gauss valuation. -/
@[simp]
theorem gaussRatFunc_algebraMap (p : K[X]) :
    v.gaussRatFunc r (algebraMap K[X] (RatFunc K) p) = p.gaussValuation v r := by
  rw [gaussRatFunc, extendToLocalization_apply_map_apply, gauss_apply]

/-- The Gauss valuation on $`K(X)` restricts to the Gauss valuation {lean}`v.gauss r` on $`K[X]`. -/
@[simp]
theorem gaussRatFunc_comap_algebraMap :
    (v.gaussRatFunc r).comap (algebraMap K[X] (RatFunc K)) = v.gauss r := by
  ext p
  simp

/-- A valuation on $`K(X)` is the Gauss valuation {lean}`v.gaussRatFunc r` iff it restricts to the
Gauss valuation {lean}`v.gauss r` on $`K[X]`: a valuation on $`K(X)` is determined by its values on
$`K[X]`. -/
theorem eq_gaussRatFunc_iff {w : Valuation (RatFunc K) Γ₀} :
    w = v.gaussRatFunc r ↔ w.comap (algebraMap K[X] (RatFunc K)) = v.gauss r := by
  refine ⟨fun h ↦ h ▸ v.gaussRatFunc_comap_algebraMap r, fun h ↦ ext fun x ↦ ?_⟩
  have hw (p : K[X]) : w (algebraMap K[X] (RatFunc K) p) = p.gaussValuation v r := by
    rw [← comap_apply, h, gauss_apply]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) x
  rw [map_div₀, map_div₀, hw, hw, gaussRatFunc_algebraMap, gaussRatFunc_algebraMap]

/-- The Gauss valuation of a constant is its valuation. -/
@[simp]
theorem gaussRatFunc_C (a : K) : v.gaussRatFunc r (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussRatFunc_algebraMap, gaussValuation_C]

/-- The variable has Gauss valuation {lean}`r`. -/
@[simp]
theorem gaussRatFunc_X : v.gaussRatFunc r RatFunc.X = r := by
  rw [← RatFunc.algebraMap_X, gaussRatFunc_algebraMap, gaussValuation_X]

/-- The Gauss valuation on $`K(X)` restricts to {lean}`v` on the constants. -/
@[simp]
theorem gaussRatFunc_comap_C : (v.gaussRatFunc r).comap RatFunc.C = v := by
  ext a
  simp

/-- The Gauss valuation on $`K(X)` is an extension of {lean}`v`. -/
instance hasExtension_gaussRatFunc : v.HasExtension (v.gaussRatFunc r) :=
  ⟨by rw [RatFunc.algebraMap_eq_C, gaussRatFunc_comap_C]; exact IsEquiv.refl⟩

/-- The valuation subring of the Gauss valuation on $`K(X)` lies over the valuation subring
of {lean}`v`. -/
@[simp]
theorem gaussRatFunc_valuationSubring_comap_C :
    (v.gaussRatFunc r).valuationSubring.comap RatFunc.C = v.valuationSubring := by
  rw [← valuationSubring_comap, gaussRatFunc_comap_C]

/-! ### The residue field of the Gauss extension -/

/-- The variable lies in the valuation subring of the Gauss extension. -/
theorem X_mem_valuationSubring_gaussRatFunc :
    RatFunc.X ∈ (v.gaussRatFunc 1).valuationSubring := by
  simp [mem_valuationSubring_iff]

/-- The variable, as an element of the valuation subring of the Gauss extension. -/
private noncomputable abbrev integerX : (v.gaussRatFunc 1).valuationSubring :=
  ⟨RatFunc.X, v.X_mem_valuationSubring_gaussRatFunc⟩

/-- Evaluating a polynomial over the valuation subring of {lean}`v` at {name}`X` in the valuation
subring of the Gauss extension gives that polynomial as a rational function. -/
private theorem coe_aeval_integerX (q : v.valuationSubring[X]) :
    (aeval v.integerX q : RatFunc K) =
      algebraMap K[X] (RatFunc K) (q.map (algebraMap v.valuationSubring K)) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  exact map_aeval_eq_aeval_map (φ := algebraMap v.valuationSubring K)
    (ψ := (v.gaussRatFunc 1).valuationSubring.subtype)
    (RingHom.ext fun a ↦
      (HasExtension.coe_algebraMap_valuationSubring_eq v (v.gaussRatFunc 1) a).symm) q v.integerX

/-- A polynomial over the valuation subring of {lean}`v` with nonzero reduction gives a unit of the
valuation subring of the Gauss extension. -/
private theorem isUnit_aeval_integerX {q : v.valuationSubring[X]}
    (hq : q.map (residue v.valuationSubring) ≠ 0) : IsUnit (aeval v.integerX q) := by
  rw [(valuationSubring.integers _).isUnit_iff_valuation_eq_one, ValuationSubring.algebraMap_apply,
    coe_aeval_integerX, gaussRatFunc_algebraMap, Units.val_one]
  exact (gaussValuation_map_valuationSubring_eq_one_iff v q).mpr hq

/-- The residue of {name}`X` in the residue field of the Gauss extension. -/
private noncomputable abbrev residueX : ResidueField (v.gaussRatFunc 1).valuationSubring :=
  residue _ v.integerX

/-- Reduction commutes with evaluation at {name}`X`: the residue of a polynomial over the valuation
subring of {lean}`v`, viewed in the Gauss extension, is its reduction evaluated at the residue of
{name}`X`. -/
private theorem residue_aeval_integerX (q : v.valuationSubring[X]) :
    residue _ (aeval v.integerX q) = aeval v.residueX (q.map (residue v.valuationSubring)) :=
  map_aeval_eq_aeval_map (φ := residue v.valuationSubring) (ψ := residue _)
    (RingHom.ext fun a ↦ IsLocalRing.ResidueField.algebraMap_residue a) q v.integerX

/-- The residue of {name}`X` in the Gauss extension is transcendental over the residue field of
{lean}`v`. -/
private theorem transcendental_residueX :
    Transcendental (ResidueField v.valuationSubring) v.residueX := by
  refine transcendental_iff_injective.mpr <|
    (injective_iff_map_eq_zero _).mpr fun P hP ↦ by_contra fun hP0 ↦ ?_
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ residue_surjective P
  rw [← residue_aeval_integerX] at hP
  exact (residue_ne_zero_iff_isUnit _).mpr (v.isUnit_aeval_integerX hP0) hP

/-- Every residue class of the Gauss extension is a quotient of polynomials over the residue
field of {lean}`v` in the residue of {name}`X`. -/
private theorem exists_residue_eq_div (x : (v.gaussRatFunc 1).valuationSubring) :
    ∃ P Q : (ResidueField v.valuationSubring)[X],
      residue _ x = aeval v.residueX P / aeval v.residueX Q := by
  obtain ⟨P, Q, hQ, hx⟩ := IsFractionRing.div_surjective (A := K[X]) (x : RatFunc K)
  obtain ⟨c, q, hc, rfl, -, hq⟩ := exists_eq_C_mul_map_residue_ne_zero v Q
  have hc0 : c ≠ 0 := by rintro rfl; simp at hQ
  -- In `K(X)`, `x` times `q(X)` is the numerator `C c⁻¹ * P`.
  have hxq : (x : RatFunc K) * algebraMap K[X] (RatFunc K) (q.map (algebraMap _ K)) =
      algebraMap K[X] (RatFunc K) (C c⁻¹ * P) := by
    have hq0 : algebraMap K[X] (RatFunc K) (q.map (algebraMap v.valuationSubring K)) ≠ 0 :=
      fun h ↦ (v.isUnit_aeval_integerX hq).ne_zero (Subtype.ext ((coe_aeval_integerX v q).trans h))
    have hc0' : RatFunc.C c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    rw [← hx, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_inv₀]
    field_simp
  -- So the numerator lies in the valuation ring, and lifts to a polynomial over that of `v`.
  have hP : (C c⁻¹ * P).gaussValuation v 1 ≤ 1 := by
    rw [← Units.val_one, ← gaussRatFunc_algebraMap, ← hxq, ← coe_aeval_integerX]
    exact (mem_valuationSubring_iff _ _).mp (x * aeval v.integerX q).property
  obtain ⟨p, hp⟩ : ∃ p : v.valuationSubring[X], p.map (algebraMap _ K) = C c⁻¹ * P :=
    (mem_lifts _).mp (v.gaussValuation_le_one_iff_mem_lifts.mp hP)
  have hmul : x * aeval v.integerX q = aeval v.integerX p :=
    Subtype.ext (by rw [MulMemClass.coe_mul, coe_aeval_integerX, coe_aeval_integerX, hp, hxq])
  refine ⟨p.map (residue _), q.map (residue _), ?_⟩
  rw [← residue_aeval_integerX, ← residue_aeval_integerX, ← hmul, map_mul,
    mul_div_cancel_right₀ _ ((v.isUnit_aeval_integerX hq).map (residue _)).ne_zero]

/-- The residue of {name}`X` generates the residue field of the Gauss extension over the residue
field of {lean}`v`. -/
private theorem adjoin_residueX_eq_top :
    IntermediateField.adjoin (ResidueField v.valuationSubring) {v.residueX} = ⊤ :=
  eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    exact (IntermediateField.mem_adjoin_simple_iff _ _).mpr (v.exists_residue_eq_div x)

/-- The residue field of the Gauss extension is transcendental over the residue field of {lean}`v`.
-/
private theorem algebraTranscendental_residueField :
    Algebra.Transcendental (ResidueField v.valuationSubring)
      (ResidueField (v.gaussRatFunc 1).valuationSubring) :=
  ⟨⟨_, v.transcendental_residueX⟩⟩

/-- The residue field of the Gauss extension of {lean}`v` to $`K(X)` is the rational function field
over the residue field of {lean}`v`, with the residue of {name}`X` as variable. It is the
isomorphism {name}`TauCeti.RatFunc.algEquivOfAdjoinEqTop` attached to the residue of {name}`X`,
which is a transcendental generator. -/
noncomputable def gaussRatFuncResidueFieldEquiv :
    RatFunc (ResidueField v.valuationSubring) ≃ₐ[ResidueField v.valuationSubring]
      ResidueField (v.gaussRatFunc 1).valuationSubring :=
  haveI := v.algebraTranscendental_residueField
  TauCeti.RatFunc.algEquivOfAdjoinEqTop v.adjoin_residueX_eq_top

/-- The isomorphism {name}`Valuation.gaussRatFuncResidueFieldEquiv` sends {name}`X` to the residue
of {name}`X`. -/
@[simp]
theorem gaussRatFuncResidueFieldEquiv_X :
    v.gaussRatFuncResidueFieldEquiv RatFunc.X =
      residue _ ⟨RatFunc.X, v.X_mem_valuationSubring_gaussRatFunc⟩ :=
  haveI := v.algebraTranscendental_residueField
  TauCeti.RatFunc.algEquivOfAdjoinEqTop_X _

/-- The isomorphism {name}`Valuation.gaussRatFuncResidueFieldEquiv` is the identity on the residue
field of {lean}`v`, embedded in both sides. -/
@[simp]
theorem gaussRatFuncResidueFieldEquiv_C (a : ResidueField v.valuationSubring) :
    v.gaussRatFuncResidueFieldEquiv (RatFunc.C a) =
      algebraMap (ResidueField v.valuationSubring)
        (ResidueField (v.gaussRatFunc 1).valuationSubring) a := by
  rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]

/-- The residue field of the Gauss extension of {lean}`v` to $`K(X)` is infinite. -/
instance infinite_residueField_gaussRatFunc :
    Infinite (ResidueField (v.gaussRatFunc 1).valuationSubring) :=
  v.transcendental_residueX.infinite

/-- If {lean}`v p < 1`, the valuation ring of the Gauss extension of {lean}`v` to $`K(X)` modulo
{lean}`p` is infinite: {lean}`p` lies in its maximal ideal, and its residue field is infinite. -/
theorem infinite_quotient_span_natCast_gaussRatFunc {p : ℕ} (hp : v p < 1) :
    Infinite ((v.gaussRatFunc 1).valuationSubring ⧸
      Ideal.span {(p : (v.gaussRatFunc 1).valuationSubring)}) := by
  refine TauCeti.infinite_quotient_of_le_maximalIdeal ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  rw [mem_maximalIdeal_iff, Subring.coe_natCast, ← map_natCast (RatFunc.C (K := K)), gaussRatFunc_C]
  exact hp

/-- If {lean}`v p < 1`, the valuation ring of the Gauss extension of {lean}`v` to $`K(X)` modulo
{lean}`p` is infinite, so its {name}`Nat.card` is $`0`. -/
theorem natCard_quotient_span_natCast_gaussRatFunc {p : ℕ} (hp : v p < 1) :
    Nat.card ((v.gaussRatFunc 1).valuationSubring ⧸
      Ideal.span {(p : (v.gaussRatFunc 1).valuationSubring)}) = 0 :=
  have := v.infinite_quotient_span_natCast_gaussRatFunc hp
  Nat.card_eq_zero_of_infinite

end Valuation
