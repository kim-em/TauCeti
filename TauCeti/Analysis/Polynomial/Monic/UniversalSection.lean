/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Monic.OfCoeff
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical section of the universal divisor of the plane

In the elementary symmetric chart {name}`Sym.coeffEquiv`, the symmetric power
$`\operatorname{Sym} \mathbb{C} m` is the space $`\mathbb{C}^m` of lower coefficients $`c` of monic
polynomials $`P_c = ` {name}`TauCeti.Polynomial.monicOfCoeff` $`c` of degree $`m`, collisions of
points included. The *universal divisor* of $`\operatorname{Sym} \mathbb{C} m \times \mathbb{C}` is
the set of pairs $`(D, w)` with $`w` a point of $`D`. In the chart it is the zero set of the
*universal section*

$`F(c, w) = P_c(w)`

({forward}`TauCeti.Polynomial.universalSection`), which vanishes exactly at the pairs $`(c, w)` with
$`w` a root of $`P_c` ({forward}`TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`). For
$`m \ge 1` it is affine in the constant coefficient, $`F(c + t e_0, w) = F(c, w) + t`
({forward}`TauCeti.Polynomial.universalSection_add_single_zero`).

The zero multiplicities of $`F`, read through the zero charges of discs, are computed in
{module -checked}`TauCeti.Analysis.Polynomial.Monic.UniversalSection.ZeroCharge`: along the fibres
the universal divisor carries the multiplicities of the points of $`D`, and it is reduced.

The universal section is the local model of the canonical section of the line bundle of a weighted
divisor in a family: near a curve along which $`m` points of the normal plane move, the divisor of
the family is pulled back from the universal divisor by the map recording the coefficients of those
points, and so is its canonical section. The plane vortex sections over
$`\operatorname{Sym} \mathbb{C} m` are nonvanishing multiples of it
({module -checked}`TauCeti.Analysis.PDE.Vortex.Divisor.UniversalSection`).

## Main definitions

* {forward}`TauCeti.Polynomial.universalSection` $`R` $`m`: the function $`(c, w) \mapsto P_c(w)` on
  $`R^m \times R`.

## Main results

* {forward}`TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`: its zero set is the
  universal divisor of $`\operatorname{Sym} K m \times K`.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 1, §1
  (the local ring of $`\mathbb{C}^n` and the Weierstrass polynomial of a divisor).
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

section Semiring

variable (R : Type*) [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] (m : ℕ)

/-- The *universal section* $`(c, w) \mapsto P_c(w)` on $`R^m \times R`, where
$`P_c = \operatorname{monicOfCoeff}(c)` is the monic polynomial of degree {lean}`m` with lower
coefficients $`c`. Over an algebraically closed field its zero set is the universal divisor of
{lean}`Sym R m × R` in the elementary symmetric chart
({forward}`TauCeti.Polynomial.universalSection_coeffEquiv_eq_zero_iff`). -/
noncomputable def universalSection : C((Fin m → R) × R, R) where
  toFun p := (monicOfCoeff p.1).eval p.2
  continuous_toFun := continuousOn_univ.1 <|
    continuousOn_eval_monicOfCoeff _ continuousOn_fst continuousOn_snd

/-- The universal section, as a function, is $`(c, w) \mapsto P_c(w)`. -/
theorem coe_universalSection :
    ⇑(universalSection R m) = fun p : (Fin m → R) × R ↦ (monicOfCoeff p.1).eval p.2 :=
  (rfl)

variable {R m}

@[simp]
theorem universalSection_apply (c : Fin m → R) (w : R) :
    universalSection R m (c, w) = (monicOfCoeff c).eval w :=
  (rfl)

/-- *The universal section is affine in the constant coefficient.* Adding {lean}`t` to the constant
coefficient adds {lean}`t` to the universal section. -/
theorem universalSection_add_single_zero {n : ℕ} (c : Fin (n + 1) → R) (t w : R) :
    universalSection R (n + 1) (c + Pi.single 0 t, w) = universalSection R (n + 1) (c, w) + t := by
  simp [monicOfCoeff_add_single_zero]

end Semiring

/-- The universal section vanishes at $`(c, w)` exactly when {lean}`w` is a root of $`P_c`. -/
theorem universalSection_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {m : ℕ} {c : Fin m → R} {w : R} :
    universalSection R m (c, w) = 0 ↔ w ∈ (monicOfCoeff c).roots := by
  rw [universalSection_apply, mem_roots (monic_monicOfCoeff c).ne_zero, IsRoot.def]

/-- *The zero set of the universal section is the universal divisor.* In the elementary symmetric
chart of {lean}`Sym K m`, the universal section vanishes at $`(D, w)` exactly when {lean}`w` is a
point of the unordered tuple {lean}`D`. -/
theorem universalSection_coeffEquiv_eq_zero_iff {K : Type*} [Field K] [IsAlgClosed K]
    [TopologicalSpace K] [IsTopologicalSemiring K] {m : ℕ} {D : Sym K m} {w : K} :
    universalSection K m (Sym.coeffEquiv K m D, w) = 0 ↔ w ∈ D := by
  rw [universalSection_eq_zero_iff, ← Sym.coeffEquiv_symm_apply, Equiv.symm_apply_apply,
    Sym.mem_coe]

end TauCeti.Polynomial
