/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.OfFn
import TauCeti.Data.Int.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting polynomials of bounded degree and bounded coefficients

For a (semi)ring $`R` and a finite set $`U` of allowed coefficient values, the polynomials of
degree at most $`d` all of whose coefficients lie in $`U` form a set of cardinality at most
$`\#U^{d + 1}`: a polynomial of degree $`\le d` is determined by its $`d + 1` coefficients
$`\operatorname{coeff}(0), \ldots, \operatorname{coeff}(d)`, each of which ranges over $`U`.

Mathlib uses the _finiteness_ of this set inline, as the engine of its
{name (scope := "Mathlib.Algebra.Polynomial.Roots")}`Polynomial.bUnion_roots_finite` (the set of
roots of all polynomials of bounded degree with coefficients in a finite set is finite), where the
same injection $`f \mapsto (\operatorname{coeff}(f, i))_i` appears, but does not expose that
finiteness; this file supplies it together with the cardinality bound.

When the allowed values are prescribed coefficient by coefficient, for
$`\operatorname{coeff}(0), \ldots, \operatorname{coeff}(d)` only, the count is exact: the
coefficient map is then a bijection onto the box of allowed coefficient vectors, since every vector
is the coefficient vector of a polynomial ({name}`Polynomial.ofFn`). Mathlib's
{name (scope := "Mathlib.NumberTheory.MahlerMeasure")}`Polynomial.ncard_boxPoly` (in
{module -checked}`Mathlib.NumberTheory.MahlerMeasure`) is this exact count for integer polynomials
with real interval bounds on each coefficient;
{forward}`TauCeti.Polynomial.ncard_natDegree_le_coeff_mem_pi` generalises it to any semiring and
arbitrary finite sets of allowed values, and its proof follows the {name}`Polynomial.ofFn` argument
of {name (scope := "Mathlib.NumberTheory.MahlerMeasure")}`Polynomial.ncard_boxPoly`.

The integer specialisation counts the polynomials of degree $`\le d` whose coefficients are bounded
in absolute value by $`B`: there are exactly $`(2 \cdot B + 1)^{d + 1}` of them. This is the
elementary counting input for an explicit count of number fields of bounded discriminant: Mathlib's
{name (scope := "Mathlib.NumberTheory.NumberField.Discriminant.Basic")}`NumberField.finite_of_discr_bdd`
already bounds the degree and coefficient height of a generating polynomial of such a field
({name (scope := "Mathlib.NumberTheory.NumberField.Discriminant.Basic")}`NumberField.hermiteTheorem.natDegree_le_rankOfDiscrBdd`,
{name (scope := "Mathlib.NumberTheory.NumberField.Discriminant.Basic")}`NumberField.hermiteTheorem.boundOfDiscBdd`).

The cardinality bound counts a number but does not by itself record finiteness ({name}`Set.ncard` is
$`0` on an infinite set), so each count is paired with the matching finiteness statement: these are
what turn an injection of some family into one of these boxes into an explicit count of the family.
Mathlib proves this finiteness only inline, inside
{name (scope := "Mathlib.Algebra.Polynomial.Roots")}`Polynomial.bUnion_roots_finite`, rather than
exposing it.

## Main results

* {forward}`TauCeti.Polynomial.ncard_natDegree_le_coeff_mem_le`: at most $`\#U^{d + 1}` polynomials
  of degree $`\le d` with every coefficient in a finite set $`U`.
* {forward}`TauCeti.Polynomial.finite_setOf_natDegree_le_coeff_mem`: that family is finite.
* {forward}`TauCeti.Polynomial.ncard_natDegree_le_coeff_mem_pi`,
  {forward}`TauCeti.Polynomial.finite_setOf_natDegree_le_coeff_mem_pi`: the coefficient-dependent
  version, exactly $`\prod_i \#s(i)` polynomials of degree $`\le d` whose $`i`-th coefficient lies
  in $`s(i)`.
* {forward}`TauCeti.Polynomial.ncard_natDegree_le_abs_intCoeff_le`: exactly
  $`(2 \cdot B + 1)^{d + 1}` integer polynomials of degree $`\le d` with every coefficient bounded
  by $`B` in absolute value.
* {forward}`TauCeti.Polynomial.finite_setOf_natDegree_le_abs_intCoeff_le`: that family is finite.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {R : Type*} [Semiring R]

/-- The coefficient map $`f \mapsto (\operatorname{coeff}(f, i))_i` into {lean}`Fin (d + 1) → R` is
injective on the polynomials of degree at most {lean}`d`: such a polynomial is determined by its
first $`d + 1` coefficients. This is the shared injection behind both the count and the finiteness
of the bounded-coefficient family. -/
private theorem coeff_injOn_natDegree_le (d : ℕ) :
    Set.InjOn (fun (f : R[X]) (i : Fin (d + 1)) => f.coeff i) {f | f.natDegree ≤ d} := by
  intro f hf g hg hfg
  rw [Set.mem_ofPred_eq] at hf hg
  exact (ext_iff_natDegree_le hf hg).2 fun i hi => congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩

/-- The polynomials of degree at most {lean}`d` whose $`i`-th coefficient lies in a finite set
$`s(i)` number exactly $`\prod_i \#s(i)`: the coefficient map is a bijection from them onto
{lean}`Fintype.piFinset s`, with inverse {name}`Polynomial.ofFn`. Unlike
{forward}`TauCeti.Polynomial.ncard_natDegree_le_coeff_mem_le`, the allowed values may depend on the
coefficient, for instance to fix the leading coefficient of a monic polynomial, and only
$`\operatorname{coeff}(0), \ldots, \operatorname{coeff}(d)` are constrained.

This generalises Mathlib's
{name (scope := "Mathlib.NumberTheory.MahlerMeasure")}`Polynomial.ncard_boxPoly`, the case
$`R = \mathbb{Z}` with each $`s(i)` the integers in a real interval, and the surjectivity half of
the proof follows its {name}`ofFn` argument ({name}`ofFn_coeff_eq_val_of_lt`,
{name}`ofFn_natDegree_lt`). -/
theorem ncard_natDegree_le_coeff_mem_pi (d : ℕ) (s : Fin (d + 1) → Finset R) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ s i}.ncard =
      ∏ i, (s i).card := by
  classical
  have hinj : Set.InjOn (fun (f : R[X]) (i : Fin (d + 1)) => f.coeff i)
      {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ s i} :=
    (coeff_injOn_natDegree_le d).mono fun f hf => hf.1
  rw [← hinj.ncard_image, ← Fintype.card_piFinset s, ← Set.ncard_coe_finset]
  congr 1
  ext c
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf.2
  · -- Every coefficient vector `c` is that of the polynomial `ofFn (d + 1) c`.
    intro hc
    have hcoeff (i : Fin (d + 1)) : (ofFn (d + 1) c).coeff i = c i :=
      ofFn_coeff_eq_val_of_lt c i.isLt
    refine ⟨ofFn (d + 1) c, ⟨Nat.le_of_lt_succ (ofFn_natDegree_lt d.succ_pos c), fun i => ?_⟩,
      funext hcoeff⟩
    rw [hcoeff]
    exact hc i

/-- The polynomials of degree at most {lean}`d` whose $`i`-th coefficient lies in a finite set
$`s(i)` form a finite set: the coefficient map injects them into the finite box
{lean}`Set.pi Set.univ s`. Finiteness needs no computable finset data, so each $`s(i)` is an
arbitrary finite {name}`Set`. -/
theorem finite_setOf_natDegree_le_coeff_mem_pi (d : ℕ) {s : Fin (d + 1) → Set R}
    (hs : ∀ i, (s i).Finite) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ s i}.Finite := by
  refine ((Set.Finite.pi hs).subset ?_).of_finite_image
    ((coeff_injOn_natDegree_le d).mono fun _ hf => hf.1)
  exact Set.image_subset_iff.2 fun _ hf i _ => hf.2 i

/-- The polynomials of degree at most {lean}`d` whose coefficients all lie in a finite set {lean}`U`
form a finite set: they lie among those whose first $`d + 1` coefficients
$`\operatorname{coeff}(0), \ldots, \operatorname{coeff}(d)` lie in {lean}`U`, which are finite by
{name}`TauCeti.Polynomial.finite_setOf_natDegree_le_coeff_mem_pi`. Finiteness needs no computable
finset data, so {lean}`U` is an arbitrary finite {name}`Set`. (Mathlib proves this only inline,
inside {name (scope := "Mathlib.Algebra.Polynomial.Roots")}`Polynomial.bUnion_roots_finite`.) -/
theorem finite_setOf_natDegree_le_coeff_mem (d : ℕ) {U : Set R} (hU : U.Finite) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ U}.Finite :=
  (finite_setOf_natDegree_le_coeff_mem_pi d fun _ => hU).subset fun _ hf => ⟨hf.1, fun i => hf.2 i⟩

/-- The polynomials of degree at most {lean}`d` whose coefficients all lie in a finite set {lean}`U`
number at most $`\#U^{d + 1}`: they lie among those whose first $`d + 1` coefficients
$`\operatorname{coeff}(0), \ldots, \operatorname{coeff}(d)` lie in {lean}`U`, which number exactly
$`\#U^{d + 1}` by {name}`TauCeti.Polynomial.ncard_natDegree_le_coeff_mem_pi`. -/
theorem ncard_natDegree_le_coeff_mem_le (d : ℕ) (U : Finset R) :
    {f : R[X] | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ U}.ncard ≤ U.card ^ (d + 1) :=
  calc {f : R[X] | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ U}.ncard
      ≤ {f : R[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ U}.ncard :=
        Set.ncard_le_ncard (fun _ hf => ⟨hf.1, fun i => hf.2 i⟩)
          (finite_setOf_natDegree_le_coeff_mem_pi d fun _ => U.finite_toSet)
    _ = ∏ _i : Fin (d + 1), U.card := ncard_natDegree_le_coeff_mem_pi d fun _ => U
    _ = U.card ^ (d + 1) := by rw [Finset.prod_const, Finset.card_fin]

/-- Bounding an integer coefficient by {lean}`B` in absolute value is membership in the interval
$`[-B, B]`, and for a polynomial of degree at most {lean}`d` only
$`\operatorname{coeff}(0), \ldots, \operatorname{coeff}(d)` need checking (the others vanish), so
the two spellings of the bounded-degree, bounded-coefficient family agree. -/
private theorem setOf_abs_intCoeff_le_eq (d B : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)} =
      {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i : Fin (d + 1), f.coeff i ∈ Finset.Icc (-(B : ℤ)) B} := by
  ext f
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, ← abs_le]
  refine and_congr_right fun hd => ⟨fun h i => h i, fun h i => ?_⟩
  rcases le_or_gt i d with hi | hi
  · exact h ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi), abs_zero]
    exact B.cast_nonneg

/-- The integer polynomials of degree at most {lean}`d` all of whose coefficients are bounded by
{lean}`B` in absolute value number exactly $`(2 \cdot B + 1)^{d + 1}`: each of the $`d + 1`
coefficients $`\operatorname{coeff}(0), \ldots, \operatorname{coeff}(d)` ranges independently over
the $`2 \cdot B + 1` integers in $`[-B, B]`. -/
theorem ncard_natDegree_le_abs_intCoeff_le (d B : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)}.ncard = (2 * B + 1) ^ (d + 1) := by
  rw [setOf_abs_intCoeff_le_eq, ncard_natDegree_le_coeff_mem_pi,
    Int.card_Icc_neg_natCast_natCast]
  simp

/-- The integer polynomials of degree at most {lean}`d` all of whose coefficients are bounded by
{lean}`B` in absolute value form a finite set: their coefficients range over the finite interval
$`[-B, B]`. -/
theorem finite_setOf_natDegree_le_abs_intCoeff_le (d B : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (B : ℤ)}.Finite := by
  rw [setOf_abs_intCoeff_le_eq]
  exact finite_setOf_natDegree_le_coeff_mem_pi d fun _ => (Finset.Icc (-(B : ℤ)) B).finite_toSet

end TauCeti.Polynomial
