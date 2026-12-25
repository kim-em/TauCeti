/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.FormInvariants
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Reciprocity
import TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The product formula for the norm-equation Hilbert symbol and for the Hasse invariant

For $`a, b \in K^x` in a number field $`K`, Hilbert's product formula says that the norm-equation
Hilbert symbols $`(a_v, b_v)_v \in \{\pm 1\}` multiply to $`1` over all the places $`v` of $`K`: the
finite places, read in the completions $`K_v`, and the real places, read in $`\mathbb{R}`. The
complex places contribute nothing, because every element of $`\mathbb{C}` is a square.

Hilbert's reciprocity law in its cohomological form is the vanishing of the sum of the local
invariants of $`(a) \cup (b)` in {lean}`ZMod 2`
({name}`TauCeti.ClassFieldTheory.hilbertProductFormula`), and the product of the norm-equation
symbols over the finite and real places is the sign of that sum
({name}`TauCeti.finprod_hilbertSymbol_mul_prod_hilbertSymbol_eq_neg_one_uzpow`). For $`K` in
{lean}`Type` this gives the norm-equation formula directly, and {name}`Shrink.ringEquiv` applied to
$`K` transports it to number fields in any universe. Over $`\mathbb{Q}` it reads
$`\prod_{\mathcal{l}} (a, b)_{\mathcal{l}} \cdot (a, b)_{\infty} = 1` over the primes $`\mathcal{l}`
and the real place, with the symbols computed in $`\mathbb{Q}_{\mathcal{l}}` and in $`\mathbb{R}`.

Multiplying the product formula over the pairs of coefficients of a diagonalization
$`Q \cong \langle a_1, \ldots, a_n\rangle` gives the product formula for the Hasse invariant of a
regular form $`Q`: the product of its finite Hasse signs and of its real Hasse signs is $`1`. With
the other conditions already checked in {name}`QuadraticForm.isAdmissible_globalInvariants_iff`, the
system of local invariants of every regular form of positive rank over $`K` is then admissible.

## Main results

* {forward}`TauCeti.hilbertSymbol_productFormula`: Hilbert's product formula for the norm-equation
  symbols over every number field.
* {forward}`TauCeti.finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one`: the product formula
  over $`\mathbb{Q}`, with the local symbols in $`\mathbb{Q}_{\mathcal{l}}` and $`\mathbb{R}`.
* {forward}`QuadraticForm.globalInvariants_hasseProduct_eq_one`: the Hasse product formula for every
  regular form over a number field.
* {forward}`QuadraticForm.isAdmissible_globalInvariants`: the system of local invariants of every
  regular form of positive rank over a number field is admissible.

## References

* J.-P. Serre, _A Course in Arithmetic_, Springer (1973), Chapter III, §2, Theorem 3, and
  Chapter IV, §3.1, condition (1) for the Hasse invariants of a form over $`\mathbb{Q}`.
* O. T. O'Meara, _Introduction to Quadratic Forms_, Springer (1963), 71:18, and 72:1 for the
  conditions satisfied by the local invariants of a global form.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace TauCeti

open scoped Classical in
/-- Hilbert's product formula in {lean}`Type`, read directly from the cohomological reciprocity law.
-/
private theorem hilbertSymbol_productFormula_zero {K₀ : Type} [Field K₀] [NumberField K₀]
    (a b : K₀ˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K₀),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b)) *
      ∏ w : {w : InfinitePlace K₀ // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = 1 := by
  rw [finprod_hilbertSymbol_mul_prod_hilbertSymbol_eq_neg_one_uzpow,
    ClassFieldTheory.hilbertProductFormula a b, uzpow_zero]

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- *Hilbert's product formula.* For $`a, b \in K^x` in a number field {lean}`K`, the product of the
norm-equation Hilbert symbols $`(a_v, b_v)_v` over the finite places and of the real Hilbert symbols
$`(a_w, b_w)_w` over the real places of {lean}`K` is $`1`. -/
theorem hilbertSymbol_productFormula (a b : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b)) *
      ∏ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = 1 := by
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  have : NumberField (Shrink.{0} K) := .of_ringEquiv K (Shrink.{0} K) e.symm
  let a₀ : (Shrink.{0} K)ˣ := Units.map (e.symm : K →* Shrink.{0} K) a
  let b₀ : (Shrink.{0} K)ˣ := Units.map (e.symm : K →* Shrink.{0} K) b
  have ha : Units.map (e : Shrink.{0} K →* K) a₀ = a := Units.ext (e.apply_symm_apply a)
  have hb : Units.map (e : Shrink.{0} K →* K) b₀ = b := Units.ext (e.apply_symm_apply b)
  rw [← ha, ← hb, finprod_hilbertSymbol_unitAtFinitePlace_ringEquiv e,
    prod_hilbertSymbol_unitAtRealPlace_ringEquiv e]
  exact hilbertSymbol_productFormula_zero a₀ b₀

/-- *Hilbert's product formula over $`\mathbb{Q}`.* For $`a, b \in \mathbb{Q}^x`, the product over
the primes $`\mathcal{l}` of the Hilbert symbols $`(a, b)_{\mathcal{l}}` computed in
$`\mathbb{Q}_{\mathcal{l}}`, times the Hilbert symbol $`(a, b)_{\infty}` computed in $`\mathbb{R}`,
is $`1`. -/
theorem finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one (a b : ℚˣ) :
    (∏ᶠ ℓ : Nat.Primes, hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom b)) *
      hilbertSymbol (Units.map (algebraMap ℚ ℝ).toMonoidHom a)
        (Units.map (algebraMap ℚ ℝ).toMonoidHom b) = 1 := by
  classical
  -- The unique real place of `ℚ` is the inclusion `ℚ → ℝ`.
  have hreal (x : ℚˣ) (w : {w : InfinitePlace ℚ // w.IsReal}) :
      unitAtRealPlace w x = Units.map (algebraMap ℚ ℝ).toMonoidHom x := by
    ext
    simp [eq_ratCast]
  have h := hilbertSymbol_productFormula a b
  rwa [Fintype.prod_subsingleton _ ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, hreal, hreal,
    ← finprod_comp_equiv (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm,
    finprod_congr fun ℓ ↦ hilbertSymbol_unitAtFinitePlace_rat ℓ a b] at h

end TauCeti

namespace QuadraticForm

open Finset

variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (Q : _root_.QuadraticForm K V) (hQ : Q.Nondegenerate)

/-- *The Hasse product formula.* For every regular form {lean}`Q` over a number field {lean}`K`, the
product of the finite Hasse signs and of the real Hasse signs of {lean}`Q` is $`1`. -/
@[simp]
theorem globalInvariants_hasseProduct_eq_one : (Q.globalInvariants hQ).hasseProduct = 1 := by
  obtain ⟨a, hdiag⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate'
    (QuadraticMap.nondegenerate_associated_iff.mpr hQ).1
  rw [QuadraticMap.weightedSumSquares_units] at hdiag
  rw [Q.globalInvariants_hasseProduct_eq_prod hQ hdiag]
  exact prod_eq_one fun i _ ↦ prod_eq_one fun j _ ↦
    TauCeti.hilbertSymbol_productFormula _ _

/-- *The local invariants of a global form are admissible.* The system of local invariants of
every regular form of positive rank over a number field {lean}`K` is admissible. -/
theorem isAdmissible_globalInvariants (hn : 1 ≤ Module.finrank K V) :
    (Q.globalInvariants hQ).IsAdmissible :=
  (Q.isAdmissible_globalInvariants_iff hQ).mpr ⟨hn, Q.globalInvariants_hasseProduct_eq_one hQ⟩

end QuadraticForm
