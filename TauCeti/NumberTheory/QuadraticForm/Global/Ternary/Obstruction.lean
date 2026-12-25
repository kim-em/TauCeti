/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.SquareClass
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A finite obstruction invisible over $`\mathbb{R}`

The ternary form $`q = \langle1, 1, -3\rangle` over $`\mathbb{Q}`, that is $`x^2 + y^2 - 3z^2`, is
indefinite: it is isotropic over $`\mathbb{R}`, where $`(\sqrt{3}, 0, 1)` is a zero. It is
anisotropic over $`\mathbb{Q}_3`, because $`3` is not a sum of two squares in $`\mathbb{Q}_3`: the
Hilbert symbol $`(-1, 3)_3` is $`-1`, the residue $`-1` being a nonsquare modulo $`3`. Since an
isotropic vector over $`\mathbb{Q}` would remain isotropic over $`\mathbb{Q}_3`, the form is
anisotropic over $`\mathbb{Q}`.

At every real place $`q` is isometric to $`\langle1, 1, -1\rangle`, which is isotropic over
$`\mathbb{Q}`. So the two forms have the same rank and the same signature at every real place but
are not isometric over $`\mathbb{Q}`: real signatures alone do not classify forms over a number
field, and isotropy at the real places does not imply global isotropy. The obstruction is visible at
the finite place $`3`.

More precisely, $`\langle1, 1, -3\rangle` is anisotropic at exactly two finite places of
$`\mathbb{Q}`, those above $`2` and $`3`. These are the finite places at which the Hilbert symbol
$`(-1, 3)` is $`-1`; at every other prime both $`-1` and $`3` are units of odd residue
characteristic, and the form is isotropic there.

## Main results

All in the namespace TauCeti.NumberField.QuadraticForm:

* {forward (full := TauCeti.NumberField.QuadraticForm.not_anisotropic_sumTwoSquaresSubThreeSq_atRealPlace)}`not_anisotropic_sumTwoSquaresSubThreeSq_atRealPlace`:
  $`\langle1, 1, -3\rangle` is isotropic at every real place of $`\mathbb{Q}`.
* {forward (full := TauCeti.NumberField.QuadraticForm.anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff)}`anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff`:
  $`\langle1, 1, -3\rangle` is anisotropic at the finite place above $`p` exactly when $`p` is $`2`
  or $`3`.
* {forward (full := TauCeti.NumberField.QuadraticForm.anisotropic_sumTwoSquaresSubThreeSq)}`anisotropic_sumTwoSquaresSubThreeSq`:
  $`\langle1, 1, -3\rangle` is anisotropic over $`\mathbb{Q}`.
* {forward (full := TauCeti.NumberField.QuadraticForm.equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atRealPlace)}`equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atRealPlace`,
  {forward (full := TauCeti.NumberField.QuadraticForm.not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq)}`not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq`:
  $`\langle1, 1, -3\rangle` and $`\langle1, 1, -1\rangle` are isometric at every real place but not
  over $`\mathbb{Q}`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Chapter III, §1 and Chapter IV, §3.
* O. T. O'Meara, _Introduction to Quadratic Forms_, §66.
-/

public section
noncomputable section

open IsDedekindDomain NumberField QuadraticMap

namespace TauCeti.NumberField.QuadraticForm

/-- The ternary form $`\langle1, 1, -3\rangle` over $`\mathbb{Q}`, isotropic over $`\mathbb{R}` and
anisotropic over $`\mathbb{Q}_3`. -/
def sumTwoSquaresSubThreeSq : _root_.QuadraticForm ℚ (Fin 3 → ℚ) :=
  weightedSumSquares ℚ ![1, 1, -3]

/-- The value of $`\langle1, 1, -3\rangle` at $`(x, y, z)` is $`x^2 + y^2 - 3z^2`. -/
@[simp]
theorem sumTwoSquaresSubThreeSq_apply (x : Fin 3 → ℚ) :
    sumTwoSquaresSubThreeSq x = x 0 ^ 2 + x 1 ^ 2 - 3 * x 2 ^ 2 := by
  simp [sumTwoSquaresSubThreeSq, weightedSumSquares_apply, Fin.sum_univ_three, pow_two]
  ring

/-- The ternary form $`\langle1, 1, -1\rangle` over $`\mathbb{Q}`, isotropic over $`\mathbb{Q}` and
isometric to $`\langle1, 1, -3\rangle` at every real place. -/
def sumTwoSquaresSubSq : _root_.QuadraticForm ℚ (Fin 3 → ℚ) :=
  weightedSumSquares ℚ ![1, 1, -1]

/-- {name}`sumTwoSquaresSubSq` is the diagonal form $`\langle1, 1, -1\rangle`. -/
theorem sumTwoSquaresSubSq_def : sumTwoSquaresSubSq = weightedSumSquares ℚ ![(1 : ℚ), 1, -1] := by
  ext x
  simp [sumTwoSquaresSubSq, weightedSumSquares_apply, Fin.sum_univ_three]

/-- The value of $`\langle1, 1, -1\rangle` at $`(x, y, z)` is $`x^2 + y^2 - z^2`. -/
@[simp]
theorem sumTwoSquaresSubSq_apply (x : Fin 3 → ℚ) :
    sumTwoSquaresSubSq x = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 := by
  simp [sumTwoSquaresSubSq, weightedSumSquares_apply, Fin.sum_univ_three, pow_two]
  ring

/-- $`\langle1, 1, -1\rangle` is nondegenerate. -/
theorem nondegenerate_sumTwoSquaresSubSq : sumTwoSquaresSubSq.Nondegenerate := by
  rw [sumTwoSquaresSubSq_def]
  exact nondegenerate_weightedSumSquares_iff.mpr fun i =>
    isRegular_iff_ne_zero.mpr (by fin_cases i <;> simp)

/-- The form $`\langle1, 1, -3\rangle` is isotropic at every real place of $`\mathbb{Q}`:
$`(\sqrt{3}, 0, 1)` is a zero. -/
theorem not_anisotropic_sumTwoSquaresSubThreeSq_atRealPlace
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.property).toAlgebra
    ¬ (sumTwoSquaresSubThreeSq.atRealPlace w).Anisotropic := by
  intro _
  have he : (sumTwoSquaresSubThreeSq.atRealPlace w).IsometryEquiv
      (weightedSumSquares ℝ fun i =>
        InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) :=
    _root_.QuadraticForm.atRealPlaceWeightedSumSquares w ![(1 : ℚ), 1, -3]
  have hcoeff : (fun i : Fin 3 =>
      InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) = ![(1 : ℝ), 1, -3] := by
    funext i
    fin_cases i <;> simp
  rw [(QuadraticMap.Equivalent.anisotropic_iff ⟨he⟩), hcoeff]
  intro h
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := h ![Real.sqrt 3, 0, 1] (by
    simp [weightedSumSquares_apply, Fin.sum_univ_three, ← pow_two, h3])
  simpa using congrFun h0 2

open _root_.QuadraticForm in
/-- *The anisotropic finite places of $`\langle1, 1, -3\rangle`.* The form $`\langle1, 1, -3\rangle`
is anisotropic at the finite place of $`\mathbb{Q}` above a prime $`p` exactly when $`p` is $`2` or
$`3`: these are the places where the Hilbert symbol $`(-1, 3)` is $`-1`. -/
theorem anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff (v : HeightOneSpectrum (𝓞 ℚ)) :
    (sumTwoSquaresSubThreeSq.atFinitePlace v).Anisotropic ↔
      (Rat.HeightOneSpectrum.primesEquiv v).val = 2 ∨
        (Rat.HeightOneSpectrum.primesEquiv v).val = 3 := by
  have hq : sumTwoSquaresSubThreeSq = weightedSumSquares ℚ ![1, -((-1 : ℚˣ) : ℚ),
      -((Units.mk0 ((3 : ℕ) : ℚ) (Nat.cast_ne_zero.2 three_ne_zero) : ℚˣ) : ℚ)] := by
    ext x
    simp [sumTwoSquaresSubThreeSq, weightedSumSquares_apply, Fin.sum_univ_three]
  rw [← hilbertSymbol_unitAtFinitePlace_neg_one_natCast_eq_neg_one_iff Nat.prime_three rfl,
    ← Int.units_ne_iff_eq_neg, hq, ← not_iff_not, not_not,
    not_anisotropic_atFinitePlace_weightedSumSquares_one_neg_neg_iff_hilbertSymbol_eq_one]

/-- The form $`\langle1, 1, -3\rangle` is anisotropic over $`\mathbb{Q}`: an isotropic vector would
remain isotropic in the completion at $`3`. -/
theorem anisotropic_sumTwoSquaresSubThreeSq : sumTwoSquaresSubThreeSq.Anisotropic := by
  by_contra h
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
  have hv : Rat.HeightOneSpectrum.primesEquiv v = (⟨3, Nat.prime_three⟩ : Nat.Primes) :=
    Equiv.apply_symm_apply _ _
  exact ((_root_.QuadraticForm.isLocallyIsotropic_iff _).mp
    (_root_.QuadraticForm.isLocallyIsotropic_of_not_anisotropic _ h)).1 v
    ((anisotropic_sumTwoSquaresSubThreeSq_atFinitePlace_iff v).mpr (Or.inr (by rw [hv])))

/-- At every real place, $`\langle1, 1, -3\rangle` is isometric to $`\langle1, 1, -1\rangle`. -/
theorem equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atRealPlace
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    let : Algebra ℚ ℝ := (InfinitePlace.embedding_of_isReal w.property).toAlgebra
    (sumTwoSquaresSubThreeSq.atRealPlace w).Equivalent (sumTwoSquaresSubSq.atRealPlace w) := by
  intro _
  have he₁ : (sumTwoSquaresSubThreeSq.atRealPlace w).IsometryEquiv
      (weightedSumSquares ℝ fun i =>
        InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) :=
    _root_.QuadraticForm.atRealPlaceWeightedSumSquares w ![(1 : ℚ), 1, -3]
  have he₂ := _root_.QuadraticForm.atRealPlaceWeightedSumSquares w ![(1 : ℚ), 1, -1]
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hcoeff₁ : (fun i : Fin 3 =>
      InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -3] i)) =
      fun i => ((![1, 1, -Units.mk0 3 h3] : Fin 3 → ℝˣ) i : ℝ) := by
    funext i
    fin_cases i <;> simp
  have hcoeff₂ : (fun i : Fin 3 =>
      InfinitePlace.embedding_of_isReal w.property (![(1 : ℚ), 1, -1] i)) =
      fun i => ((![1, 1, -1] : Fin 3 → ℝˣ) i : ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [hcoeff₁] at he₁
  rw [hcoeff₂] at he₂
  refine (Equivalent.trans ⟨he₁⟩ ?_).trans ⟨he₂.symm⟩
  rw [← weightedSumSquares_units, ← weightedSumSquares_units]
  refine equivalent_weightedSumSquares_of_isSquare_div fun i => ?_
  fin_cases i
  · simp
  · simp
  · refine ⟨Units.mk0 (Real.sqrt 3) (by positivity), Units.ext ?_⟩
    simp [← pow_two, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- $`\langle1, 1, -3\rangle` and $`\langle1, 1, -1\rangle` are not isometric over $`\mathbb{Q}`,
although they are isometric at every real place: the second is isotropic and the first is not. -/
theorem not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq :
    ¬ sumTwoSquaresSubThreeSq.Equivalent sumTwoSquaresSubSq := by
  intro h
  have hani := h.anisotropic_iff.mp anisotropic_sumTwoSquaresSubThreeSq
  have h0 := hani ![1, 0, 1] (by simp)
  simpa using congrFun h0 0

end TauCeti.NumberField.QuadraticForm
