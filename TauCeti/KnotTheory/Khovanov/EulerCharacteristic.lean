/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import TauCeti.Algebra.Homology.EulerCharacteristic.Shift
public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.Khovanov.Unlink
import TauCeti.KnotTheory.Khovanov.EnhancedState.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Khovanov homology and its graded Euler characteristic

The Khovanov homology $`\operatorname{Kh}^{i,j}(D; R)` of a planar oriented code $`D`, defined in
{module}`TauCeti.KnotTheory.Khovanov.Homology`, is the cohomology in cochain degree $`i` of the
quantum component $`j` of the normalized Khovanov complex
{name}`TauCeti.OrientedPDCode.khovanovComplex`. Its graded Euler characteristic is the Laurent
polynomial

$`\chi_q \operatorname{Kh}(D; R) = \sum_j \left(\sum_i (-1)^i \operatorname{rank} \operatorname{Kh}^{i,j}(D; R)\right) q^j`,

with $`q = T` ({forward}`TauCeti.OrientedPDCode.khovanovEulerChar`). Its coefficients are Mathlib's
homology Euler characteristics {name}`HomologicalComplex.homologyEulerChar` of the quantum
components of the normalized Khovanov complex. Only finitely many of them are nonzero, because the
bracket has finite quantum support.

Over a Noetherian ring with the rank-nullity property, such as $`\mathbb{Z}` or a field, the ranks
are the ranks of finitely generated modules, the free ranks in the case of $`\mathbb{Z}`.
Euler–Poincaré then computes each coefficient from the terms of the complex instead of its homology,
and the normalized complex is a cochain shift of the bracket by $`n_-`, so the coefficient of $`q^j`
is the signed count of enhanced states of quantum degree $`j`. In other words,
$`\chi_q \operatorname{Kh}(D; R)` is the enhanced state sum
({forward}`TauCeti.OrientedPDCode.khovanovEulerChar_eq_enhancedStateSum`). For a nonempty diagram
this is Khovanov's theorem that the graded Euler characteristic is $`(q + q^{-1})` times the Jones
polynomial at $`t^{1/2} = -q`
({forward}`TauCeti.OrientedPDCode.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial`). The empty
diagram has graded Euler characteristic $`1`. At $`q = 1`, $`\chi_q \operatorname{Kh}(D; R)`
evaluates to $`2^c`, hence is nonzero and has a nonzero coefficient in some quantum degree
$`j \equiv c(\operatorname{mod}(2))` for every planar diagram, including the empty diagram.

## Main definitions

* {forward}`TauCeti.OrientedPDCode.khovanovEulerChar` (applied to a diagram $`D`, a proof that it
  is planar and a ring $`R`): the graded Euler characteristic of the Khovanov homology of $`D`
  with coefficients in $`R`.

## Main results

* {forward}`TauCeti.OrientedPDCode.homologyEulerChar_khovanovComplex_eq_negOnePow_mul`:
  normalization multiplies the bracket homology Euler characteristic by $`(-1)^n_-` and translates
  the quantum index.
* {forward}`TauCeti.OrientedPDCode.coeff_khovanovEulerChar_eq_sum`: each coefficient is the finite
  alternating sum of homology ranks over the cochain interval $`[-n_-, n_+]`.
* {forward}`TauCeti.OrientedPDCode.coeff_khovanovEulerChar_eq_zero_of_mod_two_ne`: over any
  nontrivial commutative ring, the coefficient of $`q^j` vanishes when
  $`j \bmod 2 \ne \operatorname{componentCount}(D) \bmod 2`.
* {forward}`TauCeti.OrientedPDCode.homologyEulerChar_khovanovComplex`: Euler–Poincaré for each
  quantum component, whose Euler characteristic is the coefficient of $`q^j` in the enhanced state
  sum.
* {forward}`TauCeti.OrientedPDCode.khovanovEulerChar_eq_enhancedStateSum`:
  $`\chi_q \operatorname{Kh}(D; R)` is the enhanced state sum.
* {forward}`TauCeti.OrientedPDCode.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial`: for a nonempty
  diagram, $`\chi_q \operatorname{Kh}(D; R) = (q + q^{-1})\, J(D)|_{t^{1/2} = -q}`.
* {forward}`TauCeti.OrientedPDCode.khovanovEulerChar_empty`: the empty diagram has
  $`\chi_q \operatorname{Kh} = 1`.
* {forward}`TauCeti.OrientedPDCode.eval₂_one_khovanovEulerChar`,
  {forward}`TauCeti.OrientedPDCode.khovanovEulerChar_ne_zero`, and
  {forward}`TauCeti.OrientedPDCode.exists_coeff_khovanovEulerChar_ne_zero`:
  $`\chi_q \operatorname{Kh}(D; R)` evaluates to $`2^c` at $`q = 1`, is nonzero, and has a nonzero
  coefficient in some parity-compatible quantum degree.

## References

* M. Khovanov, _A categorification of the Jones polynomial_, Duke Math. J. 101 (2000).
* D. Bar-Natan, _On Khovanov's categorification of the Jones polynomial_, Algebr. Geom. Topol. 2
  (2002), §1.3 and §2.2.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex LaurentPolynomial

namespace TauCeti.OrientedPDCode

universe u

section Ring

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]

/-- Normalization multiplies the homology Euler characteristic by $`(-1)^n_-` and translates
the quantum index. This is an equality of alternating ranks of actual cohomology modules. -/
theorem homologyEulerChar_khovanovComplex_eq_negOnePow_mul (j : ℤ) :
    (D.khovanovComplex hD R j).homologyEulerChar =
      ((D.negativeCrossingCount : ℤ).negOnePow : ℤ) *
        (D.toPDCode.khovanovBracket hD R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).homologyEulerChar := by
  simp only [homologyEulerChar, GradedObject.eulerChar, ComplexShape.eulerCharSignsUpInt_χ,
    mul_finsum]
  apply finsum_eq_of_bijective (fun i : ℤ ↦ i + D.negativeCrossingCount)
    (Equiv.addRight (D.negativeCrossingCount : ℤ)).bijective
  intro i
  have he := (D.khovanovHomologyBracketIso hD R i j).toLinearEquiv.finrank_eq
  rw [khovanovHomology_def] at he
  rw [he]
  have hs : (D.negativeCrossingCount : ℤ).negOnePow *
      (i + D.negativeCrossingCount).negOnePow = i.negOnePow := by
    rw [Int.negOnePow_add, mul_left_comm]
    simp
  rw [← mul_assoc, ← Units.val_mul, hs]

/-- The Euler characteristic of the terms of the quantum component {lean}`j` of the normalized
Khovanov complex is $`(-1)^n_-` times that of the quantum component $`j - (n_+ - 2n_-)` of the
bracket. -/
theorem eulerChar_khovanovComplex (j : ℤ) :
    (D.khovanovComplex hD R j).eulerChar = ((D.negativeCrossingCount : ℤ).negOnePow : ℤ) *
      (D.toPDCode.khovanovBracket hD R
        (j - (D.positiveCrossingCount - 2 * D.negativeCrossingCount))).eulerChar := by
  have hj : j - ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) =
      j - D.positiveCrossingCount + 2 * D.negativeCrossingCount := by
    ring
  rw [hj, ← CochainComplex.eulerChar_shift]
  exact HomologicalComplex.eulerChar_eq_of_iso (D.khovanovComplexShiftIso hD R j)

section Nontrivial

variable [Nontrivial R]

/-- Only finitely many quantum components of the normalized Khovanov complex have a nonzero
homology Euler characteristic. -/
theorem finite_support_homologyEulerChar_khovanovComplex :
    (Function.support fun j ↦ (D.khovanovComplex hD R j).homologyEulerChar).Finite := by
  refine (D.finite_quantumSupport_khovanovComplex hD R).subset fun j hj hK ↦ hj ?_
  exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
    rw [ModuleCat.finrank_eq_zero_of_isZero
      (ExactAt.of_isZero ((eval _ _ i).map_isZero hK)).isZero_homology,
      Nat.cast_zero, mul_zero]

/-- *The graded Euler characteristic of Khovanov homology* $`\chi_q \operatorname{Kh}(D; R)` of a
planar oriented code {lean}`D`: the Laurent polynomial in $`q = T` whose coefficient of $`q^j` is
the alternating sum $`\sum_i (-1)^i \operatorname{rank} \operatorname{Kh}^{i,j}(D; R)`, Mathlib's
homology Euler characteristic of the quantum component $`j` of the normalized Khovanov complex. -/
def khovanovEulerChar : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (fun j ↦ (D.khovanovComplex hD R j).homologyEulerChar)
    (D.finite_support_homologyEulerChar_khovanovComplex hD R)

/-- The coefficient of $`q^j` in the graded Euler characteristic of Khovanov homology is the
homology Euler characteristic of the quantum component {lean}`j` of the normalized Khovanov complex.
-/
@[simp]
theorem coeff_khovanovEulerChar (j : ℤ) :
    (D.khovanovEulerChar hD R).coeff j = (D.khovanovComplex hD R j).homologyEulerChar := by
  rw [khovanovEulerChar, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

/-- The coefficient formula as an honest finite alternating sum of ranks of
$`\operatorname{Kh}^{i,j}`. Over a field these ranks are dimensions. -/
theorem coeff_khovanovEulerChar_eq_sum (j : ℤ) :
    (D.khovanovEulerChar hD R).coeff j =
      ∑ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
        (i.negOnePow : ℤ) * Module.finrank R (D.khovanovHomology hD R i j) := by
  rw [coeff_khovanovEulerChar,
    homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ _
      (finrankSupport_homology_subset_Icc (D.khovanovComplex hD R j)
        (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ComplexShape.eulerCharSignsUpInt_χ]

/-- Over any nontrivial commutative ring {lean}`R`, the coefficient of $`q^j` in
{lean}`D.khovanovEulerChar hD R` vanishes whenever {lean}`j % 2 ≠ D.componentCount % 2`. -/
theorem coeff_khovanovEulerChar_eq_zero_of_mod_two_ne {j : ℤ}
    (hj : j % 2 ≠ (D.componentCount : ℤ) % 2) :
    (D.khovanovEulerChar hD R).coeff j = 0 := by
  rw [D.coeff_khovanovEulerChar_eq_sum hD R j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ModuleCat.finrank_eq_zero_of_isZero (D.isZero_khovanovHomology_of_mod_two_ne hD R i hj),
    Nat.cast_zero, mul_zero]

/-- The empty diagram has graded Euler characteristic $`1` over every nontrivial
commutative ring. -/
@[simp]
theorem khovanovEulerChar_empty (h : (empty : OrientedPDCode 0).toPDCode.IsPlanar) :
    empty.khovanovEulerChar h R = 1 := by
  classical
  have hn : empty.negativeCrossingCount = 0 := by
    have := empty.positiveCrossingCount_add_negativeCrossingCount
    omega
  have hp : empty.positiveCrossingCount = 0 := by
    have := empty.positiveCrossingCount_add_negativeCrossingCount
    omega
  ext j
  rw [coeff_khovanovEulerChar_eq_sum]
  simp only [hn, hp, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
    Int.negOnePow_zero, Units.val_one, one_mul]
  rw [khovanovHomology_def, ← coeff_pow_eq_finrank_homology_khovanovComplex empty h R j]
  simp [← card_crossinglessComponents, crossinglessComponents_empty]

end Nontrivial

variable [IsNoetherianRing R] [HasRankNullity.{u} R]

/-- *Euler–Poincaré for Khovanov homology*: over a Noetherian ring with the rank-nullity property,
such as $`\mathbb{Z}` or a field, the homology Euler characteristic of the quantum component
{lean}`j` of the normalized Khovanov complex is the coefficient of $`q^j` in the enhanced state sum,
the signed count of enhanced states of quantum degree {lean}`j`. -/
theorem homologyEulerChar_khovanovComplex (j : ℤ) :
    (D.khovanovComplex hD R j).homologyEulerChar = D.enhancedStateSum.coeff j := by
  rw [coeff_enhancedStateSum_eq_homologyEulerChar_khovanovBracket D hD R,
    ← CochainComplex.eulerChar_eq_homologyEulerChar (D.toPDCode.khovanovBracket hD R _)
      (fun _ ↦ inferInstance) 0 n,
    ← eulerChar_khovanovComplex,
    CochainComplex.eulerChar_eq_homologyEulerChar _
      (fun _ ↦ inferInstance)
      (-D.negativeCrossingCount) D.positiveCrossingCount]

/-- *The graded Euler characteristic of Khovanov homology is the enhanced state sum*, over a
Noetherian ring with the rank-nullity property, such as $`\mathbb{Z}` or a field. -/
theorem khovanovEulerChar_eq_enhancedStateSum : D.khovanovEulerChar hD R = D.enhancedStateSum :=
  AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun j ↦ by
    rw [coeff_khovanovEulerChar, homologyEulerChar_khovanovComplex]

/-- *Khovanov's theorem*: the graded Euler characteristic of the Khovanov homology of a nonempty
planar oriented code is $`(q + q^{-1})` times its Jones polynomial at $`t^{1/2} = -q`, over a
Noetherian ring with the rank-nullity property, such as $`\mathbb{Z}` or a field. The hypothesis
{lean}`0 < D.componentCount` says that the diagram is nonempty; the empty diagram has graded Euler
characteristic $`1` ({name}`TauCeti.OrientedPDCode.khovanovEulerChar_empty`). -/
theorem khovanovEulerChar_eq_mul_eval₂_jonesPolynomial (h : 0 < D.toPDCode.componentCount) :
    D.khovanovEulerChar hD R =
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-genericUnit ℤ) D.jonesPolynomial := by
  rw [khovanovEulerChar_eq_enhancedStateSum, enhancedStateSum_eq_mul_eval₂_jonesPolynomial D h]

/-- *At $`q = 1`, the graded Euler characteristic $`\chi_q \operatorname{Kh}(D; R)` equals $`2^c`*,
for every planar oriented diagram over any Noetherian commutative ring {lean}`R` satisfying
rank-nullity. -/
@[simp] theorem eval₂_one_khovanovEulerChar :
    eval₂ (RingHom.id ℤ) 1 (D.khovanovEulerChar hD R) = (2 : ℤ) ^ D.componentCount := by
  rw [D.khovanovEulerChar_eq_enhancedStateSum hD R, D.eval₂_one_enhancedStateSum_eq_two_pow hD]

/-- *The graded Euler characteristic of Khovanov homology is nonzero* for every planar oriented
diagram (including the empty diagram) over any Noetherian commutative ring {lean}`R` satisfying
rank-nullity. -/
theorem khovanovEulerChar_ne_zero : D.khovanovEulerChar hD R ≠ 0 := by
  intro hzero
  have heval := D.eval₂_one_khovanovEulerChar hD R
  rw [hzero, map_zero] at heval
  exact (by positivity : (0 : ℤ) < (2 : ℤ) ^ D.componentCount).ne heval

/-- For every planar oriented PD-code {lean}`D`, some quantum degree $`j \equiv`
{lean}`D.componentCount` $`\pmod 2` has a nonzero coefficient in {lean}`D.khovanovEulerChar hD R`.
-/
theorem exists_coeff_khovanovEulerChar_ne_zero :
    ∃ j : ℤ, j % 2 = (D.componentCount : ℤ) % 2 ∧ (D.khovanovEulerChar hD R).coeff j ≠ 0 := by
  have ⟨j, hj⟩ := Finsupp.ne_iff.mp
    (AddMonoidAlgebra.coeff_eq_zero.not.mpr (D.khovanovEulerChar_ne_zero hD R))
  simp only [zero_apply] at hj
  exact ⟨j, by_contra fun hmod ↦ hj (D.coeff_khovanovEulerChar_eq_zero_of_mod_two_ne hD R hmod), hj⟩

end Ring

end TauCeti.OrientedPDCode
