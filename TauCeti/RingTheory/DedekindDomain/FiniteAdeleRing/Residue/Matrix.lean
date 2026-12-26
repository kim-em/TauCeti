/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Algebra.Ring.Idempotent.Units
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Square matrices over the integral finite adeles, place by place

Let $`R` be a Dedekind domain with fraction field $`K` and $`\hat{O} = \prod_v O_v` its integral
finite adeles. This file proves that a square matrix over {forward_lean}`Ô` is invertible as soon as
its reduction modulo every finite place $`v` is invertible over the residue field of $`O_v`, and
uses this to correct any square matrix $`a` over {forward_lean}`Ô` to an invertible one of the form
$`a + (1 - a \cdot x) \cdot c \cdot (1 - y \cdot a)`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.isUnit_of_forall_isUnit_mapMatrix_residue`: a square
  matrix over {forward_lean}`Ô` is invertible if its reduction at every finite place is invertible.
* {forward}`IsDedekindDomain.FiniteAdeleRing.exists_isUnit_add_mul_mul`: for square matrices $`a`,
  $`x`, $`y` over {forward_lean}`Ô`, some $`a + (1 - a \cdot x) \cdot c \cdot (1 - y \cdot a)` is
  invertible.

## Method

For the second result, diagonalize $`a = P \cdot D \cdot Q` over the valuation pair
{forward_lean}`Ô` ({name}`Subring.IsValuationPair.exists_eq_mul_diagonal_mul`) and take
$`c = P \cdot e \cdot Q` for the diagonal idempotent $`e` that is $`1` exactly where the diagonal
entry of $`D` vanishes modulo the place. Modulo each place, $`D` and $`e` then satisfy the
hypotheses of {name}`TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul`.

## References

* Ported from
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at commit
  [bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6)
  (Apache 2.0; it descends from
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean)), file
  [src/Lib/Adelic/Witt/WittTheorem.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Adelic/Witt/WittTheorem.lean)
  ([New.isUnit\_of\_forall\_isUnit\_reduceAt][WT-311], [New.exists\_isUnit\_add\_Ô][WT-321]).
  The statements are recast on
  Tau Ceti's {forward_lean (ns := IsDedekindDomain.FiniteAdeleRing)}`integralAdeles` of a general
  Dedekind domain, with {name}`IsDedekindDomain.FiniteAdeleRing.integralAdelesEquivPi` and
  {name}`IsLocalRing.residue` in place of the source's reduction map reduceAt and idempotent
  construction idem.

[WT-311]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Witt/WittTheorem.lean#L311
[WT-321]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Witt/WittTheorem.lean#L321
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix over the integral finite adeles {forward_lean}`Ô` is invertible if, at every
finite place $`v`, its reduction to the residue field of the local integers $`O_v` is invertible. -/
theorem isUnit_of_forall_isUnit_mapMatrix_residue {M : Matrix ι ι (integralAdeles R K)}
    (hM : ∀ v : HeightOneSpectrum R, IsUnit
      (((IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)).mapMatrix M)) :
    IsUnit M := by
  rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (integralAdelesEquivPi K), Pi.isUnit_iff]
  intro v
  rw [integralAdelesEquivPi_apply, ← IsLocalRing.residue_ne_zero_iff_isUnit, ← RingHom.comp_apply,
    RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 (hM v)).ne_zero

/-- For square matrices {lean}`a`, {lean}`x`, {lean}`y` over the integral finite adeles
{forward_lean}`Ô`, there is a matrix $`c` over {forward_lean}`Ô` such that
$`a + (1 - a \cdot x) \cdot c \cdot (1 - y \cdot a)` is invertible. -/
theorem exists_isUnit_add_mul_mul (a x y : Matrix ι ι (integralAdeles R K)) :
    ∃ c : Matrix ι ι (integralAdeles R K), IsUnit (a + (1 - a * x) * c * (1 - y * a)) := by
  classical
  -- Write `a = P * D * Q` with `D` diagonal and `P`, `Q` invertible, and take `c = P * e * Q`,
  -- where the diagonal idempotent `e` is `1` at the places where the entry of `D` vanishes
  -- modulo the place, and `0` at the others.
  obtain ⟨p, q, d, ha⟩ :=
    (isValuationPair_integralAdeles (R := R) (K := K)).top_subring.exists_eq_mul_diagonal_mul a
  set P : Matrix ι ι (integralAdeles R K) := (GeneralLinearGroup.map (⊤ : Subring _).subtype p).val
  set Q : Matrix ι ι (integralAdeles R K) := (GeneralLinearGroup.map (⊤ : Subring _).subtype q).val
  set D : Matrix ι ι (integralAdeles R K) := diagonal d
  let e : Matrix ι ι (integralAdeles R K) := diagonal fun i ↦ (integralAdelesEquivPi K).symm
    fun v ↦ if IsLocalRing.residue _ (integralProj K v (d i)) = 0 then 1 else 0
  refine ⟨P * e * Q, isUnit_of_forall_isUnit_mapMatrix_residue fun v ↦ ?_⟩
  set f := (IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)
  -- modulo `v`, in each diagonal position exactly one of `D` and `e` is nonzero
  have hD : f.mapMatrix D = diagonal fun i ↦ f (d i) := by
    simp [D, RingHom.mapMatrix_apply, diagonal_map (map_zero f)]
  have he : f.mapMatrix e = diagonal fun i ↦ if f (d i) = 0 then 1 else 0 := by
    simp [e, f, RingHom.mapMatrix_apply, apply_ite]
  have hDe : f.mapMatrix D * f.mapMatrix e = 0 := by
    rw [hD, he, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    ext i
    split_ifs with h <;> simp [h]
  have heD : f.mapMatrix e * f.mapMatrix D = 0 := by
    -- diagonal matrices commute
    rw [hD, he, (commute_diagonal _ _).eq, ← hD, ← he, hDe]
  have hDe_unit : IsUnit (f.mapMatrix D + f.mapMatrix e) := by
    rw [hD, he, diagonal_add, isUnit_diagonal, Pi.isUnit_iff]
    intro i
    refine isUnit_iff_ne_zero.2 ?_
    split_ifs with h <;> simp [h]
  rw [ha]
  simp only [map_add, map_mul, map_sub, map_one]
  exact TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul ((Units.isUnit _).map _)
    ((Units.isUnit _).map _) hDe heD hDe_unit _ _

end IsDedekindDomain.FiniteAdeleRing
