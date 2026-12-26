/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.MvPolynomial.HomogenizeEquiv
public import TauCeti.RingTheory.NoetherNormalization.Cone.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine charts and specialization on the homogeneous cone of a tuple

For a commutative $`k`-algebra $`A` and a tuple $`g : \iota \to A` with a unit entry $`g(i)`,
scaling by $`(g i)^{-1}` normalizes the $`i`-th coordinate to $`1`, defining
$`\operatorname{coneChartEval}(k, g, hg)` and the _affine chart coordinate ring_
{forward}`TauCeti.ConeAffineChart` of $`k`, $`g` and $`hg`, defined as {name}`MvPolynomial` $`ι`
$`k` modulo {name}`RingHom.ker` of {forward}`MvPolynomial.coneChartEval` of $`k`, $`g` and $`hg`.

The universal coordinates {forward}`TauCeti.ConeAffineChart.coord` of $`g` and $`hg` satisfy
$`\operatorname{coord}(g, hg, i) = 1`
({forward (full := TauCeti.ConeAffineChart.coord_self)}`coord_self`), evaluate polynomials to their
quotient classes ({forward (full := TauCeti.ConeAffineChart.aeval_coord)}`aeval_coord`), and lie on
the cone of $`g` ({forward (full := TauCeti.ConeAffineChart.liesOnCone_coord)}`liesOnCone_coord`).
The chart specializes uniquely
({forward (full := TauCeti.ConeAffineChart.specialize)}`ConeAffineChart.specialize`,
{forward (full := TauCeti.ConeAffineChart.specialize_unique)}`specialize_unique`) to every tuple
$`w : \iota \to B` on the homogeneous cone {name}`TauCeti.LiesOnCone` of $`k` and $`g` with $`w(i)`
a unit, and specializing to $`g` itself is an injective $`k`-algebra embedding into $`A`
({forward (full := TauCeti.ConeAffineChart.specialize_self_injective)}`specialize_self_injective`).
Lifting via the homogenization {name}`MvPolynomial.homogenizeWith` of $`P` with respect to $`X(i)`
in degree {name}`MvPolynomial.totalDegree` of $`P` represents every quotient class up to a unit on
all specializations
({forward (full := TauCeti.ConeAffineChart.associated_aeval_homogenizeWith_X_mk)}`associated_aeval_homogenizeWith_X_mk`),
spreading basic open nonvanishing conditions out to homogeneous unit conditions on the cone
({forward (full := TauCeti.ConeAffineChart.exists_homogeneous_isUnit_specialize)}`exists_homogeneous_isUnit_specialize`).

## References

* D. Eisenbud, _Commutative Algebra with a View Toward Algebraic Geometry_, GTM 150, Springer,
  1995, Chapter 13.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Chapter I, Section 2.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/Cohomology/PointClass/NoetherNormalization.lean][NoetherNormalization]
  (declarations the source's universal chart lemma for coordinate tuples with a unit entry and
  the source's lemma placing points with a unit entry in a basic open set).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[NoetherNormalization]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean
-/

public section

open MvPolynomial

namespace TauCeti

variable (k : Type*) {ι A : Type*} [CommRing k] [CommSemiring A] [Algebra k A]

/-- The coordinate ring of the standard affine chart {lean}`(X i : MvPolynomial ι k) = 1` of the
homogeneous cone of {lean}`g`.
-/
abbrev ConeAffineChart (g : ι → A) {i : ι} (hg : IsUnit (g i)) : Type _ :=
  MvPolynomial ι k ⧸ RingHom.ker (coneChartEval k g hg : MvPolynomial ι k →+* A)

variable {k}

namespace ConeAffineChart

/-- The {lean}`l`-th coordinate generator $`[\![ X(l) ]\!]` of {lean}`ConeAffineChart k g hg`. -/
noncomputable def coord (g : ι → A) {i : ι} (hg : IsUnit (g i)) (l : ι) :
    ConeAffineChart k g hg := Ideal.Quotient.mk _ (X l)

/-- The quotient class of {lean}`(X l : MvPolynomial ι k)` in {lean}`ConeAffineChart k g hg` is
{name}`coord` applied to $`g`, $`hg` and $`l`. -/
@[simp]
theorem mk_X (g : ι → A) {i : ι} (hg : IsUnit (g i)) (l : ι) :
    Ideal.Quotient.mk (RingHom.ker (coneChartEval k g hg : MvPolynomial ι k →+* A)) (X l) =
      coord (k := k) g hg l :=
  (rfl)

/-- Two {lean}`k`-algebra homomorphisms out of {lean}`ConeAffineChart k g hg` agree if they agree on
every coordinate {name}`coord` applied to $`g`, $`hg` and $`l`. -/
@[ext]
theorem algHom_ext {B : Type*} [CommSemiring B] [Algebra k B] {g : ι → A} {i : ι}
    {hg : IsUnit (g i)} {φ ψ : ConeAffineChart k g hg →ₐ[k] B}
    (h : ∀ l, φ (coord (k := k) g hg l) = ψ (coord (k := k) g hg l)) : φ = ψ :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext h)

/-- Evaluating a polynomial at {lean}`coord (k := k) g hg` yields its class in
{lean}`ConeAffineChart k g hg`. -/
@[simp]
theorem aeval_coord (g : ι → A) {i : ι} (hg : IsUnit (g i)) (P : MvPolynomial ι k) :
    aeval (coord (k := k) g hg) P = Ideal.Quotient.mk _ P :=
  (AlgHom.congr_fun (MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ k _)) P).symm

/-- The distinguished coordinate {lean}`coord (k := k) g hg i` equals $`1`. -/
@[simp]
theorem coord_self (g : ι → A) {i : ι} (hg : IsUnit (g i)) :
    coord (k := k) g hg i = 1 :=
  Ideal.kerLiftAlg_injective (coneChartEval k g hg) <| by
    rw [coord, Ideal.kerLiftAlg_mk, map_one, coneChartEval_X, hg.val_inv_mul]

/-- The universal coordinate tuple {lean}`coord (k := k) g hg` lies on the homogeneous cone of
{lean}`g`. -/
theorem liesOnCone_coord (g : ι → A) {i : ι} (hg : IsUnit (g i)) :
    LiesOnCone k g (coord (k := k) g hg) :=
  liesOnCone_iff.mpr fun P _ hP hPg ↦ by
    rw [aeval_coord, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, RingHom.coe_coe,
      coneChartEval_def, hP.aeval_smul_of_algebra, hPg, smul_zero]

section Specialize
variable {B : Type*} [CommSemiring B] [Algebra k B] {g : ι → A} {i : ι} (hg : IsUnit (g i))
  {w : ι → B} (hw : LiesOnCone k g w) (hwi : IsUnit (w i))

/-- Specialization of {lean}`ConeAffineChart k g hg` to $`w : \iota \to B` on the cone of {lean}`g`
with {lean}`w i` a unit, sending {forward_lean}`⟦P⟧` to $`P ((w i)^{-1} \cdot w)`. -/
noncomputable def specialize : ConeAffineChart k g hg →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (coneChartEval k w hwi) fun P hP ↦
    (associated_aeval_homogenizeWith_X hwi P).eq_zero_iff.mp <|
      (liesOnCone_iff.mp hw) _ _ (isHomogeneous_homogenizeWith (isHomogeneous_X k i)) <|
        (associated_aeval_homogenizeWith_X hg P).eq_zero_iff.mpr hP

@[simp]
theorem specialize_mk (P : MvPolynomial ι k) :
    specialize hg hw hwi (Ideal.Quotient.mk _ P) = coneChartEval k w hwi P :=
  Ideal.Quotient.lift_mk _ _ _

@[simp]
theorem specialize_coord (l : ι) :
    specialize hg hw hwi (coord g hg l) = (↑(hwi.unit⁻¹) : B) * w l := by
  rw [coord, specialize_mk, coneChartEval_X]

/-- Scaling the specialized coordinates by {lean}`w i` recovers {lean}`w`. -/
theorem smul_specialize_coord : w i • (specialize hg hw hwi ∘ coord g hg) = w := by
  ext l; simp [← mul_assoc]

/-- Any {lean}`k`-algebra map {lean}`φ` whose coordinates scale by {lean}`w i` to {lean}`w` equals
{name}`specialize`. -/
theorem specialize_unique {φ : ConeAffineChart k g hg →ₐ[k] B}
    (hφ : w i • (φ ∘ coord g hg) = w) : φ = specialize hg hw hwi := by
  refine AlgHom.ext fun d ↦ Quotient.inductionOn d fun P ↦ ?_
  have hcomp : φ.comp (Ideal.Quotient.mkₐ k _) = coneChartEval k w hwi := by
    refine MvPolynomial.algHom_ext fun l ↦ ?_
    calc
      φ (coord g hg l) = (↑(hwi.unit⁻¹) : B) * (w i * φ (coord g hg l)) := by
        rw [← mul_assoc, hwi.val_inv_mul, one_mul]
      _ = (↑(hwi.unit⁻¹) : B) * w l := congrArg _ (congrFun hφ l)
      _ = coneChartEval k w hwi (X l) := (coneChartEval_X w hwi l).symm
  exact (AlgHom.congr_fun hcomp P).trans (specialize_mk hg hw hwi P).symm

/-- On every specialization {lean}`w` with {lean}`w i` a unit,
{lean}`aeval w (P.homogenizeWith (X i) P.totalDegree)` is associated to
{lean}`specialize hg hw hwi (Ideal.Quotient.mk _ P)`. -/
theorem associated_aeval_homogenizeWith_X_mk (P : MvPolynomial ι k) :
    Associated (aeval w (P.homogenizeWith (X i) P.totalDegree))
      (specialize hg hw hwi (Ideal.Quotient.mk _ P)) := by
  rw [specialize_mk]
  exact associated_aeval_homogenizeWith_X hwi P

end Specialize

/-- Specializing {lean}`ConeAffineChart k g hg` to {lean}`g` itself is an injective
{lean}`k`-algebra map into {lean}`A`. -/
theorem specialize_self_injective {g : ι → A} {i : ι} (hg : IsUnit (g i)) :
    Function.Injective (specialize (k := k) hg (liesOnCone_refl g) hg) := by
  have h : specialize (k := k) hg (liesOnCone_refl g) hg =
      Ideal.kerLiftAlg (coneChartEval k g hg) :=
    algHom_ext fun l ↦ by rw [← mk_X, specialize_mk, Ideal.kerLiftAlg_mk]
  rw [h]
  exact Ideal.kerLiftAlg_injective _

/-- *Spreading out basic open loci on a cone.* For nonzero {lean}`b : ConeAffineChart k g hg`, there
is a homogeneous polynomial $`P` not vanishing at {lean}`g` such that for every $`w` on the cone of
{lean}`g` where $`\operatorname{aeval}(w, P)` is a unit, both $`w(i)` and
{tactic}`specialize hg hw hwi b` are units. -/
theorem exists_homogeneous_isUnit_specialize {g : ι → A} {i : ι} (hg : IsUnit (g i))
    {b : ConeAffineChart k g hg} (hb : b ≠ 0) :
    ∃ (P : MvPolynomial ι k) (n : ℕ), P.IsHomogeneous n ∧ aeval g P ≠ 0 ∧
      ∀ {C : Type*} [CommSemiring C] [Algebra k C] {w : ι → C} (hw : LiesOnCone k g w),
        IsUnit (aeval w P) → ∃ hwi : IsUnit (w i), IsUnit (specialize hg hw hwi b) := by
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨Q.homogenizeWith (X i) Q.totalDegree * X i, Q.totalDegree + 1,
    (isHomogeneous_homogenizeWith (isHomogeneous_X k i)).mul (isHomogeneous_X k i), ?_,
    fun hw hP ↦ ?_⟩
  · rw [map_mul, aeval_X]
    have h_ne : specialize hg (liesOnCone_refl g) hg (Ideal.Quotient.mk _ Q) ≠ 0 :=
      fun h ↦ hb (specialize_self_injective hg (h.trans (map_zero _).symm))
    have h_assoc := associated_aeval_homogenizeWith_X_mk hg (liesOnCone_refl g) hg Q
    exact fun h ↦ (h_assoc.ne_zero_iff.mpr h_ne) (hg.mul_left_eq_zero.mp h)
  · rw [map_mul, aeval_X, IsUnit.mul_iff] at hP
    exact ⟨hP.right,
      (associated_aeval_homogenizeWith_X_mk hg hw hP.right Q).isUnit_iff.mp hP.left⟩

end ConeAffineChart

end TauCeti
