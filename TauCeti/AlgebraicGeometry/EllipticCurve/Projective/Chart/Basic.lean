/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard affine charts of the projective Weierstrass cubic

For a Weierstrass curve $`W'` over $`R` and a homogeneous coordinate $`X_i`, the standard affine
chart $`D_+(X_i)` of the projective cubic is the spectrum of the degree-zero part $`A_{X_i}` of the
localization of the homogeneous coordinate ring $`A = R[X_0, X_1, X_2] / (W(X_0, X_1, X_2))` away
from $`X_i`. This file identifies $`A_{X_i}` with the dehomogenized ring

$`R[X_0, X_1, X_2] / (W(X_0, X_1, X_2), X_i - 1)`,

the fraction $`a / X_i^n` corresponding to the class of $`a` with $`X_i` set to $`1`. Keeping all
three variables and adding the relation $`X_i - 1` treats the three charts uniformly, and presents
each chart by three generators and two relations; this is the form in which the smoothness of the
projective model is checked. The isomorphism is the chart isomorphism
{name}`HomogeneousIdeal.awayEquivDehomogenize` of a general quotient by a homogeneous ideal, onto
$`R[Y_0, Y_1] / (W|_{X_i = 1})`, followed by the identification of that ring with the chart ring.

## Main definitions

* {forward}`WeierstrassCurve.Projective.chartRelation` of $`W'` and $`i`: the two relations
  $`W(X_0, X_1, X_2)` and $`X_i - 1`.
* {forward}`WeierstrassCurve.Projective.ChartRing` of $`W'` and $`i`: the quotient of
  $`R[X_0, X_1, X_2]` by them.
* {forward}`WeierstrassCurve.Projective.awayEquivChartRing` of $`W'` and $`i`: the isomorphism
  $`A_{(X_i)} \simeq_{+*} \operatorname{ChartRing}`.
* {forward}`WeierstrassCurve.Projective.chartPoint` of $`W'` and $`i`: the universal point of the
  chart, whose coordinates are the classes of $`X_0, X_1, X_2` in
  {forward}`WeierstrassCurve.Projective.ChartRing` of $`W'` and $`i`.
* {forward}`WeierstrassCurve.Projective.awayEvalHom` of $`W'` and $`g`: the homomorphism from
  $`A_{(X_i)}` to $`S`, $`a / X_i^n \mapsto a(P) / P_i^n`, at a solution $`P` of the equation of
  $`W'` base-changed along $`g` with $`P_i` a unit.

## Main results

* {forward}`WeierstrassCurve.Projective.awayEquivChartRing_mk`: the isomorphism sends $`a / X_i^n`
  to the class of $`a`.
* {forward}`WeierstrassCurve.Projective.awayEquivChartRing_symm_comp_algebraMap`: the isomorphism is
  compatible with the structure maps from $`R`.
* {forward}`WeierstrassCurve.Projective.equation_chartPoint`: the universal point of the chart is a
  solution of the Weierstrass equation over {forward}`WeierstrassCurve.Projective.ChartRing` of
  $`W'` and $`i`.

## References

* {cite "hartshorne1977"}[R. Hartshorne, _Algebraic Geometry_, II.2.5]

## Provenance

{forward (full := WeierstrassCurve.Projective.chartPoint)}`chartPoint` and
{forward (full := WeierstrassCurve.Projective.equation_chartPoint)}`equation_chartPoint` are adapted
from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], file
[projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartRing.lean][AdditionChartRing]
([affineChartPoint][AdditionChartRing-49] and
[equation\_affineChartPoint][AdditionChartRing-71]), stated for TauCeti's
{forward (full := WeierstrassCurve.Projective.ChartRing)}`ChartRing`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[AdditionChartRing]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartRing.lean
[AdditionChartRing-49]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartRing.lean#L49
[AdditionChartRing-71]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartRing.lean#L71
-/

public section

open MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace WeierstrassCurve.Projective

variable {R : Type*} [CommRing R] (W' : Projective R) (i : Fin 3)

/-- The two relations $`W(X_0, X_1, X_2)` and $`X_i - 1` cutting out the standard affine chart
$`X_i \ne 0` of the projective Weierstrass cubic, as a closed subscheme of affine $`3`-space. -/
noncomputable def chartRelation : Fin 2 → MvPolynomial (Fin 3) R :=
  ![W'.polynomial, X i - 1]

@[simp]
theorem chartRelation_zero : W'.chartRelation i 0 = W'.polynomial :=
  (rfl)

@[simp]
theorem chartRelation_one : W'.chartRelation i 1 = X i - 1 :=
  (rfl)

/-- The coordinate ring $`R[X_0, X_1, X_2] / (W(X_0, X_1, X_2), X_i - 1)` of the standard affine
chart $`X_i \ne 0` of the projective Weierstrass cubic. -/
abbrev ChartRing : Type _ :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span (Set.range (W'.chartRelation i))

/-- In the chart ring {lean}`ChartRing W' i`, the class of the coordinate $`X_i` is $`1`. -/
@[simp]
theorem chartRing_mk_X_self : (Ideal.Quotient.mk _ (X i) : W'.ChartRing i) = 1 :=
  (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (Ideal.subset_span ⟨1, by simp⟩)

/-- Evaluation at the classes of the remaining coordinates: from $`R[Y_0, Y_1]` to
{lean}`ChartRing W' i`, $`Y_j \mapsto X_{\operatorname{succAbove}(i, j)}`. -/
private noncomputable def aevalChartRing : MvPolynomial (Fin 2) R →ₐ[R] W'.ChartRing i :=
  aeval fun j ↦ Ideal.Quotient.mk _ (X (i.succAbove j))

/-- Evaluating the dehomogenization of {lean}`p` at the classes of the remaining coordinates gives
the class of {lean}`p`, since the class of $`X_i` is $`1`. -/
private theorem aevalChartRing_dehomogenize (p : MvPolynomial (Fin 3) R) :
    W'.aevalChartRing i (TauCeti.dehomogenize i p) = Ideal.Quotient.mk _ p := by
  have h : i.insertNth 1 (fun j ↦ Ideal.Quotient.mk _ (X (i.succAbove j))) =
      fun k ↦ (Ideal.Quotient.mk _ (X k) : W'.ChartRing i) :=
    Fin.insertNth_eq_iff.mpr ⟨(W'.chartRing_mk_X_self i).symm, rfl⟩
  rw [aevalChartRing, TauCeti.aeval_dehomogenize, h]
  -- `Ideal.Quotient.mkₐ` is determined by the classes of the variables
  exact (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ R _)) p).symm

/-- The dehomogenized ring $`R[Y_0, Y_1] / (W|_{X_i = 1})` maps to the chart ring by
$`Y_j \mapsto X_{\operatorname{succAbove}(i, j)}`. -/
private noncomputable def dehomogenizeToChartRing :
    (MvPolynomial (Fin 2) R ⧸ W'.homogeneousIdeal.toIdeal.map
      (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i))) →ₐ[R]
      W'.ChartRing i :=
  Ideal.Quotient.liftₐ _ (W'.aevalChartRing i) fun p hp ↦ by
    refine RingHom.mem_ker.mp (Ideal.map_le_iff_le_comap.mpr (fun q hq ↦ ?_) hp)
    rw [Ideal.mem_comap, RingHom.coe_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aevalChartRing_dehomogenize, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩ :
      {W'.polynomial} ⊆ Set.range (W'.chartRelation i)) hq

private theorem dehomogenizeToChartRing_mk (p : MvPolynomial (Fin 2) R) :
    W'.dehomogenizeToChartRing i (Ideal.Quotient.mk _ p) = W'.aevalChartRing i p :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- Setting $`X_i = 1`: the chart ring maps to the dehomogenized ring
$`R[Y_0, Y_1] / (W|_{X_i = 1})`. -/
private noncomputable def chartRingToDehomogenize :
    W'.ChartRing i →ₐ[R]
      MvPolynomial (Fin 2) R ⧸ W'.homogeneousIdeal.toIdeal.map
        (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i)) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp (TauCeti.dehomogenize i)) fun p hp ↦ by
    refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · -- `W|_{Xᵢ = 1}` generates the ideal of the dehomogenized ring
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
    · simp

private theorem chartRingToDehomogenize_mk (p : MvPolynomial (Fin 3) R) :
    W'.chartRingToDehomogenize i (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (TauCeti.dehomogenize i p) :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- Setting $`X_i = 1` identifies the dehomogenized ring $`R[Y_0, Y_1] / (W|_{X_i = 1})` with the
chart ring $`R[X_0, X_1, X_2] / (W, X_i - 1)`. -/
private noncomputable def dehomogenizeEquivChartRing :
    (MvPolynomial (Fin 2) R ⧸ W'.homogeneousIdeal.toIdeal.map
      (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) i))) ≃ₐ[R]
      W'.ChartRing i :=
  AlgEquiv.ofAlgHom (W'.dehomogenizeToChartRing i) (W'.chartRingToDehomogenize i)
    (Ideal.Quotient.algHom_ext R <| AlgHom.ext fun p ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_comp, Ideal.Quotient.mkₐ_eq_mk,
        chartRingToDehomogenize_mk, dehomogenizeToChartRing_mk, aevalChartRing_dehomogenize])
    (Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_comp, Ideal.Quotient.mkₐ_eq_mk,
        dehomogenizeToChartRing_mk, aevalChartRing, aeval_X, chartRingToDehomogenize_mk,
        TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove])

private theorem dehomogenizeEquivChartRing_mk_dehomogenize (p : MvPolynomial (Fin 3) R) :
    W'.dehomogenizeEquivChartRing i (Ideal.Quotient.mk _ (TauCeti.dehomogenize i p)) =
      Ideal.Quotient.mk _ p :=
  (W'.dehomogenizeToChartRing_mk i _).trans (W'.aevalChartRing_dehomogenize i p)

/-- The degree-zero part $`A_{X_i}` of the localization of the homogeneous coordinate ring away from
$`X_i` is the coordinate ring $`R[X_0, X_1, X_2] / (W, X_i - 1)` of the standard affine chart: the
chart isomorphism {name}`HomogeneousIdeal.awayEquivDehomogenize` of the general quotient, followed
by setting $`X_i = 1`. -/
noncomputable def awayEquivChartRing : Away W'.grading (W'.coord i) ≃+* W'.ChartRing i :=
  ((W'.homogeneousIdeal.awayEquivDehomogenize i).trans
    (W'.dehomogenizeEquivChartRing i)).toRingEquiv

/-- {name}`awayEquivChartRing` sends $`a / X_i^n` to the class of $`a` with $`X_i` set to $`1`. -/
@[simp]
theorem awayEquivChartRing_mk {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : Ideal.Quotient.mk _ p ∈ W'.grading (n • 1)) :
    W'.awayEquivChartRing i (Away.mk W'.grading (W'.coord_mem_grading i) n _ hp) =
      Ideal.Quotient.mk _ p :=
  (congrArg (W'.dehomogenizeEquivChartRing i)
    (W'.homogeneousIdeal.awayEquivDehomogenize_mk i hp)).trans
      (W'.dehomogenizeEquivChartRing_mk_dehomogenize i p)

/-- The inverse of {name}`awayEquivChartRing` sends the class of $`X_j` to the fraction
$`X_j / X_i`. -/
@[simp]
theorem awayEquivChartRing_symm_mk_X (j : Fin 3) :
    (W'.awayEquivChartRing i).symm (Ideal.Quotient.mk _ (X j)) =
      Away.mk W'.grading (W'.coord_mem_grading i) 1 (W'.coord j)
        (by simpa using W'.coord_mem_grading j) :=
  (RingEquiv.symm_apply_eq _).mpr (W'.awayEquivChartRing_mk i _).symm

/-- {name}`awayEquivChartRing` is compatible with the structure maps from {lean}`R`: on the chart
ring it is the quotient map, on $`A_{X_i}` it factors through the degree-zero part of the coordinate
ring. -/
theorem awayEquivChartRing_symm_comp_algebraMap :
    (W'.awayEquivChartRing i).symm.toRingHom.comp (algebraMap R (W'.ChartRing i)) =
      (fromZeroRingHom W'.grading _).comp (algebraMap R (W'.grading 0)) :=
  RingHom.ext ((W'.homogeneousIdeal.awayEquivDehomogenize i).trans
    (W'.dehomogenizeEquivChartRing i)).symm.commutes

/-- The universal point of the standard affine chart $`D_+(X_i)` of the projective Weierstrass
cubic: the classes of the three homogeneous coordinates in {lean}`ChartRing W' i`. -/
noncomputable def chartPoint : Fin 3 → W'.ChartRing i :=
  fun k ↦ Ideal.Quotient.mk _ (X k)

/-- The coordinates of the universal point of the chart $`D_+(X_i)` are the classes of
$`X_0, X_1, X_2`. -/
@[simp]
theorem chartPoint_apply (k : Fin 3) : W'.chartPoint i k = Ideal.Quotient.mk _ (X k) :=
  (rfl)

/-- The {lean}`i`-th coordinate of the universal point of the chart $`D_+(X_i)` is $`1`. -/
theorem chartPoint_self : W'.chartPoint i i = 1 :=
  W'.chartRing_mk_X_self i

/-- The universal point of the chart $`D_+(X_i)` is a solution of the Weierstrass equation over
{lean}`ChartRing W' i`. -/
theorem equation_chartPoint : (W'.baseChange (W'.ChartRing i)).Equation (W'.chartPoint i) := by
  -- by definition, `W'.baseChange B` is `W'.map (algebraMap R B)` and `chartPoint i` is `mkₐ ∘ X`
  change (W'.map _).Equation (Ideal.Quotient.mkₐ R _ ∘ X)
  -- evaluation at the classes of the variables is the quotient map, which kills `W'.polynomial`
  rw [Equation, map_polynomial, eval_map, ← aeval_def, ← aeval_unique, Ideal.Quotient.mkₐ_eq_mk,
    ← chartRelation_zero W' i, Ideal.Quotient.mk_span_range]

section AwayEval

variable {S : Type*} [CommRing S] (g : R →+* S) {P : Fin 3 → S} (hP : (W'.map g).Equation P) {i}

/-- The ring homomorphism from $`A_{(X_i)}` to $`S`, $`a / X_i^n \mapsto a(P) / P_i^n`
({forward}`awayEvalHom_mk`), on the degree-zero part $`A_{X_i}` of the localization of the
homogeneous coordinate ring away from $`X_i`, at a solution {lean}`P` of the projective Weierstrass
equation of {lean}`W'.map g` whose coordinate $`P_i` is a unit. It restricts to {lean}`g` on
{lean}`R` ({forward}`awayEvalHom_comp_algebraMap`). -/
noncomputable def awayEvalHom (hi : IsUnit (P i)) : Away W'.grading (W'.coord i) →+* S :=
  Away.lift _ (W'.evalHom g hP) <| by rwa [evalHom_mk, eval₂_X]

/-- {name}`awayEvalHom` is the homomorphism {name}`HomogeneousLocalization.Away.lift` induced by the
evaluation {name}`evalHom` of the homogeneous coordinate ring at {lean}`P`. -/
theorem awayEvalHom_def (hi : IsUnit (P i)) :
    W'.awayEvalHom g hP hi = Away.lift _ (W'.evalHom g hP) (by rwa [evalHom_mk, eval₂_X]) :=
  (rfl)

/-- {name}`awayEvalHom` sends the fraction $`a / X_i^n` to $`a(P) / P_i^n`. -/
@[simp]
theorem awayEvalHom_mk (hi : IsUnit (P i)) (n : ℕ) (a : W'.CoordinateRing)
    (ha : a ∈ W'.grading (n • 1)) :
    W'.awayEvalHom g hP hi (Away.mk W'.grading (W'.coord_mem_grading i) n a ha) =
      W'.evalHom g hP a * ↑(hi.unit ^ n)⁻¹ := by
  simp [awayEvalHom]

/-- {name}`awayEvalHom` restricts to {lean}`g` on the base ring {lean}`R`, which maps to $`A_{X_i}`
through the degree-zero part of the homogeneous coordinate ring. -/
theorem awayEvalHom_comp_algebraMap (hi : IsUnit (P i)) :
    (W'.awayEvalHom g hP hi).comp ((fromZeroRingHom _ _).comp (algebraMap R (W'.grading 0))) = g :=
  RingHom.ext fun r ↦ (Away.lift_algebraMap _ _ _).trans <|
    RingHom.congr_fun (W'.evalHom_comp_algebraMap g hP) r

end AwayEval

end WeierstrassCurve.Projective
