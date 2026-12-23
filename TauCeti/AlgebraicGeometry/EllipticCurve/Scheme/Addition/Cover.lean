/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Chart
import TauCeti.LinearAlgebra.Unimodular
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bosma–Lenstra chart cover of $`E \times_S E`

Let $`W` be an elliptic Weierstrass curve over a commutative ring $`R`, let
$`E = \operatorname{projModel}(W)` be its projective model and let $`S = \operatorname{Spec} R`. The
products $`D_+(X_i) \times_S D_+(X_j)` of the standard affine charts of $`E` cover $`E \times_S E`,
and $`D_+(X_i) \times_S D_+(X_j)` is the spectrum of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`
({name}`WeierstrassCurve.chartPairι`). This ring carries two universal points of the curve: $`P`,
coming from the first factor, with $`i`-th coordinate $`1`, and $`Q`, coming from the second factor,
with $`j`-th coordinate $`1`.

The six coordinates of the two Bosma–Lenstra addition laws $`\operatorname{addXYZ}(P, Q)` and
$`\operatorname{dblAddXYZ}(P, Q)` generate the unit ideal of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`
({name}`WeierstrassCurve.Projective.span_range_addXYZ_union_range_dblAddXYZ_eq_top`), so the loci
where one of them is a unit cover $`D_+(X_i) \times_S D_+(X_j)`. On such a locus, the corresponding
law is a triple with a unit coordinate. This file assembles these loci, nine chart products with six
loci each, into a finite affine open cover of $`E \times_S E`.

## Main definitions

* {forward}`WeierstrassCurve.chartPairLaw` of $`W`, $`i` and $`j`: the six coordinates of
  $`\operatorname{addXYZ}(P, Q)` and $`\operatorname{dblAddXYZ}(P, Q)` at the universal points $`P`
  and $`Q` of $`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`.
* {forward}`WeierstrassCurve.additionCover` of $`W`: the affine open cover of $`E \times_S E` by the
  spectra of the localizations of the rings
  $`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` away from the coordinates
  $`\operatorname{chartPairLaw}(W, i, j, k)`.

## Main results

* {forward}`WeierstrassCurve.comp_chartPairLaw`: pushed along a homomorphism out of a product of two
  charts, the six law coordinates are the two laws at the images of the universal points.
* {forward}`WeierstrassCurve.span_range_chartPairLaw_eq_top`: the six law coordinates generate the
  unit ideal.
* {forward}`WeierstrassCurve.exists_mem_range_specMap_comp_chartPairι`: every point of
  $`E \times_S E` lies on the locus, in some product of two charts, where some law coordinate is a
  unit.

## References

* W. Bosma and H. W. Lenstra, Jr., _Complete systems of two addition laws for elliptic curves_,
  J. Number Theory 53 (1995), 229–240.

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], directory
[projects/ModularCurves/ModularCurves/EllipticCurve/](https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve):
* from [AdditionChartRing.lean][AdditionChartRing]: the source's first universal point of a product
  of two charts, the source's second universal point of a product of two charts, the source's first
  addition-law triple and the source's second addition-law triple, as
  {forward (full := WeierstrassCurve.chartPairLaw)}`chartPairLaw`. The universal points of a product
  of two charts are the images of {name}`WeierstrassCurve.Projective.chartPoint` in the tensor
  product of TauCeti's chart rings
  {name (full := WeierstrassCurve.Projective.ChartRing)}`ChartRing`, in place of the source's
  presented ring in four variables.
* from [AdditionChartSpec.lean][AdditionChartSpec]: the source's lemma that the chart products cover
  the fiber product, as
  {forward (full := WeierstrassCurve.exists_mem_range_specMap_comp_chartPairι)}`exists_mem_range_specMap_comp_chartPairι`.
* from [AdditionSpecPoints.lean][AdditionSpecPoints]: the source's lemma pushing the first
  addition-law triple along a ring homomorphism and the source's lemma pushing the second
  addition-law triple along a ring homomorphism, as
  {forward (full := WeierstrassCurve.comp_chartPairLaw)}`comp_chartPairLaw`.
* from [AdditionChartDomain.lean][AdditionChartDomain]: the source's lemma that the coordinates of
  the two addition-law triples generate the unit ideal, as
  {forward (full := WeierstrassCurve.span_range_chartPairLaw_eq_top)}`span_range_chartPairLaw_eq_top`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[AdditionChartRing]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartRing.lean
[AdditionChartSpec]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartSpec.lean
[AdditionSpecPoints]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionSpecPoints.lean
[AdditionChartDomain]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartDomain.lean
-/

public section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial TensorProduct
open Algebra.TensorProduct (includeLeft includeLeftRingHom includeRight)

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- The six coordinates of the two Bosma–Lenstra addition laws $`\operatorname{addXYZ}(P, Q)`
(indexed by {name (full := Sum.inl)}`inl`) and $`\operatorname{dblAddXYZ}(P, Q)` (indexed by
{name (full := Sum.inr)}`inr`) at the universal points $`P = \operatorname{chartPoint}(i) \otimes 1`
and $`Q = 1 \otimes \operatorname{chartPoint}(j)` of the product
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` of two charts. -/
noncomputable def chartPairLaw (i j : Fin 3) :
    Fin 3 ⊕ Fin 3 → W.toProjective.ChartRing i ⊗[R] W.toProjective.ChartRing j :=
  Sum.elim
    ((W.toProjective.baseChange _).addXYZ (includeLeft (S := R) ∘ W.toProjective.chartPoint i)
      (includeRight ∘ W.toProjective.chartPoint j))
    ((W.toProjective.baseChange _).dblAddXYZ (includeLeft (S := R) ∘ W.toProjective.chartPoint i)
      (includeRight ∘ W.toProjective.chartPoint j))

/-- The coordinates of {name}`chartPairLaw` indexed by {name (full := Sum.inl)}`inl` are those of
$`\operatorname{addXYZ}(P, Q)`. -/
@[simp]
theorem chartPairLaw_inl (i j k : Fin 3) :
    W.chartPairLaw i j (.inl k) =
      (W.toProjective.baseChange _).addXYZ (includeLeft (S := R) ∘ W.toProjective.chartPoint i)
        (includeRight ∘ W.toProjective.chartPoint j) k :=
  (rfl)

/-- The coordinates of {name}`chartPairLaw` indexed by {name (full := Sum.inr)}`inr` are those of
$`\operatorname{dblAddXYZ}(P, Q)`. -/
@[simp]
theorem chartPairLaw_inr (i j k : Fin 3) :
    W.chartPairLaw i j (.inr k) =
      (W.toProjective.baseChange _).dblAddXYZ (includeLeft (S := R) ∘ W.toProjective.chartPoint i)
        (includeRight ∘ W.toProjective.chartPoint j) k :=
  (rfl)

/-- Pushed along a homomorphism {lean}`φ` out of the product
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` of two charts, the six
coordinates {lean}`chartPairLaw W i j` of the two laws are the laws
{name (full := WeierstrassCurve.Projective.addXYZ)}`addXYZ` and
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ`, for the curve {lean}`W` mapped
along the composite structure map $`R \to A`, at the images under {lean}`φ` of the universal points
$`P` and $`Q` of the two charts. -/
theorem comp_chartPairLaw {A : CommRingCat.{u}} {i j : Fin 3}
    (φ : CommRingCat.of (W.toProjective.ChartRing i ⊗[R] W.toProjective.ChartRing j) ⟶ A) :
    φ.hom ∘ W.chartPairLaw i j = Sum.elim
      ((W.toProjective.map (CommRingCat.ofHom (algebraMap R _) ≫
          CommRingCat.ofHom includeLeftRingHom ≫ φ).hom).addXYZ
        ((CommRingCat.ofHom includeLeftRingHom ≫ φ).hom ∘ W.toProjective.chartPoint i)
        ((CommRingCat.ofHom (includeRight : _ →ₐ[R] _).toRingHom ≫ φ).hom ∘
          W.toProjective.chartPoint j))
      ((W.toProjective.map (CommRingCat.ofHom (algebraMap R _) ≫
          CommRingCat.ofHom includeLeftRingHom ≫ φ).hom).dblAddXYZ
        ((CommRingCat.ofHom includeLeftRingHom ≫ φ).hom ∘ W.toProjective.chartPoint i)
        ((CommRingCat.ofHom (includeRight : _ →ₐ[R] _).toRingHom ≫ φ).hom ∘
          W.toProjective.chartPoint j)) := by
  have hW : (W.toProjective.baseChange
      (W.toProjective.ChartRing i ⊗[R] W.toProjective.ChartRing j)).map φ.hom =
        W.toProjective.map (CommRingCat.ofHom (algebraMap R _) ≫
          CommRingCat.ofHom includeLeftRingHom ≫ φ).hom := by
    rw [Projective.map, Projective.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map]
    congr 1
  -- both laws commute with `φ`, applied to the curve and to the points
  rw [← hW]
  ext (k | k)
  · exact (congrArg φ.hom (W.chartPairLaw_inl i j k)).trans
      (congrFun (Projective.map_addXYZ φ.hom _ _) k).symm
  · exact (congrArg φ.hom (W.chartPairLaw_inr i j k)).trans
      (congrFun (Projective.map_dblAddXYZ φ.hom _ _) k).symm

/-- On an elliptic curve, the six coordinates of the two addition laws at the universal points of
the product $`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` of two charts
generate the unit ideal. -/
theorem span_range_chartPairLaw_eq_top [W.IsElliptic] (i j : Fin 3) :
    Ideal.span (Set.range (W.chartPairLaw i j)) = ⊤ := by
  have : (W.toProjective.baseChange
      (W.toProjective.ChartRing i ⊗[R] W.toProjective.ChartRing j)).IsElliptic :=
    inferInstanceAs (W.map _).IsElliptic
  rw [chartPairLaw, Set.Sum.elim_range]
  exact Projective.span_range_addXYZ_union_range_dblAddXYZ_eq_top
    ((W.toProjective.equation_chartPoint i).baseChange _)
    ((W.toProjective.equation_chartPoint j).baseChange _)
    (IsUnit.isUnimodular_pi (i := i)
      (by simp [← Algebra.TensorProduct.one_def]))
    (IsUnit.isUnimodular_pi (i := j)
      (by simp [← Algebra.TensorProduct.one_def]))

/-- Every point of $`E \times_S E` lies on the product $`D_+(X_i) \times_S D_+(X_j)` of two charts,
at a point where some coordinate $`\operatorname{chartPairLaw}(W, i, j, k)` of one of the two
addition laws is a unit: it is in the image of {name}`Spec` of the localization of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` away from that coordinate. -/
theorem exists_mem_range_specMap_comp_chartPairι [W.IsElliptic]
    (x : ↑(pullback W.projModelOver W.projModelOver)) : ∃ a : (Fin 3 × Fin 3) × (Fin 3 ⊕ Fin 3),
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap _
        (Localization.Away (W.chartPairLaw a.1.1 a.1.2 a.2)))) ≫ W.chartPairι a.1.1 a.1.2) := by
  -- the charts `D₊(Xᵢ)` cover `projModel W`
  obtain ⟨i, hi⟩ := W.exists_mem_range_chartι (pullback.fst W.projModelOver W.projModelOver x)
  obtain ⟨j, hj⟩ := W.exists_mem_range_chartι (pullback.snd W.projModelOver W.projModelOver x)
  -- so `x` lies on the product of the charts `D₊(Xᵢ)` and `D₊(Xⱼ)`
  obtain ⟨y, rfl⟩ : x ∈ Set.range (W.chartPairι i j) := by
    rw [range_chartPairι]
    exact ⟨hi, hj⟩
  -- the law coordinates generate the unit ideal, so the localizations away from them cover
  -- `Spec (ChartRing i ⊗ ChartRing j)`
  obtain ⟨k, z, hz⟩ : ∃ k, y ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap _ (Localization.Away (W.chartPairLaw i j k))))) := by
    obtain ⟨z, hz⟩ := (Scheme.affineOpenCoverOfSpanRangeEqTop
      (R := .of (W.toProjective.ChartRing i ⊗[R] W.toProjective.ChartRing j)) (W.chartPairLaw i j)
      (W.span_range_chartPairLaw_eq_top i j)).covers y
    -- the maps of this cover are `Spec` of the localization maps
    exact ⟨_, z, Scheme.affineOpenCoverOfSpanRangeEqTop_f _ _ _ ▸ hz⟩
  exact ⟨((i, j), k), z, by rw [Scheme.Hom.comp_apply, hz]⟩

/-- The *Bosma–Lenstra chart cover* of $`E \times_S E`, for $`E = \operatorname{projModel}(W)` and
$`S = \operatorname{Spec} R`: the affine open cover by the loci, in the products
$`D_+(X_i) \times_S D_+(X_j)` of two charts, where one of the six coordinates
$`\operatorname{chartPairLaw}(W, i, j, k)` of the two addition laws is a unit. It has $`54` pieces,
indexed by $`((i, j), k)` in {lean}`(Fin 3 × Fin 3) × (Fin 3 ⊕ Fin 3)`; the piece indexed by
$`((i, j), k)` is {name}`Spec` of the localization of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` away from
$`\operatorname{chartPairLaw}(W, i, j, k)`. The definition is reducible, so its pieces and their
maps to $`E \times_S E` unfold by {tactic}`simp`. -/
@[expose, reducible, simps f]
noncomputable def additionCover [W.IsElliptic] :
    (pullback W.projModelOver W.projModelOver).AffineOpenCover where
  I₀ := (Fin 3 × Fin 3) × (Fin 3 ⊕ Fin 3)
  X a := .of (Localization.Away (W.chartPairLaw a.1.1 a.1.2 a.2))
  f a := Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ W.chartPairι a.1.1 a.1.2
  idx x := (W.exists_mem_range_specMap_comp_chartPairι x).choose
  covers x := (W.exists_mem_range_specMap_comp_chartPairι x).choose_spec

end WeierstrassCurve
