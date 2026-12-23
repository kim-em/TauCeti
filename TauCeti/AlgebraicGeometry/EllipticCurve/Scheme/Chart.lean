/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SchemeTheoreticallyDominant
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts of the projective Weierstrass model

Let $`W` be a Weierstrass curve over a commutative ring $`R`, let $`E = \operatorname{projModel}(W)`
be its projective model and let $`S = \operatorname{Spec} R`. This file presents the standard affine
chart $`D_+(X_i)` of $`E` as an open immersion from the spectrum of the chart ring
$`\operatorname{ChartRing}(i) = R[X_0, X_1, X_2] / (W, X_i - 1)`, and the product
$`D_+(X_i) \times_S D_+(X_j)` of two charts as an open immersion from the spectrum of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` into $`E \times_S E`.

The affine chart $`D_+(Z)` is scheme-theoretically dense in $`E`, with no hypothesis on $`R` or on
$`W`. Hence, by
{name (scope := "TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant")}`TauCeti.ext_of_isSchemeTheoreticallyDominant`,
two morphisms from $`E` to a scheme separated over a base that agree over the base and on $`D_+(Z)`
are equal.

## Main definitions

* {forward}`WeierstrassCurve.chartι` applied to $`W` and $`i`: the chart $`D_+(X_i)`, an open
  immersion $`\operatorname{Spec}(\operatorname{ChartRing}(i)) \to \operatorname{projModel}(W)`.
* {forward}`WeierstrassCurve.chartPairι` applied to $`W`, $`i` and $`j`: the product of the charts
  $`D_+(X_i)` and $`D_+(X_j)`, an open immersion
  $`\operatorname{Spec}(\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)) \to E \times_S E`.

## Main results

* {forward}`WeierstrassCurve.opensRange_chartι`: the image of the chart
  {forward (full := WeierstrassCurve.chartι)}`chartι` applied to $`W` and $`i` is the standard
  affine open $`D_+(X_i)`.
* {forward}`WeierstrassCurve.exists_mem_range_chartι`: the three charts cover the projective model.
* {forward}`WeierstrassCurve.isSchemeTheoreticallyDominant_chartι_two`: the chart $`D_+(Z)` is
  scheme-theoretically dense in the projective model.
* {forward}`WeierstrassCurve.chartι_projModelOver`: on the chart $`D_+(X_i)`, the structure morphism
  of the projective model is $`\operatorname{Spec}` of the structure map
  $`R \to \operatorname{ChartRing}(i)`.
* {forward}`WeierstrassCurve.chartPairι_fst` and {forward}`WeierstrassCurve.chartPairι_snd`: the two
  projections of $`E \times_S E` on the product of two charts.
* {forward}`WeierstrassCurve.SpecMap_desc_chartPairι`: the point of the product of two charts given
  by two homomorphisms out of the chart rings that agree on $`R` is the point of $`E \times_S E`
  with the corresponding points of the two charts as components.
* {forward}`WeierstrassCurve.range_chartPairι`: the product of two charts is the locus in
  $`E \times_S E` whose projections lie on the two charts.

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], file
[projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartSpec.lean][AdditionChartSpec]:
{forward (full := WeierstrassCurve.chartι)}`chartι`, the source's lemma on the structure morphism of
a chart, and the source's tensor-product isomorphism for a piece of its cover with its
first-projection and second-projection lemmas, as
{forward (full := WeierstrassCurve.chartι)}`chartι`,
{forward (full := WeierstrassCurve.chartι_projModelOver)}`chartι_projModelOver`,
{forward (full := WeierstrassCurve.chartPairι)}`chartPairι`,
{forward (full := WeierstrassCurve.chartPairι_fst)}`chartPairι_fst` and
{forward (full := WeierstrassCurve.chartPairι_snd)}`chartPairι_snd`. Here the chart is read through
{name}`WeierstrassCurve.Projective.awayEquivChartRing`, and the product of two charts is an open
immersion into $`E \times_S E` rather than an isomorphism with a pullback. From the file
[AdditionSpecPoints.lean][AdditionSpecPoints] of the same directory: the source's first-projection
lemma for the piece away from $`Z`, the corresponding second-projection lemma, the first-projection
lemma for the other pieces and the corresponding second-projection lemma, as
{forward (full := WeierstrassCurve.SpecMap_desc_chartPairι)}`SpecMap_desc_chartPairι`. The source
computes the two projections of a point of a piece of its cover through the left and right
inclusions of the tensor product; here a point of the product of two charts is built from its two
components through the pushout property of the tensor product.

{forward (full := WeierstrassCurve.isSchemeTheoreticallyDominant_chartι_two)}`isSchemeTheoreticallyDominant_chartι_two`
corresponds to the source's extensionality lemma for morphisms out of the projective model in the
file [PoleFiltration.lean][PoleFiltration] of the same directory, which states that two morphisms
from the projective model to a separated scheme that agree on the chart $`D_+(Z)` are equal, and
proves it chart by chart. Here the statement is that the chart is scheme-theoretically dominant in
the sense of Mathlib's {name}`AlgebraicGeometry.IsSchemeTheoreticallyDominant`, deduced from
{name}`AlgebraicGeometry.Proj.isSchemeTheoreticallyDominant_awayι` and
{name}`WeierstrassCurve.Projective.coord_two_mem_nonZeroDivisors`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[AdditionChartSpec]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartSpec.lean
[AdditionSpecPoints]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionSpecPoints.lean
[PoleFiltration]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/PoleFiltration.lean
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Algebra.TensorProduct (includeLeftRingHom includeRight)

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- The standard affine chart $`D_+(X_i)` of the projective Weierstrass model, as a morphism
$`\operatorname{Spec}(\operatorname{ChartRing}(i)) \to \operatorname{projModel}(W)` from the
spectrum of $`R[X_0, X_1, X_2] / (W, X_i - 1)`. -/
noncomputable def chartι (i : Fin 3) : Spec (.of (W.toProjective.ChartRing i)) ⟶ W.projModel :=
  Spec.map (W.toProjective.awayEquivChartRing i).toCommRingCatIso.hom ≫
    Proj.awayι W.toProjective.grading (W.toProjective.coord i) (W.toProjective.coord_mem_grading i)
      one_pos

/-- The chart $`D_+(X_i)` is {name}`Spec` of the isomorphism
{name (full := WeierstrassCurve.Projective.awayEquivChartRing)}`awayEquivChartRing` from the
degree-zero part $`A_{X_i}` of the localization away from $`X_i` to the chart ring, followed by the
inclusion {name}`Proj.awayι` of $`D_+(X_i)` into the projective model. The body of {name}`chartι` is
not exposed; this lemma unfolds it. -/
theorem chartι_def (i : Fin 3) : W.chartι i =
    Spec.map (CommRingCat.ofHom (W.toProjective.awayEquivChartRing i : _ →+* _)) ≫
      Proj.awayι W.toProjective.grading (W.toProjective.coord i)
        (W.toProjective.coord_mem_grading i) one_pos := (rfl)

/-- The chart $`D_+(X_i)` of the projective model is an open immersion. -/
instance isOpenImmersion_chartι (i : Fin 3) : IsOpenImmersion (W.chartι i) :=
  IsOpenImmersion.comp _ _

/-- The image of the chart {lean}`chartι W i` is the standard affine open $`D_+(X_i)` of the
projective model. -/
@[simp]
theorem opensRange_chartι (i : Fin 3) :
    (W.chartι i).opensRange = Proj.basicOpen W.toProjective.grading (W.toProjective.coord i) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

/-- The charts $`D_+(X_0)`, $`D_+(X_1)` and $`D_+(X_2)` cover the projective model. -/
theorem exists_mem_range_chartι (y : W.projModel) : ∃ i, y ∈ Set.range (W.chartι i) := by
  -- the opens `D₊(Xᵢ)` cover the projective model, and `D₊(Xᵢ)` is the image of the chart `i`
  have hy : y ∈ ⨆ i, (W.chartι i).opensRange := by
    rw [iSup_congr W.opensRange_chartι,
      Proj.iSup_basicOpen_eq_top _ _ W.toProjective.irrelevant_le_span_range_coord]
    exact TopologicalSpace.Opens.mem_top y
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i, Set.mem_range.mpr (Scheme.Hom.mem_opensRange.mp hi)⟩

/-- The standard affine chart $`D_+(Z)` is scheme-theoretically dense in the projective Weierstrass
model: the open immersion {lean}`chartι W 2` is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_chartι_two : IsSchemeTheoreticallyDominant (W.chartι 2) := by
  have := Proj.isSchemeTheoreticallyDominant_awayι W.toProjective.grading
    (W.toProjective.coord_mem_grading 2) one_pos W.toProjective.coord_two_mem_nonZeroDivisors
  rw [chartι]
  infer_instance

/-- On the chart $`D_+(X_i)`, the structure morphism of the projective model is {name}`Spec` of the
structure map $`R \to \operatorname{ChartRing}(i)`. -/
@[reassoc (attr := simp)]
theorem chartι_projModelOver (i : Fin 3) : W.chartι i ≫ W.projModelOver =
    Spec.map (CommRingCat.ofHom (algebraMap R (W.toProjective.ChartRing i))) := by
  rw [chartι, Category.assoc, awayι_projModelOver, ← Spec.map_comp,
    ← Projective.awayEquivChartRing_symm_comp_algebraMap]
  congr 1
  ext
  simp

/-- The product $`D_+(X_i) \times_S D_+(X_j)` of two standard affine charts of
$`E = \operatorname{projModel}(W)` over $`S = \operatorname{Spec} R`, as a morphism
$`\operatorname{Spec}(\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)) \to E \times_S E`.
It is an open immersion ({forward}`isOpenImmersion_chartPairι`), and its composites with the two
projections of $`E \times_S E` are given by {forward}`chartPairι_fst` and {forward}`chartPairι_snd`.
-/
noncomputable def chartPairι (i j : Fin 3) :
    Spec (.of (W.toProjective.ChartRing i ⊗[R] W.toProjective.ChartRing j)) ⟶
      pullback W.projModelOver W.projModelOver :=
  (pullbackSpecIso R _ _).inv ≫ pullback.map _ _ _ _ (W.chartι i) (W.chartι j) (𝟙 _)
    (by simp) (by simp)

/-- The product of two charts is an open immersion into $`E \times_S E`. -/
instance isOpenImmersion_chartPairι (i j : Fin 3) : IsOpenImmersion (W.chartPairι i j) := by
  rw [chartPairι]
  infer_instance

/-- Composing the product {lean}`chartPairι W i j` of the charts $`D_+(X_i)` and $`D_+(X_j)` with
the first projection $`E \times_S E \to E` gives {name}`Spec` of the inclusion
$`a \mapsto a \otimes 1` of {lean}`W.toProjective.ChartRing i` into
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`, followed by the chart
$`D_+(X_i)`. -/
@[reassoc (attr := simp)]
theorem chartPairι_fst (i j : Fin 3) :
    W.chartPairι i j ≫ pullback.fst W.projModelOver W.projModelOver =
      Spec.map (CommRingCat.ofHom includeLeftRingHom) ≫ W.chartι i := by
  simp [chartPairι]

/-- Composing the product {lean}`chartPairι W i j` of the charts $`D_+(X_i)` and $`D_+(X_j)` with
the second projection $`E \times_S E \to E` gives {name}`Spec` of the inclusion
$`b \mapsto 1 \otimes b` of {lean}`W.toProjective.ChartRing j` into
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`, followed by the chart
$`D_+(X_j)`. -/
@[reassoc (attr := simp)]
theorem chartPairι_snd (i j : Fin 3) :
    W.chartPairι i j ≫ pullback.snd W.projModelOver W.projModelOver =
      Spec.map (CommRingCat.ofHom (includeRight : _ →ₐ[R] _).toRingHom) ≫ W.chartι j := by
  simp [chartPairι]

/-- If the homomorphisms {lean}`α` and {lean}`β` from the chart rings
{lean}`W.toProjective.ChartRing i` and {lean}`W.toProjective.ChartRing j` to {lean}`A` agree on
{lean}`R`, then {name}`Spec` of the homomorphism $`a \otimes b \mapsto \alpha(a) \cdot \beta(b)`
they induce on $`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`, followed by the
product {lean}`chartPairι W i j` of the charts, is the morphism to $`E \times_S E` with components
{lean}`Spec.map α ≫ chartι W i` and {lean}`Spec.map β ≫ chartι W j`. -/
theorem SpecMap_desc_chartPairι {A : CommRingCat.{u}} {i j : Fin 3}
    (α : CommRingCat.of (W.toProjective.ChartRing i) ⟶ A)
    (β : CommRingCat.of (W.toProjective.ChartRing j) ⟶ A)
    (h : CommRingCat.ofHom (algebraMap R _) ≫ α = CommRingCat.ofHom (algebraMap R _) ≫ β) :
    Spec.map ((CommRingCat.isPushout_tensorProduct R _ _).desc α β h) ≫ W.chartPairι i j =
      pullback.lift (Spec.map α ≫ W.chartι i) (Spec.map β ≫ W.chartι j)
        (by simp [← Spec.map_comp, h]) := by
  ext <;> simp [← Spec.map_comp_assoc]

/-- A point of $`E \times_S E` lies on the product of the charts $`D_+(X_i)` and $`D_+(X_j)` exactly
when its two projections lie on $`D_+(X_i)` and $`D_+(X_j)`. -/
theorem range_chartPairι (i j : Fin 3) :
    Set.range (W.chartPairι i j) =
      pullback.fst W.projModelOver W.projModelOver ⁻¹' Set.range (W.chartι i) ∩
        pullback.snd W.projModelOver W.projModelOver ⁻¹' Set.range (W.chartι j) := by
  rw [chartPairι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (pullbackSpecIso R _ _).inv.surjective, Set.image_univ,
    Scheme.Pullback.range_map]

end WeierstrassCurve
