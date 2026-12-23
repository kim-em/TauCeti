/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
public import TauCeti.RingTheory.Grassmannian.Chart.Triple
import scripts.DocRoles

set_option doc.verso true

/-!
# The Grassmannian scheme

Let $`M` be a module over a commutative ring $`R` and $`k` a natural number. This file glues the
standard affine charts of the Grassmannian functor $`A \mapsto G(k, A \otimes_R M; A)` into a scheme
{forward}`Module.Grassmannian.scheme` (applied to $`R`, $`M` and $`k`) over
$`\operatorname{Spec} R`. The module $`M` lies in the universe of $`R`, so that the glued scheme and
$`\operatorname{Spec} R` lie in the same category of schemes.

For $`x \colon \operatorname{Fin}(k) \to M`, the chart at $`x` is
$`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x))`, whose points over $`A` are the points of
$`G(k, A \otimes_R M; A)` for which the images of the $`1 \otimes x(i)` form a basis of the quotient
({name}`Module.Grassmannian.chartHomEquiv`). Inside the chart at $`x`, the overlap with the chart at
$`y` is the basic open set $`\operatorname{Spec}(\operatorname{OverlapAlgebra}(R, x, y))` of the
determinant of the universal transition matrix, and the transition isomorphism
$`\operatorname{transitionAlgEquiv}(R, x, y)` identifies the overlaps read in the two charts
({module}`TauCeti.RingTheory.Grassmannian.Chart.Transition`). The fibre product of the overlaps with
the charts at $`y` and at $`z` inside the chart at $`x` is $`\operatorname{Spec}` of the triple
overlap algebra $`\operatorname{TripleAlgebra}(R, x, y, z)`
({forward}`Module.Grassmannian.pullbackTripleIso`), and the cyclic isomorphisms
{name (full := Module.Grassmannian.TripleAlgebra.cycle)}`TripleAlgebra.cycle` between the triple
overlaps satisfy the cocycle condition ({module}`TauCeti.RingTheory.Grassmannian.Chart.Triple`).
These are the gluing data {forward}`Module.Grassmannian.glueData`.

The gluing data are exposed, so the general API of {name}`AlgebraicGeometry.Scheme.GlueData` applies
to the Grassmannian. The chart at $`x` is the open immersion {forward}`Module.Grassmannian.chartι`
(applied to $`R` and $`x`) from $`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x))` to
$`G(k, M)`, the morphism {name (full := AlgebraicGeometry.Scheme.GlueData.ι)}`ι` at $`x` of the
gluing data {forward}`Module.Grassmannian.glueData` (applied to $`R`, $`M` and $`k`). The charts
cover the Grassmannian ({forward}`Module.Grassmannian.chartι_jointly_surjective`), and the charts at
$`x` and $`y` intersect in their overlap
$`\operatorname{Spec}(\operatorname{OverlapAlgebra}(R, x, y))`
({forward}`Module.Grassmannian.isPullback_chartι`), where they are identified by the transition
isomorphism ({forward}`Module.Grassmannian.transition_chartι`). The structure morphisms
$`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x)) \to \operatorname{Spec} R` of the charts
glue to the structure morphism {forward}`Module.Grassmannian.toSpec` of the Grassmannian.

## Main definitions

* {forward}`Module.Grassmannian.pullbackTripleIso` (applied to $`R`, $`M`, $`k`, $`x`, $`y`, $`z`):
  the fibre product of two overlaps inside a chart is $`\operatorname{Spec}` of the triple overlap
  algebra.
* {forward}`Module.Grassmannian.glueData` (applied to $`R`, $`M` and $`k`): the gluing data of the
  standard charts.
* {forward}`Module.Grassmannian.scheme` (applied to $`R`, $`M` and $`k`): the scheme glued from the
  standard charts.
* {forward}`Module.Grassmannian.toSpec` (applied to $`R`, $`M` and $`k`): its structure morphism to
  $`\operatorname{Spec} R`.
* {forward}`Module.Grassmannian.chartι` (applied to $`R` and $`x`): the open immersion of the chart
  at $`x`.
* {forward}`Module.Grassmannian.chartOpenCover` (applied to $`R`, $`M` and $`k`): the open cover of
  $`G(k, M)` by its standard charts.

## Main results

* {forward}`Module.Grassmannian.chartι_toSpec`: the structure morphism restricts on each chart to
  the structure morphism of the chart.
* {forward}`Module.Grassmannian.isPullback_chartι`: the charts at $`x` and $`y` intersect in their
  overlap.
* {forward}`Module.Grassmannian.chartι_preimage_opensRange_chartι`: inside the chart at $`x`, the
  chart at $`y` is the basic open set of the transition determinant.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Module.Grassmannian

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (k : ℕ)

open ChartAlgebra TripleAlgebra

/-- Inside the chart at {lean}`x`, the fibre product of the overlaps with the charts at {lean}`y`
and at {lean}`z` is {name}`Spec` of the triple overlap algebra {lean}`TripleAlgebra R x y z`. -/
noncomputable def pullbackTripleIso (x y z : Fin k → M) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))))
      (Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x z)))) ≅
      Spec (.of (TripleAlgebra R x y z)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (TripleAlgebra.isPushout x y z)).isoPullback.symm

variable {R M k}

@[reassoc (attr := simp)]
theorem pullbackTripleIso_inv_fst (x y z : Fin k → M) :
    (pullbackTripleIso R M k x y z).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap (OverlapAlgebra R x y) (TripleAlgebra R x y z))) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
theorem pullbackTripleIso_inv_snd (x y z : Fin k → M) :
    (pullbackTripleIso R M k x y z).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (inr R x y z : OverlapAlgebra R x z →+* TripleAlgebra R x y z)) :=
  IsPullback.isoPullback_hom_snd _

@[reassoc (attr := simp)]
theorem pullbackTripleIso_hom_fst (x y z : Fin k → M) :
    (pullbackTripleIso R M k x y z).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (OverlapAlgebra R x y) (TripleAlgebra R x y z))) =
      pullback.fst _ _ := by
  rw [← pullbackTripleIso_inv_fst, Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)]
theorem pullbackTripleIso_hom_snd (x y z : Fin k → M) :
    (pullbackTripleIso R M k x y z).hom ≫ Spec.map (CommRingCat.ofHom
        (inr R x y z : OverlapAlgebra R x z →+* TripleAlgebra R x y z)) = pullback.snd _ _ := by
  rw [← pullbackTripleIso_inv_snd, Iso.hom_inv_id_assoc]

variable (R M k)

/-- The *gluing data of the Grassmannian*: the standard charts
$`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x))`, glued along the overlaps
$`\operatorname{Spec}(\operatorname{OverlapAlgebra}(R, x, y))` by the transition isomorphisms
$`\operatorname{transitionAlgEquiv}(R, x, y)`. The cocycle condition is
{name}`TripleAlgebra.cycle_cycle`. The body is exposed so that the charts, overlaps and transition
maps of the gluing data unfold to these explicit schemes and morphisms. -/
@[expose] noncomputable def glueData : Scheme.GlueData.{u} where
  J := Fin k → M
  U x := Spec (.of (ChartAlgebra R x))
  V p := Spec (.of (OverlapAlgebra R p.1 p.2))
  f x y := Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y)))
  f_id x := by
    -- the overlap of a chart with itself is the localization away from `1`
    dsimp only [OverlapAlgebra]
    rw [transitionDet_self]
    have := localization_unit_isIso (.of (ChartAlgebra R x))
    infer_instance
  t x y := Spec.map (CommRingCat.ofHom
      (transitionAlgEquiv R x y : OverlapAlgebra R y x →+* OverlapAlgebra R x y))
  t_id x := by
    rw [transitionAlgEquiv_self]
    exact Spec.map_id _
  t' x y z := (pullbackTripleIso R M k x y z).hom ≫
    Spec.map (CommRingCat.ofHom (cycle R x y z : TripleAlgebra R y z x →+* TripleAlgebra R x y z)) ≫
      (pullbackTripleIso R M k y z x).inv
  t_fac x y z := by
    rw [← pullbackTripleIso_hom_fst]
    simp only [Category.assoc]
    rw [pullbackTripleIso_inv_snd, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext a
    exact DFunLike.congr_fun (cycle_comp_inr x y z) a
  cocycle x y z := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    have : CommRingCat.ofHom (cycle R z x y : TripleAlgebra R x y z →+* TripleAlgebra R z x y) ≫
        CommRingCat.ofHom (cycle R y z x : TripleAlgebra R z x y →+* TripleAlgebra R y z x) ≫
          CommRingCat.ofHom (cycle R x y z : TripleAlgebra R y z x →+* TripleAlgebra R x y z) =
            𝟙 _ := by
      ext a
      exact DFunLike.congr_fun (cycle_cycle x y z) a
    rw [← Category.assoc, this, Spec.map_id]
    simp
  f_open _ _ := inferInstance

/-- The *Grassmannian scheme* $`G(k, M)` over $`\operatorname{Spec} R`: the scheme glued from the
standard charts $`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x))` along their overlaps. The
chart at $`x` is the open subscheme {name (full := AlgebraicGeometry.Scheme.GlueData.ι)}`ι` at $`x`
of the gluing data {forward}`Module.Grassmannian.glueData` of $`R`, $`M` and $`k`, these charts
cover the Grassmannian ({lean}`(glueData R M k).openCover`), and the charts at $`x` and $`y`
intersect in their overlap $`\operatorname{Spec}(\operatorname{OverlapAlgebra}(R, x, y))`
({name}`AlgebraicGeometry.Scheme.GlueData.vPullbackConeIsLimit` of {lean}`glueData R M k` at $`x`
and $`y`). -/
@[expose] noncomputable def scheme : Scheme.{u} :=
  (glueData R M k).glued

/-- The *structure morphism* of the Grassmannian to $`\operatorname{Spec} R`, glued from the
structure morphisms
$`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x)) \to \operatorname{Spec} R` of the charts.
-/
noncomputable def toSpec : scheme R M k ⟶ Spec (.of R) :=
  Multicoequalizer.desc _ _ (fun x ↦ Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R x))))
    fun p ↦ by
      obtain ⟨x, y⟩ := p
      rw [GlueData.diagram_fst, GlueData.diagram_snd]
      -- the structure morphisms of the two charts agree on their overlap, since the transition
      -- isomorphism is an `R`-algebra map
      have h : Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R x))) =
            (Spec.map (CommRingCat.ofHom
                (transitionAlgEquiv R x y : OverlapAlgebra R y x →+* OverlapAlgebra R x y)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
                Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R y))) := by
        rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext a
        simp [← IsScalarTower.algebraMap_apply]
      exact h

/-- The Grassmannian is over the coefficient ring through its native structure morphism. -/
noncomputable instance instOverScheme : (scheme R M k).Over (Spec (.of R)) :=
  ⟨toSpec R M k⟩

/-- The specified structure morphism of the Grassmannian is {name}`toSpec`. -/
theorem over_scheme : scheme R M k ↘ Spec (.of R) = toSpec R M k := (rfl)

variable {M k} in
/-- The *chart at {lean}`x`* of the Grassmannian: the open immersion
$`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x)) \to G(k, M)` of the standard chart at
{lean}`x`, that is, the morphism {lean}`(glueData R M k).ι x` of the gluing data. -/
noncomputable def chartι (x : Fin k → M) : Spec (.of (ChartAlgebra R x)) ⟶ scheme R M k :=
  (glueData R M k).ι x

variable {R M k}

instance (x : Fin k → M) : IsOpenImmersion (chartι R x) :=
  Scheme.GlueData.ι_isOpenImmersion (glueData R M k) x

/-- On the chart at {lean}`x`, the structure morphism of the Grassmannian is the structure morphism
$`\operatorname{Spec}(\operatorname{ChartAlgebra}(R, x)) \to \operatorname{Spec} R` of the chart. -/
@[reassoc, simp]
theorem chartι_toSpec (x : Fin k → M) :
    chartι R x ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R x))) :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The morphism to the Grassmannian from a quotient of an affine chart is over the base. -/
@[reassoc]
theorem specMap_quotient_mk_chartι_toSpec {x : Fin k → M} (I : Ideal (ChartAlgebra R x)) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ chartι R x ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R x ⧸ I))) := by
  rw [chartι_toSpec, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    IsScalarTower.algebraMap_eq R (ChartAlgebra R x) (ChartAlgebra R x ⧸ I),
    Ideal.Quotient.algebraMap_eq]

/-- *The charts cover the Grassmannian.* -/
theorem chartι_jointly_surjective (z : scheme R M k) :
    ∃ (x : Fin k → M) (y : Spec (.of (ChartAlgebra R x))), chartι R x y = z :=
  (glueData R M k).ι_jointly_surjective z

variable (R M k) in
/-- *The standard affine open cover of the Grassmannian.* -/
noncomputable abbrev chartOpenCover : (scheme R M k).OpenCover where
  I₀ := Fin k → M
  X x := Spec (.of (ChartAlgebra R x))
  f := chartι R
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨chartι_jointly_surjective, inferInstance⟩

/-- *The charts at {lean}`x` and at {lean}`y` intersect in their overlap.* The square formed by the
inclusions of $`\operatorname{Spec}(\operatorname{OverlapAlgebra}(R, x, y))` into the chart at
{lean}`x` and, through the transition isomorphism, into the chart at {lean}`y` is a pullback square
over the Grassmannian. -/
theorem isPullback_chartι (x y : Fin k → M) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))))
      (Spec.map (CommRingCat.ofHom
          (transitionAlgEquiv R x y : OverlapAlgebra R y x →+* OverlapAlgebra R x y)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x))))
      (chartι R x) (chartι R y) :=
  IsPullback.of_isLimit ((glueData R M k).vPullbackConeIsLimit x y)

/-- Inside the chart of the Grassmannian at {lean}`x`, the chart at {lean}`y` is the basic open set
of the determinant {lean}`transitionDet R x y` of the universal transition matrix. -/
theorem chartι_preimage_opensRange_chartι (x y : Fin k → M) :
    chartι R x ⁻¹ᵁ (chartι R y).opensRange = PrimeSpectrum.basicOpen (transitionDet R x y) := by
  rw [Scheme.preimage_opensRange_of_isPullback (isPullback_chartι x y).flip]
  exact Scheme.Hom.opensRange_localizationAway (R := .of (ChartAlgebra R x)) _

/-- *The charts agree on their overlap.* On the overlap of the charts at {lean}`x` and {lean}`y`,
the chart at {lean}`x` is the chart at {lean}`y` composed with the transition isomorphism. -/
@[reassoc]
theorem transition_chartι (x y : Fin k → M) :
    Spec.map (CommRingCat.ofHom
        (transitionAlgEquiv R x y : OverlapAlgebra R y x →+* OverlapAlgebra R x y)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x))) ≫
        chartι R y =
      Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
        chartι R x :=
  (glueData R M k).glue_condition x y

end Module.Grassmannian
