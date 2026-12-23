/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.RankOne
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import scripts.DocRoles

set_option doc.verso true

/-!
# The rank-one Grassmannian is $`\operatorname{Proj}(\operatorname{Sym} M)`

Let $`M` be a module over a commutative ring $`R`. The rank-one Grassmannian $`G(1, M)` over
$`\operatorname{Spec} R` ({name}`Module.Grassmannian.scheme` applied to $`R`, $`M` and $`1`) is
glued from the charts $`\operatorname{Spec} C_x`, $`x \in M`, where $`C_x` is
{name}`Module.Grassmannian.ChartAlgebra` over $`R` of the constant family
{forward_lean}`fun _ : Fin 1 ↦ x`, and the projective spectrum
$`\operatorname{Proj}(\operatorname{Sym} M)` of the symmetric algebra is covered by the standard
opens $`D_+(x)` of the linear forms $`x \in M`
({name}`TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top`). This file identifies the two covers
chart by chart, over $`\operatorname{Spec} R`: the open immersion

{forward}`Module.Grassmannian.chartToProj` $`R` $`x`
$`: \operatorname{Spec} C_x \to \operatorname{Proj}(\operatorname{Sym} M)`

is $`\operatorname{Spec}` of the inverse of the $`R`-algebra isomorphism

{name}`Module.Grassmannian.ChartAlgebra.awayEquiv` $`R` $`x`
$`: C_x \simeq \operatorname{Sym}(M)_{(x)}`

followed by the standard chart {name (full := AlgebraicGeometry.Proj.awayι)}`Proj.awayι` of
$`D_+(x)`. Its image is $`D_+(x)`
({forward}`Module.Grassmannian.opensRange_chartToProj`), it lies over $`\operatorname{Spec} R`
({forward}`Module.Grassmannian.chartToProj_projToSpec`), and the images of the charts cover
$`\operatorname{Proj}(\operatorname{Sym} M)`
({forward}`Module.Grassmannian.iSup_opensRange_chartToProj`).

The charts agree on overlaps. A morphism
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} C_x` given by a ring map
$`\psi : C_x \to S`, followed by the chart map at $`x`, is the point of
$`\operatorname{Proj}(\operatorname{Sym} M)` with homogeneous coordinates $`\psi` composed with the
evaluation at the universal linear form, read on $`D_+(x)`
({forward}`Module.Grassmannian.SpecMap_chartToProj`). On the overlap of the charts at $`x` and $`y`,
the homogeneous coordinates coming from the chart at $`y` through the transition isomorphism are
those coming from the chart at $`x`, rescaled by the unit $`u_x(y)`
({name}`Module.Grassmannian.ChartAlgebra.algebraMap_evalUniversal_eq_pow_mul_transitionAlgEquiv`).
So the chart maps agree on the overlap, across the transition isomorphism
({forward}`Module.Grassmannian.chartToProj_transition`), and glue to a morphism

{forward}`Module.Grassmannian.toProj` $`R : G(1, M) \to \operatorname{Proj}(\operatorname{Sym} M)`

over $`\operatorname{Spec} R`, which is {forward}`Module.Grassmannian.chartToProj` $`R` $`x` on the
chart at $`x` ({forward}`Module.Grassmannian.chartι_toProj`,
{forward}`Module.Grassmannian.toProj_projToSpec`).

Inside the chart at $`y`, both the chart at $`x` and the preimage of $`D_+(x)` are the basic open
set of $`u_y(x)` ({name}`Module.Grassmannian.chartι_preimage_opensRange_chartι` with
{name (scope := "TauCeti.RingTheory.Grassmannian.Chart.RankOne")}`Module.Grassmannian.transitionDet_rankOne`,
and {forward}`Module.Grassmannian.chartToProj_preimage_basicOpen`). So the preimage of $`D_+(x)`
under {forward}`Module.Grassmannian.toProj` $`R` is the chart at $`x`
({forward}`Module.Grassmannian.toProj_preimage_basicOpen`), the base change of
{forward}`Module.Grassmannian.toProj` $`R` along {forward}`Module.Grassmannian.chartToProj` $`R`
$`x` is the identity of the chart at $`x` ({forward}`Module.Grassmannian.isPullback_chartι_toProj`),
and since the $`D_+(x)` cover $`\operatorname{Proj}(\operatorname{Sym} M)`,
{forward}`Module.Grassmannian.toProj` $`R` is an isomorphism
({forward}`Module.Grassmannian.isIso_toProj`, {forward}`Module.Grassmannian.toProjIso`).
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.SymmetricAlgebra HomogeneousLocalization

namespace Module.Grassmannian

variable (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The chart of the rank-one Grassmannian $`G(1, M)` at $`x \in M`, as the standard open $`D_+(x)`
of $`\operatorname{Proj}(\operatorname{Sym} M)`: {name}`Spec` of the inverse of
{lean}`ChartAlgebra.awayEquiv R x` followed by the standard chart {name}`Proj.awayι`. -/
noncomputable def chartToProj (x : M) :
    Spec (.of (ChartAlgebra R (fun _ : Fin 1 ↦ x))) ⟶ Proj (homogeneousSubmodule R M) :=
  Spec.map (ChartAlgebra.awayEquiv R x).toRingEquiv.toCommRingCatIso.inv ≫
    Proj.awayι (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
      (ι_mem_homogeneousSubmodule R M x) one_pos

theorem chartToProj_def (x : M) :
    chartToProj R x = Spec.map (ChartAlgebra.awayEquiv R x).toRingEquiv.toCommRingCatIso.inv ≫
      Proj.awayι (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
        (ι_mem_homogeneousSubmodule R M x) one_pos :=
  (rfl)

instance (x : M) : IsOpenImmersion (chartToProj R x) := by
  rw [chartToProj_def]
  infer_instance

/-- The image of the chart of $`G(1, M)` at {lean}`x` in
$`\operatorname{Proj}(\operatorname{Sym} M)` is the standard open $`D_+(x)`. -/
theorem opensRange_chartToProj (x : M) :
    (chartToProj R x).opensRange =
      Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x) := by
  simp only [chartToProj_def, Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- The chart of $`G(1, M)` at {lean}`x`, mapped to $`\operatorname{Proj}(\operatorname{Sym} M)`,
lies over $`\operatorname{Spec} R`: followed by the structure morphism of
$`\operatorname{Proj}(\operatorname{Sym} M)` it is the structure morphism of the chart. -/
@[reassoc (attr := simp)]
theorem chartToProj_projToSpec (x : M) :
    chartToProj R x ≫ projToSpec R M =
      Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R (fun _ : Fin 1 ↦ x)))) := by
  rw [chartToProj_def, Category.assoc, awayι_projToSpec, ← Spec.map_comp]
  congr 1
  ext r
  exact (ChartAlgebra.awayEquiv R x).symm.commutes r

/-- The images of the charts of $`G(1, M)` cover $`\operatorname{Proj}(\operatorname{Sym} M)`. -/
theorem iSup_opensRange_chartToProj :
    ⨆ x : M, (chartToProj R x).opensRange = ⊤ := by
  simp_rw [opensRange_chartToProj]
  exact iSup_basicOpen_ι_eq_top R M id (by simp)

open ChartAlgebra CategoryTheory.Limits

/-- A morphism to the chart of $`G(1, M)` at {lean}`x` given by a ring map $`\psi : C_x \to S`,
followed by {lean}`chartToProj R x`, is the point of $`\operatorname{Proj}(\operatorname{Sym} M)` on
the standard open $`D_+(x)` with homogeneous coordinates {lean}`ψ` composed with the evaluation at
the universal linear form. -/
theorem SpecMap_chartToProj (x : M) {S : Type u} [CommRing S]
    (ψ : ChartAlgebra R (fun _ : Fin 1 ↦ x) →+* S) :
    Spec.map (CommRingCat.ofHom ψ) ≫ chartToProj R x =
      Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule R M)
        (ψ.comp (evalUniversal R x).toRingHom) (by simp))) ≫
        Proj.awayι (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
          (ι_mem_homogeneousSubmodule R M x) one_pos := by
  -- Merge the two `Spec.map`s into `Spec.map` of the ring map `ψ ∘ (awayEquiv R x).symm`.
  rw [chartToProj_def, ← Category.assoc, ← Spec.map_comp, RingEquiv.toCommRingCatIso_inv,
    AlgEquiv.toRingEquiv_symm, ← CommRingCat.ofHom_comp]
  -- `(awayEquiv R x).symm` is `Away.lift` of the evaluation, and `ψ` passes inside `Away.lift`.
  rw [← RingHom.comp_homogeneousLocalizationAwayLift ψ _ (by simp), ← awayEquiv_symm_toRingHom,
    RingEquiv.toRingHom_eq_coe]

/-- *The rank-one charts agree on overlaps.* On the overlap of the charts of $`G(1, M)` at {lean}`x`
and {lean}`y`, the chart map to $`\operatorname{Proj}(\operatorname{Sym} M)` at {lean}`x` is the
chart map at {lean}`y` composed with the transition isomorphism. -/
@[reassoc]
theorem chartToProj_transition (x y : M) :
    Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R (fun _ : Fin 1 ↦ x))
        (OverlapAlgebra R (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y)))) ≫ chartToProj R x =
      Spec.map (CommRingCat.ofHom (transitionAlgEquiv R (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y) :
          OverlapAlgebra R (fun _ : Fin 1 ↦ y) (fun _ : Fin 1 ↦ x) →+*
            OverlapAlgebra R (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R (fun _ : Fin 1 ↦ y))
          (OverlapAlgebra R (fun _ : Fin 1 ↦ y) (fun _ : Fin 1 ↦ x)))) ≫ chartToProj R y := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, SpecMap_chartToProj,
    SpecMap_chartToProj]
  -- Both are points of `Proj (Sym M)` whose homogeneous coordinates differ by the unit `u_x(y)`.
  have hy : IsUnit (((algebraMap (ChartAlgebra R (fun _ : Fin 1 ↦ x))
      (OverlapAlgebra R (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y))).comp
        (evalUniversal R x).toRingHom) (SymmetricAlgebra.ι R M y)) := by
    simpa using isUnit_algebraMap_universalLinearMap R x y
  rw [Proj.SpecMap_awayLift_awayι_eq _ _ one_pos (ι_mem_homogeneousSubmodule R M y) one_pos _ hy]
  congr 3
  exact Away.lift_eq_of_forall_mem (𝒜 := homogeneousSubmodule R M) _ _
    (isUnit_algebraMap_universalLinearMap R x y).unit
    (fun n a ha ↦ algebraMap_evalUniversal_eq_pow_mul_transitionAlgEquiv R x y ha)
    (ι_mem_homogeneousSubmodule R M y) _ _

/-- The chart map {lean}`chartToProj R (x 0)` of $`G(1, M)` read on the chart indexed by
{lean}`x : Fin 1 → M`, which is {lean}`fun _ ↦ x 0`. The gluing data of the Grassmannian are indexed
by such functions. -/
private noncomputable def chartToProjOfFun (x : Fin 1 → M) :
    Spec (.of (ChartAlgebra R x)) ⟶ Proj (homogeneousSubmodule R M) :=
  ((eq_const_of_unique x).symm : (fun _ : Fin 1 ↦ x 0) = x) ▸ chartToProj R (x 0)

/-- On a constant index {lean}`fun _ ↦ m`, the cast in {name}`chartToProjOfFun` is along {name}`rfl`
and reduces, so {lean}`chartToProjOfFun R (fun _ ↦ m)` is {lean}`chartToProj R m` by definition. -/
private theorem chartToProjOfFun_const (m : M) :
    chartToProjOfFun R (fun _ : Fin 1 ↦ m) = chartToProj R m :=
  (rfl)

/-- *The rank-one Grassmannian maps to $`\operatorname{Proj}(\operatorname{Sym} M)`*, by the chart
maps {name}`chartToProj`, which agree on overlaps
({name}`Module.Grassmannian.chartToProj_transition`). -/
noncomputable def toProj : scheme R M 1 ⟶ Proj (homogeneousSubmodule R M) :=
  (chartOpenCover R M 1).glueMorphisms (fun x ↦ chartToProjOfFun R x) fun x y ↦ by
    -- The pullback of the charts at `x` and `y` is their overlap (`isPullback_chartι`).
    have h := isPullback_chartι (R := R) x y
    rw [← cancel_epi h.isoPullback.hom, ← Category.assoc, IsPullback.isoPullback_hom_fst,
      ← Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc]
    obtain ⟨a, rfl⟩ : ∃ a, x = fun _ ↦ a := ⟨_, eq_const_of_unique x⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = fun _ ↦ b := ⟨_, eq_const_of_unique y⟩
    rw [chartToProjOfFun_const, chartToProjOfFun_const]
    exact chartToProj_transition R a b

/-- On the chart indexed by {lean}`x : Fin 1 → M`, {forward}`Module.Grassmannian.toProj` $`R` is
{lean}`chartToProjOfFun R x`. -/
private theorem chartι_toProjOfFun (x : Fin 1 → M) :
    chartι R x ≫ toProj R = chartToProjOfFun R x :=
  (chartOpenCover R M 1).ι_glueMorphisms _ _ x

/-- On the chart at {lean}`m`, {forward}`Module.Grassmannian.toProj` $`R` is
{lean}`chartToProj R m`. -/
@[reassoc (attr := simp)]
theorem chartι_toProj (m : M) :
    chartι R (fun _ : Fin 1 ↦ m) ≫ toProj R = chartToProj R m :=
  (chartι_toProjOfFun R _).trans (chartToProjOfFun_const R m)

/-- {forward}`Module.Grassmannian.toProj` $`R` lies over $`\operatorname{Spec} R`. -/
@[reassoc (attr := simp)]
theorem toProj_projToSpec : toProj R ≫ projToSpec R M = toSpec R M 1 := by
  refine (chartOpenCover R M 1).hom_ext _ _ fun x ↦ ?_
  obtain ⟨a, rfl⟩ : ∃ a, x = fun _ ↦ a := ⟨_, eq_const_of_unique x⟩
  exact (chartι_toProj_assoc R a _).trans ((chartToProj_projToSpec R a).trans
    (chartι_toSpec _).symm)

/-- The rank-one Grassmannian map to the symmetric-algebra Proj is over the coefficient ring. -/
instance instIsOverToProj : (toProj R : scheme R M 1 ⟶ _).IsOver (Spec (.of R)) :=
  ⟨by simpa only [over_eq_projToSpec, over_scheme] using toProj_projToSpec (M := M) R⟩

/-! ## {forward}`toProj` is an isomorphism -/

/-- Inside the chart of $`G(1, M)` at {lean}`y`, the preimage of the standard open $`D_+(x)` of
$`\operatorname{Proj}(\operatorname{Sym} M)` is the basic open set of $`u_y(x)`. -/
theorem chartToProj_preimage_basicOpen (y x : M) :
    chartToProj R y ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x) =
      PrimeSpectrum.basicOpen (universalLinearMap R (fun _ : Fin 1 ↦ y) x 0) := by
  rw [chartToProj_def, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (homogeneousSubmodule R M) (ι_mem_homogeneousSubmodule R M y)
      one_pos (ι_mem_homogeneousSubmodule R M x) one_pos, SpecMap_preimage_basicOpen]
  congr 1
  -- The degree-zero fraction `x / y` is sent back to `u_y(x)`.
  simp only [RingEquiv.toCommRingCatIso_inv, CommRingCat.hom_ofHom, RingHom.coe_coe,
    AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv, Away.isLocalizationElem, pow_one,
    awayEquiv_symm_mk, evalUniversal_ι]

/-- *The preimage of a standard open under {name}`toProj`.* The preimage of $`D_+(x)` under
{name}`Module.Grassmannian.toProj` $`R : G(1, M) \to \operatorname{Proj}(\operatorname{Sym} M)` is
the chart of $`G(1, M)` at {lean}`x`. -/
theorem toProj_preimage_basicOpen (x : M) :
    toProj R ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x) =
      (chartι R (fun _ : Fin 1 ↦ x)).opensRange := by
  ext z
  obtain ⟨y, p, rfl⟩ := chartι_jointly_surjective (R := R) z
  obtain ⟨b, rfl⟩ : ∃ b, y = fun _ ↦ b := ⟨_, eq_const_of_unique y⟩
  -- Inside the chart at `b`, both opens are the basic open set of `u_b(x)`.
  have h : chartι R (fun _ : Fin 1 ↦ b) ⁻¹ᵁ
      (toProj R ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)) =
        chartι R (fun _ : Fin 1 ↦ b) ⁻¹ᵁ (chartι R (fun _ : Fin 1 ↦ x)).opensRange := by
    rw [← Scheme.Hom.comp_preimage, chartι_toProj, chartToProj_preimage_basicOpen,
      chartι_preimage_opensRange_chartι, transitionDet_rankOne]
  simpa only [SetLike.mem_coe, Scheme.Hom.mem_preimage] using SetLike.ext_iff.1 h p

/-- Over the standard open $`D_+(x)` of $`\operatorname{Proj}(\operatorname{Sym} M)`,
{forward}`Module.Grassmannian.toProj` $`R` is the identity of the chart: the base change of
{forward}`Module.Grassmannian.toProj` $`R` along {lean}`chartToProj R x` is $`𝟙`, with the
projection to $`G(1, M)` being {lean}`chartι R (fun _ : Fin 1 ↦ x)`. -/
theorem isPullback_chartι_toProj (x : M) :
    IsPullback (chartι R (fun _ : Fin 1 ↦ x)) (𝟙 _) (toProj R) (chartToProj R x) :=
  (IsOpenImmersion.isPullback (𝟙 _) _ _ _ (by rw [chartι_toProj, Category.id_comp])
    (by rw [opensRange_chartToProj, toProj_preimage_basicOpen])).flip

/-- *The rank-one Grassmannian is $`\operatorname{Proj}(\operatorname{Sym} M)`.* The morphism
{name}`Module.Grassmannian.toProj` $`R : G(1, M) \to \operatorname{Proj}(\operatorname{Sym} M)` is
an isomorphism: its base change along the chart {forward}`Module.Grassmannian.chartToProj` $`R` $`x`
of the standard open $`D_+(x)` is $`𝟙` ({name}`Module.Grassmannian.isPullback_chartι_toProj`). -/
instance isIso_toProj : IsIso (toProj R : scheme R M 1 ⟶ _) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _
    (iSup_opensRange_chartToProj R) fun x ↦ ?_
  have h := isPullback_chartι_toProj (R := R) x
  refine (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (morphismRestrictOpensRange _ _)).2 ?_
  rw [← h.isoPullback_inv_snd, Category.comp_id]
  exact MorphismProperty.isomorphisms.infer_property _

/-- *The rank-one Grassmannian $`G(1, M)` is isomorphic to
$`\operatorname{Proj}(\operatorname{Sym} M)`* over $`\operatorname{Spec} R`
({forward}`Module.Grassmannian.toProjIso_hom_projToSpec`), by {forward}`Module.Grassmannian.toProj`
$`R`. -/
noncomputable def toProjIso : scheme R M 1 ≅ Proj (homogeneousSubmodule R M) :=
  asIso (toProj R)

@[simp]
theorem toProjIso_hom : (toProjIso R : scheme R M 1 ≅ _).hom = toProj R :=
  (rfl)

/-- The rank-one Grassmannian identification with Proj is over the coefficient ring. -/
instance instIsOverToProjIsoHom :
    (toProjIso R : scheme R M 1 ≅ _).hom.IsOver (Spec (.of R)) := by
  rw [toProjIso_hom]
  infer_instance

@[reassoc]
theorem toProjIso_hom_projToSpec :
    (toProjIso R : scheme R M 1 ≅ _).hom ≫ projToSpec R M = toSpec R M 1 :=
  toProj_projToSpec R

@[reassoc (attr := simp)]
theorem toProjIso_inv_toSpec :
    (toProjIso R : scheme R M 1 ≅ _).inv ≫ toSpec R M 1 = projToSpec R M := by
  rw [Iso.inv_comp_eq, toProjIso_hom_projToSpec]

/-- The inverse of {name}`Module.Grassmannian.toProjIso` $`R` sends the standard open $`D_+(x)` of
$`\operatorname{Proj}(\operatorname{Sym} M)` onto the chart of $`G(1, M)` at {lean}`x`. -/
@[reassoc (attr := simp)]
theorem chartToProj_toProjIso_inv (x : M) :
    chartToProj R x ≫ (toProjIso R).inv = chartι R (fun _ : Fin 1 ↦ x) := by
  rw [Iso.comp_inv_eq, toProjIso_hom, chartι_toProj]

end Module.Grassmannian
