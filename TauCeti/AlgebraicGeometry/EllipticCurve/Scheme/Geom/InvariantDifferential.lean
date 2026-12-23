/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.OverScheme
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant differential line of an elliptic curve

Let $`E` be an elliptic curve over a scheme $`S`. Over the base of a pointed Weierstrass chart, $`E`
is the projective model of a Weierstrass equation $`W`, and the invariant differential
$`\omega_W = dx / (2y + a_1x + a_3)` generates a free line on that base. A change of variables $`C`
with $`C \cdot W_2 = W_1`, that is $`x = u^2x' + r` and $`y = u^3y' + su^2x' + t` for the
coordinates $`(x', y')` of $`W_1`, satisfies $`\omega_{W_2} = u^{-1} \omega_{W_1}`. The _invariant
differential line_ $`\omega_{E/S}` is glued from the free lines of the charts along these units
(Katz–Mazur 2.2).

Two charts $`c_1` and $`c_2` are compared over every scheme $`Y` with morphisms $`f_1` and $`f_2` to
their bases that agree over $`S`. With coefficients extended to $`\Gamma(Y, \top)`, both equations
present the same base change of $`X` to $`Y`
({forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.isPullback_toProjModel)}`PointedWeierstrassChart.isPullback_toProjModel`),
so they are related by a unique change of variables over $`\Gamma(Y, \top)`
({forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange)}`PointedWeierstrassChart.variableChange`),
by the classification of pointed isomorphisms of projective Weierstrass models over a scheme. It is
$`1` for a chart and itself, multiplicative along three charts and compatible with pulling back
along $`Y' \longrightarrow Y`, so its unit $`u` is a unit cocycle on the family of chart bases
({forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.differentialCocycle)}`PointedWeierstrassChart.differentialCocycle`):
this is the cocycle law of the line.

The bases of the pointed Weierstrass charts of $`E` are open immersions covering $`S`, hence an fpqc
covering family
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.ofArrows_baseMap_mem_fpqcTopology)}`EllipticCurveGeom.ofArrows_baseMap_mem_fpqcTopology`),
and the twist of the trivial descent datum by the cocycle is the descent datum of an invertible
sheaf. Gluing along all charts of $`E` gives $`\omega_{E/S}`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.invariantDifferentialLine)}`EllipticCurveGeom.invariantDifferentialLine`)
without a choice of atlas. Under the twist, the generator of the line of $`c_1` is $`u` times that
of $`c_2` ({name}`TauCeti.AlgebraicGeometry.UnitCocycle.pullHom_hom_eq_globalSectionsSmul_comp`), as
for $`\omega_{W_1} = u \omega_{W_2}`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel`: for a base change $`P`
  of $`X` along the composite of $`f` with the base map
  {name}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.baseMap` of $`c`, the morphism from
  $`P` to the projective model of the equation of $`c` with coefficients extended to
  $`\Gamma(Y, \top)`.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange`: the change of
  variables between two charts over a scheme.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.differentialCocycle`: its unit, as a
  unit cocycle on the bases of a family of charts.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.invariantDifferentialLine`: the invariant
  differential line $`\omega_{E/S}` of an elliptic curve.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel_projModelOver`,
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel_projModelBaseChange_modelIso_inv_toTotal)}`PointedWeierstrassChart.toProjModel_projModelBaseChange_modelIso_inv_toTotal`
  and
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel_projModelBaseChange_modelIso_inv_toBase)}`PointedWeierstrassChart.toProjModel_projModelBaseChange_modelIso_inv_toBase`:
  the morphism
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel)}`toProjModel`
  lies over $`Y \longrightarrow \operatorname{Spec} \Gamma(Y, \top)` and, through the restriction of
  $`X` to the base of the chart, over $`a : P \longrightarrow X` and the composite $`f \circ p` from
  $`P` to the base of $`c`.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.isPullback_toProjModel`: $`P` is the
  base change of the projective model along
  $`Y \longrightarrow \operatorname{Spec} \Gamma(Y, \top)`.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.comp_toProjModel` and
  {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel_comp_projModelBaseChange`:
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel)}`toProjModel`
  does not depend on the base change $`P` and commutes with base change along
  $`Y' \longrightarrow Y`.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_spec` and
  {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.eq_variableChange`: the change of
  variables between two charts is the unique one relating their projective models, on every base
  change.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_self`,
  {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_mul` and
  {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_comp`: the cocycle law.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.nonempty_toDescentData_invariantDifferentialLine_iso`
  (on the chart bases, the descent datum of $`\omega_{E/S}` is the twist of that of
  $`\mathcal{O}_S`).

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.2.
* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.1, Table 3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry

namespace PointedWeierstrassChart

variable {S X : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}

/-! ### A chart read over a scheme -/

section Model

variable (c : PointedWeierstrassChart π zero) {Y P : Scheme.{u}} {a : P ⟶ X} {p : P ⟶ Y}
  {f : Y ⟶ c.base}

-- The ring map `c.ring ⟶ Γ(Y, ⊤)` adjoint to `f ≫ c.baseIso.hom : Y ⟶ Spec c.ring` under the
-- Γ–Spec adjunction.
private noncomputable def coeffRingHom (f : Y ⟶ c.base) : c.ring →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso c.ring).inv ≫ (f ≫ c.baseIso.hom).appTop).hom

private theorem toSpecΓ_specMap_coeffRingHom (f : Y ⟶ c.base) :
    Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (c.coeffRingHom f)) = f ≫ c.baseIso.hom := by
  apply (Scheme.toSpecΓ_SpecMap_eq_iff (R := c.ring)).mpr
  exact CommRingCat.ofHom_hom ((Scheme.ΓSpecIso c.ring).inv ≫ (f ≫ c.baseIso.hom).appTop)

-- The chart equation determines the map from its coefficient ring to global sections.
private theorem eq_coeffRingHom_of {φ : c.ring →+* Γ(Y, ⊤)}
    (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f ≫ c.baseIso.hom) :
    φ = c.coeffRingHom f := by
  have h := Scheme.toSpecΓ_SpecMap_eq_iff.mp hφ
  have hc := Scheme.toSpecΓ_SpecMap_eq_iff.mp (c.toSpecΓ_specMap_coeffRingHom f)
  exact CommRingCat.hom_ext_iff.mp (h.trans hc.symm)

-- Coefficient extension of `c.coeffRingHom f` along `g : Y' ⟶ Y` lies under `g ≫ f`.
private theorem toSpecΓ_specMap_comp_coeffRingHom {Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (f : Y ⟶ c.base) :
    Y'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (g.appTop.hom.comp (c.coeffRingHom f))) =
      (g ≫ f) ≫ c.baseIso.hom := by
  rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom g.appTop, Spec.map_comp,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_specMap_coeffRingHom, Category.assoc]

-- The morphism from a base change `P` of `X` along `f ≫ c.baseMap` to the restriction of `X` to
-- the base of `c`, lying over `f`.
private noncomputable def toPullbackCarrier (hP : IsPullback a p π (f ≫ c.baseMap)) :
    P ⟶ c.pullbackCarrier :=
  c.isPullback.lift a (p ≫ f) (by rw [hP.w, Category.assoc])

@[reassoc (attr := simp)]
private theorem toPullbackCarrier_toTotal (hP : IsPullback a p π (f ≫ c.baseMap)) :
    c.toPullbackCarrier hP ≫ c.toTotal = a :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
private theorem toPullbackCarrier_toBase (hP : IsPullback a p π (f ≫ c.baseMap)) :
    c.toPullbackCarrier hP ≫ c.toBase = p ≫ f :=
  IsPullback.lift_snd _ _ _ _

-- The chart base is open in `S`, so its pullback is already determined over `X`.
private theorem comp_toPullbackCarrier (hP : IsPullback a p π (f ≫ c.baseMap))
    {Z : Scheme.{u}} {n : Z ⟶ P} {m : Z ⟶ c.pullbackCarrier} (hn : n ≫ a = m ≫ c.toTotal) :
    n ≫ c.toPullbackCarrier hP = m := by
  have : Mono c.toTotal := c.isPullback.mono_fst_of_mono
  rw [← cancel_mono c.toTotal, Category.assoc, toPullbackCarrier_toTotal, hn]

private theorem isPullback_toPullbackCarrier (hP : IsPullback a p π (f ≫ c.baseMap)) :
    IsPullback (c.toPullbackCarrier hP) p c.toBase f :=
  .of_right (by rwa [toPullbackCarrier_toTotal]) (c.toPullbackCarrier_toBase hP) c.isPullback

/-- *A pointed Weierstrass chart read over a scheme.* Let {lean}`P` be a base change of {lean}`X`
along {lean}`f ≫ c.baseMap` for a morphism {lean}`f : Y ⟶ c.base`, and let
{lean}`φ : c.ring →+* Γ(Y, ⊤)` be the ring map of {lean}`f` followed by
{lean}`c.base ≅ Spec c.ring`. This is the morphism from {lean}`P` to the projective model of the
equation of {lean}`c` with coefficients extended along {lean}`φ`, through the restriction of
{lean}`X` to the base of {lean}`c`. It exhibits {lean}`P` as the base change of that model along
{lean}`Y ⟶ Spec Γ(Y, ⊤)` ({forward}`isPullback_toProjModel`), carrying the section induced by
{lean}`zero` to the zero section ({forward}`toProjModel_zero`). -/
noncomputable def toProjModel (hP : IsPullback a p π (f ≫ c.baseMap)) (φ : c.ring →+* Γ(Y, ⊤))
    (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f ≫ c.baseIso.hom) :
    P ⟶ (c.equation.map φ).projModel :=
  (c.equation.isPullback_projModelBaseChange φ).lift (c.toPullbackCarrier hP ≫ c.modelIso.hom)
    (p ≫ Y.toSpecΓ) (by simp [hφ])

variable (hP : IsPullback a p π (f ≫ c.baseMap)) (φ : c.ring →+* Γ(Y, ⊤))
  (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f ≫ c.baseIso.hom)

@[reassoc]
private theorem toProjModel_projModelBaseChange :
    c.toProjModel hP φ hφ ≫ c.equation.projModelBaseChange φ =
      c.toPullbackCarrier hP ≫ c.modelIso.hom :=
  IsPullback.lift_fst _ _ _ _

/-- Through the restriction of {lean}`X` to the base of {lean}`c`, the morphism
{lean}`c.toProjModel hP φ hφ` lies over $`a : P \longrightarrow X`. -/
@[reassoc]
theorem toProjModel_projModelBaseChange_modelIso_inv_toTotal :
    c.toProjModel hP φ hφ ≫ c.equation.projModelBaseChange φ ≫ c.modelIso.inv ≫ c.toTotal =
      a := by
  rw [toProjModel_projModelBaseChange_assoc, Iso.hom_inv_id_assoc, toPullbackCarrier_toTotal]

/-- Through the restriction of {lean}`X` to the base of {lean}`c`, the morphism
{lean}`c.toProjModel hP φ hφ` lies over {lean}`p ≫ f : P ⟶ c.base`. -/
@[reassoc]
theorem toProjModel_projModelBaseChange_modelIso_inv_toBase :
    c.toProjModel hP φ hφ ≫ c.equation.projModelBaseChange φ ≫ c.modelIso.inv ≫ c.toBase =
      p ≫ f := by
  rw [toProjModel_projModelBaseChange_assoc, Iso.hom_inv_id_assoc, toPullbackCarrier_toBase]

/-- The morphism {lean}`c.toProjModel hP φ hφ` lies over {lean}`Y ⟶ Spec Γ(Y, ⊤)`. -/
@[reassoc (attr := simp)]
theorem toProjModel_projModelOver :
    c.toProjModel hP φ hφ ≫ (c.equation.map φ).projModelOver = p ≫ Y.toSpecΓ :=
  IsPullback.lift_snd _ _ _ _

/-- A base change {lean}`P` of {lean}`X` along {lean}`f ≫ c.baseMap` is the base change along
{lean}`Y ⟶ Spec Γ(Y, ⊤)` of the projective model of the equation of {lean}`c` with coefficients
extended to $`\Gamma(Y, \top)`, through {lean}`c.toProjModel hP φ hφ`. -/
theorem isPullback_toProjModel :
    IsPullback (c.toProjModel hP φ hφ) p (c.equation.map φ).projModelOver Y.toSpecΓ := by
  -- `P` is the base change of the projective model of `c` along `f ≫ c.baseIso.hom`
  have hbig : IsPullback (c.toPullbackCarrier hP ≫ c.modelIso.hom) p c.equation.projModelOver
      (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) := by
    rw [hφ]
    exact (c.isPullback_toPullbackCarrier hP).paste_horiz
      (IsPullback.of_horiz_isIso ⟨c.modelIso_over⟩)
  refine .of_right ?_ (c.toProjModel_projModelOver hP φ hφ)
    (c.equation.isPullback_projModelBaseChange φ)
  rwa [c.toProjModel_projModelBaseChange]

/-- The morphism {lean}`c.toProjModel hP φ hφ` carries the section of {lean}`P` induced by
{lean}`zero` to the zero section of the projective model. -/
theorem toProjModel_zero {z : Y ⟶ P} (hza : z ≫ a = f ≫ c.baseMap ≫ zero) (hzp : z ≫ p = 𝟙 Y) :
    z ≫ c.toProjModel hP φ hφ = Y.toSpecΓ ≫ (c.equation.map φ).projModelZero := by
  have hz : z ≫ c.toPullbackCarrier hP = f ≫ c.pulledZero :=
    c.comp_toPullbackCarrier hP (by simpa using hza)
  refine (c.equation.isPullback_projModelBaseChange φ).hom_ext ?_ ?_
  · rw [Category.assoc, toProjModel_projModelBaseChange, reassoc_of% hz, modelIso_zero,
      Category.assoc, projModelZero_projModelBaseChange, reassoc_of% hφ]
  · simp only [Category.assoc, toProjModel_projModelOver, reassoc_of% hzp,
      projModelZero_projModelOver]
    exact (Category.comp_id _).symm

/-- The morphism {lean}`c.toProjModel` does not depend on the base change {lean}`P`: a morphism
{lean}`n` of base changes of {lean}`X` over {lean}`Y` commutes with it. -/
theorem comp_toProjModel {P' : Scheme.{u}} {a' : P' ⟶ X} {p' : P' ⟶ Y}
    (hP' : IsPullback a' p' π (f ≫ c.baseMap)) {n : P' ⟶ P} (hna : n ≫ a = a') (hnp : n ≫ p = p') :
    n ≫ c.toProjModel hP φ hφ = c.toProjModel hP' φ hφ := by
  have hn : n ≫ c.toPullbackCarrier hP = c.toPullbackCarrier hP' :=
    c.comp_toPullbackCarrier hP (by simpa using hna)
  refine (c.equation.isPullback_projModelBaseChange φ).hom_ext ?_ ?_
  · rw [Category.assoc, toProjModel_projModelBaseChange, reassoc_of% hn,
      toProjModel_projModelBaseChange]
  · simp [reassoc_of% hnp]

/-- The morphism {lean}`c.toProjModel` commutes with base change along $`g : Y' \longrightarrow Y`:
for a morphism {lean}`n` of base changes of {lean}`X` lying over {lean}`g`, the morphism over
{lean}`Y'`, with coefficients extended along {lean}`g.appTop.hom.comp φ`, followed by the base
change of projective models along {lean}`g.appTop.hom`, is {lean}`n ≫ c.toProjModel hP φ hφ` after
identifying the two coefficient extensions by {name}`map_map`. -/
theorem toProjModel_comp_projModelBaseChange {Y' P' : Scheme.{u}} {a' : P' ⟶ X}
    {p' : P' ⟶ Y'} (g : Y' ⟶ Y) (hP' : IsPullback a' p' π ((g ≫ f) ≫ c.baseMap))
    (hφ' : Y'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (g.appTop.hom.comp φ)) =
      (g ≫ f) ≫ c.baseIso.hom) {n : P' ⟶ P} (hna : n ≫ a = a') (hnp : n ≫ p = p' ≫ g) :
    c.toProjModel hP' (g.appTop.hom.comp φ) hφ' ≫
        eqToHom (congrArg projModel (c.equation.map_map φ g.appTop.hom).symm) ≫
        (c.equation.map φ).projModelBaseChange g.appTop.hom =
      n ≫ c.toProjModel hP φ hφ := by
  have hn : n ≫ c.toPullbackCarrier hP = c.toPullbackCarrier hP' :=
    c.comp_toPullbackCarrier hP (by simpa using hna)
  refine (c.equation.isPullback_projModelBaseChange φ).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← projModelBaseChange_comp, toProjModel_projModelBaseChange,
      Category.assoc, toProjModel_projModelBaseChange, reassoc_of% hn]
  · rw [Category.assoc, Category.assoc, projModelBaseChange_projModelOver,
      eqToHom_projModelOver_assoc (c.equation.map_map φ g.appTop.hom).symm,
      toProjModel_projModelOver_assoc, CommRingCat.ofHom_hom, ← Scheme.toSpecΓ_naturality]
    simp [reassoc_of% hnp]

end Model

/-! ### The change of variables between two charts over a scheme -/

section VariableChange

variable {S₁ S₂ X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ S₁} {zero₁ : S₁ ⟶ X₁} {π₂ : X₂ ⟶ S₂}
  {zero₂ : S₂ ⟶ X₂} (c₁ : PointedWeierstrassChart π₁ zero₁) (c₂ : PointedWeierstrassChart π₂ zero₂)
  {Y P : Scheme.{u}} {f₁ : Y ⟶ c₁.base} {f₂ : Y ⟶ c₂.base} {a₁ : P ⟶ X₁} {a₂ : P ⟶ X₂}
  {p : P ⟶ Y}

/-- *Two charts over a scheme differ by a unique change of variables.* Let {lean}`P` be a base
change over {lean}`Y` both of {lean}`X₁` along {lean}`f₁ ≫ c₁.baseMap` and of {lean}`X₂` along
{lean}`f₂ ≫ c₂.baseMap`, with a section {lean}`z` lying over {lean}`zero₁` and {lean}`zero₂`. Then
the equations $`W_1` and $`W_2` of {lean}`c₁` and {lean}`c₂`, with coefficients extended to
$`\Gamma(Y, \top)`, are related by a unique change of variables $`C` with $`C \cdot W_2 = W_1` which
carries {lean}`c₁.toProjModel` to {lean}`c₂.toProjModel`. -/
theorem existsUnique_variableChange (hP₁ : IsPullback a₁ p π₁ (f₁ ≫ c₁.baseMap))
    (hP₂ : IsPullback a₂ p π₂ (f₂ ≫ c₂.baseMap)) {φ₁ : c₁.ring →+* Γ(Y, ⊤)}
    (hφ₁ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₁) = f₁ ≫ c₁.baseIso.hom)
    {φ₂ : c₂.ring →+* Γ(Y, ⊤)}
    (hφ₂ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₂) = f₂ ≫ c₂.baseIso.hom) {z : Y ⟶ P}
    (hzp : z ≫ p = 𝟙 Y) (hza₁ : z ≫ a₁ = f₁ ≫ c₁.baseMap ≫ zero₁)
    (hza₂ : z ≫ a₂ = f₂ ≫ c₂.baseMap ≫ zero₂) :
    ∃! C : VariableChange Γ(Y, ⊤), ∃ h : C • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel h.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso C).hom := by
  have H := existsUnique_hom_comp_eq_comp_projModelVariableChangeIso_hom
    (c₁.isPullback_toProjModel hP₁ φ₁ hφ₁) (c₂.isPullback_toProjModel hP₂ φ₂ hφ₂) (Iso.refl P)
    (Category.id_comp p) hzp (c₁.toProjModel_zero hP₁ φ₁ hφ₁ hza₁ hzp)
    (by rw [Iso.refl_hom, Category.id_comp]; exact c₂.toProjModel_zero hP₂ φ₂ hφ₂ hza₂ hzp)
  simp only [Iso.refl_hom, Category.id_comp] at H
  exact H

end VariableChange

section VariableChangeOfCharts

variable (c₁ c₂ : PointedWeierstrassChart π zero) {Y : Scheme.{u}} {f₁ : Y ⟶ c₁.base}
  {f₂ : Y ⟶ c₂.base}

-- The base change of `X` along `f₁ ≫ c₁.baseMap` is one along `f₂ ≫ c₂.baseMap` when they agree.
private theorem isPullback_of_eq (h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap) :
    IsPullback (pullback.fst π (f₁ ≫ c₁.baseMap)) (pullback.snd π (f₁ ≫ c₁.baseMap)) π
      (f₂ ≫ c₂.baseMap) := by
  rw [← h]
  exact .of_hasPullback π _

-- `existsUnique_variableChange` for two charts of the same curve, with the section of the base
-- change induced by `zero`; the two maps to `S` agree since `p` has a section.
private theorem existsUnique_variableChange_of_charts {P : Scheme.{u}} {a : P ⟶ X} {p : P ⟶ Y}
    (hP₁ : IsPullback a p π (f₁ ≫ c₁.baseMap)) (hP₂ : IsPullback a p π (f₂ ≫ c₂.baseMap))
    {φ₁ : c₁.ring →+* Γ(Y, ⊤)}
    (hφ₁ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₁) = f₁ ≫ c₁.baseIso.hom)
    {φ₂ : c₂.ring →+* Γ(Y, ⊤)}
    (hφ₂ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₂) = f₂ ≫ c₂.baseIso.hom) :
    ∃! C : VariableChange Γ(Y, ⊤), ∃ h : C • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel h.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso C).hom := by
  obtain ⟨z, hzp, hza⟩ : ∃ z : Y ⟶ P, z ≫ p = 𝟙 Y ∧ z ≫ a = f₁ ≫ c₁.baseMap ≫ zero :=
    ⟨hP₁.lift (f₁ ≫ c₁.baseMap ≫ zero) (𝟙 Y) (by simp),
      hP₁.lift_snd _ _ _, hP₁.lift_fst _ _ _⟩
  have h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap := by
    simpa [reassoc_of% hzp] using z ≫= (hP₁.w.symm.trans hP₂.w)
  exact existsUnique_variableChange c₁ c₂ hP₁ hP₂ hφ₁ hφ₂ hzp hza (by rw [hza, reassoc_of% h])

/-- *The change of variables between two charts over a scheme.* For morphisms
{lean}`f₁ : Y ⟶ c₁.base` and {lean}`f₂ : Y ⟶ c₂.base` agreeing over {lean}`S`, the unique change of
variables $`C` over $`\Gamma(Y, \top)` with $`C \cdot W_2 = W_1` relating the equations $`W_1` and
$`W_2` of {lean}`c₁` and {lean}`c₂` with coefficients extended to $`\Gamma(Y, \top)`, as
presentations of the base change of {lean}`X` to {lean}`Y` ({forward}`variableChange_spec`,
{forward}`eq_variableChange`). -/
noncomputable def variableChange (h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap) :
    VariableChange Γ(Y, ⊤) :=
  (existsUnique_variableChange_of_charts c₁ c₂ (.of_hasPullback π (f₁ ≫ c₁.baseMap))
    (isPullback_of_eq c₁ c₂ h) (c₁.toSpecΓ_specMap_coeffRingHom f₁)
    (c₂.toSpecΓ_specMap_coeffRingHom f₂)).exists.choose

variable {P : Scheme.{u}} {a : P ⟶ X} {p : P ⟶ Y} (h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap)
  (hP₁ : IsPullback a p π (f₁ ≫ c₁.baseMap)) (hP₂ : IsPullback a p π (f₂ ≫ c₂.baseMap))
  {φ₁ : c₁.ring →+* Γ(Y, ⊤)}
  (hφ₁ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₁) = f₁ ≫ c₁.baseIso.hom)
  {φ₂ : c₂.ring →+* Γ(Y, ⊤)}
  (hφ₂ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₂) = f₂ ≫ c₂.baseIso.hom)

/-- *The defining property of {name}`variableChange`.* On every base change {lean}`P` of {lean}`X`
to {lean}`Y`, the change of variables {forward_lean}`C = variableChange c₁ c₂ h` satisfies
$`C \cdot W_2 = W_1` and carries {lean}`c₁.toProjModel` to {lean}`c₂.toProjModel`:
$`\omega_{W_1} = u \omega_{W_2}` for the unit $`u` of $`C`. -/
theorem variableChange_spec :
    ∃ hC : variableChange c₁ c₂ h • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel hC.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso (variableChange c₁ c₂ h)).hom := by
  obtain rfl := c₁.eq_coeffRingHom_of hφ₁
  obtain rfl := c₂.eq_coeffRingHom_of hφ₂
  have hP₀ := IsPullback.of_hasPullback π (f₁ ≫ c₁.baseMap)
  have hP₀' := isPullback_of_eq c₁ c₂ h
  obtain ⟨hC, hm⟩ := (existsUnique_variableChange_of_charts c₁ c₂ hP₀ hP₀'
    (c₁.toSpecΓ_specMap_coeffRingHom f₁) (c₂.toSpecΓ_specMap_coeffRingHom f₂)).exists.choose_spec
  refine ⟨hC, ?_⟩
  -- transport from the chosen pullback along the comparison isomorphism
  rw [← c₂.comp_toProjModel hP₀' _ _ hP₂ (n := hP₁.isoPullback.hom) hP₁.isoPullback_hom_fst
      hP₁.isoPullback_hom_snd,
    ← c₁.comp_toProjModel hP₀ _ _ hP₁ (n := hP₁.isoPullback.hom) hP₁.isoPullback_hom_fst
      hP₁.isoPullback_hom_snd]
  exact (congrArg (hP₁.isoPullback.hom ≫ ·) hm).trans (Category.assoc _ _ _).symm

/-- *{name}`variableChange` is the only change of variables relating the two charts.* A change of
variables {lean}`C` with $`C \cdot W_2 = W_1` carrying {lean}`c₁.toProjModel` to
{lean}`c₂.toProjModel` on some base change {lean}`P` of {lean}`X` to {lean}`Y` is
{lean}`variableChange c₁ c₂ h`. -/
theorem eq_variableChange {C : VariableChange Γ(Y, ⊤)}
    (hC : ∃ hW : C • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel hW.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso C).hom) :
    C = variableChange c₁ c₂ h :=
  (existsUnique_variableChange_of_charts c₁ c₂ hP₁ hP₂ hφ₁ hφ₂).unique hC
    (variableChange_spec c₁ c₂ h hP₁ hP₂ hφ₁ hφ₂)

/-- *The change of variables from a chart to itself is $`1`.* -/
@[simp]
theorem variableChange_self (c : PointedWeierstrassChart π zero) (g : Y ⟶ c.base) :
    variableChange c c (f₁ := g) (f₂ := g) rfl = 1 := by
  have hP := IsPullback.of_hasPullback π (g ≫ c.baseMap)
  refine (eq_variableChange c c rfl hP hP (c.toSpecΓ_specMap_coeffRingHom g)
    (c.toSpecΓ_specMap_coeffRingHom g) ⟨one_smul _ _, ?_⟩).symm
  rw [projModelVariableChangeIso_one, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- *The changes of variables between three charts compose.* -/
theorem variableChange_mul (c₃ : PointedWeierstrassChart π zero) {f₃ : Y ⟶ c₃.base}
    (h₁₂ : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap) (h₂₃ : f₂ ≫ c₂.baseMap = f₃ ≫ c₃.baseMap) :
    variableChange c₁ c₂ h₁₂ * variableChange c₂ c₃ h₂₃ =
      variableChange c₁ c₃ (h₁₂.trans h₂₃) := by
  have hP₁ := IsPullback.of_hasPullback π (f₁ ≫ c₁.baseMap)
  have hP₂ := isPullback_of_eq c₁ c₂ h₁₂
  have hP₃ := isPullback_of_eq c₁ c₃ (h₁₂.trans h₂₃)
  have hφ₁ := c₁.toSpecΓ_specMap_coeffRingHom f₁
  have hφ₂ := c₂.toSpecΓ_specMap_coeffRingHom f₂
  have hφ₃ := c₃.toSpecΓ_specMap_coeffRingHom f₃
  obtain ⟨hW₁₂, hm₁₂⟩ := variableChange_spec c₁ c₂ h₁₂ hP₁ hP₂ hφ₁ hφ₂
  obtain ⟨hW₂₃, hm₂₃⟩ := variableChange_spec c₂ c₃ h₂₃ hP₂ hP₃ hφ₂ hφ₃
  exact eq_variableChange c₁ c₃ _ hP₁ hP₃ hφ₁ hφ₃
    (exists_eq_comp_projModelVariableChangeIso_mul_hom hW₁₂ hW₂₃ hm₁₂ hm₂₃)

/-- *The change of variables between two charts commutes with base change*: over {lean}`Y'`, along
$`g : Y' \longrightarrow Y`, it is the change of variables over {lean}`Y` with coefficients mapped
along {lean}`g.appTop : Γ(Y, ⊤) ⟶ Γ(Y', ⊤)`. -/
theorem variableChange_comp {Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    variableChange c₁ c₂ (f₁ := g ≫ f₁) (f₂ := g ≫ f₂)
        (by rw [Category.assoc, Category.assoc, h]) =
      (variableChange c₁ c₂ h).map g.appTop.hom := by
  have hP₁ := IsPullback.of_hasPullback π (f₁ ≫ c₁.baseMap)
  have hP₂ := isPullback_of_eq c₁ c₂ h
  have hsq := IsPullback.of_hasPullback (pullback.snd π (f₁ ≫ c₁.baseMap)) g
  have hP₁' : IsPullback (pullback.fst (pullback.snd π (f₁ ≫ c₁.baseMap)) g ≫
      pullback.fst π (f₁ ≫ c₁.baseMap)) (pullback.snd (pullback.snd π (f₁ ≫ c₁.baseMap)) g) π
      ((g ≫ f₁) ≫ c₁.baseMap) := by
    rw [Category.assoc]
    exact hsq.paste_horiz hP₁
  have hP₂' : IsPullback (pullback.fst (pullback.snd π (f₁ ≫ c₁.baseMap)) g ≫
      pullback.fst π (f₁ ≫ c₁.baseMap)) (pullback.snd (pullback.snd π (f₁ ≫ c₁.baseMap)) g) π
      ((g ≫ f₂) ≫ c₂.baseMap) := by
    rw [Category.assoc]
    exact hsq.paste_horiz hP₂
  have hφ₁ := c₁.toSpecΓ_specMap_coeffRingHom f₁
  have hφ₂ := c₂.toSpecΓ_specMap_coeffRingHom f₂
  have hφ₁' := c₁.toSpecΓ_specMap_comp_coeffRingHom g f₁
  have hφ₂' := c₂.toSpecΓ_specMap_comp_coeffRingHom g f₂
  obtain ⟨hW, hm⟩ := variableChange_spec c₁ c₂ h hP₁ hP₂ hφ₁ hφ₂
  obtain ⟨h', hk⟩ := exists_eq_comp_projModelVariableChangeIso_map_hom g.appTop.hom hW hm
    (c₁.equation.map_map _ _).symm (c₂.equation.map_map _ _).symm
    (c₁.toProjModel_comp_projModelBaseChange hP₁ _ hφ₁ g hP₁' hφ₁' rfl pullback.condition)
    (c₂.toProjModel_comp_projModelBaseChange hP₂ _ hφ₂ g hP₂' hφ₂' rfl pullback.condition)
    ((c₁.toProjModel_projModelOver hP₁' _ hφ₁').trans
      (c₂.toProjModel_projModelOver hP₂' _ hφ₂').symm)
  exact (eq_variableChange c₁ c₂ _ hP₁' hP₂' hφ₁' hφ₂' ⟨h', hk⟩).symm

end VariableChangeOfCharts

/-! ### The cocycle of invariant differentials -/

section Cocycle

variable {ι : Type*} (c : ι → PointedWeierstrassChart π zero)

/-- *The cocycle of invariant differentials.* For a family {lean}`c` of pointed Weierstrass charts
of {lean}`π`, the unit $`u` of the change of variables between two charts read over a scheme
({name}`variableChange`) is a unit cocycle on the family of their bases. Its value on $`f_1`, $`f_2`
is the factor $`u` in $`\omega_{W_1} = u \omega_{W_2}`, for the equations $`W_1` and $`W_2` of the
two charts with $`C \cdot W_2 = W_1`. -/
noncomputable def differentialCocycle : UnitCocycle fun i ↦ (c i).baseMap where
  val Y i₁ i₂ f₁ f₂ h := ((variableChange (c i₁) (c i₂) h).u : Γ(Y, ⊤))
  appTop_val Y' Y g i₁ i₂ f₁ f₂ h := by
    dsimp only
    rw [variableChange_comp (c i₁) (c i₂) h g]
    simp [VariableChange.map_u]
  val_self Y i g := by
    rw [variableChange_self (c i) g]
    simp [VariableChange.one_def]
  val_mul Y i₁ i₂ i₃ f₁ f₂ f₃ h₁₂ h₂₃ := by
    rw [← variableChange_mul (c i₁) (c i₂) (c i₃) h₁₂ h₂₃]
    simp [VariableChange.mul_def, Units.val_mul]

@[simp]
theorem differentialCocycle_val {Y : Scheme.{u}} {i₁ i₂ : ι} (f₁ : Y ⟶ (c i₁).base)
    (f₂ : Y ⟶ (c i₂).base) (h : f₁ ≫ (c i₁).baseMap = f₂ ≫ (c i₂).baseMap) :
    (differentialCocycle c).val f₁ f₂ h = (variableChange (c i₁) (c i₂) h).u :=
  (rfl)

end Cocycle

end PointedWeierstrassChart

/-! ### The invariant differential line -/

namespace EllipticCurveGeom

open Descent MonoidalCategory

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)

/-- The bases of the pointed Weierstrass charts of an elliptic curve form an fpqc covering family:
they are open immersions whose images cover the base. -/
theorem ofArrows_baseMap_mem_fpqcTopology :
    Sieve.ofArrows _ (fun c : PointedWeierstrassChart E.structureMap E.zero ↦ c.baseMap) ∈
      Scheme.fpqcTopology S :=
  Scheme.zariskiTopology_le_fpqcTopology _
    (Scheme.Cover.mem_grothendieckTopology (P := @IsOpenImmersion)
      (.mkOfCovers (PointedWeierstrassChart E.structureMap E.zero) (fun c ↦ c.base)
        (fun c ↦ c.baseMap) fun s ↦ by
          obtain ⟨A⟩ := E.localModel
          obtain ⟨i, b, hb⟩ := A.covers s
          exact ⟨A.chart i, b, hb⟩))

/-- The cocycle of invariant differentials of {lean}`E` on the bases of all of its pointed
Weierstrass charts. -/
noncomputable abbrev differentialCocycle :
    UnitCocycle fun c : PointedWeierstrassChart E.structureMap E.zero ↦ c.baseMap :=
  PointedWeierstrassChart.differentialCocycle id

/-- *The invariant differential line* $`\omega_{E/S}` of an elliptic curve {lean}`E` over {lean}`S`:
the invertible sheaf glued from the free lines of the pointed Weierstrass charts of {lean}`E` along
the units $`u` of the changes of variables between them, by $`\omega_{W_1} = u \omega_{W_2}` for
$`C \cdot W_2 = W_1`. On the bases of the charts, its descent datum is the twist of the descent
datum of $`\mathcal{O}_S` by {lean}`EllipticCurveGeom.differentialCocycle E`
({forward}`nonempty_toDescentData_invariantDifferentialLine_iso`). -/
noncomputable def invariantDifferentialLine : InvertibleSheaf S :=
  ⟨_, (E.differentialCocycle.exists_isInvertible_iso_twist
    E.ofArrows_baseMap_mem_fpqcTopology).choose_spec.1⟩

/-- *The invariant differential line is glued from the chart lines.* On the bases of the pointed
Weierstrass charts of {lean}`E`, the descent datum of $`\omega_{E/S}` is the twist of the descent
datum of $`\mathcal{O}_S` by the cocycle of invariant differentials. -/
theorem nonempty_toDescentData_invariantDifferentialLine_iso :
    Nonempty ((qcohPseudofunctor.toDescentData
        fun c : PointedWeierstrassChart E.structureMap E.zero ↦ c.baseMap).obj
          ((InvertibleSheaf.toQuasicoherent S).obj E.invariantDifferentialLine) ≅
      E.differentialCocycle.twist ((qcohPseudofunctor.toDescentData _).obj
        (𝟙_ (QuasicoherentSheaf S)))) :=
  (E.differentialCocycle.exists_isInvertible_iso_twist
    E.ofArrows_baseMap_mem_fpqcTopology).choose_spec.2

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
