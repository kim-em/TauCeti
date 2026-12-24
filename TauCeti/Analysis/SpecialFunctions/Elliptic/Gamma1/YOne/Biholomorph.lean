/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Chart
public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Homeomorph
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Holomorphic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import scripts.DocRoles

set_option doc.verso true

/-!
# The uniformisation of $`Y_1(N)` is a biholomorphism

For $`N \ge 4`, sending $`z \in \mathbb{H}` to the point $`u_1(z) = (E_z, 1 / N)` of the fine moduli
scheme $`Y_1(N)`, where $`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})`, induces a homeomorphism
$`\Gamma_1(N) \backslash \mathbb{H} \simeq_{t} Y_1(N)(\mathbb{C})`
({name}`TauCeti.gamma1QuotientHomeomorphYOnePoints`). Both sides are Riemann surfaces: the orbit
space $`\Gamma_1(N) \backslash \mathbb{H}`, read as the coarse quotient of the image of
$`\Gamma_1(N)` in $`\operatorname{PSL}(2, \mathbb{R})`
({name}`Subgroup.instIsManifoldOrbitRelQuotient`), and the complex points of $`Y_1(N)`, with the
Tate charts ({name}`TauCeti.AlgebraicGeometry.UniversalTate.instIsManifoldYOnePoints`). This file
proves that $`u_1` is a biholomorphism between them
({forward}`TauCeti.gamma1QuotientBiholomorphYOnePoints`), so that a map out of $`Y_1(N)(\mathbb{C})`
is holomorphic exactly when its pullback to $`\mathbb{H}` along $`u_1` is.

The map $`z \mapsto u_1(z)` from $`\mathbb{H}` is an analytic family of complex points of $`Y_1(N)`
({name}`TauCeti.isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints`), hence holomorphic for the Tate
charts ({forward}`TauCeti.mdifferentiable_gamma1QuotientHomeomorphYOnePoints_mk`). For $`N \ge 4`
the image of $`\Gamma_1(N)` in $`\operatorname{PSL}(2, \mathbb{R})` has trivial point stabilizers
({name}`TauCeti.stabilizer_Gamma1_map_eq_bot`), so a map on the quotient is holomorphic at an orbit
when its pullback to $`\mathbb{H}` is holomorphic at a point of it
({name}`Subgroup.mdifferentiableAt_of_comp_quotientMk`), and $`u_1` is holomorphic on the quotient.
A holomorphic homeomorphism between Riemann surfaces has a holomorphic inverse
({name}`Homeomorph.mdifferentiable_symm`): in charts it is an injective holomorphic function of one
variable, whose derivative therefore vanishes nowhere.

## Main definitions

* {forward}`TauCeti.gamma1QuotientBiholomorphYOnePoints`: for $`N \ge 4`, the uniformisation
  $`\Gamma_1(N) \backslash \mathbb{H} \simeq Y_1(N)(\mathbb{C})` as a biholomorphism of Riemann
  surfaces.

## Main results

* {forward}`TauCeti.mdifferentiable_gamma1QuotientHomeomorphYOnePoints_mk`: the map
  $`\mathbb{H} \to Y_1(N)(\mathbb{C})`, $`z \mapsto u_1(z)`, is holomorphic.
* {forward}`TauCeti.gamma1QuotientBiholomorphYOnePoints_mk`: the biholomorphism sends the orbit of
  $`z` to $`u_1(z)`.
* {forward}`TauCeti.mdifferentiable_comp_gamma1QuotientHomeomorphYOnePoints_mk_iff`: a map out of
  $`Y_1(N)(\mathbb{C})` is holomorphic exactly when its pullback to $`\mathbb{H}` along $`u_1` is.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5, 2.1 and 7.7.
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2.
-/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry MulAction
open scoped ContDiff Manifold MatrixGroups

namespace TauCeti

open SchemePointTopology AlgebraicGeometry.UniversalTate WeierstrassCurve.UniversalTate

variable (N : ℕ)

/-- The uniformisation of $`Y_1(N)` as a map on the coarse quotient of the image of $`\Gamma_1(N)`
in $`\operatorname{PSL}(2, \mathbb{R})`: the homeomorphism
{name}`TauCeti.gamma1QuotientHomeomorphYOnePoints` precomposed with the identification of the two
orbit spaces of $`\mathbb{H}`. -/
private def gamma1MapQuotientHomeomorphYOnePoints (hN : 4 ≤ N) :
    orbitRel.Quotient ((Gamma1 N).map sl2zToPSL2R) ℍ ≃ₜ
      Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)) :=
  ((Gamma1 N).orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul).symm.trans
    (gamma1QuotientHomeomorphYOnePoints N hN)

private theorem gamma1MapQuotientHomeomorphYOnePoints_mk (hN : 4 ≤ N) (z : ℍ) :
    gamma1MapQuotientHomeomorphYOnePoints N hN (Quotient.mk _ z) =
      gamma1QuotientHomeomorphYOnePoints N hN ⟦z⟧ := by
  rw [gamma1MapQuotientHomeomorphYOnePoints, Homeomorph.trans_apply,
    Subgroup.orbitRelQuotientHomeomorphMap_symm_mk]

variable {N} in
/-- For $`N \ge 4` the orbits of $`\Gamma_1(N)` on $`\mathbb{H}` are free, so a map on the coarse
quotient of the image of $`\Gamma_1(N)` in $`\operatorname{PSL}(2, \mathbb{R})` is holomorphic once
its pullback to $`\mathbb{H}` is. -/
private theorem mdifferentiable_of_comp_gamma1MapQuotientMk (hN : 4 ≤ N) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℂ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : orbitRel.Quotient ((Gamma1 N).map sl2zToPSL2R) ℍ → M'}
    (hF : MDifferentiable 𝓘(ℂ) I' (F ∘ Quotient.mk _)) : MDifferentiable 𝓘(ℂ) I' F := fun q ↦ by
  induction q using Quotient.inductionOn with
  | h z =>
    exact Subgroup.mdifferentiableAt_of_comp_quotientMk (stabilizer_Gamma1_map_eq_bot hN z) (hF z)

variable [NeZero N]

/-- *The uniformisation $`\mathbb{H} \to Y_1(N)(\mathbb{C})` is holomorphic.* For $`N \ge 4`, the
map sending $`z \in \mathbb{H}` to the complex point $`u_1(z) = (E_z, 1 / N)` of $`Y_1(N)` is
holomorphic for the Tate charts of $`Y_1(N)(\mathbb{C})`. -/
theorem mdifferentiable_gamma1QuotientHomeomorphYOnePoints_mk (hN : 4 ≤ N) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℍ ↦ gamma1QuotientHomeomorphYOnePoints N hN ⟦z⟧ := by
  intro z
  -- read on `ℂ` through `UpperHalfPlane.ofComplex`, the family is analytic at `z`
  have h := (mdifferentiableAt_of_isAnalyticFamilyAt
    (isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints N hN z)).comp z
      (UpperHalfPlane.mdifferentiable_coe z)
  refine h.congr_of_eventuallyEq (.of_forall fun z' ↦ Subtype.ext ?_)
  simp [ofComplex_apply]

/-- The uniformisation of $`Y_1(N)` is holomorphic on the Riemann surface
$`\Gamma_1(N) \backslash \mathbb{H}`: its pullback to $`\mathbb{H}` is holomorphic, and the orbits
of $`\Gamma_1(N)` are free for $`N \ge 4`. -/
private theorem mdifferentiable_gamma1MapQuotientHomeomorphYOnePoints (hN : 4 ≤ N) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (gamma1MapQuotientHomeomorphYOnePoints N hN) :=
  mdifferentiable_of_comp_gamma1MapQuotientMk hN fun z ↦
    (mdifferentiable_gamma1QuotientHomeomorphYOnePoints_mk N hN z).congr_of_eventuallyEq
      (.of_forall fun z' ↦ gamma1MapQuotientHomeomorphYOnePoints_mk N hN z')

/-- *The uniformisation of $`Y_1(N)` is a biholomorphism.* For $`N \ge 4`, the bijection
$`u_1 : \Gamma_1(N) \backslash \mathbb{H} \simeq Y_1(N)(\mathbb{C})`, sending the orbit of $`z` to
the point $`(E_z, 1 / N)`, is a biholomorphism between the coarse quotient of the image of
$`\Gamma_1(N)` in $`\operatorname{PSL}(2, \mathbb{R})` and the complex points of $`Y_1(N)` with
their Tate charts. Here $`Y_1(N)` is a scheme over $`\mathbb{Z}` through
$`\operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]`. -/
def gamma1QuotientBiholomorphYOnePoints (hN : 4 ≤ N) :
    orbitRel.Quotient ((Gamma1 N).map sl2zToPSL2R) ℍ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)) where
  toEquiv := (gamma1MapQuotientHomeomorphYOnePoints N hN).toEquiv
  contMDiff_toFun := (mdifferentiable_gamma1MapQuotientHomeomorphYOnePoints N hN).contMDiff
  contMDiff_invFun := ((gamma1MapQuotientHomeomorphYOnePoints N hN).mdifferentiable_symm
    (mdifferentiable_gamma1MapQuotientHomeomorphYOnePoints N hN)).contMDiff

/-- The biholomorphism {name}`TauCeti.gamma1QuotientBiholomorphYOnePoints` sends the orbit of
{lean}`z` to the point $`u_1(z) = (E_z, 1 / N)` of $`Y_1(N)`. -/
@[simp]
theorem gamma1QuotientBiholomorphYOnePoints_mk (hN : 4 ≤ N) (z : ℍ) :
    gamma1QuotientBiholomorphYOnePoints N hN (Quotient.mk _ z) =
      gamma1QuotientHomeomorphYOnePoints N hN ⟦z⟧ :=
  gamma1MapQuotientHomeomorphYOnePoints_mk N hN z

/-- The underlying homeomorphism of {name}`TauCeti.gamma1QuotientBiholomorphYOnePoints` is the
homeomorphism {name}`TauCeti.gamma1QuotientHomeomorphYOnePoints`, read on the coarse quotient of the
image of $`\Gamma_1(N)` in $`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem toHomeomorph_gamma1QuotientBiholomorphYOnePoints (hN : 4 ≤ N) :
    (gamma1QuotientBiholomorphYOnePoints N hN).toHomeomorph =
      ((Gamma1 N).orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul).symm.trans
        (gamma1QuotientHomeomorphYOnePoints N hN) :=
  (rfl)

/-- The inverse of {name}`TauCeti.gamma1QuotientBiholomorphYOnePoints` is the inverse of the
homeomorphism {name}`TauCeti.gamma1QuotientHomeomorphYOnePoints`, read on the coarse quotient of the
image of $`\Gamma_1(N)` in $`\operatorname{PSL}(2, \mathbb{R})`. -/
@[simp]
theorem gamma1QuotientBiholomorphYOnePoints_symm_apply (hN : 4 ≤ N)
    (x : Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) :
    (gamma1QuotientBiholomorphYOnePoints N hN).symm x =
      (Gamma1 N).orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul
        ((gamma1QuotientHomeomorphYOnePoints N hN).symm x) :=
  (rfl)

/-- *Holomorphic maps on $`Y_1(N)(\mathbb{C})` are holomorphic maps on $`\mathbb{H}`.* For
$`N \ge 4`, a map {lean}`f` from the complex points of $`Y_1(N)` to a complex manifold is
holomorphic exactly when its pullback $`z \mapsto f(u_1(z))` along the uniformisation is holomorphic
on $`\mathbb{H}`. -/
theorem mdifferentiable_comp_gamma1QuotientHomeomorphYOnePoints_mk_iff (hN : 4 ≤ N)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℂ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {f : Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)) → M'} :
    MDifferentiable 𝓘(ℂ) I' (fun z : ℍ ↦ f (gamma1QuotientHomeomorphYOnePoints N hN ⟦z⟧)) ↔
      MDifferentiable 𝓘(ℂ) I' f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦
    hf.comp (mdifferentiable_gamma1QuotientHomeomorphYOnePoints_mk N hN)⟩
  set e := gamma1QuotientBiholomorphYOnePoints N hN
  -- `f ∘ e` descends from `ℍ`, and `f = (f ∘ e) ∘ e⁻¹`
  have hfe : MDifferentiable 𝓘(ℂ) I' (f ∘ e) := mdifferentiable_of_comp_gamma1MapQuotientMk hN
    fun z ↦ (hf z).congr_of_eventuallyEq (.of_forall fun z' ↦ by simp [e])
  simpa [Function.comp_def] using hfe.comp (e.symm.mdifferentiable (by simp))

end TauCeti
