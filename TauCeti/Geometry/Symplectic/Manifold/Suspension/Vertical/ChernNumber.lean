/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Transgression
public import TauCeti.Topology.VectorBundle.Complex.ChernCocycle
import scripts.DocRoles

set_option doc.verso true

/-!
# The vertical Chern number on the second homology of a mapping torus

Let $`\varphi` be a diffeomorphism of a σ-compact manifold $`M` preserving a nondegenerate two-form
$`\sigma`, and let $`Y_{\varphi}` be its smooth mapping torus, with vertical tangent bundle
$`V = \ker dp` and fiber form $`\sigma_v`. The loops $`s \mapsto \gamma_s` of $`\varphi^{-1}`-seamed
paths sweep out tori $`(t, s) \mapsto [t, \gamma_s t]` in $`Y_{\varphi}`, whose classes in
$`H_2(Y_{\varphi^{-1}}; \mathbb{Z})` are their torus classes
({name}`TauCeti.SeamedPath.torusClassHom`), and the first Chern number of $`(V, \sigma_v)` on these
tori is their Chern transgression ({name}`TauCeti.SmoothMappingTorus.chernTransgression`).

The *vertical Chern number* ({forward}`TauCeti.SmoothMappingTorus.verticalChernNumberHom`) is the
additive map $`\psi_c : H_2(Y_{\varphi^{-1}}; \mathbb{Z}) \to \mathbb{Z}` evaluating the clutching
class of $`V` ({name}`TauCeti.clutchingHomologyHom`), for a complex structure on $`V` compatible
with $`\sigma_v`, read on the topological mapping torus of $`\varphi^{-1}` through
{name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`, as the area transgression
{name (scope := "TauCeti.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod")}`TauCeti.SmoothMappingTorus.areaTransgression`
reads the fiber period. On the torus class of every loop of seamed paths it is the Chern
transgression of that loop
({forward}`TauCeti.SmoothMappingTorus.verticalChernNumberHom_torusClassHom`), the torus clutching
number of the vertical bundle on the torus it sweeps out. It is therefore a valid choice of the
second transgression $`Ic` of the reference-cylinder cover of the Floer theory on
$`\varphi^{-1}`-seamed paths
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Seamed.Cover")}`TauCeti.Floer.seamedPeriodHom`,
which takes $`Ic` as a parameter), and the grading results of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Seamed.Grading` hold for it. On torus classes it
is also the torus clutching number of every complex structure on $`V` tamed by $`\sigma_v`
({name}`TauCeti.SmoothMappingTorus`
{forward (full := TauCeti.SmoothMappingTorus.verticalChernNumberHom_torusClassHom_ofMul_mk_eq_torusClutchingNumber)}`verticalChernNumberHom_torusClassHom_ofMul_mk_eq_torusClutchingNumber`),
so there it does not depend on the complex structure. A complex structure $`J` on $`V` with
$`\sigma_v(J v, v) > 0`, the tameness convention in which a compatible $`J` makes
$`\sigma_v(J \cdot, \cdot)` a metric, is the opposite of a tame one, and on torus classes its torus
clutching number is minus the vertical Chern number ({name}`TauCeti.SmoothMappingTorus`
{forward (full := TauCeti.SmoothMappingTorus.verticalChernNumberHom_torusClassHom_ofMul_mk_eq_neg_torusClutchingNumber)}`verticalChernNumberHom_torusClassHom_ofMul_mk_eq_neg_torusClutchingNumber`):
there $`c_1(V, J) = -\psi_c`. Its values on classes of $`H_2` that are not torus classes are those
of the clutching cocycle; no comparison with the Euler-class first Chern class
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass")}`TauCeti.firstChernClass`
is made here.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.verticalChernNumberHom` applied to hσ, h and G: the vertical
  Chern number $`H_2(Y_{\varphi^{-1}}; \mathbb{Z}) \to \mathbb{Z}`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.verticalChernNumberHom_torusClassHom`: on the torus class of
  a loop of seamed paths the vertical Chern number is its Chern transgression.
* {name}`TauCeti.SmoothMappingTorus`
  {forward (full := TauCeti.SmoothMappingTorus.verticalChernNumberHom_torusClassHom_ofMul_mk_eq_torusClutchingNumber)}`verticalChernNumberHom_torusClassHom_ofMul_mk_eq_torusClutchingNumber`:
  on these classes it is the torus clutching number of every tame complex structure.
* {name}`TauCeti.SmoothMappingTorus`
  {forward (full := TauCeti.SmoothMappingTorus.verticalChernNumberHom_torusClassHom_ofMul_mk_eq_neg_torusClutchingNumber)}`verticalChernNumberHom_torusClassHom_ofMul_mk_eq_neg_torusClutchingNumber`:
  on these classes it is minus the torus clutching number of every complex structure $`J` with
  $`\sigma_v(J v, v) > 0`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. *3* (2005), 221–311, §3.1.
* J. W. Milnor and J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §12.
-/

public section

noncomputable section

open AlgebraicTopology Module
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [FiniteDimensional ℝ E]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]

/-- *The vertical Chern number* $`\psi_c : H_2(Y_{\varphi^{-1}}; \mathbb{Z}) \to \mathbb{Z}`: the
clutching class {name}`TauCeti.clutchingHomologyHom` of the vertical tangent bundle $`V` of the
smooth mapping torus $`Y_{\varphi}`, with the complex structure compatible with $`\sigma_v` of
{name}`TauCeti.SmoothMappingTorus.chernTransgression` and model fibre {lean}`G`, read on the
topological mapping torus of $`\varphi^{-1}` through
{name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`. On the torus classes of loops of
$`\varphi^{-1}`-seamed paths it is their Chern transgression
({forward}`TauCeti.SmoothMappingTorus.verticalChernNumberHom_torusClassHom`). -/
def verticalChernNumberHom :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ :=
  letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  (clutchingHomologyHom G
      (exists_compatible_restrictSymplecticForm_fiberForm_contMDiff (hσ := hσ) h).choose.Fiber).comp
    (ContinuousMap.singularHomologyMap ℤ 2
      (homeomorphMappingTorus φ).symm.toContinuousMap).toAddMonoidHom

/-- The vertical Chern number is the clutching class of the vertical tangent bundle on the image
of a class in the smooth mapping torus. -/
theorem verticalChernNumberHom_apply :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ c, verticalChernNumberHom hσ h G c =
      clutchingHomologyHom G
        (exists_compatible_restrictSymplecticForm_fiberForm_contMDiff (hσ := hσ) h).choose.Fiber
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (homeomorphMappingTorus φ).symm.toContinuousMap)).hom c) :=
  fun _ ↦ (rfl)

/-- *The vertical Chern number of a torus class is the Chern transgression.* On the torus class of a
loop $`s \mapsto \gamma_s` of $`\varphi^{-1}`-seamed paths, the class of the torus
$`(t, s) \mapsto [t, \gamma_s t]` that it sweeps out, the vertical Chern number is the Chern
transgression of the loop: the first Chern number of the vertical tangent bundle on that torus. -/
theorem verticalChernNumberHom_torusClassHom (γ : SeamedPath φ.toHomeomorph.symm)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)) :
    verticalChernNumberHom hσ h G (SeamedPath.torusClassHom _ γ a) =
      chernTransgression hσ h G γ a := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  -- Read in the smooth mapping torus, the free loops of the sections are those of the seamed
  -- paths, so pushing the torus class forward gives the torus class of `s ↦ seamedPathLoop φ γ_s`.
  have hloop : (homeomorphMappingTorus φ).symm.toContinuousMap.comp
      (SeamedPath.sectionLoop _ γ) = seamedPathLoop φ γ :=
    ContinuousMap.ext fun z ↦ (seamedPathLoop_apply φ γ z).symm
  have hmap : (⟨(homeomorphMappingTorus φ).symm.toContinuousMap.comp,
      ContinuousMap.continuous_postcomp _⟩ :
        C(C(Circle, MappingTorus φ.toHomeomorph.symm), C(Circle, SmoothMappingTorus φ))).comp
      (SeamedPath.sectionLoop _) = seamedPathLoop φ :=
    ContinuousMap.ext fun γ' ↦ ContinuousMap.ext fun z ↦ (seamedPathLoop_apply φ γ' z).symm
  have hpush := freeLoopTorusClassHom_map _ hloop
    (HomotopyGroup.map (SeamedPath.sectionLoop _) rfl ⟦p⟧)
  have hcomp : HomotopyGroup.map ⟨(homeomorphMappingTorus φ).symm.toContinuousMap.comp,
      ContinuousMap.continuous_postcomp _⟩ hloop
        (HomotopyGroup.map (SeamedPath.sectionLoop _) rfl ⟦p⟧) =
      HomotopyGroup.map (seamedPathLoop φ) rfl ⟦p⟧ :=
    congrFun (HomotopyGroup.map_comp_map_of_comp_eq hmap hloop rfl rfl) ⟦p⟧
  rw [hcomp, HomotopyGroup.map_mk] at hpush
  -- There the clutching class is the torus clutching number of the swept torus, which is the
  -- Chern transgression.
  rw [verticalChernNumberHom_apply, SeamedPath.torusClassHom_apply]
  -- `toMul (ofMul ⟦p⟧)` is `⟦p⟧` only up to unfolding `HomotopyGroup` to the quotient.
  erw [← hpush]
  rw [clutchingHomologyHom_freeLoopTorusClassHom, freeLoopClutchingNumberHom_ofMul_mk,
    chernTransgression_ofMul_mk_eq_torusClutchingNumber hσ h G G p _
      fun y ↦ ((exists_compatible_restrictSymplecticForm_fiberForm_contMDiff
        (hσ := hσ) h).choose_spec.1 y).tames]

/-- *On torus classes the vertical Chern number does not depend on the complex structure.* On the
torus class of a loop {lean}`p` of $`\varphi^{-1}`-seamed paths, the vertical Chern number is the
torus clutching number, on the torus that {lean}`p` sweeps out in $`Y_{\varphi}`, of every
continuous complex structure {lean}`J` on $`V = \ker dp` tamed by the fiber form on every fibre,
with any complex model fibre {lean}`G'`. -/
theorem verticalChernNumberHom_torusClassHom_ofMul_mk_eq_torusClutchingNumber
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker),
      (∀ y, (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) y _
        (nondegenerate_restrict_bilinFormAt_fiberForm h y)).Tames (J.almostComplexStructureAt y)) →
        verticalChernNumberHom hσ h G (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
          torusClutchingNumber G' J.Fiber (freeLoopTorusCube
            (GenLoop.map (seamedPathLoop φ) rfl p :
          SingularCube C(Circle, SmoothMappingTorus φ) 1)) := by
  intro J hJ
  rw [verticalChernNumberHom_torusClassHom]
  exact chernTransgression_ofMul_mk_eq_torusClutchingNumber hσ h G G' p J hJ

/-- *On torus classes, a complex structure with $`\sigma_v(J v, v) > 0` gives minus the vertical
Chern number.* On the torus class of a loop {lean}`p` of $`\varphi^{-1}`-seamed paths, the vertical
Chern number is minus the torus clutching number, on the torus that {lean}`p` sweeps out in
$`Y_{\varphi}`, of every continuous complex structure {lean}`J` on $`V = \ker dp` with
$`\sigma_v(J v, v) > 0` for every nonzero vertical vector $`v`, with any complex model fibre
{lean}`G'`. Such a {lean}`J` is the opposite of a complex structure tamed by $`\sigma_v`. -/
theorem verticalChernNumberHom_torusClassHom_ofMul_mk_eq_neg_torusClutchingNumber
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker),
      (∀ y (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker), v ≠ 0 →
        0 < (fiberForm φ σ hσ).eval₂ y (J y v : TangentSpace (𝓘(ℝ).prod I) y)
          (v : TangentSpace (𝓘(ℝ).prod I) y)) →
        verticalChernNumberHom hσ h G (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
          -torusClutchingNumber G' J.Fiber (freeLoopTorusCube
            (GenLoop.map (seamedPathLoop φ) rfl p :
          SingularCube C(Circle, SmoothMappingTorus φ) 1)) := by
  intro J hJ
  set q := GenLoop.map (seamedPathLoop φ) rfl p
  rw [verticalChernNumberHom_torusClassHom, chernTransgression_ofMul_mk,
    torusClutchingNumber_eq_neg_verticalTorusChernNumber hσ h G G' _
      (freeLoopTorusCube_right_eq_left q)
      (fun s ↦ (freeLoopTorusCube_top q s).trans (freeLoopTorusCube_bottom q s).symm) J hJ,
    neg_neg]

end TauCeti.SmoothMappingTorus
