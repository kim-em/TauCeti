/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Basic
public import TauCeti.Topology.MappingTorus.Section
public import TauCeti.Topology.VectorBundle.Complex.FreeLoop
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chern transgression of loops of seamed paths

Let $`\varphi` be a diffeomorphism of a σ-compact manifold $`M` preserving a nondegenerate two-form
$`\sigma`, and let $`Y_{\varphi} = (\mathbb{R} \times M) / ((t + 1, x) \sim (t, \varphi x))` be its
smooth mapping torus, with vertical tangent bundle $`V = \ker dp` and fiber form $`\sigma_v`. A
$`\varphi^{-1}`-seamed path $`\gamma`, a path with $`\gamma 1 = \varphi^{-1} (\gamma 0)`
({name}`TauCeti.SeamedPath`), is a section $`t \mapsto [t, \gamma t]` of the projection
$`Y_{\varphi} \to \mathbb{R} / \mathbb{Z}`, and so a free loop of $`Y_{\varphi}`
({forward}`TauCeti.SmoothMappingTorus.seamedPathLoop`). A loop $`s \mapsto \gamma_s` of seamed paths
therefore sweeps out the torus $`(t, s) \mapsto [t, \gamma_s t]` in $`Y_{\varphi}`, oriented by
$`dt \land ds`, whose class in $`H_2(Y_{\varphi}; \mathbb{Z})` is its torus class
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass")}`TauCeti.SeamedPath.torusClassHom`).

The *Chern transgression* of loops of seamed paths
({forward}`TauCeti.SmoothMappingTorus.chernTransgression`) is the homomorphism
$`\pi_1(\operatorname{SeamedPath}(\varphi^{-1}), \gamma) \to \mathbb{Z}` sending a loop of seamed
paths to the first Chern number of $`(V, \sigma_v)` on the torus it sweeps out, the vertical Chern
number of {name}`TauCeti.SmoothMappingTorus.verticalTorusChernNumber`
({forward}`TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk`). It is the Chern transgression
of loops of free loops of $`Y_{\varphi}` ({name}`TauCeti.freeLoopClutchingNumberHom`), for $`V` with
a complex structure compatible with $`\sigma_v`, read on loops of seamed paths through their free
loops; any complex structure on $`V` tamed by $`\sigma_v` gives the same homomorphism
({forward}`TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk_eq_torusClutchingNumber`). The
loops of seamed paths sweep out tori in $`Y_{\varphi}`, not spheres or tori in $`M`.

In the Floer theory of the symplectomorphism $`\varphi^{-1}`, the Chern transgression and the area
transgression
{name (scope := "TauCeti.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod")}`TauCeti.SmoothMappingTorus.areaTransgression`
are the two periods of loops of seamed paths, which the reference cylinders of the Floer complex are
taken modulo.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.seamedPathLoop` applied to φ: the free loop of $`Y_{\varphi}`
  traced by a seamed path.
* {forward}`TauCeti.SmoothMappingTorus.chernTransgression` applied to hσ, h, G and γ: the Chern
  transgression $`\pi_1(\operatorname{SeamedPath}(\varphi^{-1}), \gamma) \to \mathbb{Z}`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk`: the Chern transgression of a
  loop of seamed paths is the vertical Chern number of the torus it sweeps out.
* {forward}`TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk_eq_torusClutchingNumber`: it is
  the torus clutching number of $`V` for every complex structure tamed by $`\sigma_v`.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* S. Dostoglou and D. A. Salamon, _Self-dual instantons and holomorphic curves_, Ann. of Math. 139
  (1994), 581–640.
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable (φ : M ≃ₘ⟮I, I⟯ M) in
/-- The free loop $`\exp(2\pi i t) \mapsto [t, \gamma(t)]` of the smooth mapping torus
$`Y_{\varphi}` traced by a $`\varphi^{-1}`-seamed path $`\gamma`: its section
{name}`TauCeti.SeamedPath.sectionLoop` in the topological mapping torus of $`\varphi^{-1}`, read in
$`Y_{\varphi}` through {name}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`. -/
def seamedPathLoop : C(SeamedPath φ.toHomeomorph.symm, C(Circle, SmoothMappingTorus φ)) :=
  ContinuousMap.comp ⟨fun g ↦ (homeomorphMappingTorus φ).symm.toContinuousMap.comp g,
    ContinuousMap.continuous_postcomp _⟩ (SeamedPath.sectionLoop φ.toHomeomorph.symm)

/-- The free loop of a seamed path is its section in the topological mapping torus, read in the
smooth mapping torus. -/
theorem seamedPathLoop_apply (φ : M ≃ₘ⟮I, I⟯ M) (γ : SeamedPath φ.toHomeomorph.symm)
    (z : Circle) :
    seamedPathLoop φ γ z = (homeomorphMappingTorus φ).symm (SeamedPath.sectionLoop _ γ z) :=
  (rfl)

/-- The free loop of a seamed path {lean}`γ` passes through $`[t, \gamma t]` at $`\exp(2\pi i t)`.
-/
theorem seamedPathLoop_unitToCircle (φ : M ≃ₘ⟮I, I⟯ M) (γ : SeamedPath φ.toHomeomorph.symm)
    (t : unitInterval) : seamedPathLoop φ γ (unitToCircle t) = mk φ t (γ.val t) := by
  rw [seamedPathLoop_apply, SeamedPath.sectionLoop_unitToCircle, homeomorphMappingTorus_symm_mk]

section Chern

variable [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [FiniteDimensional ℝ E]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]

/-- *The Chern transgression of loops of seamed paths*: the homomorphism
$`\pi_1(\operatorname{SeamedPath}(\varphi^{-1}), \gamma) \to \mathbb{Z}` sending a loop
$`s \mapsto \gamma_s` of $`\varphi^{-1}`-seamed paths at {lean}`γ` to the first Chern number of the
vertical tangent bundle $`(V, \sigma_v)` of the mapping torus $`Y_{\varphi}` on the torus
$`(t, s) \mapsto [t, \gamma_s t]` it sweeps out. It is the Chern transgression
{name}`TauCeti.freeLoopClutchingNumberHom` of $`V`, with a complex structure compatible with
$`\sigma_v` and model fibre {lean}`G`, on the loops of free loops $`s \mapsto {}`
{name}`TauCeti.SmoothMappingTorus.seamedPathLoop` of $`\varphi` and $`\gamma_s`. -/
def chernTransgression (γ : SeamedPath φ.toHomeomorph.symm) :
    Additive (HomotopyGroup (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) →+ ℤ :=
  letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  (freeLoopClutchingNumberHom G
      (exists_compatible_restrictSymplecticForm_fiberForm_contMDiff (hσ := hσ) h).choose.Fiber
    (seamedPathLoop φ γ)).comp (HomotopyGroup.mapHom (seamedPathLoop φ) rfl).toAdditive

/-- The complex structure on $`V` chosen in {name}`chernTransgression`, compatible with $`\sigma_v`,
is tamed by $`\sigma_v`. -/
private theorem tames_chernTransgression_structure :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ y, (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) y _
      (nondegenerate_restrict_bilinFormAt_fiberForm h y)).Tames
        ((exists_compatible_restrictSymplecticForm_fiberForm_contMDiff (hσ := hσ)
          h).choose.almostComplexStructureAt y) :=
  fun y ↦ ((exists_compatible_restrictSymplecticForm_fiberForm_contMDiff h).choose_spec.1 y).tames

/-- *The Chern transgression is that of every tame structure.* The Chern transgression of a loop
{lean}`p` of seamed paths is the torus clutching number of
the complex bundle {name (full := TauCeti.Bundle.ContinuousComplexStructure.Fiber)}`Fiber` of
{lean}`J` on the torus that {lean}`p` sweeps out in $`Y_{\varphi}`, for every continuous complex
structure {lean}`J` on $`V = \ker dp` tamed by the fiber form on every fibre,
with any complex model fibre {lean}`G'`. -/
theorem chernTransgression_ofMul_mk_eq_torusClutchingNumber (G' : Type*) [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker),
      (∀ y, (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) y _
        (nondegenerate_restrict_bilinFormAt_fiberForm h y)).Tames (J.almostComplexStructureAt y)) →
        chernTransgression hσ h G γ (Additive.ofMul ⟦p⟧) =
          torusClutchingNumber G' J.Fiber (freeLoopTorusCube
            (GenLoop.map (seamedPathLoop φ) rfl p :
          SingularCube C(Circle, SmoothMappingTorus φ) 1)) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  intro J hJ
  set q := GenLoop.map (seamedPathLoop φ) rfl p
  have hR := freeLoopTorusCube_right_eq_left q
  have hT (s : unitInterval) :=
    (freeLoopTorusCube_top q s).trans (freeLoopTorusCube_bottom q s).symm
  -- Both sides are the vertical Chern number of the swept torus: on the left for the compatible
  -- structure chosen in `chernTransgression`, on the right for `J`.
  rw [torusClutchingNumber_eq_verticalTorusChernNumber hσ h G G' _ hR hT J hJ,
    ← torusClutchingNumber_eq_verticalTorusChernNumber hσ h G G _ hR hT _
      (tames_chernTransgression_structure hσ h)]
  simp only [chernTransgression, AddMonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.toAdditive_apply_apply, HomotopyGroup.mapHom_apply]
  -- The class of `p` is carried to the class of its loop of free loops `q`.
  exact freeLoopClutchingNumberHom_ofMul_mk q

/-- *The Chern transgression of a loop of seamed paths is a vertical Chern number*: the vertical
Chern number of the torus $`(t, s) \mapsto [t, \gamma_s t]` that the loop $`s \mapsto \gamma_s`
sweeps out in $`Y_{\varphi}`. -/
theorem chernTransgression_ofMul_mk {γ : SeamedPath φ.toHomeomorph.symm}
    (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) :
    chernTransgression hσ h G γ (Additive.ofMul ⟦p⟧) =
      verticalTorusChernNumber hσ h G (freeLoopTorusCube
        (GenLoop.map (seamedPathLoop φ) rfl p :
          SingularCube C(Circle, SmoothMappingTorus φ) 1)) := by
  set q := GenLoop.map (seamedPathLoop φ) rfl p
  rw [chernTransgression_ofMul_mk_eq_torusClutchingNumber hσ h G G p _
    (tames_chernTransgression_structure hσ h)]
  exact torusClutchingNumber_eq_verticalTorusChernNumber hσ h G G _
    (freeLoopTorusCube_right_eq_left q)
    (fun s ↦ (freeLoopTorusCube_top q s).trans (freeLoopTorusCube_bottom q s).symm) _
    (tames_chernTransgression_structure hσ h)

end Chern

end TauCeti.SmoothMappingTorus
