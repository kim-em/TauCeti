/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Semilinear
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear elliptic regularity on the Sobolev space $`H^1(M)`

Let $`M` be a closed smooth Riemannian manifold of dimension at most three, with Riemannian volume
$`dV` and Sobolev space $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1`). Using the local coordinate
divergence-form representation of
{module}`TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart` and De Giorgi continuity
from {module}`TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic`, this file proves the
semilinear $`C^{\infty}` bootstrap:

* *Semilinear $`C^{\infty}` bootstrap*
  ({forward}`TauCeti.Manifold.SobolevH1.contMDiff_of_dirichletForm_eq_semilinear`): in dimension at
  most three, if the metric, $`A`, $`C` on $`M`, and $`\Phi : \mathbb{R} \to \mathbb{R}` are smooth,
  then any continuous function $`u` representing a weak solution $`w \in H^1(M)` of
  $`\Delta^+w = A \Phi(u) + C` is smooth on $`M` and solves $`\Delta^+u = A \Phi(u) + C` classically
  everywhere.
* *Weak semilinear solutions are smooth*
  ({forward (full := TauCeti.Manifold.SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear)}`SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear`):
  combining De Giorgi continuity with the bootstrap, a weak solution $`w \in H^1(M)` of
  $`\Delta^+w = A \Phi(w) + C` with $`A \Phi(w) + C \in L^2(M)` in dimension at most three is a
  smooth classical solution.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.contMDiff_of_dirichletForm_eq_semilinear`: smoothness and
  classical equation $`\Delta^+u = A \Phi(u) + C` for continuous weak solutions in dimension at most
  three.
* {forward (full := TauCeti.Manifold.SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear)}`SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear`:
  a semilinear weak solution in dimension at most three with $`L^2` forcing is a smooth classical
  solution.

## References

* T. Aubin, _Some Nonlinear Problems in Riemannian Geometry_, Springer (1998), §3.7.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., American Mathematical Society (2010),
  §6.3.
* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer (2001), Chapter 8.

## Attribution

Adapted from the semilinear bootstrap of
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  Topology

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

section Semilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [I.Boundaryless] [T2Space M] in
/-- *Semilinear smooth bootstrap in a chart.* In dimension at most three, a continuous
representative {lean}`u` of a weak solution $`w \in H^1(M)` of $`\Delta^+w = A \Phi(u) + C`, read in
the coordinates of the chart data {lean}`d`, is smooth on the coordinate domain. -/
private theorem IsChartPDEData.contDiffOn_comp_chartInvMap_of_dirichletForm_eq {p : M}
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {T : SobolevH1 I M →L[ℝ] W1p volume Ω 2} (d : IsChartPDEData (I := I) p Ω T)
    (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M} {u : M → ℝ}
    (hu_cont : Continuous u) (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (A x * Φ (u x) + C x) * φ x ∂riemannianVolume I M) :
    ContDiffOn ℝ ∞ (fun y ↦ u (chartInvMap (I := I) p y)) Ω := by
  -- In coordinates the equation reads `-div(a ∇(u ∘ ψ)) = A₀ Φ(u ∘ ψ) + C₀` with `A₀ = ρ (A ∘ ψ)`
  -- and `C₀ = ρ (C ∘ ψ)`, where `ψ` is the inverse chart and `ρ` the chart volume density.
  obtain ⟨_, _, hell⟩ := d.exists_uniformlyEllipticOn
  have hψ := contMDiffOn_chartInvMap p d.mapsTo_target
  have hA₀ : ContDiffOn ℝ ∞ (chartWeighted (I := I) p A) Ω :=
    contDiffOn_chartWeighted p d.mapsTo_target hA.contMDiffOn
  have hC₀ : ContDiffOn ℝ ∞ (chartWeighted (I := I) p C) Ω :=
    contDiffOn_chartWeighted p d.mapsTo_target hC.contMDiffOn
  let F : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ :=
    fun y ↦ chartWeighted (I := I) p A y * Φ (u (chartInvMap (I := I) p y)) +
      chartWeighted (I := I) p C y
  have hF_eq (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      chartWeighted (I := I) p (fun x ↦ A x * Φ (u x) + C x) y = F y := by
    have h := congrFun (chartWeighted_add (I := I) p (A * (Φ ∘ u)) C) y
    rw [chartWeighted_mul] at h
    simpa only [Pi.add_def, Pi.mul_def, Function.comp_def, F] using h
  have hRHS_cont : Continuous fun x ↦ A x * Φ (u x) + C x :=
    (hA.continuous.mul (hΦ.continuous.comp hu_cont)).add hC.continuous
  have hF_L2 : MemLp F 2 (volume.restrict (Ω : Set _)) :=
    (d.memLp_chartWeighted (hRHS_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).ae_eq (Filter.Eventually.of_forall hF_eq)
  have hu_test : ∀ φ : 𝓓(Ω, ℝ),
      PDE.energyFormH1 (chartMatrix (I := I) p) 0 0 (T w)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ y in (Ω : Set _), F y * φ y := fun φ ↦ by
    obtain ⟨Φt, hD, hI⟩ := d.exists_contMDiff_testFunction φ
    refine (hD w).symm.trans ((hw Φt).trans ((hI fun x ↦ A x * Φ (u x) + C x).trans ?_))
    simp_rw [hF_eq]
  -- The equation extends from test functions to `H¹₀(Ω)`, as the Euclidean bootstrap requires.
  have hu_H10 := PDE.forall_energyFormH1_restrictL_eq_setIntegral
    (le_rfl : Ω ≤ Ω) d.memLp_energyIntegrand hu_test hF_L2
  have h_id : W1p.restrictL (le_rfl : Ω ≤ Ω) (T w) = T w :=
    W1p.ext_value (Lp.ext (W1p.value_restrictL_ae le_rfl (T w)))
  rw [h_id] at hu_H10
  have hTv_u : W1p.value (T w) =ᵐ[volume.restrict (Ω : Set _)]
      fun y ↦ u (chartInvMap (I := I) p y) :=
    (d.value_ae_eq w).trans ((ae_eq_restrict_chartSet_iff p d.mapsTo_target).1
      (ae_restrict_of_ae hwu))
  exact hell.contDiffOn_of_energyFormH1_eq (by simpa using hE)
    (contDiffOn_chartMatrix p d.mapsTo_target) hA₀ hC₀ hΦ
    (hu_cont.continuousOn.comp hψ.continuousOn (mapsTo_univ _ _)) hTv_u hu_H10

/-- Shared semilinear smooth bootstrap returning the {name}`ContMDiff` proof together with
$`w = \operatorname{ofSmooth}(\langle u, hu \rangle)` and the pointwise equation. -/
private theorem contMDiff_and_eq_ofSmooth_of_dirichletForm_eq_semilinear (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M} {u : M → ℝ}
    (hu_cont : Continuous u) (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (A x * Φ (u x) + C x) * φ x ∂riemannianVolume I M) :
    ∃ hu : ContMDiff I 𝓘(ℝ) ∞ u,
      w = ofSmooth ⟨u, hu⟩ ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  -- Near `p`, `u` agrees with its smooth reading in the coordinates of a chart at `p`.
  have hu_smooth : ContMDiff I 𝓘(ℝ) ∞ u := fun p ↦ by
    obtain ⟨Ω, T, d⟩ := exists_isChartPDEData (I := I) p
    have hcoord := d.contDiffOn_comp_chartInvMap_of_dirichletForm_eq hE hA hC hΦ hu_cont hwu hw
    refine ((contMDiffOn_comp_euclideanEquivL_extChartAt p hcoord).congr fun x hx ↦ ?_).contMDiffAt
      ((isOpen_chartSet p Ω).mem_nhds (mem_chartSet_self p d.mem_domain))
    rw [chartInvMap_euclideanEquivL_extChartAt (chartSet_subset_source p Ω hx)]
  have hcl := eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq (u := ⟨u, hu_smooth⟩)
    ((hA.continuous.mul (hΦ.continuous.comp hu_cont)).add hC.continuous) hwu hw
  exact ⟨hu_smooth, hcl.1, hcl.2⟩

/-- *Semilinear smooth bootstrap on $`H^1(M)`.* Let {lean}`M` be a closed smooth Riemannian manifold
of dimension at most three, let {lean}`A` and {lean}`C` be smooth on {lean}`M`, and let
$`\Phi : \mathbb{R} \to \mathbb{R}` be smooth. If $`w \in H^1(M)` agrees almost everywhere with a
continuous function $`u : M \to \mathbb{R}` and solves
$`D(w, \varphi) = \int (A \Phi(u) + C) \varphi \, dV` against every smooth function $`\varphi`, then
{lean}`u` is smooth on {lean}`M` and
$`-\operatorname{laplaceBeltrami}(I, u, x) = A(x) \cdot \Phi(u(x)) + C(x)` holds everywhere on
{lean}`M`. -/
theorem contMDiff_of_dirichletForm_eq_semilinear (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M} {u : M → ℝ}
    (hu_cont : Continuous u) (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (A x * Φ (u x) + C x) * φ x ∂riemannianVolume I M) :
    ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x :=
  let ⟨hu, _, hΔ⟩ :=
    contMDiff_and_eq_ofSmooth_of_dirichletForm_eq_semilinear hE hA hC hΦ hu_cont hwu hw
  ⟨hu, hΔ⟩

/-- *Semilinear weak solutions in dimension $`< 4` are smooth.* Let {lean}`M` be a closed smooth
Riemannian manifold of dimension $`< 4`, let $`A, C : M \to \mathbb{R}` and
$`\Phi : \mathbb{R} \to \mathbb{R}` be smooth, and let $`w \in H^1(M)` satisfy
$`D(w, \psi) = \int (A \Phi(w) + C) \psi \, dV` for every smooth function $`\psi`, with
$`A \Phi(w) + C \in L^2(M)`. Then {lean}`w` is a smooth function $`u` solving
$`-\operatorname{laplaceBeltrami}(I, u, x) = A(x) \cdot \Phi(u(x)) + C(x)` everywhere on {lean}`M`.
-/
theorem exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear
    (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M}
    (hf : MemLp (fun x ↦ A x * Φ (toLp w x) + C x) 2 (riemannianVolume I M))
    (hw : ∀ ψ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth ψ) =
        ∫ x, (A x * Φ (toLp w x) + C x) * ψ x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      w = ofSmooth u ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x := by
  have hE2 : (finrank ℝ E : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    exact_mod_cast (by omega : finrank ℝ E < 2 * 2)
  obtain ⟨u, hu_cont, hwu⟩ :=
    exists_continuous_ae_eq_of_dirichletForm_eq (r := 2) le_rfl hE2 hf hw
  have hw' : ∀ ψ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth ψ) =
        ∫ x, (A x * Φ (u x) + C x) * ψ x ∂riemannianVolume I M := fun ψ ↦ by
    rw [hw ψ]
    refine integral_congr_ae ?_
    filter_upwards [hwu] with x hx
    rw [hx]
  obtain ⟨hu_sm, hwu', hΔ⟩ :=
    contMDiff_and_eq_ofSmooth_of_dirichletForm_eq_semilinear hE hA hC hΦ hu_cont hwu hw'
  exact ⟨⟨u, hu_sm⟩, hwu', hΔ⟩

end Semilinear

end SobolevH1

end TauCeti.Manifold
