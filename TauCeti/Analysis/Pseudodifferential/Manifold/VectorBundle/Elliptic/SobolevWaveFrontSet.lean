/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.MicrolocalEllipticRegularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic operators between bundles shift Sobolev wave front sets exactly

Let $`M` be a σ-compact manifold modelled on $`\mathbb{R}^n`, for instance a compact one, let $`E`,
$`F` be smooth complex vector bundles over $`M` with finite-dimensional model fibres, and let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order $`m`
({name}`TauCeti.IsSectionClassicalElliptic`). Its transpose $`T \mapsto T \circ P`
({name}`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acts on the real functionals on the
bundle tests of $`F`, for instance on distributional sections of $`F`. Every such transpose loses at
most $`m` orders of microlocal Sobolev regularity
({name}`TauCeti.BundleTest.IsMicrolocallySobolevAt.sectionPseudodifferentialDualCLM`). This file
proves that an elliptic $`P` loses exactly $`m` orders, at every nonzero covector and for every real
$`s` (Hörmander III, §18.1; Taylor, Lecture I, §7):

* {forward}`TauCeti.IsSectionClassicalElliptic.isMicrolocallySobolevAt_of_sectionPseudodifferentialDualCLM`:
  *microlocal elliptic regularity*, if $`T \circ P` is microlocally $`H^{s - m}` at a nonzero
  covector $`\xi`, then $`T` is microlocally $`H^s` there;
* {forward}`TauCeti.IsSectionClassicalElliptic.sobolevWaveFrontSet_sectionPseudodifferentialDualCLM`:
  $`\operatorname{WF}_{s - m}(T \circ P) = \operatorname{WF}_s(T)`;
* {forward}`TauCeti.IsSectionClassicalElliptic.sobolevSingularSupport_sectionPseudodifferentialDualCLM`:
  $`\operatorname{singsupp}_{s - m}(T \circ P) = \operatorname{singsupp}_s(T)`.

No a priori regularity of $`T` is assumed.

## The argument

An elliptic operator has empty characteristic set
({name}`TauCeti.sectionClassicalCharacteristicSet_eq_empty_iff`), so microlocal elliptic regularity
is the case of microlocal Sobolev regularity off the characteristic set
({name}`TauCeti.BundleTest.IsMicrolocallySobolevAt.of_sectionPseudodifferentialDualCLM_of_notMem`)
in which no covector is excluded.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985, §18.1
  (parametrices of elliptic operators on manifolds and the wave front sets of their values).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §7 (microlocal
  regularity, $`\operatorname{WF}(u) \subseteq \operatorname{WF}(P u) \cup \operatorname{Char}(P)`).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

open BundleTest

namespace IsSectionClassicalElliptic

/-- *Microlocal elliptic regularity on the Sobolev scale between bundles.* On a σ-compact manifold,
let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`. If the transpose $`T \circ P` of a functional {lean}`T` on the bundle tests of {lean}`F`
is microlocally $`H^{s - m}` at a nonzero covector {lean}`ξ`, then {lean}`T` is microlocally $`H^s`
there. -/
theorem isMicrolocallySobolevAt_of_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {s : ℝ} {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySobolevAt (s - m) (sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallySobolevAt s T x ξ := by
  -- `P` is elliptic, so no covector is characteristic.
  have hC := sectionClassicalCharacteristicSet_eq_empty_iff.2 hPe
  simpa using IsMicrolocallySobolevAt.of_sectionPseudodifferentialDualCLM_of_notMem hP hξ
    (by simp [hC]) (by simp [hC]) h

/-- *Elliptic operators between bundles shift microlocal Sobolev regularity exactly.* On a σ-compact
manifold, for an elliptic classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of
order {lean}`m`, the transpose $`T \circ P` of a functional {lean}`T` on the bundle tests of
{lean}`F` is microlocally $`H^{s - m}` at a nonzero covector exactly when {lean}`T` is microlocally
$`H^s` there. -/
theorem isMicrolocallySobolevAt_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {s : ℝ} {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    IsMicrolocallySobolevAt (s - m) (sectionPseudodifferentialDualCLM P hP T) x ξ ↔
      IsMicrolocallySobolevAt s T x ξ :=
  ⟨hPe.isMicrolocallySobolevAt_of_sectionPseudodifferentialDualCLM hP hξ,
    fun h ↦ h.sectionPseudodifferentialDualCLM hP hξ⟩

/-- *Elliptic operators between bundles shift Sobolev wave front sets exactly.* On a σ-compact
manifold, for an elliptic classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of
order {lean}`m` and a functional {lean}`T` on the bundle tests of {lean}`F`,
$`\operatorname{WF}_{s - m}(T \circ P) = \operatorname{WF}_s(T)`. -/
theorem sobolevWaveFrontSet_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM P hP T) =
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff]
  exact and_congr_right fun hp ↦
    not_congr (hPe.isMicrolocallySobolevAt_sectionPseudodifferentialDualCLM_iff hP hp)

/-- *Elliptic operators between bundles shift Sobolev singular supports exactly.* On a σ-compact
manifold, for an elliptic classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of
order {lean}`m` and a functional {lean}`T` on the bundle tests of {lean}`F`, the transpose
$`T \circ P` is $`H^{s - m}` near a point exactly when {lean}`T` is $`H^s` there:
$`\operatorname{singsupp}_{s - m}(T \circ P) = \operatorname{singsupp}_s(T)`. -/
theorem sobolevSingularSupport_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM P hP T) =
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s T := by
  rw [← proj_image_sobolevWaveFrontSet, ← proj_image_sobolevWaveFrontSet,
    hPe.sobolevWaveFrontSet_sectionPseudodifferentialDualCLM hP s T]

end IsSectionClassicalElliptic

end TauCeti
