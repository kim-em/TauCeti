/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.MicrolocalEllipticRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Wave front sets of distributional sections under pseudodifferential operators

Let $`M` be a σ-compact manifold modelled on $`\mathbb{R}^n`, $`n \ne 0`, let $`E`, $`F` be smooth
complex vector bundles over $`M` with finite-dimensional model fibres, and let
$`P : \Gamma(E) \to \Gamma(F)` be a classical pseudodifferential operator of order $`m`. It acts on
the distributional sections of $`E` ({name}`TauCeti.BundleDistribution`) through its density
transpose, $`u \mapsto u \circ P^t` ({name}`ContinuousLinearMap.extendBundleDistributionCLM`). This
file proves the microlocal properties of this action (Hörmander III, §18.1), for every
distributional section $`u` of $`E` and real $`s`:

* *microlocality*: $`\operatorname{WF}(P u) \subseteq \operatorname{WF}(u)`, in the namespace
  {name}`TauCeti.BundleTest`
  ({forward (full := TauCeti.BundleTest.waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset)}`waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset`),
  and, on the $`H^s` scale, $`\operatorname{WF}_{s - m}(P u) \subseteq \operatorname{WF}_s(u)`
  ({forward (full := TauCeti.BundleTest.sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset)}`sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset`);
  in particular $`P` does not enlarge singular supports;
* *microlocal elliptic regularity*:
  $`\operatorname{WF}(u) \subseteq \operatorname{WF}(P u) \cup \operatorname{Char}(P) \cup -\operatorname{Char}(P)`
  ({forward (full := TauCeti.BundleTest.waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union)}`waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union`),
  and
  $`\operatorname{WF}_{s + m}(u) \subseteq \operatorname{WF}_s(P u) \cup \operatorname{Char}(P) \cup -\operatorname{Char}(P)`,
  where $`\operatorname{Char}(P)` is the characteristic set
  {name}`TauCeti.sectionClassicalCharacteristicSet` and $`-\operatorname{Char}(P)` consists of the
  covectors $`\xi` with $`-\xi \in \operatorname{Char}(P)`;
* for elliptic $`P`, whose characteristic set is empty:
  $`\operatorname{WF}(P u) = \operatorname{WF}(u)` and
  $`\operatorname{WF}_{s - m}(P u) = \operatorname{WF}_s(u)`
  ({forward}`TauCeti.IsSectionClassicalElliptic.waveFrontSet_extendBundleDistributionCLM`,
  {forward}`TauCeti.IsSectionClassicalElliptic.sobolevWaveFrontSet_extendBundleDistributionCLM`),
  and the same for singular supports;
* *detection by elliptic test operators*: $`\xi \notin \operatorname{WF}(u)` exactly when some
  classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(E)` of order $`0`, characteristic
  neither at $`\xi` nor at $`-\xi`, gives $`P u` an empty wave front set
  ({forward}`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM`), and,
  for every real $`m`, $`\xi \notin \operatorname{WF}_s(u)` exactly when some such $`P` of order
  $`m` gives $`P u` an empty $`H^{s - m}` wave front set
  ({forward}`TauCeti.BundleTest.notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM`).
  This identifies the Fourier-decay definition of the wave front set of a distributional section
  with the definition by elliptic test operators.

The corresponding statements for the transpose action $`T \mapsto T \circ P` on functionals on the
bundle tests of $`F` are
{name}`TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset`,
{name}`TauCeti.BundleTest.sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset` and
{name}`TauCeti.BundleTest.waveFrontSet_subset_waveFrontSet_sectionPseudodifferentialDualCLM_union`.
They transfer to distributional sections because $`P u` is the transpose by an operator
$`Q : \Gamma(F) \to \Gamma(E)` of order $`m` applied to $`u` read through smooth isomorphisms of
$`E` and $`F` with their dual-density bundles
({name}`TauCeti.BundleTest.exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`).
Here $`Q` is a formal adjoint of $`P`, so its principal symbol is bijective exactly where that of
$`P` is, and $`\operatorname{Char}(Q) = \operatorname{Char}(P)`. Smooth bundle isomorphisms change
neither wave front sets nor $`H^s` wave front sets
({name}`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap`,
{name}`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap`).

The detection by test operators runs the other way. The transpose-side characterization
{name}`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM` provides
a test operator $`Q` for the functional corresponding to $`u`, and $`Q` is a formal adjoint of the
operator $`P` sought: once fibre metrics are fixed, every transpose by $`Q` is the action of its
formal adjoint on distributional sections, read through the same isomorphisms
({name (full := TauCeti.BundleTest.exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq)}`exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq`
in {name}`TauCeti.BundleTest`).

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles, their action on
  distributional sections, and the wave front set of $`P u`).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §8.2 (wave front sets of distributional sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

omit [NeZero n] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- Smooth isomorphisms {lean}`ϕ` and {lean}`ψ` of {lean}`E` and {lean}`F` with their dual-density
bundles change no wave front set: reading distributional sections of {lean}`E` through {lean}`ϕ`
preserves wave front sets and $`H^s` wave front sets, and whenever the action of
$`P : \Gamma(E) \to \Gamma(F)` is a transpose by $`Q` read through {lean}`ϕ` and {lean}`ψ`, it has
the same wave front sets as that transpose. -/
private theorem waveFrontSet_localOperatorDualCLM_dualDensity
    {ϕ : ∀ x, E x ≃L[ℝ] (E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    (hϕ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] ℝ)) ∞ fun p : TotalSpace V E ↦
        TotalSpace.mk' (V →L[ℝ] ℝ)
          (E := fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
          (ϕ p.proj p.snd))
    {ψ : ∀ x, F x ≃L[ℝ] (F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    (hψ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W →L[ℝ] ℝ)) ∞ fun p : TotalSpace W F ↦
        TotalSpace.mk' (W →L[ℝ] ℝ)
          (E := fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) p.proj
          (ψ p.proj p.snd)) :
    let e := localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ϕ x).toLinearMap) hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
    (∀ u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E,
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) = waveFrontSet 𝓘(ℝ, CoordinateSpace n) u) ∧
    (∀ s (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E),
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u) ∧
    ∀ {m : ℝ}
      (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
      (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
      (∀ u, (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u =
        localOperatorDualCLM (ContMDiffSection.mapLinearMap (fun x ↦ (ψ x).symm.toLinearMap)
            (contMDiff_bundle_symm ψ hψ))
          (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _)
          (sectionPseudodifferentialDualCLM Q hQ (e u))) →
      (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
      ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  have hϕ' := contMDiff_bundle_symm ϕ hϕ
  have hψ' := contMDiff_bundle_symm ψ hψ
  refine ⟨fun u ↦ waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) u,
    fun s u ↦ sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hϕ'
      (fun x v ↦ (ϕ x).apply_symm_apply v) s u,
    fun P hP Q hQ hPu ↦ ⟨fun u ↦ ?_, fun s u ↦ ?_⟩⟩
  · rw [hPu]
    exact waveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) _
  · rw [hPu]
    exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap hψ' hψ
      (fun x v ↦ (ψ x).symm_apply_apply v) s _

/-- For wave front sets and $`H^s` wave front sets, the action of {lean}`P` on distributional
sections of {lean}`E` behaves like the transpose by an operator $`Q : \Gamma(F) \to \Gamma(E)` of
the same order and with the same characteristic set, on functionals on the tests of {lean}`E`
corresponding to the distributional sections. -/
private theorem exists_waveFrontSet_extendBundleDistributionCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∃ hQ : Q ∈ sectionClassicalPseudodifferentialOperators m,
      sectionClassicalCharacteristicSet m Q = sectionClassicalCharacteristicSet m P ∧
      ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
          (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) u) ∧
        (∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u) ∧
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
        ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  obtain ⟨Q, hQ, hσ, ϕ, hϕ, ψ, hψ, hPu⟩ :=
    exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq hP
  obtain ⟨he, he', hPQ⟩ := waveFrontSet_localOperatorDualCLM_dualDensity hϕ hψ
  exact ⟨Q, hQ, by ext; simp [hσ], _, he, he', hPQ P hP Q hQ hPu⟩

/-! ### Microlocality -/

/-- *Pseudodifferential operators do not enlarge wave front sets* (Hörmander III, §18.1). The wave
front set of the image $`P u` of a distributional section {lean}`u` of {lean}`E` under a classical
pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` lies in the wave front set of {lean}`u`.
-/
theorem waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) u := by
  obtain ⟨Q, hQ, -, e, he, -, hPe, -⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he]
  exact waveFrontSet_sectionPseudodifferentialDualCLM_subset hQ (e u)

/-- *The order shift of the $`H^s` wave front set on distributional sections* (Hörmander III,
§18.1). For a classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order
{lean}`m` and a distributional section {lean}`u` of {lean}`E`,
$`\operatorname{WF}_{s - m}(P u) \subseteq \operatorname{WF}_s(u)`. -/
theorem sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u := by
  obtain ⟨Q, hQ, -, e, -, he, -, hPe⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he]
  exact sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset hQ s (e u)

/-- *Pseudolocality on distributional sections.* The singular support of the image $`P u` of a
distributional section {lean}`u` of {lean}`E` under a classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` lies in the singular support of {lean}`u`. -/
theorem singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    singularSupport 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      singularSupport 𝓘(ℝ, CoordinateSpace n) u := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    hP u)

/-- *The order shift of the $`H^s` singular support on distributional sections.* For a classical
pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`, the image $`P u` of a
distributional section {lean}`u` of {lean}`E` is $`H^{s - m}` near every point near which {lean}`u`
is $`H^s`: $`\operatorname{singsupp}_{s - m}(P u) \subseteq \operatorname{singsupp}_s(u)`. -/
theorem sobolevSingularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ⊆
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s u := by
  rw [← proj_image_sobolevWaveFrontSet, ← proj_image_sobolevWaveFrontSet]
  exact image_mono
    (sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hP s u)

/-! ### Microlocal elliptic regularity -/

/-- *Microlocal elliptic regularity on distributional sections* (Hörmander III, §18.1). For a
classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` and a distributional section
{lean}`u` of {lean}`E`,
$`\operatorname{WF}(u) \subseteq \operatorname{WF}(P u) \cup \operatorname{Char}(P) \cup -\operatorname{Char}(P)`,
where $`-\operatorname{Char}(P)` consists of the covectors $`\xi` with
$`-\xi \in \operatorname{Char}(P)`. -/
theorem waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) u ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∪
        sectionClassicalCharacteristicSet m P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  obtain ⟨Q, hQ, hC, e, he, -, hPe, -⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he, ← hC]
  exact waveFrontSet_subset_waveFrontSet_sectionPseudodifferentialDualCLM_union hQ (e u)

/-- *Microlocal Sobolev elliptic regularity on distributional sections* (Hörmander III, §18.1). For
a classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`, a
distributional section {lean}`u` of {lean}`E` and every real {lean}`s`,
$`\operatorname{WF}_{s + m}(u) \subseteq \operatorname{WF}_s(P u) \cup \operatorname{Char}(P) \cup -\operatorname{Char}(P)`,
where $`-\operatorname{Char}(P)` consists of the covectors $`\xi` with
$`-\xi \in \operatorname{Char}(P)`. No a priori regularity of {lean}`u` is assumed. -/
theorem sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) u ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) ∪
        sectionClassicalCharacteristicSet m P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  obtain ⟨Q, hQ, hC, e, -, he, -, hPe⟩ := exists_waveFrontSet_extendBundleDistributionCLM_eq hP
  rw [hPe, ← he, ← hC]
  exact sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_union hQ s
    (e u)

/-! ### Elliptic test operators -/

/-- For wave front sets and $`H^s` wave front sets, every transpose by an operator
$`Q : \Gamma(F) \to \Gamma(E)`, applied to the functionals on the tests of {lean}`E` corresponding
to the distributional sections, behaves like the action on distributional sections of an operator
$`P : \Gamma(E) \to \Gamma(F)` of the same order and with the same characteristic set. The
correspondence $`e` is fixed before $`Q`. -/
private theorem exists_forall_exists_waveFrontSet_extendBundleDistributionCLM_eq :
    ∃ e : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →L[ℝ]
        (BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L_c[ℝ] ℝ),
      (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n) (e u) =
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) u) ∧
      (∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (e u) =
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u) ∧
      ∀ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        ∃ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        ∃ hP : P ∈ sectionClassicalPseudodifferentialOperators m,
        sectionClassicalCharacteristicSet m P = sectionClassicalCharacteristicSet m Q ∧
        (∀ u, waveFrontSet 𝓘(ℝ, CoordinateSpace n)
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ (e u))) ∧
        ∀ s u, sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
          sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
            (sectionPseudodifferentialDualCLM Q hQ (e u)) := by
  obtain ⟨ϕ, hϕ, ψ, hψ, hQP⟩ :=
    exists_forall_exists_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq (n := n)
      (M := M) (V := V) (E := E) (W := W) (F := F) (m := m)
  obtain ⟨he, he', hPQ⟩ := waveFrontSet_localOperatorDualCLM_dualDensity hϕ hψ
  refine ⟨_, he, he', fun Q hQ ↦ ?_⟩
  obtain ⟨P, hP, hσ, hPu⟩ := hQP Q hQ
  exact ⟨P, hP, by ext; simp [hσ], hPQ P hP Q hQ hPu⟩

/-- *The wave front set of a distributional section by elliptic test operators* (Hörmander III,
§18.1). A covector {lean}`ξ` at {lean}`x` lies outside the wave front set of a distributional
section {lean}`u` of {lean}`E` exactly when some classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(E)` of order $`0`, characteristic neither at {lean}`ξ` nor at $`-\xi`,
makes $`P u` smooth, that is, gives $`P u` an empty wave front set. This identifies the
Fourier-decay definition of the wave front set of a distributional section with the definition by
elliptic test operators. -/
theorem notMem_waveFrontSet_iff_exists_extendBundleDistributionCLM
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) u ↔
      ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators 0),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 P ∧
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 P ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅ := by
  refine ⟨fun hu ↦ ?_, fun ⟨P, hP, hPξ, hPξ', hWF⟩ hu ↦ ?_⟩
  · -- A test operator `Q` of the functional `e u` corresponding to `u`, and the operator `P` whose
    -- action on distributional sections is the transpose by `Q`.
    obtain ⟨e, he, -, hQP⟩ :=
      exists_forall_exists_waveFrontSet_extendBundleDistributionCLM_eq (n := n) (M := M) (V := V)
        (E := E) (W := V) (F := E) (m := 0)
    obtain ⟨Q, hQ, hQξ, hQξ', hQWF⟩ :=
      notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM.1 ((he u).symm ▸ hu)
    obtain ⟨P, hP, hC, hPu, -⟩ := hQP Q hQ
    exact ⟨P, hP, hC ▸ hQξ, hC ▸ hQξ', (hPu u).trans hQWF⟩
  · -- Microlocal elliptic regularity for `P`.
    rcases waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union hP u hu with
      (h | h) | h
    · rw [hWF] at h
      exact Set.notMem_empty _ h
    · exact hPξ h
    · exact hPξ' h

/-- *The $`H^s` wave front set of a distributional section by elliptic test operators* (Hörmander
III, §18.1). For every real {lean}`m`, a covector {lean}`ξ` at {lean}`x` lies outside the $`H^s`
wave front set of a distributional section {lean}`u` of {lean}`E` exactly when some classical
pseudodifferential operator $`P : \Gamma(E) \to \Gamma(E)` of order {lean}`m`, characteristic
neither at {lean}`ξ` nor at $`-\xi`, makes $`P u` microlocally $`H^{s - m}` at every covector. This
identifies the Fourier-decay definition of the $`H^s` wave front set of a distributional section
with the definition by elliptic test operators of any fixed order; for $`m = s`, $`P u` is
microlocally $`L^2` at every covector. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_extendBundleDistributionCLM
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {s : ℝ} (m : ℝ) :
    TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u ↔
      ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P ∧
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m P ∧
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) = ∅ := by
  refine ⟨fun hu ↦ ?_, fun ⟨P, hP, hPξ, hPξ', hWF⟩ hu ↦ ?_⟩
  · -- A test operator `Q` of order `m` of the functional `e u` corresponding to `u`, and the
    -- operator `P` whose action on distributional sections is the transpose by `Q`.
    obtain ⟨e, -, he, hQP⟩ :=
      exists_forall_exists_waveFrontSet_extendBundleDistributionCLM_eq (n := n) (M := M) (V := V)
        (E := E) (W := V) (F := E) (m := m)
    obtain ⟨Q, hQ, hQξ, hQξ', hQWF⟩ :=
      (notMem_sobolevWaveFrontSet_iff_exists_sectionPseudodifferentialDualCLM m).1
        ((he s u).symm ▸ hu)
    obtain ⟨P, hP, hC, -, hPu⟩ := hQP Q hQ
    exact ⟨P, hP, hC ▸ hQξ, hC ▸ hQξ', (hPu (s - m) u).trans hQWF⟩
  · -- Microlocal Sobolev elliptic regularity for `P`, of order `m`.
    have h := sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union hP
      (s - m) u
    rw [sub_add_cancel, hWF] at h
    rcases h hu with (h | h) | h
    · exact Set.notMem_empty _ h
    · exact hPξ h
    · exact hPξ' h

end TauCeti.BundleTest

/-! ### Elliptic operators -/

namespace TauCeti.IsSectionClassicalElliptic

open BundleTest

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- *Elliptic operators preserve wave front sets of distributional sections.* On a σ-compact
manifold of positive dimension, the image $`P u` of a distributional section {lean}`u` of {lean}`E`
under an elliptic classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` has the wave
front set of {lean}`u`. -/
theorem waveFrontSet_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) u := by
  refine (waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hP
    u).antisymm ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hPe] using
    waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union
      hP u

/-- *Elliptic operators preserve singular supports of distributional sections.* On a σ-compact
manifold of positive dimension, the image $`P u` of a distributional section {lean}`u` of {lean}`E`
under an elliptic classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` has the
singular support of {lean}`u`. -/
theorem singularSupport_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    singularSupport 𝓘(ℝ, CoordinateSpace n)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      singularSupport 𝓘(ℝ, CoordinateSpace n) u := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    hPe.waveFrontSet_extendBundleDistributionCLM hP u]

/-- *Elliptic operators shift Sobolev wave front sets of distributional sections exactly.* On a
σ-compact manifold of positive dimension, for an elliptic classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` and a distributional section {lean}`u` of
{lean}`E`, $`\operatorname{WF}_{s - m}(P u) = \operatorname{WF}_s(u)`. -/
theorem sobolevWaveFrontSet_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s u := by
  refine (sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset hP s
    u).antisymm ?_
  simpa [sectionClassicalCharacteristicSet_eq_empty_iff.2 hPe] using
    sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union hP (s - m) u

/-- *Elliptic operators shift Sobolev singular supports of distributional sections exactly.* On a
σ-compact manifold of positive dimension, for an elliptic classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`, the image $`P u` of a distributional section
{lean}`u` of {lean}`E` is $`H^{s - m}` near a point exactly when {lean}`u` is $`H^s` there:
$`\operatorname{singsupp}_{s - m}(P u) = \operatorname{singsupp}_s(u)`.
-/
theorem sobolevSingularSupport_extendBundleDistributionCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM u) =
      sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s u := by
  rw [← proj_image_sobolevWaveFrontSet, ← proj_image_sobolevWaveFrontSet,
    hPe.sobolevWaveFrontSet_extendBundleDistributionCLM hP s u]

end TauCeti.IsSectionClassicalElliptic
