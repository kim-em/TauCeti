/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Regularity
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenform decomposition of the Witten Laplacian

Let $`M` be a compact oriented Riemannian manifold without boundary, modelled on $`\mathbb{R}^n`,
with a smooth metric, of dimension $`m = k + l`, let $`f` be a smooth function on $`M` and $`t` a
real parameter, and let $`\Delta_t` be the self-adjoint Witten Laplacian on the space
$`L^2\Omega^k(M)` of square-integrable $`k`-forms ({name}`TauCeti.L2Form.wittenLaplacian`). This
file proves that $`L^2\Omega^k(M)` has a Hilbert basis of smooth eigenforms of $`\Delta_t`, whose
eigenvalues are nonnegative and have no finite accumulation point
({forward}`TauCeti.L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul`), in every degree $`k` and
for every $`f` and $`t`. This is the spectral decomposition in which Witten's analytic approach to
Morse theory counts the low-lying eigenvalues of $`\Delta_t` as $`t \to \infty`.

* *The eigenbasis.* $`\Delta_t` is self-adjoint
  ({name}`TauCeti.L2Form.isSelfAdjoint_wittenLaplacian`), $`-1` lies in its resolvent set, and the
  resolvent there is compact ({name}`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`). A
  self-adjoint operator whose resolvent is compact at a real point has a Hilbert basis of
  eigenvectors in its domain
  ({name}`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent`).
* *The eigenvalues.* They are nonnegative since $`\langle \Delta_t u, u \rangle \ge 0`
  ({name}`TauCeti.L2Form.inner_wittenLaplacian_self_nonneg`), and only finitely many basis vectors
  have eigenvalue at most any given bound, since the resolvent is compact
  ({name}`LinearPMap.HasCompactResolvent.finite_setOf_le`).
* *Smoothness.* An eigenform of $`\Delta_t` is the class of a smooth form $`\alpha` with
  $`\Delta_t \alpha = \mu \alpha`, by elliptic regularity
  ({name}`TauCeti.L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul`).
* *Spectral subspaces.* Hence the span of the $`L^2` eigenforms with eigenvalues in a set $`\Omega`
  consists of the $`L^2` classes of the span of the smooth eigenforms with eigenvalues in $`\Omega`
  ({forward}`TauCeti.L2Form.pointSpectralSubspace_wittenLaplacian_eq_map`), and the latter is
  finite-dimensional when $`\Omega` is bounded above
  ({forward}`TauCeti.finiteDimensional_pointSpectralSubspace_wittenLaplacian`).

The statement and its proof follow those of the eigenform decomposition of the Hodge Laplacian,
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Eigenbasis")}`TauCeti.L2Form.exists_hilbertBasis_hodgeLaplacian_eq_smul`
in {module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Eigenbasis`, with the
Witten Laplacian in place of the Hodge Laplacian.

## Main results

* {forward}`TauCeti.L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul`: the eigenform
  decomposition, a Hilbert basis of $`L^2\Omega^k(M)` of smooth eigenforms of $`\Delta_t` with
  nonnegative eigenvalues, finitely many of them below any bound.
* {forward}`TauCeti.L2Form.finiteDimensional_pointSpectralSubspace_wittenLaplacian_Iic`: the
  eigenforms with eigenvalue at most a given bound span a finite-dimensional space.
* {forward}`TauCeti.L2Form.pointSpectralSubspace_wittenLaplacian_eq_map`: the $`L^2` spectral
  subspaces of $`\Delta_t` are the classes of the smooth ones, since $`L^2` eigenforms are smooth;
  so they have the same dimension
  ({forward}`TauCeti.L2Form.finrank_pointSpectralSubspace_wittenLaplacian`).
* {forward}`TauCeti.finiteDimensional_pointSpectralSubspace_wittenLaplacian`: the smooth spectral
  subspaces of $`\Delta_t` below a level are finite-dimensional.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692,
  Section 2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340 (the Witten Laplacian on a
  closed manifold, a self-adjoint operator with compact resolvent).
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics IV: Analysis of Operators_,
  §XIII.14 (operators with compact resolvent).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenEigenbasis :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-- *The eigenform decomposition of the Witten Laplacian.* On a compact oriented Riemannian manifold
without boundary, the space $`L^2\Omega^k(M)` of square-integrable {lean}`k`-forms has a Hilbert
basis $`b` of eigenforms of the Witten Laplacian, $`\Delta_t(b(i)) = \lambda(i) \cdot b(i)`, such
that

* every eigenvalue $`\lambda(i)` is nonnegative;
* for every $`C`, only finitely many $`i` have $`\lambda(i) \le C`;
* every $`b(i)` is the class of a smooth form $`\alpha` with
  $`\Delta_t \alpha = \lambda(i) \cdot \alpha`.

The basis is indexed by a set of $`L^2` forms, as in {name}`exists_hilbertBasis`. This is the Witten
analogue of
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Eigenbasis")}`TauCeti.L2Form.exists_hilbertBasis_hodgeLaplacian_eq_smul`,
with the same proof. -/
theorem exists_hilbertBasis_wittenLaplacian_eq_smul [CompactSpace M] (hkl : k + l = m) :
    ∃ (s : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M k))
      (b : HilbertBasis s ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M k)) (lam : s → ℝ),
      ⇑b = ((↑) : s → L2Form 𝓘(ℝ, CoordinateSpace n) M k) ∧
      (∀ i, ∃ hi : b i ∈ (wittenLaplacian o f t hkl).domain,
        wittenLaplacian o f t hkl ⟨b i, hi⟩ = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ C : ℝ, {i | lam i ≤ C}.Finite) ∧
      ∀ i, ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        toL2Form 𝓘(ℝ, CoordinateSpace n) M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α) =
            b i ∧ TauCeti.wittenLaplacian o f t hkl α = lam i • α := by
  have hz := neg_one_mem_continuousResolventSet_wittenLaplacian o f t hkl
  have hc := hasCompactResolvent_wittenLaplacian o f t hkl
  obtain ⟨s, b, lam, hb, hev⟩ := (isSelfAdjoint_wittenLaplacian o f t hkl)
    |>.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent hz (by simp)
      (hc.isCompactOperator_resolvent hz)
  have hev' (i : s) : ∃ hi : b i ∈ (wittenLaplacian o f t hkl).domain,
      wittenLaplacian o f t hkl ⟨b i, hi⟩ = lam i • b i := by
    simpa using hev i
  -- The eigenvalues are nonnegative: `λ i = ⟪Δ_t (b i), b i⟫ ≥ 0`, as `‖b i‖ = 1`.
  have hlam (i : s) : 0 ≤ lam i := by
    obtain ⟨hi, h⟩ := hev' i
    simpa [h, real_inner_smul_left, b.orthonormal.1 i] using
      inner_wittenLaplacian_self_nonneg o f t hkl ⟨b i, hi⟩
  refine ⟨s, b, lam, hb, hev', hlam, hc.finite_setOf_le b hev hlam, fun i ↦ ?_⟩
  obtain ⟨hi, h⟩ := hev' i
  exact exists_toL2Form_eq_of_wittenLaplacian_eq_smul o f t hkl h

/-- On a closed manifold, the eigenforms of the Witten Laplacian with eigenvalue at most {lean}`c`
span a finite-dimensional space, so the orthogonal projection onto it exists. -/
instance finiteDimensional_pointSpectralSubspace_wittenLaplacian_Iic [CompactSpace M]
    (hkl : k + l = m) (c : ℝ) :
    FiniteDimensional ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Set.Iic c)) := by
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  rw [(isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.pointSpectralSubspace_eq_span_image_of_hilbertBasis b hb (hfin c)]
  exact FiniteDimensional.span_of_finite ℝ ((hfin c).image b)

/-- *The spectral subspaces of the Witten Laplacian on $`L^2` forms are smooth.* On a compact
oriented Riemannian manifold without boundary, the span of the eigenforms of the self-adjoint Witten
Laplacian on $`L^2\Omega^k(M)` with eigenvalues in {lean}`Ω` consists of the $`L^2` classes of the
sums of smooth eigenforms of $`\Delta_t` with eigenvalues in {lean}`Ω`. -/
theorem pointSpectralSubspace_wittenLaplacian_eq_map [CompactSpace M] (hkl : k + l = m)
    (Ω : Set ℝ) :
    (wittenLaplacian o f t hkl).pointSpectralSubspace Ω =
      (Module.End.pointSpectralSubspace (TauCeti.wittenLaplacian o f t hkl) Ω).map
        (toL2Form _ M k ∘ₗ (ofCompactSpace _ M k).toLinearMap) := by
  refine le_antisymm (LinearPMap.pointSpectralSubspace_le_iff.2 fun μ hμ u hu ↦ ?_) ?_
  · -- An `L²` eigenform is the class of a smooth eigenform.
    have hud := LinearPMap.mem_domain_of_mem_graph hu
    obtain ⟨α, hα, hΔα⟩ := exists_toL2Form_eq_of_wittenLaplacian_eq_smul o f t hkl
      (u := ⟨u, hud⟩) (μ := μ) (by simpa using ((LinearPMap.image_iff hud).2 hu).symm)
    exact ⟨α, Module.End.eigenspace_le_pointSpectralSubspace hμ (by simpa using hΔα), hα⟩
  rw [Submodule.map_le_iff_le_comap]
  refine Module.End.pointSpectralSubspace_le_iff.2 fun μ hμ α hα ↦ ?_
  -- The class of a smooth eigenform is an `L²` eigenform.
  have hΔα : TauCeti.wittenLaplacian o f t hkl α = μ • α := by
    simpa using Module.End.mem_eigenspace_iff.1 hα
  have heq : compactlySupportedForms.wittenLaplacian o f t hkl (ofCompactSpace _ M k α) =
      μ • ofCompactSpace _ M k α :=
    Subtype.ext (by simp [hΔα])
  have h := toL2Form_mem_graph_wittenLaplacian o f t hkl (ofCompactSpace _ M k α)
  rw [heq, map_smul] at h
  exact LinearPMap.mem_pointSpectralSubspace_of_mem_graph hμ (by simpa using h)

/-- On a compact oriented Riemannian manifold without boundary, the span of the eigenforms of the
Witten Laplacian on $`L^2\Omega^k(M)` with eigenvalues in {lean}`Ω` has the dimension of the span of
the smooth eigenforms of $`\Delta_t` with eigenvalues in {lean}`Ω`. -/
theorem finrank_pointSpectralSubspace_wittenLaplacian [CompactSpace M] (hkl : k + l = m)
    (Ω : Set ℝ) :
    Module.finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace Ω) =
      Module.finrank ℝ
        (Module.End.pointSpectralSubspace (TauCeti.wittenLaplacian o f t hkl) Ω) := by
  rw [pointSpectralSubspace_wittenLaplacian_eq_map]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ toL2Form_comp_ofCompactSpace_injective _)).symm

end L2Form

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- *The spectral subspaces of the Witten Laplacian below a level are finite-dimensional.* On a
compact oriented Riemannian manifold without boundary, the smooth eigenforms of $`\Delta_t` with
eigenvalues in a set {lean}`Ω` bounded above span a finite-dimensional space. -/
theorem finiteDimensional_pointSpectralSubspace_wittenLaplacian [CompactSpace M] (hkl : k + l = m)
    {Ω : Set ℝ} (hΩ : BddAbove Ω) :
    FiniteDimensional ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω) := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨C, hC⟩ := hΩ
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ :=
    L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hfinΩ : {i | lam i ∈ Ω}.Finite := (hfin C).subset fun i hi ↦ hC hi
  have hL2 : FiniteDimensional ℝ ((L2Form.wittenLaplacian o f t hkl).pointSpectralSubspace Ω) := by
    rw [(L2Form.isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
      |>.pointSpectralSubspace_eq_span_image_of_hilbertBasis b hb hfinΩ]
    exact FiniteDimensional.span_of_finite ℝ (hfinΩ.image b)
  rw [L2Form.pointSpectralSubspace_wittenLaplacian_eq_map] at hL2
  exact Module.Finite.equiv (Submodule.equivMapOfInjective _
    compactlySupportedForms.toL2Form_comp_ofCompactSpace_injective _).symm

end TauCeti
