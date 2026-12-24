/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.PurePoint
public import TauCeti.Dynamics.Ergodic.Eigenfunction
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.Eigenbasis
import TauCeti.Analysis.Fourier.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Measure-preserving maps with discrete spectrum

A measure-preserving map $`T` of $`(X, \mu)` acts on $`L^2(\mu; \mathbb{C})` by its Koopman isometry
$`f \mapsto f \circ T` ({name}`MeasureTheory.Lp.compMeasurePreservingₗᵢ`). The map has _discrete
spectrum_ ({forward}`TauCeti.HasDiscreteSpectrum`) when the eigenfunctions of this isometry span a
dense subspace of $`L^2(\mu; \mathbb{C})`, that is, when the pure point subspace of the Koopman
isometry ({name}`LinearIsometry.purePointSubspace`) is the whole space. Equivalently, the spectral
measure of every $`f \in L^2(\mu; \mathbb{C})` is carried by a countable subset of the circle
({forward}`TauCeti.hasDiscreteSpectrum_iff_forall_exists_countable_spectralMeasure_compl_eq_zero`).
Discrete spectrum is the opposite extreme to weak mixing, for which the constants are the only
eigenfunctions.

The eigenvalues of an ergodic map are simple ({name}`Ergodic.finrank_eigenspace_eq_one`), so an
ergodic map with discrete spectrum has a Hilbert basis of eigenfunctions indexed by its eigenvalues.
This gives the spectral form of the *Halmos–von Neumann theorem*
({forward}`TauCeti.koopman_linearIsometryEquiv_iff_eigenvalues_eq`): two ergodic maps with discrete
spectrum have unitarily equivalent Koopman isometries exactly when they have the same eigenvalues.
Neither map needs to be invertible, nor the measures finite.

Rotations of the circle are the basic examples. For the rotation $`x \mapsto x + a` of
$`\operatorname{AddCircle}(q)` with its Haar probability measure, the Fourier mode
$`e_n = \operatorname{fourierLp}(2, n)` is an eigenfunction with eigenvalue $`e_n(a)`
({name}`AddCircle.compMeasurePreserving_add_right_fourierLp`), and the Fourier modes span a dense
subspace of $`L^2`, so every rotation has discrete spectrum
({forward}`AddCircle.hasDiscreteSpectrum_add_right`). Since eigenfunctions for distinct eigenvalues
are orthogonal, its eigenvalues are exactly the values $`e_n(a)` of the characters at the rotation
({forward}`AddCircle.hasEigenvalue_compMeasurePreservingₗᵢ_add_right_iff`).

## References

* P. Walters, _An Introduction to Ergodic Theory_, Graduate Texts in Mathematics 79, Springer,
  1982, §3.3.
* P. R. Halmos and J. von Neumann, _Operator methods in classical mechanics. II_, Ann. of Math.
  (2) *43* (1942), 332–350.
* O. Sarig, _Lecture notes on ergodic theory_ (2023), §3.2.
-/

public section

open MeasureTheory Module.End Set
open scoped InnerProductSpace

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- A map {lean}`T` preserving {lean}`μ` has *discrete spectrum* when the eigenfunctions of its
Koopman isometry $`f \mapsto f \circ T` of $`L^2(\mu; \mathbb{C})` span a dense subspace: the pure
point subspace of the Koopman isometry is the whole space. -/
structure HasDiscreteSpectrum (T : X → X) (μ : Measure X) : Prop
    extends MeasurePreserving T μ μ where
  /-- The closed span of the eigenfunctions of the Koopman isometry is $`L^2(\mu; \mathbb{C})`. -/
  purePointSubspace_eq_top :
    (Lp.compMeasurePreservingₗᵢ ℂ T toMeasurePreserving :
      Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ).purePointSubspace = ⊤

/-- A measure-preserving map has discrete spectrum exactly when the eigenfunctions of its Koopman
isometry span a dense subspace of $`L^2(\mu; \mathbb{C})`. -/
theorem hasDiscreteSpectrum_iff_dense (hT : MeasurePreserving T μ μ) :
    HasDiscreteSpectrum T μ ↔
      Dense ((⨆ c : ℂ, eigenspace
        (Lp.compMeasurePreservingₗᵢ ℂ T hT : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ).toLinearMap c :
          Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) :=
  ⟨fun h ↦ (LinearIsometry.purePointSubspace_eq_top_iff _).1 h.purePointSubspace_eq_top,
    fun h ↦ ⟨hT, (LinearIsometry.purePointSubspace_eq_top_iff _).2 h⟩⟩

/-- *Discrete spectrum and spectral measures.* A measure-preserving map has discrete spectrum
exactly when the spectral measure of every $`f \in L^2(\mu; \mathbb{C})` for its Koopman isometry is
carried by a countable subset of the circle. -/
theorem hasDiscreteSpectrum_iff_forall_exists_countable_spectralMeasure_compl_eq_zero
    (hT : MeasurePreserving T μ μ) :
    HasDiscreteSpectrum T μ ↔ ∀ f : Lp ℂ 2 μ, ∃ S : Set Circle, S.Countable ∧
      (Lp.compMeasurePreservingₗᵢ ℂ T hT : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ).spectralMeasure f Sᶜ = 0 := by
  simp_rw [← LinearIsometry.mem_purePointSubspace_iff, ← Submodule.eq_top_iff']
  exact ⟨fun h ↦ h.purePointSubspace_eq_top, fun h ↦ ⟨hT, h⟩⟩

/-- *The Halmos–von Neumann theorem, spectral form.* Two ergodic measure-preserving maps with
discrete spectrum have unitarily equivalent Koopman isometries on $`L^2(\cdot; \mathbb{C})`, through
a linear isometric equivalence intertwining them, exactly when their Koopman isometries have the
same eigenvalues. -/
theorem koopman_linearIsometryEquiv_iff_eigenvalues_eq {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {S : Y → Y} (hTe : Ergodic T μ) (hSe : Ergodic S ν)
    (hTd : HasDiscreteSpectrum T μ) (hSd : HasDiscreteSpectrum S ν) :
    (∃ V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν, ∀ f,
        V (Lp.compMeasurePreservingₗᵢ ℂ T hTe.toMeasurePreserving f) =
          Lp.compMeasurePreservingₗᵢ ℂ S hSe.toMeasurePreserving (V f)) ↔
      {c : ℂ | HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T
          hTe.toMeasurePreserving).toLinearMap c} =
        {c : ℂ | HasEigenvalue (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ S
          hSe.toMeasurePreserving).toLinearMap c} :=
  LinearIsometry.exists_linearIsometryEquiv_iff_eigenvalues_eq _ _ hTd.purePointSubspace_eq_top
    hSd.purePointSubspace_eq_top (fun _ ↦ hTe.finrank_eigenspace_eq_one)
    (fun _ ↦ hSe.finrank_eigenspace_eq_one)

end TauCeti

namespace AddCircle

variable {q : ℝ} [Fact (0 < q)]

/-- The Fourier mode $`e_n` lies in the eigenspace of the Koopman isometry of the rotation
$`x \mapsto x + a` for the eigenvalue $`e_n(a)`. -/
theorem fourierLp_mem_eigenspace_compMeasurePreservingₗᵢ_add_right (a : AddCircle q) (n : ℤ) :
    fourierLp 2 n ∈ eigenspace (Lp.compMeasurePreservingₗᵢ ℂ (· + a)
      (measurePreserving_add_right haarAddCircle a) :
        Lp ℂ 2 haarAddCircle →ₗᵢ[ℂ] Lp ℂ 2 (haarAddCircle (T := q))).toLinearMap (fourier n a) :=
  mem_eigenspace_iff.2 (compMeasurePreserving_add_right_fourierLp a n)

/-- *Rotations of the circle have discrete spectrum*: the Fourier modes are eigenfunctions of
the rotation $`x \mapsto x + a`, and they span a dense subspace of $`L^2`. -/
theorem hasDiscreteSpectrum_add_right (a : AddCircle q) :
    TauCeti.HasDiscreteSpectrum (· + a) (haarAddCircle (T := q)) := by
  refine ⟨measurePreserving_add_right haarAddCircle a, top_le_iff.1 ?_⟩
  rw [← span_fourierLp_closure_eq_top (p := 2) ENNReal.ofNat_ne_top]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 <| range_subset_iff.2
    fun n ↦ ?_) (LinearIsometry.isClosed_purePointSubspace _)
  exact LinearIsometry.eigenspace_le_purePointSubspace _ (fourier n a)
    (fourierLp_mem_eigenspace_compMeasurePreservingₗᵢ_add_right a n)

/-- *The eigenvalues of a rotation of the circle* are the values of the characters at the rotation:
{lean}`c` is an eigenvalue of the Koopman isometry of $`x \mapsto x + a` exactly when $`c = e_n(a)`
for some $`n : \mathbb{Z}`. -/
theorem hasEigenvalue_compMeasurePreservingₗᵢ_add_right_iff (a : AddCircle q) {c : ℂ} :
    HasEigenvalue (Lp.compMeasurePreservingₗᵢ ℂ (· + a)
      (measurePreserving_add_right haarAddCircle a) :
        Lp ℂ 2 haarAddCircle →ₗᵢ[ℂ] Lp ℂ 2 (haarAddCircle (T := q))).toLinearMap c ↔
      ∃ n : ℤ, (fourier n a : ℂ) = c := by
  set U : Lp ℂ 2 haarAddCircle →ₗᵢ[ℂ] Lp ℂ 2 (haarAddCircle (T := q)) :=
    Lp.compMeasurePreservingₗᵢ ℂ (· + a) (measurePreserving_add_right haarAddCircle a)
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
    obtain ⟨hf, hf0⟩ := hasEigenvector_iff.1 hf
    by_contra! hne
    -- `f` is orthogonal to every Fourier mode, which span a dense subspace, so `f = 0`.
    have hle : Submodule.span ℂ (range (fourierLp (T := q) 2)) ≤ (ℂ ∙ f)ᗮ :=
      Submodule.span_le.2 <| range_subset_iff.2 fun n ↦
        Submodule.mem_orthogonal_singleton_iff_inner_left.2 <|
          U.orthogonalFamily_eigenspaces (hne n)
            ⟨_, fourierLp_mem_eigenspace_compMeasurePreservingₗᵢ_add_right a n⟩ ⟨f, hf⟩
    have hf' : f ∈ (ℂ ∙ f)ᗮ := by
      refine Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _) ?_
      rw [span_fourierLp_closure_eq_top ENNReal.ofNat_ne_top]
      trivial
    exact hf0 (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hf'))
  · rintro ⟨n, rfl⟩
    exact hasEigenvalue_of_hasEigenvector
      ⟨fourierLp_mem_eigenspace_compMeasurePreservingₗᵢ_add_right a n,
        (orthonormal_fourier (T := q)).ne_zero n⟩

end AddCircle
