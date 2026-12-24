/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Analysis.InnerProductSpace.Euclidean.Kernel
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Submersion
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.LinearAlgebra.Dimension.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimally degenerate critical points

Kirwan calls a function $`f` on a manifold _minimally degenerate_ along a piece of its critical set
when that piece is the set where $`f` attains its minimum on a submanifold $`\Sigma`, whose tangent
space at each point of the piece is a maximal subspace on which the Hessian of $`f` is positive
semidefinite. This is the local condition behind Kirwan's Morse theory of the stratification by the
gradient flow of $`f`, and the norm square of a moment map satisfies it.

{forward}`TauCeti.IsMinimallyDegenerateAt`, applied to the model with corners $`I`, the function
$`f` and the point $`x_0`, states this near a critical point $`x_0`, with $`\Sigma` cut out as
$`\Psi^{-1} S` by a map $`\Psi` into a Euclidean space, smooth at $`x_0` with surjective
differential near $`x_0`, and a linear subspace $`S`:

* near $`x_0`, $`f \ge f x_0` on $`\Sigma`;
* near $`x_0`, the critical points of $`f` are exactly the points of $`\Sigma` where $`f = f x_0`;
* at every critical point $`y` near $`x_0`, the critical Hessian of $`f` is positive semidefinite on
  the tangent space $`K_y = (d\Psi_y)^{-1} S` of $`\Sigma`, and
  $`\dim K_y + \operatorname{ind}_y f = \dim M`, the largest dimension of such a subspace.

The condition is unchanged along a submersion $`\pi : N \to M`
({forward}`TauCeti.isMinimallyDegenerateAt_comp_iff`): $`f \circ \pi` is minimally degenerate at
$`n_0` exactly when $`f` is at $`\pi n_0`.

* *Pulling back* ({forward}`TauCeti.IsMinimallyDegenerateAt.comp`): $`\Psi \circ \pi` and $`S` serve
  for $`f \circ \pi`. The critical points of $`f \circ \pi` are the points over critical points of
  $`f`, its Hessian is the Hessian of $`f` read through the surjection $`d\pi`, so it has the same
  Morse index, and the preimage of $`K_y` under $`d\pi` gains the dimension of $`\ker d\pi`.
* *Pushing forward* ({forward}`TauCeti.IsMinimallyDegenerateAt.of_comp`): read $`f` through a local
  section $`s` of $`\pi` through $`n_0`, so that $`f = (f \circ \pi) \circ s` near $`\pi n_0`. At a
  critical point the Hessian of $`f \circ \pi` vanishes on $`\ker d\pi`, so $`\ker d\pi` lies in its
  radical, and a maximal positive semidefinite subspace contains the radical
  ({name (scope := "TauCeti.LinearAlgebra.QuadraticForm.Signature.Radical")}`QuadraticForm.radical_le_of_finrank_add_sigNeg_eq`).
  Hence $`K` contains $`\ker d\pi`, and $`ds^{-1} K` has the dimension of $`K` minus that of
  $`\ker d\pi`. The map $`\Psi \circ s` may fail to have surjective differential, since $`\Psi` may
  vary along the fibres of $`\pi`; following it by a surjection $`L` with kernel $`S` repairs this,
  and $`L \circ \Psi \circ s` cuts out $`s^{-1}(\Psi^{-1} S)` with the subspace $`0`.

## Main definitions

* {forward}`TauCeti.IsMinimallyDegenerateAt` (applied to $`I`, $`f` and $`x_0`): $`f` is minimally
  degenerate near its critical point $`x_0`.

## Main results

* {forward}`TauCeti.IsMinimallyDegenerateAt.comp`,
  {forward}`TauCeti.IsMinimallyDegenerateAt.of_comp` and
  {forward}`TauCeti.isMinimallyDegenerateAt_comp_iff`: minimal degeneracy along a submersion.
* {forward}`Diffeomorph.isMinimallyDegenerateAt_comp_iff`: minimal degeneracy is invariant under
  diffeomorphisms.

## References

* F. Kirwan, _Cohomology of Quotients in Symplectic and Algebraic Geometry_, Mathematical Notes
  31, Princeton University Press, 1984, §10 (minimally degenerate functions).
-/

public section

noncomputable section

open Filter Function Module Set Topology Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x₀ : M}

variable (I) in
/-- *Kirwan's minimal degeneracy near a critical point.* A real function {lean}`f` is minimally
degenerate at a critical point {lean}`x₀` when there are a map $`\Psi` into a Euclidean space,
smooth at {lean}`x₀` with surjective differential at every point near {lean}`x₀`, and a linear
subspace $`S`, such that, for $`\Sigma = \Psi^{-1} S`, near {lean}`x₀`:

* $`f \ge f x_0` on $`\Sigma`;
* the critical points of {lean}`f` are exactly the points of $`\Sigma` where $`f = f x_0`;
* at every critical point $`y`, the critical Hessian of {lean}`f` is positive semidefinite on
  $`K_y = (d\Psi_y)^{-1} S`, the tangent space of $`\Sigma`, and
  $`\dim K_y + \operatorname{ind}_y f = \dim M`, so that $`K_y` is a maximal subspace on which the
  critical Hessian is positive semidefinite. -/
def IsMinimallyDegenerateAt (f : M → ℝ) (x₀ : M) : Prop :=
  mvfderiv I f x₀ = 0 ∧
    ∃ (m : ℕ) (Ψ : M → EuclideanSpace ℝ (Fin m)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Ψ x₀ ∧
      (∀ᶠ y in 𝓝 x₀, Surjective (mvfderiv I Ψ y)) ∧
      (∀ᶠ x in 𝓝 x₀, Ψ x ∈ S → f x₀ ≤ f x) ∧
      (∀ᶠ x in 𝓝 x₀, mvfderiv I f x = 0 ↔ Ψ x ∈ S ∧ f x = f x₀) ∧
      ∀ᶠ y in 𝓝 x₀, mvfderiv I f y = 0 →
        (∀ v : TangentSpace I y, mvfderiv I Ψ y v ∈ S → 0 ≤ criticalHessian I f y v v) ∧
        finrank ℝ (S.comap (mvfderiv I Ψ y : TangentSpace I y →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
          manifoldMorseIndex I f y = finrank ℝ E

/-- Unfolding {name}`TauCeti.IsMinimallyDegenerateAt`. -/
theorem isMinimallyDegenerateAt_iff :
    IsMinimallyDegenerateAt I f x₀ ↔ mvfderiv I f x₀ = 0 ∧
      ∃ (m : ℕ) (Ψ : M → EuclideanSpace ℝ (Fin m)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
        ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Ψ x₀ ∧
        (∀ᶠ y in 𝓝 x₀, Surjective (mvfderiv I Ψ y)) ∧
        (∀ᶠ x in 𝓝 x₀, Ψ x ∈ S → f x₀ ≤ f x) ∧
        (∀ᶠ x in 𝓝 x₀, mvfderiv I f x = 0 ↔ Ψ x ∈ S ∧ f x = f x₀) ∧
        ∀ᶠ y in 𝓝 x₀, mvfderiv I f y = 0 →
          (∀ v : TangentSpace I y, mvfderiv I Ψ y v ∈ S → 0 ≤ criticalHessian I f y v v) ∧
          finrank ℝ (S.comap (mvfderiv I Ψ y : TangentSpace I y →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
            manifoldMorseIndex I f y = finrank ℝ E :=
  Iff.rfl

/-- A minimally degenerate point is a critical point. -/
theorem IsMinimallyDegenerateAt.mvfderiv_eq_zero (h : IsMinimallyDegenerateAt I f x₀) :
    mvfderiv I f x₀ = 0 :=
  h.1

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {π : N → M} {n₀ : N}

omit [I.Boundaryless] [IsManifold I ∞ M] [J.Boundaryless] [IsManifold J ∞ N] in
/-- Along a surjective differential $`d\pi_y`, the preimage of a subspace {lean}`K'` of
$`T_{\pi y} M` gains the dimension of $`\ker d\pi_y`, which is $`\dim N - \dim M`. -/
private theorem finrank_comap_mfderiv_add_finrank {y : N} (hy : Surjective (mfderiv J I π y))
    (K' : Submodule ℝ (TangentSpace I (π y))) :
    finrank ℝ (K'.comap (mfderiv J I π y : TangentSpace J y →ₗ[ℝ] TangentSpace I (π y))) +
      finrank ℝ E = finrank ℝ K' + finrank ℝ E' := by
  -- Tangent spaces are their model spaces.
  have : FiniteDimensional ℝ (TangentSpace I (π y)) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace J y) := inferInstanceAs (FiniteDimensional ℝ E')
  have hE : finrank ℝ (TangentSpace I (π y)) = finrank ℝ E := rfl
  have hE' : finrank ℝ (TangentSpace J y) = finrank ℝ E' := rfl
  have hle := LinearMap.finrank_le_finrank_of_surjective hy
  rw [LinearMap.finrank_comap_of_surjective hy, LinearMap.finrank_ker_eq_sub_of_surjective _ hy]
  omega

omit [IsManifold J ∞ N] in
/-- *Minimal degeneracy pulls back along a submersion.* If {lean}`f` is $`C^2` at {lean}`π n₀` and
minimally degenerate there, and {lean}`π` is a smooth submersion at {lean}`n₀`, then $`f \circ \pi`
is minimally degenerate at {lean}`n₀`, with the same subspace and the map $`\Psi \circ \pi`. -/
theorem IsMinimallyDegenerateAt.comp (h : IsMinimallyDegenerateAt I f (π n₀))
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π n₀)) (hπ : IsSubmersionAt J I ∞ π n₀) :
    IsMinimallyDegenerateAt J (f ∘ π) n₀ := by
  obtain ⟨hcrit, m, Ψ, S, hΨ, hsurj, hmin, hiff, hhess⟩ := h
  have hT : Tendsto π (𝓝 n₀) (𝓝 (π n₀)) := hπ.contMDiffAt.continuousAt
  -- Near `n₀` the map `π` is a submersion, and near `π n₀` the map `f` is `C²` and `Ψ` is `C¹`.
  have hsub : ∀ᶠ y in 𝓝 n₀, IsSubmersionAt J I ∞ π y := isOpen_isSubmersionAt.mem_nhds hπ
  have hf2 : ∀ᶠ y in 𝓝 n₀, ContMDiffAt I 𝓘(ℝ) 2 f (π y) :=
    hT.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf)
  have hΨ1 : ∀ᶠ y in 𝓝 n₀, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 Ψ (π y) :=
    hT.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hΨ.of_le (by simp)))
  have hdΨ (y : N) (hy : IsSubmersionAt J I ∞ π y)
      (hΨy : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 1 Ψ (π y)) :
      mvfderiv J (Ψ ∘ π) y = (mvfderiv I Ψ (π y)).comp (mfderiv J I π y) :=
    mvfderiv_comp y (hΨy.mdifferentiableAt one_ne_zero)
      (hy.contMDiffAt.mdifferentiableAt (by simp))
  refine ⟨mem_criticalPoints.1 <| (hπ.mem_criticalPoints_comp_iff (by simp)
      (hf.mdifferentiableAt two_ne_zero)).2 (mem_criticalPoints.2 hcrit), m, Ψ ∘ π, S,
    hΨ.comp n₀ hπ.contMDiffAt, ?_, hT.eventually hmin, ?_, ?_⟩
  · filter_upwards [hsub, hΨ1, hT.eventually hsurj] with y hy hΨy hsy
    rw [hdΨ y hy hΨy, ContinuousLinearMap.coe_comp]
    exact hsy.comp (hy.surjective_mfderiv (by simp))
  · filter_upwards [hsub, hf2, hT.eventually hiff] with y hy hfy hiffy
    rw [← mem_criticalPoints, hy.mem_criticalPoints_comp_iff (by simp)
      (hfy.mdifferentiableAt two_ne_zero), mem_criticalPoints, hiffy]
    simp only [Function.comp_apply]
  · filter_upwards [hsub, hf2, hΨ1, hT.eventually hhess] with y hy hfy hΨy hhy hcy
    have hcy' := (hy.mem_criticalPoints_comp_iff (by simp) (hfy.mdifferentiableAt two_ne_zero)).1
      (mem_criticalPoints.2 hcy)
    obtain ⟨hpsd, hdim⟩ := hhy (mem_criticalPoints.1 hcy')
    have hπ2 : ContMDiffAt J I 2 π y := hy.contMDiffAt.of_le (by simp)
    have hreg : IsRegularPoint J I π y := isRegularPoint_iff.2 (hy.surjective_mfderiv (by simp))
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · rw [criticalHessian_comp_apply rfl hfy hπ2 hcy']
      refine hpsd _ ?_
      rwa [hdΨ y hy hΨy] at hv
    · rw [hreg.manifoldMorseIndex_comp hfy hπ2 hcy', hdΨ y hy hΨy,
        ContinuousLinearMap.toLinearMap_comp, Submodule.comap_comp]
      have := finrank_comap_mfderiv_add_finrank (hy.surjective_mfderiv (by simp))
        (S.comap (mvfderiv I Ψ (π y) : TangentSpace I (π y) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))
      omega

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ N] in
/-- If $`d\pi \circ d\sigma = \operatorname{id}` at {lean}`x`, then $`w - d\sigma(d\pi(w))` lies in
$`\ker d\pi` for every tangent vector {lean}`w` at {lean}`σ x`. -/
private theorem sub_mfderiv_comp_mem_ker {σ : M → N} {x : M}
    (hdσ : ∀ v : TangentSpace I x, mfderiv J I π (σ x) (mfderiv I J σ x v) = v)
    (w : TangentSpace J (σ x)) :
    w - mfderiv I J σ x (mfderiv J I π (σ x) w) ∈
      LinearMap.ker (mfderiv J I π (σ x) :
        TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x))) := by
  rw [LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.2 (hdσ _).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ N] in
/-- A step of {forward}`TauCeti.IsMinimallyDegenerateAt.of_comp`: if
$`d\pi \circ d\sigma = \operatorname{id}` at {lean}`x` and $`K = d\Psi^{-1} S` contains
$`\ker d\pi`, then for a surjection {lean}`L` with kernel {lean}`S` the map
$`L \circ \Psi \circ \sigma` has surjective differential at {lean}`x`. -/
private theorem surjective_mvfderiv_comp_comp {m k : ℕ} {σ : M → N}
    {Ψ : N → EuclideanSpace ℝ (Fin m)} {S : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)} (hLs : Surjective L)
    (hLker : LinearMap.ker (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) = S)
    {x : M} (hdσ : ∀ v : TangentSpace I x, mfderiv J I π (σ x) (mfderiv I J σ x v) = v)
    (hσd : MDifferentiableAt I J σ x)
    (hΨ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Ψ (σ x))
    (hsurj : Surjective (mvfderiv J Ψ (σ x)))
    (hK : LinearMap.ker (mfderiv J I π (σ x) : TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x)))
      ≤ S.comap (mvfderiv J Ψ (σ x) : TangentSpace J (σ x) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) :
    Surjective (mvfderiv I (L ∘ Ψ ∘ σ) x) := by
  intro z
  obtain ⟨u, rfl⟩ := hLs z
  obtain ⟨w, rfl⟩ := hsurj u
  let v : TangentSpace I x := mfderiv J I π (σ x) w
  refine ⟨v, ?_⟩
  -- `w - dσ (dπ w)` lies in `ker dπ ⊆ K`, so `L ∘ dΨ` does not distinguish it from `0`.
  have h0 := Submodule.mem_comap.1 (hK (sub_mfderiv_comp_mem_ker hdσ w))
  rw [← hLker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_sub,
    sub_eq_zero] at h0
  rw [L.mvfderiv_comp_apply (hΨ.comp x hσd), mvfderiv_comp_apply x hΨ hσd]
  exact h0.symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A step of {forward}`TauCeti.IsMinimallyDegenerateAt.of_comp`: at a critical point {lean}`x` of
{lean}`f` with {lean}`π (σ x) = x` and $`d\pi \circ d\sigma = \operatorname{id}`, if a subspace
$`K \supseteq \ker d\pi` of $`T_{\sigma x} N` satisfies
$`\dim K + \operatorname{ind}(f \circ \pi) = \dim N`, then $`d\sigma^{-1} K` satisfies
$`\dim(d\sigma^{-1} K) + \operatorname{ind} f = \dim M`. -/
private theorem finrank_comap_add_manifoldMorseIndex_eq {σ : M → N} {x : M}
    (hσx : π (σ x) = x) (hdσ : ∀ v : TangentSpace I x, mfderiv J I π (σ x) (mfderiv I J σ x v) = v)
    (hs : IsSubmersionAt J I ∞ π (σ x)) (hfx : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcx : mvfderiv I f x = 0) {K : Submodule ℝ (TangentSpace J (σ x))}
    (hK : LinearMap.ker (mfderiv J I π (σ x) :
      TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x))) ≤ K)
    (hdim : finrank ℝ K + manifoldMorseIndex J (f ∘ π) (σ x) = finrank ℝ E') :
    finrank ℝ (K.comap (mfderiv I J σ x : TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x))) +
      manifoldMorseIndex I f x = finrank ℝ E := by
  -- `K` is the preimage of `dσ⁻¹ K` under `dπ`, since `w - dσ (dπ w) ∈ ker dπ ⊆ K`.
  have hsub (w : TangentSpace J (σ x)) : w - mfderiv I J σ x (mfderiv J I π (σ x) w) ∈ K :=
    hK (sub_mfderiv_comp_mem_ker hdσ w)
  have hiff (w : TangentSpace J (σ x)) :
      w ∈ K ↔ mfderiv I J σ x (mfderiv J I π (σ x) w) ∈ K :=
    ⟨fun hw ↦ by simpa using K.sub_mem hw (hsub w), fun hw ↦ by simpa using K.add_mem hw (hsub w)⟩
  have hKeq : K = (K.comap (mfderiv I J σ x : TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x))).comap
      (mfderiv J I π (σ x) : TangentSpace J (σ x) →ₗ[ℝ] TangentSpace I (π (σ x))) :=
    Submodule.ext hiff
  have hsurjπ := hs.surjective_mfderiv (by simp)
  have h1 : finrank ℝ K + finrank ℝ E = finrank ℝ (K.comap (mfderiv I J σ x :
      TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x))) + finrank ℝ E' := by
    conv_lhs => rw [hKeq]
    -- `dσ⁻¹ K` is a subspace of `T_x M`, which is `T_{π (σ x)} M`: both tangent spaces are `E`.
    exact finrank_comap_mfderiv_add_finrank hsurjπ _
  have h4 : manifoldMorseIndex J (f ∘ π) (σ x) = manifoldMorseIndex I f x := by
    rw [(isRegularPoint_iff.2 hsurjπ).manifoldMorseIndex_comp (by rw [hσx]; exact hfx)
      (hs.contMDiffAt.of_le (by simp)) (mem_criticalPoints.2 (by rw [hσx]; exact hcx)), hσx]
  omega

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pointwise step of {forward}`TauCeti.IsMinimallyDegenerateAt.of_comp`, at a critical point
{lean}`x` of {lean}`f` read through a local section {lean}`σ` of {lean}`π` with
$`\pi \circ \sigma = id` near {lean}`x`. For a surjection {lean}`L` with kernel {lean}`S`, the map
$`L \circ \Psi \circ \sigma` has surjective differential at {lean}`x`, and the preimage of $`0`
under it is a maximal subspace on which the critical Hessian of {lean}`f` is positive semidefinite.
-/
private theorem of_comp_aux {m k : ℕ} {σ : M → N} {Ψ : N → EuclideanSpace ℝ (Fin m)}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)} (hLs : Surjective L)
    (hLker : LinearMap.ker (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) = S)
    {x : M} (hπσ : ∀ᶠ y in 𝓝 x, π (σ y) = y) (hs : IsSubmersionAt J I ∞ π (σ x))
    (hσ : ContMDiffAt I J ∞ σ x) (hfx : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hΨ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) Ψ (σ x))
    (hsurj : Surjective (mvfderiv J Ψ (σ x))) (hcx : mvfderiv I f x = 0)
    (hpsd : ∀ v, mvfderiv J Ψ (σ x) v ∈ S → 0 ≤ criticalHessian J (f ∘ π) (σ x) v v)
    (hdim : finrank ℝ (S.comap (mvfderiv J Ψ (σ x) :
        TangentSpace J (σ x) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
      manifoldMorseIndex J (f ∘ π) (σ x) = finrank ℝ E') :
    Surjective (mvfderiv I (L ∘ Ψ ∘ σ) x) ∧
      (∀ v, mvfderiv I (L ∘ Ψ ∘ σ) x v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) →
        0 ≤ criticalHessian I f x v v) ∧
      finrank ℝ ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).comap
          (mvfderiv I (L ∘ Ψ ∘ σ) x : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin k))) +
        manifoldMorseIndex I f x = finrank ℝ E := by
  have hσx : π (σ x) = x := hπσ.self_of_nhds
  have hσd : MDifferentiableAt I J σ x := hσ.mdifferentiableAt (by simp)
  have hπ2 : ContMDiffAt J I 2 π (σ x) := hs.contMDiffAt.of_le (by simp)
  have hfπ : ContMDiffAt I 𝓘(ℝ) 2 f (π (σ x)) := by rw [hσx]; exact hfx
  -- `π ∘ σ = id` near `x`, so `dπ ∘ dσ = id` and `f = (f ∘ π) ∘ σ` near `x`.
  have hdσ := MDifferentiableAt.mfderiv_apply_mfderiv_of_eventuallyEq_id
    (hs.contMDiffAt.mdifferentiableAt (by simp)) hσd hπσ
  have hcπ : π (σ x) ∈ criticalPoints I f := by rw [hσx]; exact mem_criticalPoints.2 hcx
  have hcF : σ x ∈ criticalPoints J (f ∘ π) :=
    (hs.mem_criticalPoints_comp_iff (by simp) (hfπ.mdifferentiableAt two_ne_zero)).2 hcπ
  have hK := ker_mfderiv_le_of_finrank_add_manifoldMorseIndex_eq hπ2 hfπ hcπ hpsd hdim
  -- The differential of `L ∘ Ψ ∘ σ` vanishes on `v` exactly when `dσ v ∈ K`.
  have hmem (v : TangentSpace I x) : mvfderiv I (L ∘ Ψ ∘ σ) x v = 0 ↔
      mfderiv I J σ x v ∈ S.comap (mvfderiv J Ψ (σ x) : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
    rw [L.mvfderiv_comp_apply (hΨ.comp x hσd), mvfderiv_comp_apply x hΨ hσd, Submodule.mem_comap,
      ← hLker, LinearMap.mem_ker]
    simp only [ContinuousLinearMap.coe_coe]
  refine ⟨surjective_mvfderiv_comp_comp hLs hLker hdσ hσd hΨ hsurj hK, fun v hv ↦ ?_, ?_⟩
  · rw [Submodule.mem_bot, hmem] at hv
    rw [criticalHessian_congr_of_eventuallyEq
        (show f =ᶠ[𝓝 x] (f ∘ π) ∘ σ from hπσ.mono fun y hy ↦ by simp [hy]),
      criticalHessian_comp_apply rfl (hfπ.comp (σ x) hπ2) (hσ.of_le (by simp)) hcF]
    exact hpsd _ hv
  · have hcomap : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).comap
        (mvfderiv I (L ∘ Ψ ∘ σ) x : TangentSpace I x →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
          (S.comap (mvfderiv J Ψ (σ x) : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin m))).comap
            (mfderiv I J σ x : TangentSpace I x →ₗ[ℝ] TangentSpace J (σ x)) :=
      Submodule.ext fun v ↦ by rw [Submodule.mem_comap, Submodule.mem_bot]; exact hmem v
    rw [hcomap]
    exact finrank_comap_add_manifoldMorseIndex_eq hσx hdσ hs hfx hcx hK hdim

/-- *Minimal degeneracy descends along a submersion.* If {lean}`π` is a smooth submersion at
{lean}`n₀`, {lean}`f` is $`C^2` at {lean}`π n₀` and $`f \circ \pi` is minimally degenerate at
{lean}`n₀`, then {lean}`f` is minimally degenerate at {lean}`π n₀`. For a local section $`\sigma` of
{lean}`π` through {lean}`n₀` and a surjection $`L` with kernel $`S`, the map
$`L \circ \Psi \circ \sigma` serves, with the subspace $`0`. -/
theorem IsMinimallyDegenerateAt.of_comp (h : IsMinimallyDegenerateAt J (f ∘ π) n₀)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π n₀)) (hπ : IsSubmersionAt J I ∞ π n₀) :
    IsMinimallyDegenerateAt I f (π n₀) := by
  obtain ⟨hcrit, m, Ψ, S, hΨ, hsurj, hmin, hiff, hhess⟩ := h
  obtain ⟨U, hU, hn₀U, σ, hσn₀, hσ, hπσ⟩ := hπ.exists_contMDiffOn_section
  obtain ⟨k, L, hLs, hLker⟩ := S.exists_continuousLinearMap_surjective_ker_eq
  have hUx : U ∈ 𝓝 (π n₀) := hU.mem_nhds hn₀U
  have hσc : Tendsto σ (𝓝 (π n₀)) (𝓝 n₀) := by
    simpa [hσn₀] using (hσ.continuousOn.continuousAt hUx).tendsto
  -- Near `π n₀`: `π ∘ σ = id`, `π` is a submersion at `σ x`, `f` is `C²` and `Ψ` is `C¹` at `σ x`.
  have hsub := hσc.eventually (isOpen_isSubmersionAt.mem_nhds hπ)
  have hf2 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  have hΨ1 := hσc.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hΨ.of_le (by simp)))
  -- At each critical point near `π n₀`, the conclusion of `of_comp_aux`; its type is inferred.
  have hcritpt := ((hU.eventually_mem hn₀U).and <| hsub.and <| hf2.and <| hΨ1.and <|
      (hσc.eventually hsurj).and (hσc.eventually hhess)).mono
    fun x ⟨hx, hs, hfx, hΨx, hsx, hhx⟩ (hcx : mvfderiv I f x = 0) ↦
    have hcF := mem_criticalPoints.1 <| (hs.mem_criticalPoints_comp_iff (by simp)
      (by rw [hπσ x hx]; exact hfx.mdifferentiableAt two_ne_zero)).2
        (by rwa [hπσ x hx, mem_criticalPoints])
    of_comp_aux hLs hLker (eventually_of_mem (hU.mem_nhds hx) hπσ) hs
      (hσ.contMDiffAt (hU.mem_nhds hx)) hfx (hΨx.mdifferentiableAt one_ne_zero) hsx hcx
      (hhx hcF).1 (hhx hcF).2
  have hcrit₀ : mvfderiv I f (π n₀) = 0 :=
    mem_criticalPoints.1 <| (hπ.mem_criticalPoints_comp_iff (by simp)
      (hf.mdifferentiableAt two_ne_zero)).1 (mem_criticalPoints.2 hcrit)
  have hΨM : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (L ∘ Ψ ∘ σ) (π n₀) :=
    L.contMDiff.contMDiffAt.comp _ ((hσn₀ ▸ hΨ).comp _ (hσ.contMDiffAt hUx))
  refine ⟨hcrit₀, k, L ∘ Ψ ∘ σ, ⊥, hΨM, ?_, ?_, ?_, hcritpt.mono fun x hx hcx ↦ (hx hcx).2⟩
  · -- The differential is onto at `π n₀`, hence near it.
    exact ((isRegularPoint_iff_surjective_mvfderiv.2 (hcritpt.self_of_nhds hcrit₀).1
      ).eventually_isRegularPoint hΨM (by simp)).mono fun _ hy ↦
        isRegularPoint_iff_surjective_mvfderiv.1 hy
  · filter_upwards [hUx, hσc.eventually hmin] with x hx hmx hΨx
    have hS : Ψ (σ x) ∈ S := by
      rw [← hLker, LinearMap.mem_ker]
      exact (Submodule.mem_bot ℝ).1 hΨx
    simpa [hπσ x hx] using hmx hS
  · filter_upwards [hUx, hsub, hf2, hσc.eventually hiff] with x hx hs hfx hix
    have hcx : mvfderiv J (f ∘ π) (σ x) = 0 ↔ mvfderiv I f x = 0 := by
      rw [← mem_criticalPoints, hs.mem_criticalPoints_comp_iff (by simp)
        (by rw [hπσ x hx]; exact hfx.mdifferentiableAt two_ne_zero), hπσ x hx, mem_criticalPoints]
    rw [← hcx, hix, ← hLker]
    simp [hπσ x hx]

/-- *Minimal degeneracy along a submersion.* If {lean}`π` is a smooth submersion at {lean}`n₀` and
{lean}`f` is $`C^2` at {lean}`π n₀`, then $`f \circ \pi` is minimally degenerate at {lean}`n₀`
exactly when {lean}`f` is minimally degenerate at {lean}`π n₀`. -/
theorem isMinimallyDegenerateAt_comp_iff (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π n₀))
    (hπ : IsSubmersionAt J I ∞ π n₀) :
    IsMinimallyDegenerateAt J (f ∘ π) n₀ ↔ IsMinimallyDegenerateAt I f (π n₀) :=
  ⟨fun h ↦ h.of_comp hf hπ, fun h ↦ h.comp hf hπ⟩

/-- *Minimal degeneracy is invariant under diffeomorphisms.* For a smooth diffeomorphism {lean}`Φ`
and a function {lean}`f` which is $`C^2` at {lean}`Φ x`, the function $`f \circ \Phi` is minimally
degenerate at {lean}`x` exactly when {lean}`f` is minimally degenerate at {lean}`Φ x`. -/
theorem _root_.Diffeomorph.isMinimallyDegenerateAt_comp_iff (Φ : N ≃ₘ⟮J, I⟯ M) {x : N}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (Φ x)) :
    IsMinimallyDegenerateAt J (f ∘ Φ) x ↔ IsMinimallyDegenerateAt I f (Φ x) :=
  TauCeti.isMinimallyDegenerateAt_comp_iff hf
    ((Φ.isLocalDiffeomorph.isSubmersion (by simp)).isSubmersionAt x)

end TauCeti
