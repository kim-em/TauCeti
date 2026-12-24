/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Spherical harmonics as eigenfunctions of the round Laplace–Beltrami operator

This file connects the algebraic space $`\operatorname{harmonicSubmodule}(\sigma, \mathbb{R}, d)` of
degree-$`d` harmonic homogeneous polynomials and its continuous sphere restriction
{name}`MvPolynomial.harmonicSphereRestriction` to the Riemannian geometry and $`L^2` spectral theory
of the unit round sphere $`S^m \subset \operatorname{EuclideanSpace}(\mathbb{R}, \sigma)`
($`\dim = m + 1`), with the sign convention
$`\Delta_{S^m} = \operatorname{div} \circ \operatorname{grad}`.

1. *Smoothness and eigenvalue equation.* Every restricted harmonic homogeneous polynomial of degree
   $`d` is analytic on $`S^m` and satisfies
   $`\Delta_{S^m}(\operatorname{harmonicSphereRestriction}(\sigma, d, p)) = -d(d + m - 1, \operatorname{harmonicSphereRestriction}(\sigma, d, p))`
   for every $`m \ge 0` ({forward}`TauCeti.laplaceBeltrami_harmonicSphereRestriction`), obtained
   from Euler's homogeneity reduction {name}`TauCeti.laplaceBeltrami_comp_coe_sphere_of_smul` and
   {name}`MvPolynomial.laplacian_eval_euclidean`.
2. *Orthogonality.* For $`m \ge 1`, the sequence $`d \mapsto d (d + m - 1)` is strictly increasing
   ({forward}`TauCeti.strictMono_natCast_mul_add_sub_one`), so Green's second identity for
   {name}`TauCeti.riemannianVolume` forces spherical harmonics of distinct degrees (and, more
   generally, any $`C^2` eigenfunction with $`\Delta_{S^m} g = -\lambda g` and
   $`\lambda \ne d(d + m - 1)`) to be $`L^2`-orthogonal to degree-$`d` spherical harmonics
   ({forward}`TauCeti.integral_harmonicSphereRestriction_mul_eq_zero`, and
   {forward}`TauCeti.inner_toLp_harmonicSphereRestriction_eq_zero` over any
   {forward_lean}`[RCLike 𝕜]`).
3. *Complete $`C^2` eigenspace classification ($`m \ge 1`).* Combining $`L^2` completeness of
   spherical harmonics
   ({name}`TauCeti.eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero`) with orthogonal
   projection onto the finite-dimensional degree-$`d` harmonic subspace in $`L^2(S^m, \mathbb{R})`
   identifies the full $`C^2` eigenspace of $`-d(d + m - 1)` with the range of
   $`\operatorname{harmonicSphereRestriction}(\sigma, d)`
   ({forward}`TauCeti.laplaceBeltrami_eq_neg_mul_iff_exists_harmonicSphereRestriction`), and every
   nonzero $`C^2` solution of $`\Delta_{S^m} f = -\lambda f` has $`\lambda = d(d + m - 1)` and comes
   from a degree-$`d` harmonic homogeneous polynomial
   ({forward}`TauCeti.eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul`). The hypothesis
   $`1 \le m` is sharp: on $`S^0 = \{\pm 1\}` the Laplace–Beltrami operator vanishes identically
   while $`f(1) = 1, f(-1) = 2` is neither constant ($`d = 0`) nor odd ($`d = 1`).

## Main results

* {forward}`MvPolynomial.contMDiff_sphereEval`,
  {forward}`TauCeti.contMDiff_harmonicSphereRestriction`: polynomial restrictions and spherical
  harmonics are $`C^k` ($`k \in \mathbb{N} \cup \{\infty, \omega\}`) on $`S^m`.
* {forward}`TauCeti.laplaceBeltrami_harmonicSphereRestriction`: degree-$`d` spherical harmonics
  satisfy $`\Delta_{S^m} f = -d (d + m - 1) f`.
* {forward}`TauCeti.integral_harmonicSphereRestriction_mul_eq_zero`,
  {forward}`TauCeti.inner_toLp_harmonicSphereRestriction_eq_zero`: orthogonality of distinct degrees
  ($`m \ge 1`, over $`\mathbb{R}` and any {forward_lean}`[RCLike 𝕜]`).
* {forward}`TauCeti.laplaceBeltrami_eq_neg_mul_iff_exists_harmonicSphereRestriction`,
  {forward}`TauCeti.eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul`: complete $`C^2`
  eigenspace identification on $`S^m` ($`m \ge 1`).

## References

* M. E. Taylor, _Introduction to Lie Groups_, §8.2, Proposition 8.2.1 (spherical harmonics and the
  spectrum of the round Laplacian).
* S. Axler, P. Bourdon and W. Ramey, _Harmonic Function Theory_, 2nd ed., Springer (2001),
  Chapter 5 (spherical harmonics and $`L^2` decomposition on the unit sphere).
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapters 2
  and 8 (round metric, Riemannian volume, and Green's identities).
-/

public section

open Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace MvPolynomial

/-- Restricting a polynomial over a normed commutative $`\mathbb{R}`-algebra to the unit round
sphere gives a $`C^k` map for every {lean}`k : ℕ∞ω` (including $`\omega` and $`\infty`). -/
theorem contMDiff_sphereEval {σ R : Type*} [Fintype σ] {m : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)] [NormedCommRing R] [NormedAlgebra ℝ R]
    {k : ℕ∞ω} (p : MvPolynomial σ R) :
    ContMDiff (𝓡 m) 𝓘(ℝ, R) k (sphereEval p) := by
  have heq : ⇑(sphereEval p) =
      (fun x : EuclideanSpace ℝ σ ↦ eval (fun i ↦ algebraMap ℝ R (x i)) p) ∘ Subtype.val :=
    _root_.funext fun x ↦ sphereEval_apply p x
  rw [heq]
  exact (contDiff_eval_euclidean_algebraMap p).contMDiff.comp contMDiff_coe_sphere

end MvPolynomial

namespace TauCeti

/-- Every spherical harmonic in the image of {name}`MvPolynomial.harmonicSphereRestriction` is
$`C^k` on the round sphere for every {lean}`k : ℕ∞ω` (in particular analytic and $`C^{\infty}`). -/
theorem contMDiff_harmonicSphereRestriction {σ R : Type*} [Fintype σ] {m : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)] [NormedCommRing R] [NormedAlgebra ℝ R]
    {k : ℕ∞ω} (d : ℕ) (p : MvPolynomial.harmonicSubmodule σ R d) :
    ContMDiff (𝓡 m) 𝓘(ℝ, R) k (MvPolynomial.harmonicSphereRestriction σ d p) := by
  rw [MvPolynomial.harmonicSphereRestriction_coe]
  exact MvPolynomial.contMDiff_sphereEval (p : MvPolynomial σ R)

section Eigenvalue

variable {σ : Type*} [Fintype σ] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)]

/-- *Spherical harmonics are round Laplace–Beltrami eigenfunctions.* Every real harmonic homogeneous
polynomial {lean}`p` of degree {lean}`d` restricts on $`S^m` to an eigenfunction of
{lean}`Manifold.laplaceBeltrami (𝓡 m) (M := sphere (0 : EuclideanSpace ℝ σ) 1)` with eigenvalue
$`-d(d + m - 1)` ($`\Delta_{S^m} f = -d (d + m - 1) f`), valid for every
$`m : \mathbb{N}` and $`d : \mathbb{N}`. -/
theorem laplaceBeltrami_harmonicSphereRestriction (d : ℕ)
    (p : MvPolynomial.harmonicSubmodule σ ℝ d) (x : sphere (0 : EuclideanSpace ℝ σ) 1) :
    Manifold.laplaceBeltrami (𝓡 m) (MvPolynomial.harmonicSphereRestriction σ d p) x =
      -(d : ℝ) * ((d : ℝ) + m - 1) * MvPolynomial.harmonicSphereRestriction σ d p x := by
  obtain ⟨hp_hom, hp_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.1 p.property
  let F : EuclideanSpace ℝ σ → ℝ := fun y ↦ MvPolynomial.eval y (p : MvPolynomial σ ℝ)
  have hF : ContDiffAt ℝ 2 F x := by
    simpa only [F, Algebra.algebraMap_self, RingHom.id_apply] using
      (MvPolynomial.contDiff_eval_euclidean_algebraMap (R := ℝ) (k := 2) p.val).contDiffAt
        (x := (x : EuclideanSpace ℝ σ))
  have hrestr : ⇑(MvPolynomial.harmonicSphereRestriction σ d p) = F ∘ Subtype.val := by
    funext y
    simp only [MvPolynomial.harmonicSphereRestriction_coe, MvPolynomial.sphereEval_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Function.comp_apply, F]
  have hsmul : (fun t : ℝ ↦ F (t • (x : EuclideanSpace ℝ σ))) =ᶠ[𝓝 (1 : ℝ)]
      fun t ↦ t ^ (d : ℝ) * F x :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [Real.rpow_natCast]
      exact hp_hom.eval_smul t (x : EuclideanSpace ℝ σ)
  have hΔ : Δ F x = 0 := by
    rw [congrFun (MvPolynomial.laplacian_eval_euclidean p.val) x, hp_lap, map_zero]
  rw [hrestr, laplaceBeltrami_comp_coe_sphere_of_smul hF hsmul, hΔ]
  simp only [Function.comp_apply, F]
  ring

/-- For $`1 \le m`, the eigenvalues $`d \mapsto d (d + m - 1)` of $`-\Delta_{S^m}` are strictly
increasing in the degree $`d : \mathbb{N}`. -/
theorem strictMono_natCast_mul_add_sub_one {m : ℕ} (hm : 1 ≤ m) :
    StrictMono fun d : ℕ ↦ (d : ℝ) * ((d : ℝ) + m - 1) := by
  intro d₁ d₂ hd
  have hd_lt : (d₁ : ℝ) < d₂ := Nat.cast_lt.2 hd
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  nlinarith [hd_lt, hm_ge, Nat.cast_nonneg (α := ℝ) d₁]

/-- Any $`C^2` function {lean}`g` on $`S^m` satisfying $`\Delta_{S^m} g = -\lambda g` with
$`\lambda \ne d(d + m - 1)` is $`L^2`-orthogonal (with respect to {name}`riemannianVolume`) to every
degree-{lean}`d` spherical harmonic. -/
theorem integral_harmonicSphereRestriction_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
    {g : sphere (0 : EuclideanSpace ℝ σ) 1 → ℝ} (hg : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 2 g) {lam : ℝ}
    (heig : ∀ x, Manifold.laplaceBeltrami (𝓡 m) g x = -lam * g x) {d : ℕ}
    (hlam : lam ≠ (d : ℝ) * ((d : ℝ) + m - 1))
    (p : MvPolynomial.harmonicSubmodule σ ℝ d) :
    ∫ x, MvPolynomial.harmonicSphereRestriction σ d p x * g x
      ∂riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ σ) 1) = 0 := by
  have : IsManifold (𝓡 m) ∞ (sphere (0 : EuclideanSpace ℝ σ) 1) := IsManifold.of_le le_top
  exact Manifold.integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
    (contMDiff_harmonicSphereRestriction d p) (HasCompactSupport.of_compactSpace _) hg
    (fun x ↦ by rw [laplaceBeltrami_harmonicSphereRestriction]; ring) heig hlam.symm

/-- Spherical harmonics of distinct degrees on $`S^m` ($`m \ge 1`) are orthogonal with respect to
the round {name}`riemannianVolume`. -/
theorem integral_harmonicSphereRestriction_mul_eq_zero (hm : 1 ≤ m) {d₁ d₂ : ℕ} (hd : d₁ ≠ d₂)
    (p₁ : MvPolynomial.harmonicSubmodule σ ℝ d₁) (p₂ : MvPolynomial.harmonicSubmodule σ ℝ d₂) :
    ∫ x, MvPolynomial.harmonicSphereRestriction σ d₁ p₁ x *
        MvPolynomial.harmonicSphereRestriction σ d₂ p₂ x
      ∂riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ σ) 1) = 0 :=
  integral_harmonicSphereRestriction_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul
    (contMDiff_harmonicSphereRestriction d₂ p₂)
    (fun x ↦ by rw [laplaceBeltrami_harmonicSphereRestriction]; ring)
    ((strictMono_natCast_mul_add_sub_one hm).injective.ne hd.symm) p₁

/-- In $`L^2(S^m, \mathbb{k})` with the round Riemannian volume ($`m \ge 1`, {lean}`[RCLike 𝕜]`),
spherical harmonics of distinct degrees are orthogonal. -/
theorem inner_toLp_harmonicSphereRestriction_eq_zero {𝕜 : Type*} [RCLike 𝕜] (hm : 1 ≤ m)
    {d₁ d₂ : ℕ} (hd : d₁ ≠ d₂) (p₁ : MvPolynomial.harmonicSubmodule σ 𝕜 d₁)
    (p₂ : MvPolynomial.harmonicSubmodule σ 𝕜 d₂) :
    ⟪ContinuousMap.toLp (E := 𝕜) 2 (riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ σ) 1)) 𝕜
        (MvPolynomial.harmonicSphereRestriction σ d₁ p₁),
      ContinuousMap.toLp (E := 𝕜) 2 (riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ σ) 1)) 𝕜
        (MvPolynomial.harmonicSphereRestriction σ d₂ p₂)⟫_𝕜 = 0 := by
  have : IsManifold (𝓡 m) 1 (sphere (0 : EuclideanSpace ℝ σ) 1) := IsManifold.of_le le_top
  let μ := riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ σ) 1)
  let f₁ := MvPolynomial.harmonicSphereRestriction σ d₁ p₁
  let f₂ := MvPolynomial.harmonicSphereRestriction σ d₂ p₂
  let h₁ := MvPolynomial.harmonicSphereRestriction (R := ℝ) σ d₁
  let h₂ := MvPolynomial.harmonicSphereRestriction (R := ℝ) σ d₂
  let r₁ := MvPolynomial.mapHarmonicSubmodule (RCLike.reLm (K := 𝕜)).toAddMonoidHom d₁ p₁
  let i₁ := MvPolynomial.mapHarmonicSubmodule (RCLike.imLm (K := 𝕜)).toAddMonoidHom d₁ p₁
  let r₂ := MvPolynomial.mapHarmonicSubmodule (RCLike.reLm (K := 𝕜)).toAddMonoidHom d₂ p₂
  let i₂ := MvPolynomial.mapHarmonicSubmodule (RCLike.imLm (K := 𝕜)).toAddMonoidHom d₂ p₂
  have hint : Integrable (fun x ↦ f₂ x * starRingEnd 𝕜 (f₁ x)) μ :=
    (f₂.continuous.mul ((RCLike.conjCLE (K := 𝕜)).continuous.comp
      f₁.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintMul (a b) : Integrable (fun x ↦ h₁ a x * h₂ b x) μ :=
    ((h₁ a).continuous.mul (h₂ b).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmul (a b) : ∫ x, h₁ a x * h₂ b x ∂μ = 0 :=
    integral_harmonicSphereRestriction_mul_eq_zero hm hd a b
  rw [ContinuousMap.inner_toLp]
  apply RCLike.ext
  · rw [map_zero, ← RCLike.reCLM_apply, ← RCLike.reCLM.integral_comp_comm hint]
    have hre : (fun x ↦ RCLike.reCLM (f₂ x * starRingEnd 𝕜 (f₁ x))) =
        fun x ↦ h₁ r₁ x * h₂ r₂ x + h₁ i₁ x * h₂ i₂ x := funext fun x ↦ by
      simp only [RCLike.reCLM_apply, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im,
        MvPolynomial.harmonicSphereRestriction_mapHarmonicSubmodule_apply, RCLike.reLm_coe,
        RCLike.imLm_coe, f₁, f₂, h₁, h₂, r₁, i₁, r₂, i₂]
      ring
    rw [hre, integral_add (hintMul r₁ r₂) (hintMul i₁ i₂), hmul r₁ r₂, hmul i₁ i₂, add_zero]
  · rw [map_zero, ← RCLike.imCLM_apply, ← RCLike.imCLM.integral_comp_comm hint]
    have him : (fun x ↦ RCLike.imCLM (f₂ x * starRingEnd 𝕜 (f₁ x))) =
        fun x ↦ h₁ r₁ x * h₂ i₂ x - h₁ i₁ x * h₂ r₂ x := funext fun x ↦ by
      simp only [RCLike.imCLM_apply, RCLike.mul_im, RCLike.conj_re, RCLike.conj_im,
        MvPolynomial.harmonicSphereRestriction_mapHarmonicSubmodule_apply, RCLike.reLm_coe,
        RCLike.imLm_coe, f₁, f₂, h₁, h₂, r₁, i₁, r₂, i₂]
      ring
    rw [him, integral_sub (hintMul r₁ i₂) (hintMul i₁ r₂), hmul r₁ i₂, hmul i₁ r₂, sub_zero]

end Eigenvalue

section Completeness

variable {σ : Type*} [Fintype σ] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ σ) = m + 1)]

/-- *Complete $`C^2` degree-{lean}`d` eigenspace identification on the round sphere ($`m \ge 1`).* A
$`C^2` function $`f : S^m \to \mathbb{R}` satisfies $`\Delta_{S^m} f = -d (d + m - 1) f` if and only
if it is the restriction of a real harmonic homogeneous polynomial of degree {lean}`d`. -/
theorem laplaceBeltrami_eq_neg_mul_iff_exists_harmonicSphereRestriction (hm : 1 ≤ m) (d : ℕ)
    {f : sphere (0 : EuclideanSpace ℝ σ) 1 → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 2 f) :
    (∀ x, Manifold.laplaceBeltrami (𝓡 m) f x = -(d : ℝ) * ((d : ℝ) + m - 1) * f x) ↔
      ∃ p : MvPolynomial.harmonicSubmodule σ ℝ d,
        ⇑(MvPolynomial.harmonicSphereRestriction σ d p) = f := by
  refine ⟨fun heig ↦ ?_, ?_⟩
  · have : IsManifold (𝓡 m) 1 (sphere (0 : EuclideanSpace ℝ σ) 1) := IsManifold.of_le le_top
    let μ := riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ σ) 1)
    let T := ContinuousMap.toLp (E := ℝ) 2 μ ℝ
    let fC : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) := ⟨f, hf.continuous⟩
    let K : Submodule ℝ (Lp ℝ 2 μ) :=
      LinearMap.range (T.toLinearMap.comp (MvPolynomial.harmonicSphereRestriction (R := ℝ) σ d))
    obtain ⟨p, hp⟩ := LinearMap.mem_range.1 (K.starProjection_apply_mem (T fC))
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hp
    have hr_mem : T fC - K.starProjection (T fC) ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (T fC)
    have hr_zero : T fC - K.starProjection (T fC) = 0 := by
      refine eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero fun e q ↦ ?_
      rcases eq_or_ne e d with rfl | hed
      · exact (K.mem_orthogonal _).1 hr_mem _ (LinearMap.mem_range.2 ⟨q, by simp [T]⟩)
      · rw [inner_sub_right, ← hp, inner_toLp_harmonicSphereRestriction_eq_zero hm hed q p,
          sub_zero, ContinuousMap.inner_toLp]
        have hne := (strictMono_natCast_mul_add_sub_one hm).injective.ne hed.symm
        simp only [RCLike.conj_to_real, fC, ContinuousMap.coe_mk, mul_comm (f _)]
        exact integral_harmonicSphereRestriction_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul hf
          (fun x ↦ by rw [heig x]; ring) hne q
    have hTf : T (MvPolynomial.harmonicSphereRestriction σ d p) = T fC :=
      hp.trans (sub_eq_zero.1 hr_zero).symm
    exact ⟨p, congrArg DFunLike.coe ((ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ) hTf)⟩
  · rintro ⟨p, rfl⟩ x
    exact laplaceBeltrami_harmonicSphereRestriction d p x

/-- *Smooth/$`C^2` eigenfunctions of the round sphere ($`m \ge 1`).* Every nonzero $`C^2` function
{lean}`f` on the unit round sphere $`S^m` satisfying $`\Delta_{S^m} f = -\lambda f` has
$`\lambda = d(d + m - 1)` for some degree $`d : \mathbb{N}` and is the restriction of a real
harmonic homogeneous polynomial of degree $`d`. -/
theorem eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul (hm : 1 ≤ m)
    (f : sphere (0 : EuclideanSpace ℝ σ) 1 → ℝ) (hf : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 2 f) (hf0 : f ≠ 0)
    {lam : ℝ} (heig : ∀ x, Manifold.laplaceBeltrami (𝓡 m) f x = -lam * f x) :
    ∃ d : ℕ, lam = (d : ℝ) * ((d : ℝ) + m - 1) ∧
      ∃ p : MvPolynomial.harmonicSubmodule σ ℝ d,
        ⇑(MvPolynomial.harmonicSphereRestriction σ d p) = f := by
  have : IsManifold (𝓡 m) 1 (sphere (0 : EuclideanSpace ℝ σ) 1) := IsManifold.of_le le_top
  let μ := riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ σ) 1)
  let T := ContinuousMap.toLp (E := ℝ) 2 μ ℝ
  let fC : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) := ⟨f, hf.continuous⟩
  have hex : ∃ d : ℕ, lam = (d : ℝ) * ((d : ℝ) + m - 1) := by
    by_contra! hne
    have hTf : T fC = 0 := by
      refine eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero fun d p ↦ ?_
      rw [ContinuousMap.inner_toLp]
      simp only [RCLike.conj_to_real, fC, ContinuousMap.coe_mk, mul_comm (f _)]
      exact integral_harmonicSphereRestriction_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul hf heig
        (hne d) p
    have hfC : fC = 0 :=
      (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ) (hTf.trans T.map_zero.symm)
    exact hf0 (congrArg DFunLike.coe hfC)
  obtain ⟨d, rfl⟩ := hex
  refine ⟨d, rfl, (laplaceBeltrami_eq_neg_mul_iff_exists_harmonicSphereRestriction hm d hf).1 ?_⟩
  intro x
  rw [heig x]
  ring

end Completeness

end TauCeti

end
