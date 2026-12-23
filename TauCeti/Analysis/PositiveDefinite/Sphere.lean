/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Correlation classes on spheres

On the unit sphere $`S^d \subset \mathbb{R}^{d+1}` the great-circle distance between $`x` and $`y`
is $`\theta(x, y) = \arccos \langle x, y\rangle \in [0, \pi]`. A function
$`\psi : \mathbb{R} \to \mathbb{R}` gives the kernel {forward_lean}`TauCeti.sphereKernel d ψ`,
$`(x, y) \mapsto \psi(\theta(x, y))`, a matrix indexed by the points of $`S^d`. The class $`\Psi_d`
= {forward_lean}`TauCeti.sphereClass d` consists of the $`\psi` continuous on $`[0, \pi]` with
$`\psi 0 = 1` whose kernel is positive semidefinite, that is, the correlation functions of the
isotropic random fields on $`S^d`; its strictly positive definite members form $`\Psi_d^+` =
{forward_lean}`TauCeti.strictSphereClass d`. Mathlib's {name}`Matrix.PosDef` over the infinite index
type quantifies over finitely supported vectors, so it is strict positive definiteness at every
finite set of distinct points. The classes of all spheres are the intersections $`\Psi_{\infty}` =
{forward}`TauCeti.sphereClassInf` = $`\bigcap_{d \ge 1} \Psi_d` and $`\Psi_{\infty}^+` =
{forward}`TauCeti.strictSphereClassInf`.

The class $`\Psi_d` is convex and closed under products (sums, nonnegative multiples and Schur
products of positive semidefinite kernels), and closed under pointwise limits on $`[0, \pi]` along
any nontrivial filter, provided the limit is continuous on $`[0, \pi]` (positive semidefinite
matrices form a closed set for the entrywise topology). The class $`\Psi_{\infty}` inherits these
properties by intersection. The strict classes are not closed under limits.

## Main definitions

* {forward_lean}`TauCeti.sphereKernel d ψ`: the kernel $`\psi(\arccos \langle x, y\rangle)` on
  $`S^d`.
* {forward_lean}`TauCeti.sphereClass d`, {forward_lean}`TauCeti.strictSphereClass d`: the classes
  $`\Psi_d` and $`\Psi_d^+`.
* {forward}`TauCeti.sphereClassInf`, {forward}`TauCeti.strictSphereClassInf`: the classes
  $`\Psi_{\infty}` and $`\Psi_{\infty}^+`.

## Main statements

* {forward}`TauCeti.convex_sphereClass`: $`\Psi_d` is convex and closed under products.
* {forward}`TauCeti.mem_sphereClass_of_tendsto`: $`\Psi_d` is closed under pointwise limits on
  $`[0, \pi]` with continuous limit.
* {forward}`TauCeti.convex_sphereClassInf`, {forward}`TauCeti.mem_sphereClassInf_of_tendsto`: the
  same for $`\Psi_{\infty}`.

## References

* Tilmann Gneiting, _Strictly and non-strictly positive definite functions on spheres_,
  Bernoulli 19 (2013), 1327–1349, Section 2 and p. 1332.
* Isaac J. Schoenberg, _Positive definite functions on spheres_, Duke Math. J. 9 (1942),
  96–108.

The definitions and the closure proofs are adapted from B. Braams, lean-MSSS,
[MSSS/RandomFields/Sphere.lean](https://github.com/bjbraams/lean-MSSS/blob/main/MSSS/RandomFields/Sphere.lean)
({url}`https://github.com/bjbraams/lean-MSSS`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-- The kernel $`\psi(\theta(x, y))` on the unit sphere $`S^d \subset \mathbb{R}^{d+1}`, where
$`\theta(x, y) = \arccos \langle x, y\rangle` is the great-circle distance. -/
def sphereKernel (d : ℕ) (ψ : ℝ → ℝ) :
    Matrix (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ℝ :=
  Matrix.of fun x y ↦ ψ (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), y⟫)

/-- The entry of the sphere kernel at {lean}`x` and {lean}`y` is
$`\psi(\arccos \langle x, y\rangle)`. -/
@[simp]
theorem sphereKernel_apply (d : ℕ) (ψ : ℝ → ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereKernel d ψ x y = ψ (Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), y⟫) :=
  Matrix.of_apply _ _ _

/-- The class $`\Psi_d` of the functions $`\psi`, continuous on $`[0, \pi]` with $`\psi 0 = 1`,
whose kernel $`\psi(\theta(x, y))` on $`S^d` is positive semidefinite. -/
def sphereClass (d : ℕ) : Set (ℝ → ℝ) :=
  {ψ | ContinuousOn ψ (Icc 0 Real.pi) ∧ ψ 0 = 1 ∧ (sphereKernel d ψ).PosSemidef}

/-- The class $`\Psi_d^+` of the functions $`\psi`, continuous on $`[0, \pi]` with $`\psi 0 = 1`,
whose kernel $`\psi(\theta(x, y))` on $`S^d` is strictly positive definite at every finite set of
distinct points. -/
def strictSphereClass (d : ℕ) : Set (ℝ → ℝ) :=
  {ψ | ContinuousOn ψ (Icc 0 Real.pi) ∧ ψ 0 = 1 ∧ (sphereKernel d ψ).PosDef}

/-- The class $`\Psi_{\infty} = \bigcap_{d \ge 1} \Psi_d` of correlations on all spheres. -/
def sphereClassInf : Set (ℝ → ℝ) := ⋂ d : ℕ, sphereClass (d + 1)

/-- The class $`\Psi_{\infty}^+ = \bigcap_{d \ge 1} \Psi_d^+` of strict correlations on all spheres.
-/
def strictSphereClassInf : Set (ℝ → ℝ) := ⋂ d : ℕ, strictSphereClass (d + 1)

/-- Membership in $`\Psi_d`, unfolded. -/
theorem mem_sphereClass {d : ℕ} {ψ : ℝ → ℝ} : ψ ∈ sphereClass d ↔
    ContinuousOn ψ (Icc 0 Real.pi) ∧ ψ 0 = 1 ∧ (sphereKernel d ψ).PosSemidef :=
  Iff.rfl

/-- Membership in $`\Psi_d^+`, unfolded. -/
theorem mem_strictSphereClass {d : ℕ} {ψ : ℝ → ℝ} : ψ ∈ strictSphereClass d ↔
    ContinuousOn ψ (Icc 0 Real.pi) ∧ ψ 0 = 1 ∧ (sphereKernel d ψ).PosDef :=
  Iff.rfl

/-- A function lies in $`\Psi_{\infty}` exactly when it lies in $`\Psi_d` for every $`d \ge 1`. -/
theorem mem_sphereClassInf {ψ : ℝ → ℝ} : ψ ∈ sphereClassInf ↔ ∀ d : ℕ, ψ ∈ sphereClass (d + 1) :=
  mem_iInter

/-- A function lies in $`\Psi_{\infty}^+` exactly when it lies in $`\Psi_d^+` for every $`d \ge 1`.
-/
theorem mem_strictSphereClassInf {ψ : ℝ → ℝ} :
    ψ ∈ strictSphereClassInf ↔ ∀ d : ℕ, ψ ∈ strictSphereClass (d + 1) :=
  mem_iInter

/-- Every strictly positive definite correlation on $`S^d` is a correlation on $`S^d`. -/
theorem strictSphereClass_subset_sphereClass (d : ℕ) : strictSphereClass d ⊆ sphereClass d :=
  fun _ h ↦
  let ⟨hc, h₀, hp⟩ := mem_strictSphereClass.1 h
  mem_sphereClass.2 ⟨hc, h₀, hp.posSemidef⟩

/-- Every strictly positive definite correlation on all spheres is a correlation on all
spheres. -/
theorem strictSphereClassInf_subset_sphereClassInf : strictSphereClassInf ⊆ sphereClassInf :=
  iInter_mono fun d ↦ strictSphereClass_subset_sphereClass (d + 1)

/-- The class $`\Psi_d` is closed under products: the Schur product of positive semidefinite kernels
is positive semidefinite. -/
theorem mul_mem_sphereClass {d : ℕ} {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ψ₁ ∈ sphereClass d)
    (h₂ : ψ₂ ∈ sphereClass d) : ψ₁ * ψ₂ ∈ sphereClass d := by
  obtain ⟨hc₁, h₀₁, hp₁⟩ := mem_sphereClass.1 h₁
  obtain ⟨hc₂, h₀₂, hp₂⟩ := mem_sphereClass.1 h₂
  refine mem_sphereClass.2 ⟨hc₁.mul hc₂, by simp [h₀₁, h₀₂], ?_⟩
  convert hp₁.hadamard hp₂ using 1
  ext x y
  simp

/-- The class $`\Psi_d` is convex and closed under products. -/
theorem convex_sphereClass (d : ℕ) :
    Convex ℝ (sphereClass d) ∧
      ∀ ψ₁ ∈ sphereClass d, ∀ ψ₂ ∈ sphereClass d, ψ₁ * ψ₂ ∈ sphereClass d := by
  refine ⟨fun ψ hψ φ hφ a b ha hb hab ↦ ?_, fun _ h₁ _ h₂ ↦ mul_mem_sphereClass h₁ h₂⟩
  obtain ⟨hψc, hψ₀, hψp⟩ := mem_sphereClass.1 hψ
  obtain ⟨hφc, hφ₀, hφp⟩ := mem_sphereClass.1 hφ
  refine mem_sphereClass.2
    ⟨(hψc.const_smul a).add (hφc.const_smul b), by simpa [hψ₀, hφ₀] using hab, ?_⟩
  convert (hψp.smul ha).add (hφp.smul hb) using 1
  ext x y
  simp

/-- The class $`\Psi_d` is closed under pointwise limits on $`[0, \pi]` along a nontrivial filter,
provided the limit is continuous on $`[0, \pi]`. -/
theorem mem_sphereClass_of_tendsto {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {ψ : ι → ℝ → ℝ} {ψ₀ : ℝ → ℝ} (hψ : ∀ k, ψ k ∈ sphereClass d)
    (hlim : ∀ θ ∈ Icc 0 Real.pi, Tendsto (fun k ↦ ψ k θ) l (𝓝 (ψ₀ θ)))
    (hc : ContinuousOn ψ₀ (Icc 0 Real.pi)) : ψ₀ ∈ sphereClass d := by
  have hspec k := mem_sphereClass.1 (hψ k)
  refine mem_sphereClass.2
    ⟨hc, tendsto_nhds_unique (hlim 0 ⟨le_rfl, Real.pi_nonneg⟩) ?_, ?_⟩
  · simpa only [(hspec _).2.1] using tendsto_const_nhds
  · have hK : Tendsto (fun k ↦ sphereKernel d (ψ k)) l (𝓝 (sphereKernel d ψ₀)) := by
      refine tendsto_pi_nhds.2 fun x ↦ tendsto_pi_nhds.2 fun y ↦ ?_
      simpa only [sphereKernel_apply] using
        hlim _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto hK
      (Eventually.of_forall fun k ↦ (hspec k).2.2)

/-- The class $`\Psi_{\infty}` is convex and closed under products. -/
theorem convex_sphereClassInf :
    Convex ℝ sphereClassInf ∧
      ∀ ψ₁ ∈ sphereClassInf, ∀ ψ₂ ∈ sphereClassInf, ψ₁ * ψ₂ ∈ sphereClassInf :=
  ⟨convex_iInter fun d ↦ (convex_sphereClass (d + 1)).1, fun _ h₁ _ h₂ ↦
    mem_sphereClassInf.2 fun d ↦
      mul_mem_sphereClass (mem_sphereClassInf.1 h₁ d) (mem_sphereClassInf.1 h₂ d)⟩

/-- The class $`\Psi_{\infty}` is closed under pointwise limits on $`[0, \pi]` along a nontrivial
filter, provided the limit is continuous on $`[0, \pi]`. -/
theorem mem_sphereClassInf_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {ψ : ι → ℝ → ℝ} {ψ₀ : ℝ → ℝ} (hψ : ∀ k, ψ k ∈ sphereClassInf)
    (hlim : ∀ θ ∈ Icc 0 Real.pi, Tendsto (fun k ↦ ψ k θ) l (𝓝 (ψ₀ θ)))
    (hc : ContinuousOn ψ₀ (Icc 0 Real.pi)) : ψ₀ ∈ sphereClassInf :=
  mem_sphereClassInf.2 fun d ↦
    mem_sphereClass_of_tendsto (fun k ↦ mem_sphereClassInf.1 (hψ k) d) hlim hc

end TauCeti
