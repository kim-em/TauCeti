/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Disc
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.ForcedDisc
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary loop of a holomorphic disc on an isotropic submanifold

Let $`\sigma` be a linear symplectic form on a finite-dimensional real vector space $`V`, with its
radial primitive $`\lambda` ({name}`TauCeti.SymplecticForm.radialPrimitive`), and let $`i : N \to V`
be a smooth isotropic map, such as a Lagrangian embedding, so that $`i^* \lambda` is a closed
one-form on $`N`. Let $`u` be a nonconstant holomorphic disc, for an almost complex structure tamed
by $`\sigma`, whose boundary loop lies on $`i(N)` and lifts along $`i` to a $`C^1` loop $`\gamma` in
$`N`. The period of $`i^* \lambda` along $`\gamma` is the symplectic area of $`u`, which is positive
({forward}`TauCeti.SymplecticForm.pathClassIntegral_mpullback_radialPrimitive_pos`). So the de Rham
class of $`i^* \lambda` in $`H^1_{dR}(N)` is nonzero, since exact forms have no periods
({forward}`TauCeti.SymplecticForm.mk_mpullback_radialPrimitive_ne_zero`), and the class of $`\gamma`
in real homology $`H_1(N; \mathbb{R})` is nonzero, since periods vanish on loops vanishing there
({name}`TauCeti.SymplecticForm.exists_eqOn_const_of_loopClass_eq_zero`).

When $`i` is a smooth embedding the lift exists: the boundary loop lies on $`i(N)`, so it is $`i`
composed with a curve in $`N`, which is $`C^1` because smoothness of a map into $`N` can be tested
after composing with a smooth embedding ({name}`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`). A
compact manifold injectively immersed in $`V`, such as a compact Lagrangian submanifold of
$`\mathbb{C}^n`, is smoothly embedded
({name}`Manifold.IsImmersion.isSmoothEmbedding_of_isProperMap`). So a smoothly embedded isotropic
submanifold bounding a nonconstant holomorphic disc carries a loop with nonzero real homology class
({forward}`TauCeti.SymplecticForm.exists_loopClass_ne_zero_of_mem_range`), and its form
$`i^* \lambda` is not exact
({forward}`TauCeti.SymplecticForm.mk_mpullback_radialPrimitive_ne_zero_of_mem_range`). This does not
depend on the primitive of $`\sigma`: if $`i^* \alpha` is exact for one smooth one-form $`\alpha`
with $`d\alpha = \sigma`, every holomorphic disc with boundary on $`i(N)` is constant
({forward}`TauCeti.SymplecticForm.exists_eqOn_const_of_mpullback_mem_exactForms`), since any two
primitives of $`\sigma` differ by an exact form on $`V`
({name}`TauCeti.mpullback_mem_exactForms_iff_of_mextDerivₗ_eq`). Combined with Gromov's theorem that
a compact Lagrangian submanifold of $`\mathbb{C}^n` bounds a nonconstant holomorphic disc, these
statements show that such a submanifold has nonzero first real homology and is not exact, so that
$`\mathbb{C}^n` contains no compact exact Lagrangian submanifold.

## Main results

In the namespace {name}`TauCeti.SymplecticForm`:

* {forward (full := TauCeti.SymplecticForm.pathClassIntegral_mpullback_radialPrimitive_pos)}`pathClassIntegral_mpullback_radialPrimitive_pos`:
  along the lifted boundary loop the period of $`i^* \lambda` is positive.
* {forward (full := TauCeti.SymplecticForm.mk_mpullback_radialPrimitive_ne_zero)}`mk_mpullback_radialPrimitive_ne_zero`:
  the de Rham class of $`i^* \lambda` is nonzero.
* {forward (full := TauCeti.SymplecticForm.exists_loopClass_ne_zero_of_mem_range)}`exists_loopClass_ne_zero_of_mem_range`:
  a smoothly embedded isotropic submanifold containing the boundary of a nonconstant holomorphic
  disc carries a loop, lifting the boundary loop, with positive period and nonzero class in real
  homology.
* {forward (full := TauCeti.SymplecticForm.mk_mpullback_radialPrimitive_ne_zero_of_mem_range)}`mk_mpullback_radialPrimitive_ne_zero_of_mem_range`:
  for such a submanifold the de Rham class of $`i^* \lambda` is nonzero.
* {forward (full := TauCeti.SymplecticForm.exists_eqOn_const_of_mpullback_mem_exactForms)}`exists_eqOn_const_of_mpullback_mem_exactForms`:
  a holomorphic disc with boundary on a smoothly embedded submanifold which is exact for some
  primitive of $`\sigma` is constant.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347 (compact Lagrangian submanifolds of $`\mathbb{C}^n` and exactness).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, §4.1 (area and exactness).
-/

public section

open Complex Function Metric Set
open scoped Real Manifold ContDiff
open TauCeti.HurewiczOne Manifold

namespace TauCeti

namespace SymplecticForm

/- The scoped `ContDiff` notation makes `ω` a notation, so the symplectic form is called `σ` in
this file. -/

section LiftedBoundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SymplecticForm V} {u : ℂ → V} {z₀ : ℂ} {b : ℝ} {J : V → AlmostComplexStructure V}
  {E' H' : Type*} {N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [IsManifold I' ∞ N] {i : N → V} {c : ℝ → N}

/-- *The boundary loop of a nonconstant holomorphic disc has positive period.* Let {lean}`u` be a
nonconstant holomorphic disc, $`C^2` on the open disc $`\|z - z_0\| < b` and $`C^1` up to its
boundary circle, whose target structure is tamed by {lean}`σ` along its image. If its boundary loop
lifts along a smooth isotropic map $`i : N \to V` to a $`C^1` curve {lean}`c`,
$`u(z_0 + b e^{i\theta}) = i(c(\theta))` for $`\theta \in [-\pi, \pi]`, which traces a loop
{lean}`γ`, then the period of the closed form $`i^* \lambda` along {lean}`γ` is positive: it is the
symplectic area of {lean}`u`. -/
theorem pathClassIntegral_mpullback_radialPrimitive_pos
    (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    (hhol : ∀ z ∈ ball z₀ b,
      IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) J u z)
    (htame : ∀ z ∈ ball z₀ b, σ.Tames (J (u z)))
    (hne : ¬∃ x, EqOn u (fun _ ↦ x) (closedBall z₀ b))
    (hi : ContMDiff I' 𝓘(ℝ, V) ∞ i) (hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap z₀ b θ) = i (c θ))
    {x : N} {γ : Path x x} (hγ : ∀ t : unitInterval, γ t = c (2 * π * t - π)) :
    0 < pathClassIntegral (mpullback I' 𝓘(ℝ, V) i σ.radialPrimitive.val) (.mk γ) := by
  obtain ⟨hsmooth, hclosed⟩ :=
    σ.isSmoothForm_mpullback_radialPrimitive_and_mextDeriv_eq_zero hi hiso
  rw [pathClassIntegral_mk_eq_pathIntegral_of_eq_mul_add hsmooth hclosed hc
    (a := -π) (b := π) fun t ↦ by rw [hγ t]; ring_nf]
  exact pathIntegral_mpullback_radialPrimitive_pos hu hu₁ hhol htame
    (fun θ _ ↦ (hi (c θ)).mdifferentiableAt (by simp))
    (fun θ _ ↦ (hc θ).mdifferentiableAt one_ne_zero) hbd hne

/-- *The form $`i^* \lambda` is not exact.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.pathClassIntegral_mpullback_radialPrimitive_pos`, the de Rham class of
the closed form $`i^* \lambda` in $`H^1_{dR}(N)` is nonzero, since its period along the lifted
boundary loop is positive while exact forms have no periods. -/
theorem mk_mpullback_radialPrimitive_ne_zero (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z)
    (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    (hhol : ∀ z ∈ ball z₀ b,
      IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) J u z)
    (htame : ∀ z ∈ ball z₀ b, σ.Tames (J (u z)))
    (hne : ¬∃ x, EqOn u (fun _ ↦ x) (closedBall z₀ b))
    (hi : ContMDiff I' 𝓘(ℝ, V) ∞ i) (hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I' 1 c) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap z₀ b θ) = i (c θ))
    {x : N} {γ : Path x x} (hγ : ∀ t : unitInterval, γ t = c (2 * π * t - π)) :
    deRhamCohomology.mk I' 1 ⟨SmoothForm.mpullback i hi σ.radialPrimitive,
      (σ.isClosed_mpullback_radialPrimitive hi hiso).mem_closedForms⟩ ≠ 0 := by
  have hpos :=
    pathClassIntegral_mpullback_radialPrimitive_pos hu hu₁ hhol htame hne hi hiso hc hbd hγ
  rw [Ne, deRhamCohomology.mk_eq_zero_iff]
  intro hexact
  have h := congr($(homologyPeriodHom_eq_zero_of_mem_exactForms hexact)
    (H₁AddEquivHomology ℤ (.of N) (loopClass ℤ (X := .of N) γ)))
  rw [homologyPeriodHom_loopClass, SmoothForm.coe_mpullback] at h
  exact hpos.ne' h

end LiftedBoundary

section EmbeddedBoundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SymplecticForm V} {u : ℂ → V} {z₀ : ℂ} {b : ℝ} {J : V → AlmostComplexStructure V}
  {E' H' : Type*} {N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [IsManifold I' ∞ N] {i : N → V}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E'] [T2Space N] [IsManifold I' ∞ N] in
/-- The boundary loop of a disc, nonconstant on its closed disc and $`C^1` up to its boundary
circle, whose boundary lies on a smoothly embedded submanifold $`i : N \to V`, lifts along {lean}`i`
to a $`C^1` curve $`c` in {lean}`N`, which traces the loop $`t \mapsto c(2\pi t - \pi)` over one
turn. -/
private theorem exists_contMDiff_lift_circleMap (hne : ¬∃ x, EqOn u (fun _ ↦ x) (closedBall z₀ b))
    (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b)) (hi : IsSmoothEmbedding I' 𝓘(ℝ, V) ∞ i)
    (hbd : ∀ θ, u (circleMap z₀ b θ) ∈ range i) :
    ∃ c : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) I' 1 c ∧ (∀ θ, u (circleMap z₀ b θ) = i (c θ)) ∧
      ∃ γ : Path (c (-π)) (c (-π)), ∀ t : unitInterval, γ t = c (2 * π * t - π) := by
  -- A closed disc of nonpositive radius is at most a point, on which `u` is constant.
  have hb : 0 < b := lt_of_not_ge fun hb ↦
    hne (Function.IsConstOn.of_subsingleton (subsingleton_closedBall z₀ hb) u).exists_eqOn_const
  choose c hc using hbd
  have hlift (θ : ℝ) : u (circleMap z₀ b θ) = i (c θ) := (hc θ).symm
  -- A curve into a smoothly embedded submanifold is `C¹` when its image in `V` is.
  have hcd : ContMDiff 𝓘(ℝ, ℝ) I' 1 c := by
    refine ((hi.of_le (by simp)).contMDiff_iff_comp).2 ?_
    rw [show i ∘ c = fun θ ↦ u (circleMap z₀ b θ) from funext hc]
    exact contMDiff_iff_contDiff.mpr
      (hu₁.comp_contDiff (contDiff_circleMap z₀ b) (circleMap_mem_closedBall z₀ hb.le))
  -- The boundary circle closes up after one turn, and `i` is injective, so `c` does too.
  have hloop : c (2 * π * 1 - π) = c (-π) := hi.isEmbedding.injective <| by
    rw [← hlift, ← hlift, show 2 * π * 1 - π = -π + 2 * π by ring, periodic_circleMap]
  exact ⟨c, hcd, hlift, Path.ofLine (f := fun t ↦ c (2 * π * t - π))
    (hcd.continuous.comp (by fun_prop)).continuousOn (by simp) hloop, fun t ↦ by simp [Path.ofLine]⟩

/-- *An isotropic submanifold bounding a nonconstant holomorphic disc carries a loop that is nonzero
in real homology.* Let $`i : N \to V` be a smoothly embedded isotropic submanifold, such as a
compact Lagrangian submanifold of $`\mathbb{C}^n`, and let {lean}`u` be a nonconstant holomorphic
disc, $`C^2` on the open disc $`\|z - z_0\| < b` and $`C^1` up to its boundary circle, with target
structure tamed by {lean}`σ` along its image and boundary loop on $`i(N)`. Then the boundary loop
lifts to a loop $`\gamma` in {lean}`N` on which $`i^* \lambda` has positive period, and whose class
in $`H_1(N; \mathbb{R})` is nonzero. -/
theorem exists_loopClass_ne_zero_of_mem_range (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z)
    (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    (hhol : ∀ z ∈ ball z₀ b,
      IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) J u z)
    (htame : ∀ z ∈ ball z₀ b, σ.Tames (J (u z)))
    (hne : ¬∃ x, EqOn u (fun _ ↦ x) (closedBall z₀ b))
    (hi : IsSmoothEmbedding I' 𝓘(ℝ, V) ∞ i)
    (hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i)
    (hbd : ∀ θ, u (circleMap z₀ b θ) ∈ range i) :
    ∃ (x : N) (γ : Path x x), (∀ t : unitInterval, i (γ t) = u (circleMap z₀ b (2 * π * t - π))) ∧
      0 < pathClassIntegral (mpullback I' 𝓘(ℝ, V) i σ.radialPrimitive.val) (.mk γ) ∧
      loopClass ℝ (X := .of N) γ ≠ 0 := by
  obtain ⟨c, hc, hlift, γ, hγ⟩ := exists_contMDiff_lift_circleMap hne hu₁ hi hbd
  exact ⟨c (-π), γ, fun t ↦ by rw [hγ, hlift],
    pathClassIntegral_mpullback_radialPrimitive_pos hu hu₁ hhol htame hne hi.contMDiff hiso hc
      (fun θ _ ↦ hlift θ) hγ,
    fun h0 ↦ hne (exists_eqOn_const_of_loopClass_eq_zero hu hu₁ hhol htame hi.contMDiff hiso hc
      (fun θ _ ↦ hlift θ) hγ h0)⟩

/-- *An isotropic submanifold bounding a nonconstant holomorphic disc is not exact.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.exists_loopClass_ne_zero_of_mem_range`, the de Rham
class of the closed form $`i^* \lambda` in $`H^1_{dR}(N)` is nonzero. -/
theorem mk_mpullback_radialPrimitive_ne_zero_of_mem_range
    (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    (hhol : ∀ z ∈ ball z₀ b,
      IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) J u z)
    (htame : ∀ z ∈ ball z₀ b, σ.Tames (J (u z)))
    (hne : ¬∃ x, EqOn u (fun _ ↦ x) (closedBall z₀ b))
    (hi : IsSmoothEmbedding I' 𝓘(ℝ, V) ∞ i)
    (hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i)
    (hbd : ∀ θ, u (circleMap z₀ b θ) ∈ range i) :
    deRhamCohomology.mk I' 1 ⟨SmoothForm.mpullback i hi.contMDiff σ.radialPrimitive,
      (σ.isClosed_mpullback_radialPrimitive hi.contMDiff hiso).mem_closedForms⟩ ≠ 0 := by
  obtain ⟨c, hc, hlift, γ, hγ⟩ := exists_contMDiff_lift_circleMap hne hu₁ hi hbd
  exact mk_mpullback_radialPrimitive_ne_zero hu hu₁ hhol htame hne hi.contMDiff hiso hc
    (fun θ _ ↦ hlift θ) hγ

/-- *Holomorphic discs with boundary on an exact submanifold are constant.* Let $`i : N \to V` be a
smoothly embedded submanifold which is exact for some primitive of {lean}`σ`: there is a smooth
one-form {lean}`α` on {lean}`V` with $`d\alpha = \sigma` for which the closed form $`i^* \alpha` is
exact, such as $`\alpha = \lambda` for an exact Lagrangian submanifold. Then every holomorphic disc,
$`C^2` on the open disc $`\|z - z_0\| < b` and $`C^1` up to its boundary circle, with target
structure tamed by {lean}`σ` along its image and boundary loop on $`i(N)`, is constant on the closed
disc. The choice of primitive does not matter, since two primitives of {lean}`σ` differ by an exact
form on {lean}`V`.
-/
theorem exists_eqOn_const_of_mpullback_mem_exactForms {α : SmoothForm 𝓘(ℝ, V) V ℝ 1}
    (hα : mextDerivₗ 𝓘(ℝ, V) 1 α = σ.constSmooth) (hu : ∀ z ∈ ball z₀ b, ContDiffAt ℝ 2 u z)
    (hu₁ : ContDiffOn ℝ 1 u (closedBall z₀ b))
    (hhol : ∀ z ∈ ball z₀ b,
      IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) J u z)
    (htame : ∀ z ∈ ball z₀ b, σ.Tames (J (u z)))
    (hi : IsSmoothEmbedding I' 𝓘(ℝ, V) ∞ i)
    (hexact : SmoothForm.mpullback i hi.contMDiff α ∈ exactForms I' N 1)
    (hbd : ∀ θ, u (circleMap z₀ b θ) ∈ range i) :
    ∃ x, EqOn u (fun _ ↦ x) (closedBall z₀ b) := by
  by_contra hne
  -- A primitive with exact pullback makes `i` isotropic, and `i^* λ` is then exact as well.
  have hiso : (isNondegenerate_constSmooth σ).IsIsotropicMap I' i := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hi.contMDiff, ← hα,
      ← SmoothForm.mextDerivₗ_mpullback]
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero I' _).mp (exactForms_le_closedForms I' 1 hexact)
  refine mk_mpullback_radialPrimitive_ne_zero_of_mem_range hu hu₁ hhol htame hne hi hiso hbd
    ((deRhamCohomology.mk_eq_zero_iff _ _ _).mpr ?_)
  exact (mpullback_mem_exactForms_iff_of_mextDerivₗ_eq
    (hα.trans σ.mextDerivₗ_radialPrimitive.symm) hi.contMDiff).mp hexact

end EmbeddedBoundary

end SymplecticForm

end TauCeti
