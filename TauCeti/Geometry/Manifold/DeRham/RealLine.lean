/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactly supported de Rham cohomology of the real line

Integration identifies the top compactly supported de Rham cohomology of the real line with
$`\mathbb{R}`: for every orientation $`o` of $`\mathbb{R}`, integration
$`H^1_c(\mathbb{R}) \to \mathbb{R}` is bijective
({forward}`TauCeti.compactlySupportedDeRhamCohomology.bijective_integral_real`). Together with the
vanishing of $`H^0_c` on preconnected noncompact manifolds
({name}`TauCeti.subsingleton_compactlySupportedDeRhamCohomology_zero`) and above the dimension
({name}`TauCeti.subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt`), this computes
$`H^\bullet_c(\mathbb{R})` in every degree. Compact supports are not homotopy invariant, so this is
not a consequence of the vanishing of $`H^\bullet_{dR}(\mathbb{R})` in positive degrees. This is the
one-dimensional case of the top compactly supported cohomology of every finite-dimensional real
normed space,
{name (scope := "TauCeti.Geometry.Manifold.DeRham.Euclidean")}`TauCeti.finrank_compactlySupportedDeRhamCohomology_normedSpace`,
whose proof uses it for $`n = 1`.

Injectivity is the heart of the matter: a compactly supported $`1`-form $`\varphi` on $`\mathbb{R}`
with integral zero is the differential of a compactly supported function
({forward}`TauCeti.mem_exactCompactlySupportedForms_one_real`). By the Poincaré lemma
$`\varphi = dF` for some smooth $`F`; by the fundamental theorem of calculus $`F` is constant on
each of the two components of the complement of a large interval containing the support of
$`\varphi`, and the two constants differ by the integral of $`\varphi`. When that integral vanishes,
$`F` minus the common constant is compactly supported. Surjectivity comes from a normalized bump
function times $`dx` ({name}`TauCeti.compactlySupportedDeRhamCohomology.surjective_integral`).

## Main declarations

* {forward}`TauCeti.mem_exactCompactlySupportedForms_one_real`: a compactly supported $`1`-form on
  $`\mathbb{R}` with integral zero is compactly supported exact.
* {forward}`TauCeti.compactlySupportedDeRhamCohomology.bijective_integral_real`: integration
  $`H^1_c(\mathbb{R}) \to \mathbb{R}` is bijective, for either orientation of $`\mathbb{R}`.
* {forward}`TauCeti.compactlySupportedDeRhamCohomology.integral_mk_funSMulₗ_realLineCoordForm`: for
  compactly supported smooth $`g`, the class of $`g\,dx` integrates to $`\int g`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 17, section *Cohomology with
  Compact Support*, the case $`n = 1` of Lemma 17.27.
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, GTM 82, §1 and §4.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

/-- *The compactly supported Poincaré lemma on the line.* A compactly supported $`1`-form on
$`\mathbb{R}` (automatically closed, as every $`1`-form on the line is) whose integral against
Lebesgue measure vanishes is the exterior derivative of a compactly supported function. -/
theorem mem_exactCompactlySupportedForms_one_real {φ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1}
    (hφ : φ ∈ compactlySupportedForms 𝓘(ℝ, ℝ) ℝ 1)
    (h : ∫ t, φ.val t (fun _ ↦ 1) = 0) :
    φ ∈ exactCompactlySupportedForms 𝓘(ℝ, ℝ) ℝ 1 := by
  have hc := (mem_compactlySupportedForms _).mp hφ
  have hcl := mem_closedForms_of_finrank_le 𝓘(ℝ, ℝ) (by simp) φ
  -- A primitive `g` of `φ`, by the Poincaré lemma on `ℝ`.
  rw [← exactForms_succ_eq_closedForms_normedSpace, exactForms_succ] at hcl
  obtain ⟨g, hg⟩ := hcl
  have hdg : mextDeriv g.val = φ.val := by rw [← mextDerivₗ_apply, hg]
  -- The support of `φ` lies in `[-r, r]`.
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hφ0 (t : ℝ) (ht : r < |t|) : φ.val t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hr h
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith
  -- The fundamental theorem of calculus for the function `F` of `g`.
  set F : ℝ → ℝ := fun x ↦ g.val x 0
  have hF (a b : ℝ) : ∫ t in a..b, φ.val t (fun _ ↦ 1) = F b - F a := by
    rw [← mpullback_id φ.val, ← pathIntegral_eq_integral_mpullback, ← hdg]
    exact pathIntegral_mextDeriv (g.isSmoothForm.of_le (by simp)) contMDiff_id a b
  -- `F` is constant, equal to `F R`, outside `[-r, r]`, because `φ` has integral zero.
  set R := |r| + 1
  have hR : r < |R| := by rw [abs_of_pos (by positivity)]; linarith [le_abs_self r]
  have hFc (x : ℝ) (hx : r < |x|) : F x = F R :=
    intervalIntegral.eq_of_integral_eq_sub hF (fun t ht ↦ by simp [hφ0 t ht]) h hx hR
  -- Subtracting the constant `F R` from `g` gives a compactly supported primitive.
  rw [← hg]
  refine mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const _ (isCompact_closedBall 0 r)
    Metric.isClosed_closedBall fun x hx ↦ hFc x ?_
  rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx

/-- Integration $`H^1_c(\mathbb{R}) \to \mathbb{R}` against the standard orientation is bijective.
-/
private theorem bijective_integral_standard :
    Function.Bijective (compactlySupportedDeRhamCohomology.integral Manifold.Orientation.real) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_,
    compactlySupportedDeRhamCohomology.surjective_integral Manifold.Orientation.real⟩
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective _ 1 x
  have hφ := (mem_compactlySupportedClosedForms _).mp φ.property
  rw [compactlySupportedDeRhamCohomology.integral_mk,
    integralTopForm_real_eq_integral (φ.val.isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms _).mp hφ.1)] at hx
  exact (compactlySupportedDeRhamCohomology.mk_eq_zero_iff _ 1 φ).mpr
    (mem_exactCompactlySupportedForms_one_real hφ.1 hx)

/-- *Top compactly supported cohomology of the line.* For either orientation {lean}`o` of
$`\mathbb{R}`, integration $`H^1_c(\mathbb{R}) \to \mathbb{R}` is bijective. -/
theorem compactlySupportedDeRhamCohomology.bijective_integral_real
    (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ (Fin 1)) :
    Function.Bijective (compactlySupportedDeRhamCohomology.integral o) := by
  obtain ⟨hi, hs⟩ := bijective_integral_standard
  rcases Manifold.Orientation.eq_or_eq_neg o Manifold.Orientation.real with rfl | rfl
  · exact ⟨hi, hs⟩
  · rw [compactlySupportedDeRhamCohomology.integral_neg]
    exact ⟨fun x y hxy ↦ hi (neg_injective hxy),
      fun y ↦ (hs (-y)).imp fun x hx ↦ by simp [hx]⟩

/-- For compactly supported smooth {lean}`g`, the one-form $`g\,dx` of the line is compactly
supported and closed. -/
theorem funSMulₗ_realLineCoordForm_mem_compactlySupportedClosedForms {g : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯}
    (hgc : HasCompactSupport g) :
    SmoothForm.funSMulₗ g SmoothForm.realLineCoordForm ∈
      compactlySupportedClosedForms 𝓘(ℝ) ℝ 1 := by
  refine (mem_compactlySupportedClosedForms _).mpr ⟨(mem_compactlySupportedForms _).mpr ?_,
    mem_closedForms_of_finrank_le 𝓘(ℝ) (by simp) _⟩
  rw [SmoothForm.coe_funSMulₗ]
  exact hgc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)

/-- For compactly supported smooth {lean}`g`, the integral of the class of $`g\,dx` in
$`H^1_c(\mathbb{R})` against the standard orientation is $`\int g`. -/
theorem compactlySupportedDeRhamCohomology.integral_mk_funSMulₗ_realLineCoordForm
    {g : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯} (hgc : HasCompactSupport g) :
    compactlySupportedDeRhamCohomology.integral Manifold.Orientation.real
        (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ) 1
          ⟨_, funSMulₗ_realLineCoordForm_mem_compactlySupportedClosedForms hgc⟩) =
      ∫ r, g r := by
  rw [compactlySupportedDeRhamCohomology.integral_mk, integralTopForm_real_eq_integral
    (SmoothForm.isSmoothForm _ |>.of_le (by simp)) ((mem_compactlySupportedForms _).mp
      ((mem_compactlySupportedClosedForms _).mp
        (funSMulₗ_realLineCoordForm_mem_compactlySupportedClosedForms hgc)).1)]
  simp only [SmoothForm.coe_funSMulₗ, FunLike.coe_smul, Pi.smul_apply,
    SmoothForm.realLineCoordForm_apply]
  -- The value of `g dx` on the unit vector `1` is `g r • 1 = g r`.
  exact congrArg (fun f : ℝ → ℝ ↦ ∫ r, f r) (funext fun r ↦ mul_one (g r))

end TauCeti
