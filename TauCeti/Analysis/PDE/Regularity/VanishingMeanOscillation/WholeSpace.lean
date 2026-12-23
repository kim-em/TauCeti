/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.HomogeneousSobolev
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.Sobolev.D1p0.Restriction
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# The whole-space $`W^{1,p}` estimate for coefficients of small BMO seminorm, $`1 < p < \infty`

Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with
constants $`0 < \lambda \le \Lambda`, neither symmetric nor continuous in general, whose field of
operators $`x \mapsto a(x)` has BMO seminorm ({name}`TauCeti.bmoSeminorm`) at most a threshold
$`\delta`: its mean oscillation is small on balls of every radius. Let $`u` be a finite-energy weak
solution of

$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in $`\mathbb{R}^{n+1}`,

that is an element of the homogeneous Sobolev space $`D^{1,2}(\mathbb{R}^{n+1})`
({name}`TauCeti.D1p0`), recorded by its gradient field, with
$`\int \langle a \nabla u, \nabla \varphi \rangle = \int \langle G, \nabla \varphi \rangle` for
every test function $`\varphi`, where $`G \in L^2`. This file proves, for every $`1 < p < \infty`,
that $`G \in L^p` implies $`\nabla u \in L^p` with

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p}`,

where $`C` and $`\delta > 0` depend only on $`n`, $`p`, $`\lambda` and $`\Lambda`
({forward (full := TauCeti.PDE.exists_memLp_and_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_bmoSeminorm_le)}`exists_memLp_and_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_bmoSeminorm_le`,
in the namespace TauCeti.PDE). Nothing is assumed about the integrability of $`\nabla u` beyond
$`L^2`: membership in $`L^p` is part of the conclusion. This is the small-BMO whole-space form of Di
Fazio's and Auscher–Qafsaoui's $`W^{1,p}` estimate, on both sides of $`p = 2`; coefficients of
vanishing mean oscillation, whose oscillation is small only below some radius, are not covered. The
a priori estimate
{name}`TauCeti.PDE.exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le`
covers $`2 < p < \infty` only, and only for solutions already known to have $`\nabla u \in L^p`.

## The argument

* *$`2 < p < \infty`.* On every ball $`B(0, R)` the solution is the gradient of a function in $`H^1`
  of the ball ({name}`TauCeti.D1p0.exists_w1p_gradient_ae_eq`) that solves the same equation there.
  The interior regularity theorem for coefficients of small mean oscillation below the radius $`4R`
  ({name}`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le`) applies at every
  radius, since the VMO modulus of $`a` is at most its BMO seminorm, and gives
  $`\|\nabla u\|_{L^p(B(0, R/2))} \le C (\|G\|_{L^p} + |B(0, R)|^{1/p - 1/2} \|\nabla u\|_{L^2})`.
  The exponent $`1/p - 1/2` is negative, so the last term vanishes as $`R \to \infty`, and Fatou's
  lemma gives the global estimate ({name}`TauCeti.eLpNorm_le_of_forall_eLpNorm_restrict_ball_le`).
* *$`p = 2`.* This is the energy estimate $`\lambda \|\nabla u\|_{L^2} \le \|G\|_{L^2}`
  ({name}`TauCeti.PDE.mul_norm_le_of_forall_integral_matrixBilinearForm_eq_integral_inner`).
* *$`1 < p < 2`, by duality.* Let $`p'` be the Hölder conjugate exponent, so $`p' > 2`. A bounded
  field $`H` vanishing off a set of finite measure lies in $`L^2 \cap L^{p'}`, and the adjoint
  problem $`-\partial_i((a^T)^{ij} \partial_j w) = -\operatorname{div} H` has a solution
  $`w \in D^{1,2}(\mathbb{R}^{n+1})`
  ({name}`TauCeti.PDE.existsUnique_forall_integral_matrixBilinearForm_eq_integral_inner`). The
  transposed coefficients are uniformly elliptic with the same constants, and their BMO seminorm is
  that of $`a`, since the operator of $`A^T` is the adjoint of that of $`A`
  ({name}`Matrix.bmoSeminorm_toEuclideanCLM_transpose`). So the case $`p' > 2` gives
  $`\|\nabla w\|_{L^{p'}} \le C \|H\|_{L^{p'}}`. Testing the two equations with each other
  ({name}`TauCeti.PDE.integral_inner_eq_integral_inner_of_forall_transpose`),
  $`\int \langle \nabla u, H \rangle = \int \langle a^T \nabla w, \nabla u \rangle = \int \langle a \nabla u, \nabla w \rangle = \int \langle G, \nabla w \rangle`,
  which is at most $`\|G\|_{L^p} C \|H\|_{L^{p'}}` by Hölder's inequality. Since such fields $`H`
  norm $`L^p`
  ({name (full := MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le)}`AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`),
  this bounds $`\|\nabla u\|_{L^p}`.

## References

* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) *10* (1996), 409–420, Theorem 2.1.
* P. Auscher, M. Qafsaoui, *Observations on $`W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Un. Mat. Ital. B (8) *5* (2002), 487–509, Theorem 1.1.
* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- The gradient field of an element of $`D^{1,2}(\mathbb{R}^{n+1})` is a.e. strongly measurable,
and has finite $`L^2` norm, for Lebesgue measure. -/
private theorem aestronglyMeasurable_and_eLpNorm_ne_top_coe_d1p0
    (u : D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) :
    AEStronglyMeasurable (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))) volume ∧
      eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))) 2 volume ≠ ∞ := by
  have h := And.intro (Lp.aestronglyMeasurable (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))))))
    (Lp.eLpNorm_ne_top (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))))))
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

/-- A weak formulation over the whole space, stated for Lebesgue measure, is the same as its form
over the open set {lean}`(⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))`, in which the
Dirichlet-problem API on $`D^{1,2}` states it. -/
private theorem forall_setIntegral_top_iff {ι : Type*}
    {f g : ι → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    (∀ i, ∫ x in (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), f i x =
        ∫ x in (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), g i x) ↔
      ∀ i, ∫ x, f i x = ∫ x, g i x := by
  simp only [Opens.coe_top, Measure.restrict_univ]

/-- *Whole-space $`W^{1,p}` regularity, $`2 < p < \infty`.* For coefficients of small BMO seminorm,
a finite-energy weak solution of $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` with
$`G \in L^p` has $`\nabla u \in L^p`, with $`\|\nabla u\|_{L^p} \le C \|G\|_{L^p}`. The interior
regularity theorem bounds $`\nabla u` on $`B(0, R/2)` by $`\|G\|_{L^p}` and
$`|B(0, R)|^{1/p - 1/2} \|\nabla u\|_{L^2}`, and the second term vanishes as $`R \to \infty`. -/
private theorem exists_memLp_and_eLpNorm_le_of_two_lt {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume ≤ ENNReal.ofReal δ →
        ∀ (u : D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
                ((u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) x) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp G p volume →
          MemLp (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) p volume ∧
            eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) p volume ≤
              C * eLpNorm G p volume := by
  obtain ⟨C, δ, hδ, hreg⟩ :=
    exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, δ, hδ, fun {a} ha hell hbmo u G hu hG => ?_⟩
  obtain ⟨hgm, hg2⟩ := aestronglyMeasurable_and_eLpNorm_ne_top_coe_d1p0 u
  have hexp : p.toReal⁻¹ - 2⁻¹ < 0 := by
    have hp2 : 2 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by simp) hp_top).2 hp
    linarith [inv_strictAnti₀ two_pos hp2]
  -- The interior estimate on every ball `B(0, R)`, with the norms on the right taken globally.
  refine (fun hle => ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans hp).ne').2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hG.eLpNorm_lt_top)), hle⟩)
    (eLpNorm_le_of_forall_eLpNorm_restrict_ball_le hgm hexp hg2 ENNReal.coe_ne_top
      fun R hR => ?_)
  set B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R, isOpen_ball⟩
  obtain ⟨v, hv⟩ := D1p0.exists_w1p_gradient_ae_eq (le_top : B ≤ ⊤) (convex_ball 0 R)
    isBounded_ball u
  have hvB := energyFormH1_ofTestFunctionₗ_eq_integral_inner_of_gradient_ae_eq
    (le_top : B ≤ ⊤)
    (forall_setIntegral_top_iff.2 hu) hv
  have hle := (hreg (r₀ := 4 * R) ha hell ((vmoModulus_le_bmoSeminorm _ _ _).trans hbmo)
    (Ω := B) (x₀ := 0) hR le_rfl subset_rfl v G hvB (hG.restrict _)).2
  have hvR : W1p.gradient v =ᵐ[volume.restrict (ball 0 R)]
      (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
    simpa only [B, Opens.coe_mk] using hv
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (half_le_self hR.le)) hvR), eLpNorm_congr_ae hvR] at hle
  refine hle.trans ?_
  gcongr
  all_goals exact Measure.restrict_le_self

/-- *The estimate for $`1 < p < 2`, by duality.* The case of the conjugate exponent $`q > 2`,
applied to the transposed coefficients and a bounded datum $`H` of finite-measure support, bounds
$`\int \langle \nabla u, H \rangle = \int \langle G, \nabla w \rangle` by
$`C \|G\|_{L^p} \|H\|_{L^q}`, and such $`H` norm $`L^p`. -/
private theorem exists_memLp_and_eLpNorm_le_of_lt_two {p : ℝ≥0∞} (hp : 1 < p) (hp2 : p < 2)
    (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume ≤ ENNReal.ofReal δ →
        ∀ (u : D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
                ((u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) x) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp G 2 volume →
          eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) p volume ≤
              C * eLpNorm G p volume := by
  set q := p.conjExponent
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  obtain ⟨C, δ, hδ, hreg⟩ := exists_memLp_and_eLpNorm_le_of_two_lt (n := n)
    (ENNReal.HolderConjugate.two_lt hp2) (ENNReal.conjExponent_ne_top hp) lam Lam
  refine ⟨C, δ, hδ, fun {a} ha hell hbmo u G hu hG2 => ?_⟩
  have haT : AEStronglyMeasurable (fun x => (a x)ᵀ) volume :=
    (continuous_id.matrix_transpose).comp_aestronglyMeasurable ha
  have hbmoT : bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)ᵀ) volume ≤
      ENNReal.ofReal δ := by
    rwa [bmoSeminorm_toEuclideanCLM_transpose]
  refine AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le
    (aestronglyMeasurable_and_eLpNorm_ne_top_coe_d1p0 u).1 (𝕜 := ℝ) (q' := q)
    fun H s hs hsupp hH => ?_
  have hH2 : MemLp H 2 volume := hH.mono_exponent_of_measure_support_ne_top hsupp hs le_top
  -- The adjoint problem `-∂ᵢ((aᵀ)ⁱʲ ∂ⱼw) = -div H` has a finite-energy solution `w`.
  obtain ⟨w, hw, -⟩ := existsUnique_forall_integral_matrixBilinearForm_eq_integral_inner
    (Omega := ⊤) (hell.transpose.mono_set (subset_univ _))
    haT.restrict (hH2.restrict _)
  have hw' := forall_setIntegral_top_iff.1 hw
  have hrec := integral_inner_eq_integral_inner_of_forall_transpose (Omega := ⊤) ha.restrict
    (ae_of_all _ fun x => hell.opNorm_matrixBilinearForm_le (mem_univ x)) (hG2.restrict _)
    (hH2.restrict _) (forall_setIntegral_top_iff.2 hu) hw
  simp only [Opens.coe_top, Measure.restrict_univ] at hrec
  rw [hrec]
  calc _ ≤ eLpNorm G p volume * eLpNorm (w : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))))) q volume :=
        enorm_integral_inner_le
    _ ≤ eLpNorm G p volume * (C * eLpNorm H q volume) := by
        gcongr
        exact (hreg haT hell.transpose hbmoT w H hw'
          (hH.mono_exponent_of_measure_support_ne_top hsupp hs le_top)).2
    _ = C * eLpNorm G p volume * eLpNorm H q volume := by ring

/-- *The estimate for $`p = 2`* is the energy estimate
$`\lambda \|\nabla u\|_{L^2} \le \|G\|_{L^2}`. -/
private theorem eLpNorm_coe_d1p0_le_of_uniformlyEllipticOn {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam)
    {u : D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
      ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
          ((u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))))) x) =
        ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hG : MemLp G 2 volume) :
    eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))) 2 volume ≤
      Real.toNNReal lam⁻¹ * eLpNorm G 2 volume := by
  have hlam := hell.pos
  have hen := mul_norm_le_of_forall_integral_matrixBilinearForm_eq_integral_inner
    (Omega := ⊤) (hell.mono_set (subset_univ _))
    ha.restrict (hG.restrict _) (forall_setIntegral_top_iff.2 hu)
  simp only [Opens.coe_top, Measure.restrict_univ] at hen
  have h : ENNReal.ofReal ‖u‖ = eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))))) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    rw [← Submodule.norm_coe, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  rw [ENNReal.ofNNReal_toNNReal, ← h]
  calc ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (lam⁻¹ * (eLpNorm G 2 volume).toReal) :=
        ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hlam).2 hen)
    _ = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (eLpNorm G 2 volume).toReal :=
        ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)
    _ ≤ ENNReal.ofReal lam⁻¹ * eLpNorm G 2 volume := by
        gcongr
        exact ENNReal.ofReal_toReal_le

/-- *The whole-space $`W^{1,p}` estimate for coefficients of small BMO seminorm, $`1 < p < \infty`.*
Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C` and $`\delta > 0`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, whose field of operators has BMO seminorm at most $`\delta`. Let $`u` be an
element of the homogeneous Sobolev space $`D^{1,2}_0(\mathbb{R}^{n+1})` ({name}`TauCeti.D1p0`),
recorded by its gradient field, which solves
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly, that is
$`\int \langle a \nabla u, \nabla \varphi \rangle = \int \langle G, \nabla \varphi \rangle` for
every test function $`\varphi`, with $`G \in L^2 \cap L^p`. Then $`\nabla u \in L^p` and

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p}`.

Neither continuity nor symmetry of $`a` is assumed, and nothing is assumed about the integrability
of $`\nabla u` beyond $`L^2`. For $`p > 2` the estimate comes from interior regularity on large
balls, for $`p = 2` it is the energy estimate, and for $`p < 2` it follows by duality from the case
of the conjugate exponent, applied to the transposed coefficients. -/
theorem exists_memLp_and_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_bmoSeminorm_le
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume ≤ ENNReal.ofReal δ →
        ∀ (u : D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
                ((u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) x) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp G 2 volume → MemLp G p volume →
          MemLp (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) p volume ∧
            eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) p volume ≤
              C * eLpNorm G p volume := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · obtain ⟨C, δ, hδ, h⟩ := exists_memLp_and_eLpNorm_le_of_lt_two (n := n) hp hp2 lam Lam
    refine ⟨C, δ, hδ, fun ha hell hbmo u G hu hG2 hG => ?_⟩
    have hle := h ha hell hbmo u G hu hG2
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hG.eLpNorm_lt_top)), hle⟩
  · refine ⟨Real.toNNReal lam⁻¹, 1, one_pos, fun ha hell _ u G hu hG2 _ => ?_⟩
    have hle := eLpNorm_coe_d1p0_le_of_uniformlyEllipticOn ha hell hu hG2
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hG2.eLpNorm_lt_top)), hle⟩
  · obtain ⟨C, δ, hδ, h⟩ := exists_memLp_and_eLpNorm_le_of_two_lt (n := n) hp2 hp_top lam Lam
    exact ⟨C, δ, hδ, fun ha hell hbmo u G hu _ hG => h ha hell hbmo u G hu hG⟩

end PDE

end TauCeti
