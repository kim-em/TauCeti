/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.EReal
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental solution is superharmonic

Let $`\Phi`, that is {name}`TauCeti.fundamentalSolution` at dimension $`n`, be the fundamental
solution of $`-\Delta` on $`\mathbb{R}^n`, with the value {lean}`(⊤ : EReal)` at the origin. For
$`n \ge 2` it is continuous as an {name}`EReal`-valued function
({name}`TauCeti.continuous_fundamentalSolution`), and for every pole $`a` the function
$`x \mapsto \Phi(x - a)` is superharmonic on every open set
({forward}`TauCeti.isSuperharmonicOn_fundamentalSolution_sub`), in the sense of
{name}`TauCeti.IsSuperharmonicOn`. In the plane this says that $`\log \|x - a\|`, with the value
$`-\infty` at $`a`, is subharmonic, the basic example of a subharmonic function with a pole.

## The argument

Off the pole, $`\Phi(\cdot - a)` agrees with its real kernel $`k`, that is
{name}`TauCeti.fundamentalSolutionKernel` at dimension $`n`,: the Newtonian kernel for $`n \ge 3`
and $`-(2\pi)^{-1} \log \|\cdot\|` for $`n = 2`. The kernel is locally integrable, and for a ball
$`B(x, r)` whose centre is not the pole its average is at most its value at the centre. Outside the
ball this is the mean-value property of the harmonic kernel; when the ball contains the pole it is
Newton's computation of the potential of a uniform ball
({name}`TauCeti.setAverage_ball_newtonianKernel_sub_le`, and
{name}`TauCeti.setAverage_ball_planarNewtonianKernel_sub_le` transported from $`\mathbb{C}` along a
linear isometry). Every continuous minorant of $`\Phi(\cdot - a)` on the closed ball lies below
$`k(\cdot - a)` almost everywhere, so the ball mean is at most this average
({name}`TauCeti.ballMean_le_coe_setAverage_of_ae_le`). At the pole the inequality is trivial, the
value there being {lean}`(⊤ : EReal)`.

In dimension one the value {lean}`(⊤ : EReal)` at the origin is not lower semicontinuous, since the
Newtonian kernel $`-|x| / 2` is bounded near $`0`; this is why $`n \ge 2` is assumed.

## Main statements

* {forward}`TauCeti.fundamentalSolutionKernel_two_eq`: in the plane, the real kernel is the planar
  Newtonian kernel after any linear isometry onto $`\mathbb{C}`.
* {forward}`TauCeti.locallyIntegrable_fundamentalSolutionKernel`: the real kernel is locally
  integrable.
* {forward}`TauCeti.setAverage_ball_fundamentalSolutionKernel_sub_le`: the super-mean-value
  inequality of the real kernel on the balls whose centre is not the pole.
* {forward}`TauCeti.isSuperharmonicOn_fundamentalSolution_sub`: for $`n \ge 2`, $`\Phi(\cdot - a)`
  is superharmonic on every open set.

## References

* D. H. Armitage and S. J. Gardiner, _Classical Potential Theory_, Springer Monographs in
  Mathematics, Springer, 2001, Section 3.1.
* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

variable {n : ℕ}

/-- In the plane, the real kernel of $`\Phi` is the planar Newtonian kernel after any linear
isometry onto $`\mathbb{C}`. -/
theorem fundamentalSolutionKernel_two_eq (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) :
    fundamentalSolutionKernel 2 = planarNewtonianKernel ∘ e := by
  ext v
  simp [fundamentalSolutionKernel_def, planarNewtonianKernel_def, e.norm_map]

/-- *Super-mean-value inequality of the real kernel.* In every dimension, the real kernel $`k`, that
is {name}`TauCeti.fundamentalSolutionKernel` at dimension $`n`, of $`\Phi` dominates its averages
over the balls whose centre is not the pole:
$`\frac{1}{|B(x, r)|}\int_{B(x, r)} k(y - a)\,dy \le k(x - a)` for $`x \ne a`. -/
theorem setAverage_ball_fundamentalSolutionKernel_sub_le
    {x a : EuclideanSpace ℝ (Fin n)} (hxa : x ≠ a) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball x r, fundamentalSolutionKernel n (y - a) ≤
      fundamentalSolutionKernel n (x - a) := by
  rcases eq_or_ne n 2 with rfl | h2
  · -- In the plane, transport Newton's computation for discs from `ℂ`.
    set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    simp_rw [fundamentalSolutionKernel_two_eq e, Function.comp_apply, map_sub,
      planarNewtonianKernel_sub_comm _ (e a)]
    have hpre : e.toHomeomorph.toMeasurableEquiv ⁻¹' ball (e x) r = ball x r := by
      simp [e.preimage_ball]
    have h := setAverage_comp_preimage_of_map_eq_smul (e := e.toHomeomorph.toMeasurableEquiv)
      (μ := volume) (ν := volume) (by simpa using e.measurePreserving.map_eq) one_ne_zero
      ENNReal.one_ne_top (fun z ↦ planarNewtonianKernel (e a - z)) (ball (e x) r)
    rw [hpre] at h
    refine h.le.trans ?_
    exact setAverage_ball_planarNewtonianKernel_sub_le (e.injective.ne hxa.symm) hr
  · simp_rw [fundamentalSolutionKernel_of_ne_two h2, newtonianKernel_sub_comm n _ a]
    exact setAverage_ball_newtonianKernel_sub_le hxa.symm hr

/-- The real kernel {lean}`TauCeti.fundamentalSolutionKernel n` of $`\Phi` is locally integrable in
every dimension. -/
theorem locallyIntegrable_fundamentalSolutionKernel (n : ℕ) :
    LocallyIntegrable (fundamentalSolutionKernel n) := by
  rcases eq_or_ne n 2 with rfl | h2
  · rw [fundamentalSolutionKernel_two_eq Complex.orthonormalBasisOneI.repr.symm]
    exact locallyIntegrable_planarNewtonianKernel_comp _
  · rw [fundamentalSolutionKernel_of_ne_two h2]
    exact locallyIntegrable_newtonianKernel n

/-- *The fundamental solution is superharmonic.* For $`n \ge 2` and any pole {lean}`a`, the function
$`x \mapsto \Phi(x - a)`, equal to {lean}`(⊤ : EReal)` at {lean}`a`, is superharmonic on every open
set $`\Omega \subseteq \mathbb{R}^n`. For $`n = 2` this is the subharmonicity of
$`x \mapsto \log \|x - a\|`, with the value $`-\infty` at {lean}`a`. -/
theorem isSuperharmonicOn_fundamentalSolution_sub (hn : 2 ≤ n) (a : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    IsSuperharmonicOn (fun x ↦ fundamentalSolution n (x - a)) Ω := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- Off the pole the function is the real kernel `k(· - a)`.
  have hcoe : ∀ {y}, y ≠ a →
      fundamentalSolution n (y - a) = fundamentalSolutionKernel n (y - a) :=
    fun hy ↦ fundamentalSolution_eq_coe_fundamentalSolutionKernel (sub_ne_zero.2 hy)
  refine
    { lowerSemicontinuousOn := ((continuous_fundamentalSolution hn).comp
        (continuous_sub_right a)).lowerSemicontinuous.lowerSemicontinuousOn Ω
      ne_bot := fun x _ ↦ ?_
      ballMean_le := fun x r hr _ ↦ ?_
      exists_ne_top := fun x hx ↦ ?_ }
  · rcases eq_or_ne x a with rfl | hxa
    · simp
    · exact hcoe hxa ▸ EReal.coe_ne_bot _
  · rcases eq_or_ne x a with rfl | hxa
    · simp
    -- The pole is a null set, so `k(· - a)` lies above every continuous minorant almost everywhere.
    have hae : ∀ᵐ y ∂(volume.restrict (ball x r)),
        fundamentalSolution n (y - a) ≤ fundamentalSolutionKernel n (y - a) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton a)] with y hy
      exact (hcoe hy).le
    have hint : IntegrableOn (fun y ↦ fundamentalSolutionKernel n (y - a)) (ball x r) :=
      (by simpa only [fundamentalSolutionKernel_sub_comm _ _ a] using
          (locallyIntegrable_fundamentalSolutionKernel n).comp_sub_left a :
        LocallyIntegrable fun y ↦ fundamentalSolutionKernel n (y - a)).integrableOn_isCompact
        (isCompact_closedBall x r) |>.mono_set ball_subset_closedBall
    calc ballMean (fun y ↦ fundamentalSolution n (y - a)) x r
        ≤ ((⨍ y in ball x r, fundamentalSolutionKernel n (y - a) : ℝ) : EReal) :=
          ballMean_le_coe_setAverage_of_ae_le hint hae
      _ ≤ fundamentalSolutionKernel n (x - a) :=
          EReal.coe_le_coe_iff.2 (setAverage_ball_fundamentalSolutionKernel_sub_le hxa hr)
      _ = fundamentalSolution n (x - a) := (hcoe hxa).symm
  · -- The component of `x` is open, so it contains a point other than `a`.
    have hmem : connectedComponentIn Ω x ∈ 𝓝 x :=
      hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
    obtain ⟨y, hy, hyx⟩ := ((eventually_nhdsWithin_of_eventually_nhds hmem).and
      self_mem_nhdsWithin).exists (f := 𝓝[≠] x)
    rcases eq_or_ne x a with rfl | hxa
    · exact ⟨y, hy, hcoe hyx ▸ EReal.coe_ne_top _⟩
    · exact ⟨x, mem_connectedComponentIn hx, hcoe hxa ▸ EReal.coe_ne_top _⟩

end TauCeti
