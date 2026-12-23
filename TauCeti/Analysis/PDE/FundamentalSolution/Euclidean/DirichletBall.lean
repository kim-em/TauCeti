/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirichlet problem on a ball via the Newtonian potential

Let $`B = B(z, R) \subseteq \mathbb{R}^n` be a ball in any dimension $`n \ge 1`. If $`v` is a
classical solution of $`-\Delta v = f` in $`B`, of class $`C^2` in $`B` and continuous on its
closure, and $`h` is harmonic in $`B`, continuous on its closure and equal to $`v` on the sphere,
then $`v - h` is the classical solution of $`-\Delta u = f` in $`B`, $`u = 0` on $`\partial B`. This
file shows that $`v - h` is the weak solution: the unique $`u \in H^1_0(B)` with
$`\int_B \nabla v \cdot \nabla u = \int_B f v` for every $`v \in H^1_0(B)`
({name}`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`) agrees almost
everywhere with $`v - h`. The comparison rests on
{name}`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_of_contDiffOn`: a function of class $`C^2`
inside a bounded domain, continuous up to the boundary and vanishing there, is the weak solution of
the Dirichlet problem for its own Laplacian.

The main special case is $`n = 1` or $`n \ge 3` and $`f` of class $`C^2` with compact support, with
$`v = G_n \star f` the Newtonian potential: the weak solution is $`G_n \star f - h` for the harmonic
function $`h` on $`B` with boundary values $`G_n \star f` on the sphere. Such an $`h` exists, given
by the Poisson integral
({name}`TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`). So the variational
solution produced by Lax--Milgram, the Newtonian potential, and the Poisson integral describe the
same function. In dimension $`2` the general comparison applies to the logarithmic potential
instead.

## Main declarations

* {forward}`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_sub_of_laplacian_eq_neg`: the weak
  solution on a ball is $`v - h` for every classical solution $`v` of $`-\Delta v = f` in the ball
  and every harmonic $`h` with the boundary values of $`v`; this is the form used for kernels other
  than $`G_n`.
* {forward}`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_newtonianKernel_convolution_sub`: the
  weak solution on a ball is $`G_n \star f - h` for every harmonic $`h` with boundary values
  $`G_n \star f`.
* {forward}`TauCeti.PDE.IsWeakSolutionDirichlet.exists_harmonicOnNhd_value_ae_eq`: such an $`h`
  exists.

## References

* L. C. Evans, _Partial Differential Equations_, Section 2.2.1 (the Newtonian potential), Section
  2.2.4 (Green's function) and Section 6.2 (weak solutions).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 2.5 and Theorem 8.3.
-/

public section

namespace TauCeti

namespace PDE

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Convolution

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))}
  {R : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
  {u : W1p0 volume Omega 2}

/-- *The weak solution of Poisson's equation on a ball is a corrected classical solution.* Let
{lean}`v` be of class $`C^2` on the ball $`B = B(z, R)` and continuous on its closure, with
$`-\Delta v = f` in $`B`, and let {lean}`h` be harmonic on $`B`, continuous on its closure and equal
to {lean}`v` on the sphere. If $`u \in H^1_0(B)` is the weak solution of $`-\Delta u = f` in $`B`,
$`u = 0` on $`\partial B`, then $`u = v - h` almost everywhere on $`B`. The function {lean}`v` is
typically a Newtonian potential of {lean}`f`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_sub_of_laplacian_eq_neg
    {v h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : ContDiffOn ℝ 2 v (ball z R))
    (hvc : ContinuousOn v (closedBall z R)) (hΔ : ∀ x ∈ ball z R, Δ v x = -f x)
    (hh : HarmonicOnNhd h (ball z R)) (hhc : ContinuousOn h (closedBall z R))
    (hhv : EqOn h v (sphere z R))
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball z R)
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] v - h := by
  rcases le_or_gt R 0 with hR | hR
  · -- The ball is empty, and there is nothing to prove.
    refine (ae_restrict_iff' Omega.isOpen.measurableSet).2 (ae_of_all _ fun x hx => ?_)
    rw [hΩ, ball_eq_empty.2 hR] at hx
    exact absurd hx (notMem_empty x)
  have hΔ' : ∀ x ∈ ball z R, Δ (v - h) x = -f x := fun x hx => by
    rw [(hv.contDiffAt (isOpen_ball.mem_nhds hx)).laplacian_sub (hh x hx).1, hΔ x hx,
      (hh x hx).2.eq_of_nhds, Pi.zero_apply, sub_zero]
  refine hu.value_ae_eq_of_contDiffOn hΩ.le ?_ ?_ ?_ ?_
  · rw [hΩ]
    exact hv.sub fun x hx => (hh x hx).1.contDiffWithinAt
  · rw [hΩ, closure_ball z hR.ne']
    exact hvc.sub hhc
  · intro x hx
    rw [hΩ, frontier_ball z hR.ne'] at hx
    rw [Pi.sub_apply, hhv hx, sub_self]
  · filter_upwards [hg, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    rw [hx, Pi.neg_apply, hΔ' x (hΩ ▸ hxΩ), neg_neg]

/-- *The weak solution of Poisson's equation on a ball is the corrected Newtonian potential.* Let
$`n \ne 1`, so that the dimension $`n + 1` is $`1` or at least $`3`, let {lean}`f` be of class
$`C^2` with compact support on $`\mathbb{R}^{n+1}`, and let {lean}`h` be harmonic on the ball
$`B(z, R)`, continuous on its closure and equal to the Newtonian potential $`G \star f` on the
sphere. If $`u \in H^1_0(B)` is the weak solution of $`-\Delta u = f` in $`B`, $`u = 0` on
$`\partial B`, then $`u = G \star f - h` almost everywhere on $`B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_newtonianKernel_convolution_sub (hn : n ≠ 1)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hh : HarmonicOnNhd h (ball z R)) (hhc : ContinuousOn h (closedBall z R))
    (hhG : EqOn h (newtonianKernel (n + 1) ⋆ f) (sphere z R))
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball z R)
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        newtonianKernel (n + 1) ⋆ f - h := by
  have hv := contDiff_newtonianKernel_convolution (n := n + 1) hf hc
  exact hu.value_ae_eq_sub_of_laplacian_eq_neg hv.contDiffOn hv.continuous.continuousOn
    (fun x _ => congrFun (laplacian_newtonianKernel_convolution (by omega) (by omega) hf hc) x)
    hh hhc hhG hΩ hg

/-- *The Dirichlet problem for Poisson's equation on a ball.* Let $`n \ne 1`, so that the dimension
$`n + 1` is $`1` or at least $`3`, and let {lean}`f` be of class $`C^2` with compact support on
$`\mathbb{R}^{n+1}`. The weak solution $`u \in H^1_0(B)` of $`-\Delta u = f` in the ball
$`B = B(z, R)`, $`u = 0` on $`\partial B`, is the Newtonian potential corrected by a harmonic
function: there is $`h`, harmonic on $`B`, continuous on its closure and equal to $`G \star f` on
the sphere, with $`u = G \star f - h` almost everywhere on $`B`. -/
theorem IsWeakSolutionDirichlet.exists_harmonicOnNhd_value_ae_eq (hn : n ≠ 1)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball z R)
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HarmonicOnNhd h (ball z R) ∧
      ContinuousOn h (closedBall z R) ∧ EqOn h (newtonianKernel (n + 1) ⋆ f) (sphere z R) ∧
      W1p.value (u : W1p volume Omega 2)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          newtonianKernel (n + 1) ⋆ f - h := by
  obtain ⟨h, hh, hhc, hhG⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (contDiff_newtonianKernel_convolution (n := n + 1) hf hc).continuous.continuousOn
  exact ⟨h, hh, hhc, hhG,
    hu.value_ae_eq_newtonianKernel_convolution_sub hn hf hc hh hhc hhG hΩ hg⟩

end PDE

end TauCeti
