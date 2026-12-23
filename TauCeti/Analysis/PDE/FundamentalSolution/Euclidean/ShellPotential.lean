/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import scripts.DocRoles

set_option doc.verso true

/-!
# Newton's theorem for a spherical shell

Let $`G_n` = {name}`TauCeti.newtonianKernel` $`n` be the Newtonian kernel of $`\mathbb{R}^n` and let
$`\sigma` be the surface measure {name}`MeasureTheory.Measure.toSphere` of
{name}`MeasureTheory.volume` on the unit sphere $`S`, of total mass $`n \omega_n`. Newton's shell
theorem gives the potential of the uniform measure on the sphere of radius $`R \ge 0`. For $`n > 0`
it is

$`\int_S G_n(x - R \theta) \, d\sigma(\theta) = \max(\|x\|, R)^{2 - n} / (n - 2)`.

Outside the shell the potential is that of the total mass $`\sigma(S)` at the centre, and inside the
shell it is constant, equal to its value at the centre. For $`n = 2` the kernel is $`0`, and the
right side is $`1 / 0 = 0` in Lean; for $`n = 1` the formula is $`-\max(|x|, R)`.

## The argument

Outside the sphere, $`y \mapsto G_n(x - y)` is harmonic on a neighbourhood of the closed ball of
radius $`s`, and the mean-value property on spheres
({name}`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq`) evaluates its sphere integral. Inside
the sphere, write $`x = \rho \eta` with $`\rho = \|x\| < s` and $`\eta` a unit vector. For unit
vectors $`\eta` and $`\theta` the distances $`\|\rho \eta - s \theta\|` and
$`\|s \eta - \rho \theta\|` agree, as both squares are
$`\rho^2 - 2 \rho s \langle \eta, \theta \rangle + s^2`. So the sphere integral of radius $`s` of
$`y \mapsto G_n(x - y)` is the sphere integral of radius $`\rho` of $`y \mapsto G_n(s \eta - y)`,
which is harmonic on a neighbourhood of the closed ball of radius $`\rho`; the mean-value property
gives $`|S| G_n(s \eta)`, which is also the value at the centre.

On the shell, $`\|x\| = s > 0`, take $`t > 1` and $`n \ge 3`. The point $`t x` is outside the shell,
so
$`\int_S G_n(t x - s \theta) \, d\sigma(\theta) = \sigma(S) G_n(t x) = t^{2 - n} \sigma(S) G_n(x)`.
For $`t > 1` the displacement $`t x - s \theta` is not zero and its norm increases with $`t`, so
$`G_n(t x - s \theta)` increases as $`t` decreases to $`1`. At $`t = 1` the displacement is zero for
$`\theta = x / s`, and $`G_n(t x - s \theta)` tends to $`G_n(x - s \theta)` for every
$`\theta \ne x / s`. The point $`x / s` is null for $`\sigma`
({name}`MeasureTheory.Measure.toSphere_singleton`), and the monotone convergence theorem gives the
value $`\sigma(S) G_n(x)` on the shell. For $`n \le 2` the kernel is continuous, and the value on
the shell is the limit of the values at $`t x` as $`t` decreases to $`1`.

## Main declarations

* {forward}`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_lt_norm`,
  {forward}`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_norm_lt`,
  {forward}`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_norm_eq`: Newton's theorems for a
  spherical shell, outside, inside and on the shell.
* {forward}`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_le_norm`: on and outside the
  shell.
* {forward}`TauCeti.toSphere_real_univ_mul_inv_measureReal_ball_mul`,
  {forward}`TauCeti.toSphere_real_univ_mul_newtonianKernel`: the total surface measure
  $`\sigma(S) = n \omega_n` cancels the factor $`n \omega_n` of the kernel,
  $`\sigma(S) G_n(y) = \|y\|^{2 - n} / (n - 2)`.
* {forward}`TauCeti.integral_toSphere_newtonianKernel_smul`: the sphere integral
  $`\int_S G_n(s \theta) \, d\sigma(\theta) = s^{2 - n} / (n - 2)` about the pole.
* {forward}`TauCeti.integral_newtonianKernel_sub_smul_sphere`: Newton's shell theorem in closed
  form.
* {forward}`TauCeti.integrable_toSphere_newtonianKernel_sub_smul`: the shell kernel is integrable on
  the sphere.

## References

* I. Newton, _Philosophiæ Naturalis Principia Mathematica_, Book I, Section XII, Propositions 70
  and 71.
* O. D. Kellogg, _Foundations of Potential Theory_, Springer, 1929, Ch. I, Section 4, pp. 6-8.
* E. H. Lieb, M. Loss, _Analysis_, 2nd ed., Theorem 9.7 (Newton's theorem).
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {n : ℕ}

section Shell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

/-- *Newton's theorem outside a spherical shell.* For $`0 \le s < \|x\|`, the Newtonian potential at
{lean}`x` of the uniform measure on the sphere of radius {lean}`s` about the origin, parametrized by
the unit sphere with the surface measure {lean}`μ.toSphere`, is that of its total mass placed at the
origin: $`\int_S G_n(x - s \theta) \, d\theta = |S| G_n(x)`. -/
theorem integral_toSphere_newtonianKernel_sub_smul_of_lt_norm {x : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hs : 0 ≤ s) (hsx : s < ‖x‖) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  have hu : HarmonicOnNhd (fun y ↦ newtonianKernel n (y - x)) (closedBall 0 s) := fun y hy ↦
    harmonicOnNhd_newtonianKernel_sub n x y fun hyx : y = x ↦ by
      rw [hyx, mem_closedBall_zero_iff] at hy
      exact hy.not_gt hsx
  simpa [newtonianKernel_sub_comm n _ x, newtonianKernel_eq_of_norm_eq n (norm_neg x)] using
    hu.integral_toSphere_eq (μ := μ) (x₀ := 0) hs

/-- *Newton's theorem inside a spherical shell.* For $`\|x\| < s`, the Newtonian potential at
{lean}`x` of the uniform measure on the sphere of radius {lean}`s` about the origin, parametrized by
the unit sphere with the surface measure {lean}`μ.toSphere`, does not depend on {lean}`x`: it equals
its value at the centre, $`\int_S G_n(x - s \theta) \, d\theta = \int_S G_n(s \theta) \, d\theta`.
-/
theorem integral_toSphere_newtonianKernel_sub_smul_of_norm_lt {x : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hxs : ‖x‖ < s) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (s • (θ : _))
        ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
  · have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : EuclideanSpace ℝ (Fin n)) 0] using
        norm_eq_of_mem_sphere θ⟩
    simp [Measure.eq_zero_of_isEmpty]
  -- Write `x = ρ η` with `ρ = ‖x‖` and `η` a unit vector.
  obtain ⟨η, hη, hxη⟩ : ∃ η : EuclideanSpace ℝ (Fin n), ‖η‖ = 1 ∧ x = ‖x‖ • η := by
    rcases eq_or_ne x 0 with rfl | hx
    · obtain ⟨η, hη⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
      exact ⟨η, hη, by simp⟩
    · exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx], by simp [smul_smul, hx]⟩
  have hs : 0 < s := (norm_nonneg x).trans_lt hxs
  -- For unit vectors `η` and `θ`, `‖ρ η - s θ‖ = ‖s η - ρ θ‖`.
  have hswap : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (x - s • (θ : _)) = newtonianKernel n ((0 + ‖x‖ • (θ : _)) - s • η) := by
    intro θ
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere θ
    refine newtonianKernel_eq_of_norm_eq n ?_
    rw [zero_add, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
      norm_sub_sq_real]
    conv_lhs => rw [hxη]
    simp only [norm_smul, norm_norm, hη, hθ, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm η]
  have hu : HarmonicOnNhd (fun y ↦ newtonianKernel n (y - s • η)) (closedBall 0 ‖x‖) :=
    fun y hy ↦ harmonicOnNhd_newtonianKernel_sub n (s • η) y fun hyη : y = s • η ↦ by
      rw [hyη, mem_closedBall_zero_iff, norm_smul, hη, mul_one, Real.norm_of_nonneg hs.le] at hy
      exact hy.not_gt hxs
  have hconst : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (s • (θ : _)) = newtonianKernel n (0 - s • η) := fun θ ↦
    newtonianKernel_eq_of_norm_eq n <| by
      rw [zero_sub, norm_neg, norm_smul, norm_smul, hη, norm_eq_of_mem_sphere θ]
  simp_rw [hswap, hconst, hu.integral_toSphere_eq (μ := μ) (norm_nonneg x), integral_const]

/-- For $`\|x\| = s > 0` and $`s < \|t \cdot x\|`, the point $`t x` lies outside the shell of radius
{lean}`s`, and the potential of the shell there is $`t^{2 - n} \sigma(S) G_n(x)`. -/
private theorem integral_toSphere_newtonianKernel_smul_sub_smul {x : EuclideanSpace ℝ (Fin n)}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (htx : s < ‖t • x‖) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (t • x - s • (θ : _))
        ∂μ.toSphere = t ^ (2 - (n : ℝ)) * (μ.toSphere.real univ * newtonianKernel n x) := by
  rw [integral_toSphere_newtonianKernel_sub_smul_of_lt_norm hs htx, newtonianKernel_smul,
    Real.norm_of_nonneg ht]
  ring

/-- For $`\|x\| = s > 0` and $`t k \to 1`, the kernels $`\theta \mapsto G_n(t k x - s \theta)`
converge to $`\theta \mapsto G_n(x - s \theta)` at every unit vector $`\theta \ne x / s`, so almost
everywhere for {lean}`μ.toSphere`. -/
private theorem ae_tendsto_newtonianKernel_smul_sub_smul (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ = s) {t : ℕ → ℝ}
    (htlim : Tendsto t atTop (𝓝 1)) :
    ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂μ.toSphere,
      Tendsto (fun k ↦ newtonianKernel n (t k • x - s • (θ : EuclideanSpace ℝ (Fin n)))) atTop
        (𝓝 (newtonianKernel n (x - s • (θ : EuclideanSpace ℝ (Fin n))))) := by
  have hp : s⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_sphere_zero_iff_norm.2 ((norm_inv_smul_eq_one_iff hs).2 hxs)
  filter_upwards [compl_mem_ae_iff.2 (μ.toSphere_singleton
    (by rw [finrank_euclideanSpace_fin]; omega) ⟨_, hp⟩)] with θ hθp
  have hx0 : x - s • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h ↦
    hθp <| Subtype.ext <| (eq_inv_smul_iff₀ hs.ne').2 (sub_eq_zero.1 h).symm
  refine (contDiffAt_newtonianKernel n hx0).continuousAt.tendsto.comp ?_
  simpa using (htlim.smul_const x).sub_const (s • (θ : EuclideanSpace ℝ (Fin n)))

/-- Newton's theorem on a spherical shell of radius $`s > 0` for $`n \ge 3`, by monotone convergence
from the points $`t x`, $`t > 1`, outside the shell. -/
private theorem integral_toSphere_newtonianKernel_sub_smul_of_norm_eq_of_three_le (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ = s) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  obtain ⟨t, hanti, ht, htlim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  have hθ : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = s := norm_smul_of_mem_sphere hs.le
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ zero_le_one.trans (ht k).le
  have htx : ∀ k, s < ‖t k • x‖ := fun k ↦ lt_norm_smul_of_norm_eq hs hxs (ht k)
  have hne : ∀ k (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      t k • x - s • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun k θ ↦
    sub_ne_zero.2 <| ne_of_apply_ne norm <| by rw [hθ θ]; exact (htx k).ne'
  have hcont : ∀ k, Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      newtonianKernel n (t k • x - s • (θ : EuclideanSpace ℝ (Fin n))) := fun k ↦
    continuous_iff_continuousAt.2 fun θ ↦ ContinuousAt.comp' (g := newtonianKernel n)
      (contDiffAt_newtonianKernel n (hne k θ)).continuousAt (by fun_prop)
  have hint : ∀ k, Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      newtonianKernel n (t k • x - s • (θ : _))) μ.toSphere := fun k ↦
    (hcont k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun k ↦ ((measurable_newtonianKernel n).comp (by fun_prop)).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun θ k m hkm ↦ ENNReal.ofReal_le_ofReal (newtonianKernel_smul_sub_le n
      ((hθ θ).trans hxs.symm).le (ht m).le (hanti.antitone hkm) (hne m θ)))
    ((ae_tendsto_newtonianKernel_smul_sub_smul (μ := μ) (by omega) hs hxs htlim).mono fun _ h ↦
      (ENNReal.continuous_ofReal.tendsto _).comp h)
  have hval : ∀ k, ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ENNReal.ofReal (newtonianKernel n (t k • x - s • (θ : _))) ∂μ.toSphere =
      ENNReal.ofReal (t k ^ (2 - (n : ℝ)) * (μ.toSphere.real univ * newtonianKernel n x)) :=
    fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint k)
        (ae_of_all _ fun _ ↦ newtonianKernel_nonneg n hn _),
        integral_toSphere_newtonianKernel_smul_sub_smul hs.le (ht0 k) (htx k)]
  have hlim' : Tendsto (fun k ↦ ENNReal.ofReal (t k ^ (2 - (n : ℝ)) *
      (μ.toSphere.real univ * newtonianKernel n x))) atTop
      (𝓝 (ENNReal.ofReal (μ.toSphere.real univ * newtonianKernel n x))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp <| by
      simpa using (htlim.rpow_const (Or.inl one_ne_zero)).mul_const
        (μ.toSphere.real univ * newtonianKernel n x)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ newtonianKernel_nonneg n hn _)
      ((measurable_newtonianKernel n).comp (by fun_prop)).aestronglyMeasurable,
    tendsto_nhds_unique (hlim.congr hval) hlim',
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (newtonianKernel_nonneg n hn x))]

/-- Newton's theorem on a spherical shell of radius $`s > 0` for $`n \le 2`: the kernel is
continuous, so the potential of the shell is continuous in $`t` along the ray $`t \mapsto t x`, and
its values $`t^{2 - n} \sigma(S) G_n(x)` for $`t > 1` tend to $`\sigma(S) G_n(x)`. -/
private theorem integral_toSphere_newtonianKernel_sub_smul_of_norm_eq_of_le_two (hn : n ≤ 2)
    {x : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs : 0 < s) (hxs : ‖x‖ = s) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hexp : (0 : ℝ) ≤ 2 - n := by linarith
  have hF : Continuous fun t : ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (t • x - s • (θ : EuclideanSpace ℝ (Fin n))) ∂μ.toSphere := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := μ.toSphere) (s := univ)
      (f := fun (t : ℝ) (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        newtonianKernel n (t • x - s • (θ : EuclideanSpace ℝ (Fin n))))
      ((continuous_newtonianKernel_of_le_two hn).comp
        (f := fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          p.1 • x - s • (p.2 : EuclideanSpace ℝ (Fin n))) (by fun_prop)) isCompact_univ
  have heq : (fun t : ℝ ↦ t ^ (2 - (n : ℝ)) * (μ.toSphere.real univ * newtonianKernel n x))
      =ᶠ[𝓝[>] 1] fun t ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (t • x - s • (θ : EuclideanSpace ℝ (Fin n))) ∂μ.toSphere := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    exact (integral_toSphere_newtonianKernel_smul_sub_smul hs.le (zero_le_one.trans ht.le)
      (lt_norm_smul_of_norm_eq hs hxs ht)).symm
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (2 - (n : ℝ)) * (μ.toSphere.real univ * newtonianKernel n x))
      (𝓝[>] 1) (𝓝 (μ.toSphere.real univ * newtonianKernel n x)) := by
    simpa using (((continuous_id.rpow_const fun _ ↦ Or.inr hexp).tendsto 1).mono_left
      nhdsWithin_le_nhds).mul_const (μ.toSphere.real univ * newtonianKernel n x)
  simpa using tendsto_nhds_unique ((hF.tendsto 1).mono_left nhdsWithin_le_nhds) (hlim.congr' heq)

/-- *Newton's theorem on a spherical shell.* For a point {lean}`x` on the sphere of radius
$`s = \|x\|`, the Newtonian potential at {lean}`x` of the uniform measure on that sphere,
parametrized by the unit sphere with the surface measure {lean}`μ.toSphere`, is that of its total
mass placed at the origin: $`\int_S G_n(x - s \theta) \, d\theta = |S| G_n(x)`. -/
theorem integral_toSphere_newtonianKernel_sub_smul_of_norm_eq {x : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hxs : ‖x‖ = s) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  replace hs : 0 < s := by
    rw [← hxs] at hs ⊢
    exact norm_pos_iff.2 (norm_ne_zero_iff.1 hs)
  rcases le_or_gt n 2 with hn | hn
  · exact integral_toSphere_newtonianKernel_sub_smul_of_norm_eq_of_le_two hn hs hxs
  · exact integral_toSphere_newtonianKernel_sub_smul_of_norm_eq_of_three_le hn hs hxs

/-- *Newton's theorem on and outside a spherical shell.* For $`0 \le s \le \|x\|`, the Newtonian
potential at {lean}`x` of the uniform measure on the sphere of radius {lean}`s` about the origin,
parametrized by the unit sphere with the surface measure {lean}`μ.toSphere`, is that of its total
mass placed at the origin: $`\int_S G_n(x - s \theta) \, d\theta = |S| G_n(x)`. -/
theorem integral_toSphere_newtonianKernel_sub_smul_of_le_norm {x : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hs : 0 ≤ s) (hsx : s ≤ ‖x‖) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  rcases hsx.lt_or_eq with hsx | hsx
  · exact integral_toSphere_newtonianKernel_sub_smul_of_lt_norm hs hsx
  · exact integral_toSphere_newtonianKernel_sub_smul_of_norm_eq hsx.symm

end Shell

/-- The total surface measure $`\sigma(S) = n \omega_n` of the unit sphere cancels the factor
$`n \omega_n` of the normalizing coefficient of the Newtonian kernel:
$`\sigma(S) ((n (n - 2) \omega_n)^{-1} a) = a / (n - 2)`. -/
theorem toSphere_real_univ_mul_inv_measureReal_ball_mul (hn : n ≠ 0) (a : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        (((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * a) =
      a / ((n : ℝ) - 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hω := (volume_real_unitBall_pos n).ne'
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  rcases eq_or_ne ((n : ℝ) - 2) 0 with h2 | h2
  · simp [h2]
  field_simp

/-- The surface measure of the unit sphere times the Newtonian kernel:
$`\sigma(S) G_n(y) = \|y\|^{2 - n} / (n - 2)`, the normalization $`\sigma(S) = n \omega_n`
cancelling the factor $`n \omega_n` of the kernel. -/
theorem toSphere_real_univ_mul_newtonianKernel (y : EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ * newtonianKernel n y =
      ‖y‖ ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Subsingleton.elim y 0]
  rw [newtonianKernel_def, toSphere_real_univ_mul_inv_measureReal_ball_mul hn]

/-- The integral of the Newtonian kernel over the sphere of radius $`s \ge 0` about its pole, with
the surface measure of the unit sphere:
$`\int_S G_n(s \theta) \, d\sigma(\theta) = s^{2 - n} / (n - 2)`, the constant value of the
potential of the shell inside it. -/
theorem integral_toSphere_newtonianKernel_smul (hn : n ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (s • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
      s ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) hs
  have hconst : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (s • (θ : EuclideanSpace ℝ (Fin n))) = newtonianKernel n e := fun θ ↦
    newtonianKernel_eq_of_norm_eq n <| by rw [norm_smul_of_mem_sphere hs, he]
  simp_rw [hconst, integral_const, smul_eq_mul]
  rw [toSphere_real_univ_mul_newtonianKernel, he]

/-- *Newton's shell theorem.* For $`n > 0` and $`R \ge 0`, the integral of $`G_n(x - R \theta)` over
the unit sphere with its surface measure is $`\max(\|x\|, R)^{2 - n} / (n - 2)`: outside the shell
the potential is that of the total mass at the centre, and inside the shell it is constant. For
$`n = 2` both sides are $`0`, and for $`n = 1` the formula is $`-\max(|x|, R)`. -/
theorem integral_newtonianKernel_sub_smul_sphere (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (x - R • (θ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
      max ‖x‖ R ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) := by
  rcases le_or_gt R ‖x‖ with hRx | hxR
  · rw [integral_toSphere_newtonianKernel_sub_smul_of_le_norm hR hRx,
      toSphere_real_univ_mul_newtonianKernel, max_eq_left hRx]
  rw [integral_toSphere_newtonianKernel_sub_smul_of_norm_lt hxR,
    integral_toSphere_newtonianKernel_smul (by omega) hR, max_eq_right hxR.le]

/-- For $`R \ge 0` the kernel $`\theta \mapsto G_n(x - R \theta)` of the shell of radius {lean}`R`
is integrable on the unit sphere with its surface measure. -/
theorem integrable_toSphere_newtonianKernel_sub_smul (x : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      newtonianKernel n (x - R • (θ : EuclideanSpace ℝ (Fin n)))) volume.toSphere := by
  rcases le_or_gt n 2 with hn2 | hn3
  · exact ((continuous_newtonianKernel_of_le_two hn2).comp
      (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rcases (le_max_of_le_left (norm_nonneg x) : 0 ≤ max ‖x‖ R).eq_or_lt with h | h
  · obtain ⟨hx, hR0⟩ := max_le_iff.1 h.symm.le
    simp [norm_le_zero_iff.1 hx, le_antisymm hR0 hR]
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_newtonianKernel_sub_smul_sphere (by omega) x hR]
  exact (div_pos (Real.rpow_pos_of_pos h _) (by linarith)).ne'

end TauCeti
