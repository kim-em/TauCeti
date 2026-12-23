/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.SmallMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.PDE.Ellipticity.Integral
import TauCeti.Analysis.PDE.Ellipticity.OperatorNorm
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.Analysis.Normed.Module.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{2,p}` estimate near a flat boundary portion for VMO coefficients

Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in
general, let $`H = \{x \mid c_0 < \langle x, \nu\rangle\}` be a half-space, and let $`\Omega` be an
open set which agrees with $`H` inside a ball $`B_R = B(x_0, R)`, so that inside $`B_R` the boundary
of $`\Omega` is the hyperplane $`\partial H`. Let $`u \in W^{2,p}(\Omega)`, $`1 < p < \infty`,
vanish on this flat boundary portion and be a strong solution of the non-divergence-form equation

$`\sum_{ij} a_{ij} \partial_i\partial_j u = f` almost everywhere on $`\Omega \cap B_R`.

Suppose that $`a` is uniformly elliptic with constants $`0 < \lambda \le \Lambda` on $`B(x_0, 2 R)`
and that its VMO modulus at the scale $`16 R` is at most $`\delta`, in the operator norm of $`a(x)`
acting on Euclidean space. This file proves the local estimate up to the flat boundary portion

$`\|D^2u\|_{L^p(\Omega \cap B_{R/2})} \le C (\|f\|_{L^p(\Omega \cap B_R)} + R^{-1} \|\nabla u\|_{L^p(\Omega \cap B_R)} + R^{-2} \|u\|_{L^p(\Omega \cap B_R)})`,

with $`C` and the threshold $`\delta` depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le`). For
coefficients of vanishing mean oscillation the threshold is reached below a radius $`r_0`, and the
estimate holds on every such ball of radius $`R \le r_0`
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO`).

It is the boundary counterpart of the interior estimate
{name}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`. Together they are
the local ingredients for a global $`W^{2,p}` estimate for the Dirichlet problem with coefficients
of vanishing mean oscillation on a domain whose boundary is flattened in charts, where the gradient
term would be absorbed by an interpolation inequality; this is why it is kept on the right here.

With bounded lower-order terms,
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f`, and for a coefficient
field $`A` of vanishing mean oscillation, elliptic on an open set $`U` in which $`\Omega` agrees
with the half-space, the same holds on every compact $`K \subseteq U` in the form
$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`): the lower-order
terms move to the right-hand side, and finitely many balls of a radius below $`r_0` cover $`K`. This
is the form in which the estimate is transported along a chart flattening a curved boundary. On a
ball $`B(x, \rho) \subseteq \Omega`, which lies inside a half-space and meets no boundary of
$`\Omega`, it gives the interior estimate
$`\|D^2u\|_{L^p(K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`
on every compact $`K \subseteq B(x, \rho)`, for every $`u \in W^{2,p}(\Omega)` solving the equation
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset`). Both constants
depend on $`A` only through $`\lambda`, $`\Lambda` and a radius $`r_0` at which its VMO modulus is
below a threshold $`\delta` that depends only on $`n`, $`p`, $`\lambda` and $`\Lambda`
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq`,
{forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset`), as the
Calderón–Zygmund theory for VMO coefficients requires of its estimates.

Both estimates also hold with $`\delta` and $`C` depending on the ellipticity constants only through
a bound $`\mathrm{ratio}` for $`\Lambda / \lambda`, uniformly over $`\lambda > 0`, when $`A` is
elliptic with constant $`\lambda` and bounded by $`\mathrm{ratio} \cdot \lambda`,
$`\eta_A(r_0) \le \lambda \delta`, $`\|b\| \le \beta \lambda`, $`|c| \le \gamma \lambda`, and
$`\|f\|` is replaced by $`\|f\| / \lambda`
({forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq_of_le_mul`,
{forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset_of_le_mul`).
The equation is invariant under dividing $`A`, $`b`, $`c` and $`f` by $`\lambda`
({forward}`TauCeti.PDE.inv_smul_coefficients_of_le_mul`), which divides the ellipticity constants
({name}`TauCeti.PDE.inv_smul_principal_of_le_mul`, {name}`TauCeti.PDE.smul_mem_ellipticCLMSet`) and
the VMO modulus ({name}`TauCeti.vmoModulus_inv_smul_le`) by $`\lambda` and reduces them to the
estimates at the constants $`(1, \mathrm{ratio})`.

On the whole half-space the ball estimates combine into a global one: every $`u \in W^{2,p}(H)`
whose first-order part lies in $`W^{1,p}_0(H)` and which solves
$`\sum_{ij} a_{ij} \partial_i\partial_j u = f \in L^p(H)` almost everywhere on $`H` satisfies

$`\|D^2u\|_{L^p(H)} \le C (\|f\|_{L^p(H)} + r_0^{-2} \|u\|_{L^p(H)})`,

with $`C` depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`, and $`r_0` any radius at which
the VMO modulus satisfies $`\eta_a(16 r_0) \le \delta`
({forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt`); for
coefficients of vanishing mean oscillation such a radius exists
({forward}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`). The ball estimates
are summed over all centres ({name}`TauCeti.eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add`), and the
gradient term is absorbed by the interpolation inequality on a half-space
({name}`TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt`). This is the half-space
counterpart of the whole-space estimate
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, the form to which
Agmon's device of an extra variable applies in the whole-space estimate with a zero-order shift,
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift")}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`.

## The argument

* *Extension of the coefficients.* As in the interior, the coefficients are replaced by a uniformly
  elliptic field which agrees with $`a` on $`B_R` and has small mean oscillation on every ball
  ({name}`TauCeti.PDE.exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le`). On a ball
  centred in the closed half-space, $`H` carries at least half of the ball's measure, so the mean
  deviation on the half-ball is at most twice that on the ball.
* *Localization.* For a cutoff $`\zeta` between $`B_{R/2}` and $`B_{3R/4}`, the product $`\zeta u`
  has zero boundary values on $`\Omega` and vanishes off a compact subset of $`B_R`, so its
  extension by zero lies in $`W^{2,p}(H)` with first-order part in $`W^{1,p}_0(H)`. Its Hessian is
  $`\zeta D^2u + T` with the Leibniz remainder
  $`T = \nabla\zeta \otimes \nabla u + \nabla u \otimes \nabla\zeta + u D^2\zeta`, and it solves the
  equation on $`H` with the extended coefficients and right side the extension by zero of
  $`\zeta f + \sum_{ij} a_{ij} T_{ij}`.
* *The half-space estimate.* The $`W^{2,p}` estimate up to a flat boundary for coefficients of small
  mean oscillation ({name}`TauCeti.PDE.exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le`)
  bounds $`D^2(\zeta u)` by that right side, and $`\zeta D^2u = D^2(\zeta u) - T`. It holds for
  every $`1 < p < \infty`, and is applied with $`s = p` to the extension of $`\zeta u` in
  $`W^{2,p}(H)`.

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475.
* F. Chiarenza, M. Frasca, P. Longo, *$`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. *336* (1993),
  841–853.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 9.12 and the proof of Theorem 9.13 (the localization near a flat boundary portion).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Gradient ContDiff

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *Mean deviations on half-balls.* If the coefficient field {lean}`a`, uniformly elliptic
everywhere, deviates in mean by at most {lean}`δ` from a uniformly elliptic constant matrix on every
ball, then on every ball centred in the closed half-space $`\{c_0 \le \langle x, \nu\rangle\}` it
deviates in mean by at most $`2 \delta` from one on the part of the ball in
$`H = \{c_0 < \langle x, \nu\rangle\}`, which carries at least half the ball's measure. -/
private theorem forall_exists_setAverage_inter_le {lam Lam δ : ℝ}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (ham : AEStronglyMeasurable a volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (hosc : ∀ (c : E) (r : ℝ), 0 < r → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
        ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ)
    {H : Opens E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (c : E) (r : ℝ) (hc : c₀ ≤ ⟪c, ν⟫_ℝ) (hr : 0 < r) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
        ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ 2 * δ := by
  obtain ⟨A, hA, hδ⟩ := hosc c r hr
  refine ⟨A, hA, ?_⟩
  have : IsFiniteMeasure (volume.restrict (ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- The deviation `‖a x - A‖` is bounded, hence integrable on the ball.
  have hint : IntegrableOn (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖)
      (ball c r) := by
    have h := (((hell.mono_set (subset_univ (ball c r))).memLp_top_toEuclideanCLM measurableSet_ball
      ham.restrict).integrable le_top).sub (integrableOn_const (C :=
        Matrix.toEuclideanCLM (𝕜 := ℝ) A) measure_ball_lt_top.ne)
    simpa only [IntegrableOn, norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub, Pi.sub_apply]
      using h.norm
  have hHs : (H : Set E) = {x | c₀ < ⟪x, ν⟫_ℝ} := Set.ext hH
  calc ⨍ x in ball c r ∩ H, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
      ≤ 2 * ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ := by
        rw [hHs]
        exact setAverage_ball_inter_setOf_lt_inner_le_two_mul hν hc
          (ae_of_all _ fun _ => ContinuousLinearMap.opNorm_nonneg _) hint
    _ ≤ 2 * δ := by gcongr

/-- *The half-space estimate near a flat boundary portion.* Let $`1 < p < \infty`, let $`a` be
uniformly elliptic everywhere with small mean oscillation on every ball, and let
$`\Omega \cap B = H \cap B` for a ball $`B = B(x_0, R)` and the half-space $`H`. Every
$`w \in W^{2,p}(\Omega)`, with first-order part in $`W^{1,p}_0(\Omega)`, which vanishes off a
compact subset of $`B` and solves $`\sum_{ij} a_{ij} \partial_i\partial_j w = F` on $`\Omega \cap B`
satisfies $`\|D^2w\|_{L^p(\Omega \cap B)} \le C \|F\|_{L^p(\Omega \cap B)}`: extended by zero, $`w`
is a function on $`H` to which the half-space estimate for coefficients of small mean oscillation
applies. -/
private theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_setAverage_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : E) (r : ℝ), 0 < r → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
            ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E} {x₀ : E} {R : ℝ},
        (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ {K : Set E}, IsCompact K → K ⊆ ball x₀ R →
      ∀ (w : Wkp volume Omega p 2), Wkp.firstOrder 1 w ∈ w1p0Submodule volume Omega p →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), x ∉ K → Wkp.value 2 w x = 0) →
      ∀ {F : E → ℝ}, MemLp F p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) →
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) = F x) →
        lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) ≤
          C * lpNorm F p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) := by
  obtain ⟨C, δ, hδ, hSMO⟩ :=
    exists_eLpNorm_iteratedGradient_le_of_setAverage_inter_le (n := n) (s := p) hp hp_top hp
      lam Lam
  refine ⟨C, δ / 2, half_pos hδ, fun {a} ham hell hosc {H ν c₀} hν hH {Omega x₀ R} hΩH
    {K} hK hKB w hw0 hwK {F} hF hwF => ?_⟩
  set S : Set E := (Omega : Set E) ∩ ball x₀ R
  have hSm : MeasurableSet S := Omega.isOpen.measurableSet.inter measurableSet_ball
  have hSH : S ⊆ H := fun x hx => (hΩH ▸ hx : x ∈ (H : Set E) ∩ ball x₀ R).1
  -- Extend `w` by zero to `W ∈ W^{2,p}(H)`. Off `K ⊆ B` the weak Hessian of `w` vanishes, so the
  -- weak Hessian of `W` is the extension by zero of `D²w` from `Ω ∩ B`.
  obtain ⟨W, hW0, -, hWD₀⟩ := Wkp.exists_value_ae_eq_indicator_of_inter_eq_of_isCompact
    (U := ⟨ball x₀ R, isOpen_ball⟩) hΩH hK hKB hw0 hwK
  have hWD : (Wkp.iteratedGradient 1 W : E → E →L[ℝ] E) =ᵐ[volume.restrict (H : Set E)]
      S.indicator (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E) := by
    filter_upwards [hWD₀, ae_restrict_of_ae ((ae_restrict_iff' Omega.isOpen.measurableSet).1
      (Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 1 w hK.isClosed.isOpen_compl
        hwK))] with x h1 h2
    rw [h1]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS.1]
    · rw [indicator_of_notMem hxS]
      by_cases hxΩ : x ∈ (Omega : Set E)
      · rw [indicator_of_mem hxΩ, h2 hxΩ fun hxK => hxS ⟨hxΩ, hKB hxK⟩]
      · rw [indicator_of_notMem hxΩ]
  -- Extended by zero, `w` solves the equation on `H` with right side `1_{Ω ∩ B} F`.
  have hWeq : ∀ᵐ x ∂volume.restrict (H : Set E), ∑ i, ∑ j, a x i j *
      ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        S.indicator F x := by
    filter_upwards [hWD, ae_restrict_of_ae ((ae_restrict_iff' hSm).1 hwF)] with x h1 h2
    rw [← Matrix.contraction_apply, h1]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx, h2 hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  have hD2p : MemLp (Wkp.iteratedGradient 1 W : E → E →L[ℝ] E) p (volume.restrict H) :=
    (((memLp_indicator_iff_restrict hSm.nullMeasurableSet).2 ((Lp.memLp
      (Wkp.iteratedGradient 1 w)).mono_measure (Measure.restrict_mono inter_subset_left
        le_rfl))).restrict _).ae_eq hWD.symm
  have hkey := hSMO hν hH ham.restrict (hell.mono_set (subset_univ _))
    (fun c r hc hr => (forall_exists_setAverage_inter_le ham hell hosc hν hH c r hc hr).imp
      fun _ hA => ⟨hA.1, hA.2.trans_eq (by ring)⟩) W (S.indicator F) hW0 hWeq hD2p
  -- Read the half-space estimate back on `Ω ∩ B`.
  have hres : (volume.restrict (H : Set E)).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hSm, inter_eq_left.2 hSH]
  have hSm' : NullMeasurableSet S (volume.restrict (H : Set E)) := hSm.nullMeasurableSet
  have e1 := eLpNorm_indicator_eq_eLpNorm_restrict
    (f := (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E)) (p := p) hSm'
  rw [eLpNorm_congr_ae hWD, e1,
    eLpNorm_indicator_eq_eLpNorm_restrict hSm', hres] at hkey
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.eLpNorm_ne_top) hkey

/-- *The localized estimate near a flat boundary portion.* Let $`1 < p < \infty`, let $`a` be
uniformly elliptic everywhere with small mean oscillation on every ball, let
$`\Omega \cap B = H \cap B` for a ball $`B = B(x_0, R)` and the half-space $`H`, and let $`\zeta` be
smooth with compact support in $`B`, $`\|\nabla\zeta\| \le M_1` and $`\|D^2\zeta\| \le M_2`. Every
$`u \in W^{2,p}(\Omega)` with $`\zeta u \in W^{1,p}_0(\Omega)` which solves
$`\sum_{ij} a_{ij} \partial_i\partial_j u = f` on $`\Omega \cap B` satisfies, in
$`L^p(\Omega \cap B)`,
$`\|\zeta D^2u\| \le C \|\zeta f\| + (C (n + 1)^2 \Lambda + 1) (2 M_1 \|\nabla u\| + M_2 \|u\|)`. -/
private theorem exists_lpNorm_smul_iteratedGradient_inter_ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        (∀ (c : E) (r : ℝ), 0 < r → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
            ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E} {x₀ : E} {R : ℝ},
        (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ {ζ : E → ℝ} {M₁ M₂ : ℝ}, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball x₀ R →
        (∀ x, ‖∇ ζ x‖ ≤ M₁) → (∀ x, ‖fderiv ℝ (∇ ζ) x‖ ≤ M₂) →
      ∀ (u : Wkp volume Omega p 2),
        (∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ζ x * Wkp.value 2 u x) →
      ∀ {f : E → ℝ}, MemLp f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) →
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          Matrix.contraction (a x) (Wkp.iteratedGradient 1 u x) = f x) →
        lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) ≤
          C * lpNorm (fun x => ζ x * f x) p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) *
              (2 * M₁ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
                M₂ * lpNorm (Wkp.value 2 u) p
                  (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hhalf⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_setAverage_le (n := n) hp hp_top lam Lam
  refine ⟨C, δ, hδ, fun {a} ham hell hosc {H ν c₀} hν hH {Omega x₀ R} hΩH
    {ζ M₁ M₂} hζ hcpt hζB hM₁ hM₂ u hu0 {f} hf heq => ?_⟩
  set S : Set E := (Omega : Set E) ∩ ball x₀ R
  have hSΩ : volume.restrict S ≤ volume.restrict (Omega : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  -- The product `w = ζ u`, whose weak Hessian is `ζ D²u + T` with the Leibniz remainder `T`.
  obtain ⟨w, hwv⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ hcpt u
  set T := fun x => leibnizRemainder ζ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)
    (Wkp.value 2 u x) x
  have hD := Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hζ hwv
  obtain ⟨hTp, hTle⟩ := Wkp.memLp_leibnizRemainder_and_lpNorm_le
    (U := Omega ⊓ ⟨ball x₀ R, isOpen_ball⟩) inf_le_left hM₁ hM₂ u
    ((Wkp.aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul hζ hwv).mono_measure hSΩ)
  -- `ζ u` has zero boundary values and vanishes off the support of `ζ`.
  have hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume Omega p := hu0.elim fun v hv =>
    Wkp.firstOrder_mem_w1p0Submodule_of_value_ae_eq v.property (hv.trans hwv.symm)
  have hwK : ∀ᵐ x ∂volume.restrict (Omega : Set E), x ∉ tsupport ζ → Wkp.value 2 w x = 0 := by
    filter_upwards [hwv] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]
  -- The equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ(ζ u) = ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ` on `Ω ∩ B`, and its estimate.
  obtain ⟨hE, hEle⟩ := Matrix.memLp_contraction_and_lpNorm_le ham.restrict
    (ae_of_all _ fun x i j => hell.abs_apply_le (mem_univ x) i j) hTp
  have hζf : MemLp (fun x => ζ x * f x) p (volume.restrict S) :=
    (hζ.continuous.memLp_top_of_hasCompactSupport hcpt _).smul hf
  have hwle := hhalf ham hell hosc hν hH hΩH hcpt.isCompact hζB w hw0 hwK (hζf.add hE) (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hD, heq] with x h1 h2
    rw [h1, map_add, map_smul, h2, smul_eq_mul, Pi.add_apply])
  -- `ζ D²u = D²(ζ u) - T`.
  have hsub : lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p (volume.restrict S) =
      lpNorm (fun x => Wkp.iteratedGradient 1 w x - T x) p (volume.restrict S) :=
    lpNorm_congr_ae ((ae_restrict_of_ae_restrict_of_subset inter_subset_left hD).mono fun _ h =>
      eq_sub_of_add_eq h.symm)
  rw [hsub]
  have h1 := lpNorm_sub_le (g := T) ((Lp.memLp (Wkp.iteratedGradient 1 w)).mono_measure hSΩ)
    Fact.out
  have h2 := lpNorm_add_le (g := fun x => Matrix.contraction (a x) (T x)) hζf Fact.out
  have hΛ : 0 ≤ Lam := hell.upper_nonneg
  calc _ ≤ _ := h1
    _ ≤ C * (lpNorm (fun x => ζ x * f x) p (volume.restrict S) +
          ((n + 1 : ℕ) : ℝ) ^ 2 * Lam * lpNorm T p (volume.restrict S)) +
          lpNorm T p (volume.restrict S) := by
        gcongr
        exact hwle.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr; exact hEle)) C.val_nonneg)
    _ = C * lpNorm (fun x => ζ x * f x) p (volume.restrict S) +
          (C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1) * lpNorm T p (volume.restrict S) := by ring
    _ ≤ _ := by
        gcongr
        exact hTle

/-- The bookkeeping of constants in
{forward}`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le`, for a cutoff
between $`B_{R/2}` and $`B_{3R/4}`. -/
private theorem le_mul_add_add_of_le_mul_add {C K c R L X X' Y Z : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hR : 0 < R) (hX : X' ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : L ≤ C * X' + K * (2 * (c / (3 * R / 4 - R / 2)) * Y + c / (3 * R / 4 - R / 2) ^ 2 * Z)) :
    L ≤ (C + 16 * c * K) * (X + R⁻¹ * Y + (R ^ 2)⁻¹ * Z) := by
  have e : 2 * (c / (3 * R / 4 - R / 2)) * Y + c / (3 * R / 4 - R / 2) ^ 2 * Z =
      8 * c * (R⁻¹ * Y) + 16 * c * ((R ^ 2)⁻¹ * Z) := by
    field_simp
    ring
  have hY' : 0 ≤ R⁻¹ * Y := mul_nonneg (inv_nonneg.2 hR.le) hY
  have hZ' : 0 ≤ (R ^ 2)⁻¹ * Z := mul_nonneg (inv_nonneg.2 (sq_nonneg R)) hZ
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_left hX hC, mul_nonneg (mul_nonneg hc hK) (hX'.trans hX),
    mul_nonneg (mul_nonneg hc hK) hY', mul_nonneg hC hY', mul_nonneg hC hZ']

/-- A cutoff equal to $`1` on $`B(x_0, R/2)` dominates the indicator of $`\Omega \cap B(x_0, R/2)`
in the $`L^p(\Omega \cap B(x_0, R))` norm of $`\zeta D^2u`. -/
private theorem lpNorm_iteratedGradient_inter_ball_half_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens E} {x₀ : E} {R : ℝ} (hR : 0 < R) {ζ : E → ℝ} (hζ : Continuous ζ)
    (hζc : HasCompactSupport ζ) (hζ1 : EqOn ζ 1 (closedBall x₀ (R / 2)))
    (u : Wkp volume Omega p 2) :
    lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
      lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 u x) p
        (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) := by
  have hst : ball x₀ (R / 2) ∩ ((Omega : Set E) ∩ ball x₀ R) =
      (Omega : Set E) ∩ ball x₀ (R / 2) := by
    rw [inter_left_comm, inter_eq_left.2 (ball_subset_ball (by linarith))]
  rw [← hst, ← Measure.restrict_restrict measurableSet_ball]
  exact lpNorm_restrict_le_lpNorm_smul measurableSet_ball
    (fun x hx => hζ1 (ball_subset_closedBall hx))
    ((hζ.memLp_top_of_hasCompactSupport hζc _).smul
      ((Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)))

/-- *The $`W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following
property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous
in general, whose operators $`a(x)` are locally integrable, uniformly elliptic with the constants
$`\lambda, \Lambda` on $`B(x_0, 2 R)`, and of VMO modulus $`\eta_a(16 R) \le \delta`: on every ball
of radius at most $`16 R`, $`a` deviates in mean from its average by at most $`\delta` in operator
norm. Let $`H = \{x \mid c_0 < \langle x, \nu\rangle\}` with $`\nu \ne 0`, and let $`\Omega` be open
with $`\Omega \cap B_R = H \cap B_R`, where $`B_R = B(x_0, R)`: inside $`B_R`, the boundary of
$`\Omega` is the hyperplane $`\partial H`. Let $`u \in W^{2,p}(\Omega)` vanish on this flat boundary
portion, in the sense that $`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` with compact
support in $`B_R`, and solve $`\sum_{ij} a_{ij} \partial_i\partial_j u = f` almost everywhere on
$`\Omega \cap B_R`. Then

$`\|D^2u\|_{L^p(\Omega \cap B_{R/2})} \le C (\|f\|_{L^p(\Omega \cap B_R)} + R^{-1} \|\nabla u\|_{L^p(\Omega \cap B_R)} + R^{-2} \|u\|_{L^p(\Omega \cap B_R)})`,

where $`D^2u` is the weak Hessian, {name}`TauCeti.Wkp.iteratedGradient` applied to $`1` and
$`u`, and $`\nabla u` the weak gradient {name}`TauCeti.Wkp.iteratedGradient` applied to $`0`
and to {name}`TauCeti.Wkp.lowerOrder` of $`1` and $`u`. The centre $`x_0` need not lie on
$`\partial H`, and $`f` is not assumed to be in $`L^p`: the equation and the bound on $`a` force
it. This is the boundary counterpart of the
interior estimate {name}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_vmoModulus_le`,
with the gradient term kept on the right. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x₀ : E} {R : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * R) ≤
          ENNReal.ofReal δ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ (u : Wkp volume Omega p 2),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      ∀ (f : E → ℝ),
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hloc⟩ :=
    exists_lpNorm_smul_iteratedGradient_inter_ball_le (n := n) hp hp_top lam Lam
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall («E» := E)
  have hD : (0 : ℝ) < 2 + 20 * 8 ^ Module.finrank ℝ E := by positivity
  set K : ℝ := C * ((n + 1 : ℕ) : ℝ) ^ 2 * Lam + 1
  refine ⟨(C + 16 * c * K).toNNReal, δ / (2 + 20 * 8 ^ Module.finrank ℝ E), div_pos hδ hD,
    fun {a x₀ R} hli hell hη {H ν c₀} hν hH {Omega} hΩH u hu0 f heq => ?_⟩
  have hK : 0 ≤ K := by
    have := hell.upper_nonneg
    positivity
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases le_or_gt R 0 with hR | hR
  · simp only [ball_eq_empty.2 hR, ball_eq_empty.2 (by linarith : R / 2 ≤ 0), inter_empty,
      Measure.restrict_empty, lpNorm_measure_zero, mul_zero, add_zero, le_refl]
  set S : Set E := (Omega : Set E) ∩ ball x₀ R with hSdef
  have hSm : MeasurableSet S := Omega.isOpen.measurableSet.inter measurableSet_ball
  have hSΩ : volume.restrict S ≤ volume.restrict (Omega : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  -- Extend the coefficients from `B_R`, and cut off between `B_{R/2}` and `B_{3R/4}`.
  obtain ⟨a', ha'm, ha'Λ, ha'a, ha'osc⟩ :=
    exists_eqOn_ball_and_forall_setAverage_matrixBilinearForm_sub_le (div_pos hδ hD).le hR hli
      hell hη
  obtain ⟨ζ, hζ, hζr, hζ1, hζts, hζg, hζh⟩ :=
    hcut x₀ (show (0 : ℝ) ≤ R / 2 by positivity) (show R / 2 < 3 * R / 4 by linarith)
  have hζc : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport ζ) hζts
  have hζB : tsupport ζ ⊆ ball x₀ R := hζts.trans (closedBall_subset_ball (by linarith))
  -- The equation holds with `a'`, and forces `f ∈ Lᵖ(Ω ∩ B_R)`.
  have heq' : ∀ᵐ x ∂volume.restrict S,
      Matrix.contraction (a' x) (Wkp.iteratedGradient 1 u x) = f x := by
    filter_upwards [ae_restrict_mem hSm, heq] with x hx h
    rw [Matrix.contraction_apply, ha'a hx.2, h]
  have hf : MemLp f p (volume.restrict S) :=
    (Matrix.memLp_contraction_and_lpNorm_le ha'm.restrict
      (ae_of_all _ fun x i j => ha'Λ.abs_apply_le (mem_univ x) i j)
      ((Lp.memLp (Wkp.iteratedGradient 1 u)).mono_measure hSΩ)).1.ae_eq heq'
  have key := hloc ha'm ha'Λ (fun c r hr => (ha'osc c r hr).imp fun A hA =>
      ⟨hA.1, hA.2.trans_eq (mul_div_cancel₀ δ hD.ne')⟩) hν hH hΩH hζ hζc hζB hζg hζh u
    (hu0 ζ hζ hζc hζB) hf heq'
  rw [← hSdef] at key
  -- `ζ = 1` on `B_{R/2}` and `|ζ| ≤ 1`.
  have hζf : lpNorm (fun x => ζ x * f x) p (volume.restrict S) ≤
      lpNorm f p (volume.restrict S) := by
    refine (lpNorm_smul_le_mul_lpNorm_of_ae_le (ψ := ζ) hf (c := 1)
      (ae_of_all _ fun x => ?_)).trans_eq (one_mul _)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩
  exact (lpNorm_iteratedGradient_inter_ball_half_le hR hζ.continuous hζc hζ1 u).trans
    (le_mul_add_add_of_le_mul_add C.val_nonneg hK hc0 hR hζf lpNorm_nonneg lpNorm_nonneg
      lpNorm_nonneg key)

/-- *The $`W^{2,p}` estimate near a flat boundary portion for coefficients of vanishing mean
oscillation, below a radius $`r_0`.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There is
a constant $`C`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the
following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with
the constants $`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then
there is a radius $`r_0 > 0` such that for every ball $`B_R = B(x_0, R)` with $`R \le r_0` and every
open $`\Omega` with $`\Omega \cap B_R = H \cap B_R` for a half-space
$`H = \{x \mid c_0 < \langle x, \nu\rangle\}`, every $`u \in W^{2,p}(\Omega)` vanishing on the flat
boundary portion, in the sense that $`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` with
compact support in $`B_R`, with $`\sum_{ij} a_{ij} \partial_i\partial_j u = f` almost everywhere on
$`\Omega \cap B_R` satisfies

$`\|D^2u\|_{L^p(\Omega \cap B_{R/2})} \le C (\|f\|_{L^p(\Omega \cap B_R)} + R^{-1} \|\nabla u\|_{L^p(\Omega \cap B_R)} + R^{-2} \|u\|_{L^p(\Omega \cap B_R)})`.

For the explicit dependence of the admissible radii on the VMO modulus of $`a`, see
{name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le`. -/
theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_memVMO {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {x₀ : E} {R : ℝ}, R ≤ r₀ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ {Omega : Opens E}, (Omega : Set E) ∩ ball x₀ R = (H : Set E) ∩ ball x₀ R →
      ∀ (u : Wkp volume Omega p 2),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      ∀ (f : E → ℝ),
        (∀ᵐ x ∂volume.restrict ((Omega : Set E) ∩ ball x₀ R),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x₀ (R / 2))) ≤
          C * (lpNorm f p (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            R⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R)) +
            (R ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p
              (volume.restrict ((Omega : Set E) ∩ ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hmain⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨hbmo, hlim⟩ := memVMO_iff_tendsto.1 hvmo
  -- The VMO modulus is below `δ` on `(0, r₁)`.
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  have hr₁' : 0 < r₁ := Set.mem_Ioi.1 hr₁
  refine ⟨r₁ / 32, by positivity, fun {x₀ R} hRr {H ν c₀} hν hH {Omega} hΩH u hu0 f heq => ?_⟩
  rcases le_or_gt R 0 with hR0 | hR0
  · simp only [ball_eq_empty.2 hR0, ball_eq_empty.2 (by linarith : R / 2 ≤ 0), inter_empty,
      Measure.restrict_empty, lpNorm_measure_zero, mul_zero, add_zero, le_refl]
  exact hmain hbmo.locallyIntegrable (hell.mono_set (subset_univ _))
    (hsub ⟨by positivity, by linarith⟩).le hν hH hΩH u hu0 f heq


/-! ### Lower-order terms and compact sets -/

/-- The arithmetic of the ball estimate: a bound by
$`C_0 (F + \beta G + \gamma V + R^{-1} G + R^{-2} V)` is a bound by a multiple of $`F + G + V`. -/
private theorem le_mul_add_add_of_le_mul_add_add {X C₀ F G V g G' V' β γ s t : ℝ} (hC₀ : 0 ≤ C₀)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hF : 0 ≤ F) (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hX : X ≤ C₀ * (g + s * G' + t * V')) (hg : g ≤ F + β * G + γ * V) (hG' : G' ≤ G)
    (hV' : V' ≤ V) :
    X ≤ C₀ * (1 + β + γ + s + t) * (F + G + V) := by
  have h₁ : g + s * G' + t * V' ≤ (1 + β + γ + s + t) * (F + G + V) := by
    have : s * G' ≤ s * G := mul_le_mul_of_nonneg_left hG' hs
    have : t * V' ≤ t * V := mul_le_mul_of_nonneg_left hV' ht
    nlinarith [mul_nonneg hβ hF, mul_nonneg hβ hV, mul_nonneg hγ hF, mul_nonneg hγ hG,
      mul_nonneg hs hF, mul_nonneg hs hV, mul_nonneg ht hF, mul_nonneg ht hG]
  calc X ≤ C₀ * (g + s * G' + t * V') := hX
    _ ≤ C₀ * ((1 + β + γ + s + t) * (F + G + V)) := mul_le_mul_of_nonneg_left h₁ hC₀
    _ = _ := by ring

/-- *The estimate on one ball.* Let $`0 < \lambda \le \Lambda`. There are constants $`C_0` and
$`\delta > 0` with the following property. Let $`A` be locally integrable, elliptic with constant
$`\lambda` and bounded by $`\Lambda` on $`B(x, 2 R)`, $`R > 0`, with VMO modulus
$`\eta_A(16 R) \le \delta`, let $`\Omega \cap B(x, R) = H \cap B(x, R)` for a half-space $`H`, and
let $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on $`\Omega`. Then every
$`u \in W^{2,p}(\Omega)` vanishing on the flat boundary portion and solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` has
$`\|D^2u\|_{L^p(\Omega \cap B(x, R/2))} \le C_0 (1 + \beta + \gamma + R^{-1} + R^{-2}) (\|f\| + \|\nabla u\| + \|u\|)`.
-/
private theorem exists_lpNorm_iteratedGradient_inter_ball_le_of_lowerOrder {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam) :
    ∃ C₀ : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {A : E → E →L[ℝ] E} {x : E} {R : ℝ}, 0 < R →
      LocallyIntegrable A volume → (∀ y ∈ ball x (2 * R), A y ∈ ellipticCLMSet lam Lam) →
      vmoModulus A volume (16 * R) ≤ ENNReal.ofReal δ →
      ∀ {H Omega : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 → (∀ y, y ∈ H ↔ c₀ < ⟪y, ν⟫_ℝ) →
      (Omega : Set E) ∩ ball x R = (H : Set E) ∩ ball x R →
      ∀ {b : E → E} {c : E → ℝ} {β γ : ℝ}, 0 ≤ β → 0 ≤ γ →
        AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ y ∂volume.restrict (Omega : Set E), ‖b y‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set E)) →
        (∀ᵐ y ∂volume.restrict (Omega : Set E), |c y| ≤ γ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x R →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun y => ψ y * Wkp.value 2 u y) →
        (∀ᵐ y ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A y ∘L Wkp.iteratedGradient 1 u y) +
            ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y⟫_ℝ + c y * Wkp.value 2 u y =
              f y) →
        lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set E) ∩ ball x (R / 2))) ≤
          C₀ * (1 + β + γ + R⁻¹ + (R ^ 2)⁻¹) *
            (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, δ, hδ, hflat⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨C₀, δ, hδ, fun {A x R} hR hli hell hη {H Omega ν c₀} hν hH hΩH {b c β γ} hβ hγ hb hbβ hc
    hcγ u f hu0 heq => ?_⟩
  -- The coefficients as a matrix field, whose operators are `A`.
  set a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun y => (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (n + 1))).symm (A y)
  have haA : (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (a y)) = A := funext fun y => by simp [a]
  -- The principal equation `tr (A ∘ D²u) = g` with `g = f - ⟪b, ∇u⟫ - c u`.
  obtain ⟨G, hG⟩ : ∃ G, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) = G := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, Wkp.value 2 u = V := ⟨_, rfl⟩
  rw [hG, hV] at heq ⊢
  obtain ⟨g, hgeq, hgnorm⟩ := Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq hb hbβ hc
    (hcγ.mono fun y hy => (Real.norm_eq_abs (c y)).trans_le hy) G V f heq
  have heq' : ∀ᵐ y ∂volume.restrict ((Omega : Set E) ∩ ball x R),
      ∑ i, ∑ j, a y i j * ⟪Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = g y := by
    refine ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_
    filter_upwards [hgeq] with y hy
    rw [← Matrix.contraction_apply, Matrix.contraction_apply_eq_traceCLM, ← hy]
    simp [a]
  have key := hflat (by rwa [haA]) (uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hlam hle
    fun y hy => by simpa [a] using hell y hy) (by rwa [haA]) hν hH hΩH u hu0 g heq'
  rw [hV, hG] at key
  -- Compare the norms on `Ω ∩ B(x, R)` with those on `Ω`.
  have hsub : volume.restrict ((Omega : Set E) ∩ ball x R) ≤ volume.restrict (Omega : Set E) :=
    Measure.restrict_mono inter_subset_left le_rfl
  exact le_mul_add_add_of_le_mul_add_add C₀.coe_nonneg hβ hγ (by positivity) (by positivity)
    (norm_nonneg f) (norm_nonneg G) (norm_nonneg V) key
    ((lpNorm_mono_measure (Lp.memLp g) hsub).trans
      ((Lp.norm_eq_lpNorm_of_ae_eq .rfl).ge.trans hgnorm))
    ((lpNorm_mono_measure (Lp.memLp G) hsub).trans (Lp.norm_eq_lpNorm_of_ae_eq .rfl).ge)
    ((lpNorm_mono_measure (Lp.memLp V) hsub).trans (Lp.norm_eq_lpNorm_of_ae_eq .rfl).ge)

/-- *The $`W^{2,p}` estimate near a flat boundary portion, uniformly in the VMO modulus.* Let
$`1 < p < \infty` and $`0 < \lambda`. There is a threshold $`\delta > 0`, depending only on
{lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`H = \{x \mid c_0 < \langle x, \nu\rangle\}` with $`\nu \ne 0` be a half-space of
$`\mathbb{R}^{n+1}`, let $`\Omega` and $`U` be open with $`\Omega \cap U = H \cap U`, let
$`K \subseteq U` be compact, and fix a radius $`r_0 > 0` and bounds $`\beta`, $`\gamma`. Then there
is a constant $`C`, depending only on these data, such that for every locally integrable field $`A`
of endomorphisms of $`\mathbb{R}^{n+1}` which is elliptic with constant $`\lambda` and bounded by
$`\Lambda` at every point of $`U`, in the sense of {name}`TauCeti.PDE.ellipticCLMSet`, and whose VMO
modulus satisfies $`\eta_A(r_0) \le \delta`, and for all $`b` and $`c` measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on $`\Omega`, every
$`u \in W^{2,p}(\Omega)` with $`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` compactly
supported in $`U` and solving

$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega`

satisfies
$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.
The constant does not depend on $`A` beyond $`\lambda`, $`\Lambda` and the radius $`r_0` at which
its modulus is below $`\delta`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {H Omega U : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → (Omega : Set E) ∩ U = (H : Set E) ∩ U →
      ∀ {K : Set E}, IsCompact K → K ⊆ U → ∀ {r₀ : ℝ}, 0 < r₀ → ∀ β γ : ℝ,
      ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E}, LocallyIntegrable A volume →
        (∀ x ∈ (U : Set E), A x ∈ ellipticCLMSet lam Lam) →
        vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x =
              f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, δ, hδ, hball⟩ := exists_lpNorm_iteratedGradient_inter_ball_le_of_lowerOrder
    (n := n) hp hp_top hlam (le_max_right Lam lam)
  refine ⟨δ, hδ, fun {H Omega U ν c₀} hν hH hΩU {K} hK hKU {r₀} hr₀ β γ => ?_⟩
  -- The balls of radius `2 R` about `K` lie in `U`, and `16 R ≤ r₀`.
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open U.isOpen hKU
  set R : ℝ := min (ε / 2) (r₀ / 16)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hBU : ∀ x ∈ K, ball x (2 * R) ⊆ U := fun x hx =>
    (ball_subset_ball (by linarith [min_le_left (ε / 2) (r₀ / 16)])).trans
      ((ball_subset_thickening hx ε).trans hεU)
  have hBU' : ∀ x ∈ K, ball x R ⊆ U := fun x hx =>
    (ball_subset_ball (by linarith)).trans (hBU x hx)
  -- Finitely many balls of radius `R / 2` about points of `K` cover `K`.
  obtain ⟨t, htK, hcover⟩ :=
    hK.elim_nhds_subcover (fun x => ball x (R / 2)) fun x _ => ball_mem_nhds x (by positivity)
  set C' : ℝ := C₀ * (1 + max β 0 + max γ 0 + R⁻¹ + (R ^ 2)⁻¹)
  refine ⟨t.card * C', fun {A} hli hell hη {b c} hb hbβ hc hcγ u f hu0 heq => ?_⟩
  have hη' : vmoModulus A volume (16 * R) ≤ ENNReal.ofReal δ :=
    (monotone_vmoModulus A volume (by linarith [min_le_right (ε / 2) (r₀ / 16)])).trans hη
  have hcoverΩ : (Omega : Set E) ∩ K ⊆ ⋃ x ∈ t, (Omega : Set E) ∩ ball x (R / 2) :=
    fun y hy => by
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy.2)
      exact mem_iUnion₂.2 ⟨x, hxt, hy.1, hyx⟩
  -- Sum the ball estimates over the cover of `Ω ∩ K`.
  calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K))
      ≤ ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 1 u) p
          (volume.restrict ((Omega : Set E) ∩ ball x (R / 2))) :=
        lpNorm_restrict_le_sum_of_subset_biUnion (Fact.out : 1 ≤ p) hcoverΩ fun x _ =>
          (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    _ ≤ ∑ _x ∈ t, C' * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.value 2 u‖) := Finset.sum_le_sum fun x hxt => by
        have hxK := htK x hxt
        refine hball hR hli
          (fun y hy => ellipticCLMSet_mono le_rfl (le_max_left Lam lam) (hell y (hBU x hxK hy)))
          hη' hν hH ?_ (le_max_right β 0) (le_max_right γ 0) hb
          (hbβ.mono fun y hy => hy.trans (le_max_left β 0)) hc
          (hcγ.mono fun y hy => hy.trans (le_max_left γ 0)) u f
          (fun ψ hψ hψc hψs => hu0 ψ hψ hψc (hψs.trans (hBU' x hxK))) heq
        have h := congrArg (· ∩ ball x R) hΩU
        simp only [inter_assoc, inter_eq_right.2 (hBU' x hxK)] at h
        exact h
    _ = t.card * C' * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.value 2 u‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- *The $`W^{2,p}` estimate near a flat boundary portion for VMO coefficients, with lower-order
terms.* Let $`1 < p < \infty`, let $`H = \{x \mid c_0 < \langle x, \nu\rangle\}` with $`\nu \ne 0`
be a half-space of $`\mathbb{R}^{n+1}`, let $`\Omega` and {lean}`U` be open with
$`\Omega \cap U = H \cap U`, so that inside {lean}`U` the boundary of $`\Omega` is the hyperplane
$`\partial H`, and let $`K \subseteq U` be compact. Let {lean}`A` be a field of endomorphisms of
$`\mathbb{R}^{n+1}` of vanishing mean oscillation which is elliptic with constant $`\lambda > 0` and
bounded by $`\Lambda` at every point of {lean}`U`, in the sense of
{name}`TauCeti.PDE.ellipticCLMSet`, and let {lean}`b` and {lean}`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on $`\Omega`. Then there is a constant
$`C` such that every $`u \in W^{2,p}(\Omega)` with $`\psi u \in W^{1,p}_0(\Omega)` for every smooth
$`\psi` compactly supported in {lean}`U` (zero boundary values on $`\partial\Omega \cap U`) and
solving

$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega`

satisfies
$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.
The set {lean}`K` may meet the boundary hyperplane, and nothing is assumed about $`\partial\Omega`
outside {lean}`U`. This is the VMO counterpart of
{name (scope := "TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.ContinuousCoefficient")}`TauCeti.exists_lpNorm_iteratedGradient_le_of_continuousWithinAt_of_normalHalfSpace`;
for a constant depending on {lean}`A` only through $`\lambda`, $`\Lambda` and its VMO modulus, see
{name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq`. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {lam Lam : ℝ}
    (hlam : 0 < lam) {H Omega U : Opens E} {ν : E} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hΩU : (Omega : Set E) ∩ U = (H : Set E) ∩ U)
    (hell : ∀ x ∈ (U : Set E), A x ∈ ellipticCLMSet lam Lam) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c : E → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set E)))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
          =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * Wkp.value 2 u x) →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq (n := n) hp hp_top hlam Lam
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hA).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C, hC⟩ := hunif hν hH hΩU hK hKU hr₀ β γ
  exact ⟨C, hC hA.memBMO.locallyIntegrable hell hη hb hbβ hc hcγ⟩

/-- *The interior Calderón–Zygmund estimate with lower-order terms, uniformly in the VMO modulus.*
Let $`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, let the ball $`B(x, \rho)`
lie in $`\Omega`, let $`K \subseteq B(x, \rho)` be compact, and let $`\lambda > 0`, {lean}`Λ`,
{lean}`β` and {lean}`κ` be constants. There is a threshold $`\delta > 0` such that for every radius
$`r_0 > 0` there is a constant $`C` with the following property. Let $`A` be a locally integrable
field of endomorphisms of $`\mathbb{R}^{n+1}`, bounded by {lean}`Λ` and elliptic with constant
$`\lambda` at every point of $`B(x, \rho)`, with VMO modulus $`\eta_A(r_0) \le \delta`, and let $`b`
and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \kappa` almost everywhere on $`\Omega`.
Then every $`u \in W^{2,p}(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies
$`\|D^2u\|_{L^p(K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.
This is the uniform estimate near a flat boundary portion
({name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq`) on a ball
inside $`\Omega` and inside a half-space, which meets no boundary of $`\Omega`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ}
    (hρΩ : ball x ρ ⊆ (Omega : Set E)) {K : Set E} (hK : IsCompact K) (hKρ : K ⊆ ball x ρ)
    (Λ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {A : E → E →L[ℝ] E},
      LocallyIntegrable A volume → (∀ y ∈ ball x ρ, ‖A y‖ ≤ Λ) →
      (∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal δ →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x =
              f x) →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  -- Inside `B(x, ρ) ⊆ Ω`, the domain agrees with the half-space `{⟪x, ν⟫ - ρ < ⟪y, ν⟫}`.
  set ν : E := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let B : Opens E := ⟨ball x ρ, isOpen_ball⟩
  let H : Opens E := ⟨{y | ⟪x, ν⟫_ℝ - ρ < ⟪y, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hBH : (B : Set E) ⊆ H := ball_subset_setOf_lt_inner (c := ⟪x, ν⟫_ℝ - ρ)
    (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) (by rw [hν, mul_one, sub_add_cancel])
  have hΩB : (Omega : Set E) ∩ B = (H : Set E) ∩ B := by
    have hBΩ : (B : Set E) ⊆ Omega := hρΩ
    rw [inter_eq_right.2 hBΩ, inter_eq_right.2 hBH]
  obtain ⟨δ, hδ, hflat⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq (n := n) hp hp_top hlam Λ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hflat (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) (fun _ => Iff.rfl) hΩB hK
    hKρ hr₀ β κ
  refine ⟨C, fun {A} hli hAΛ hell hη {b c₀} hb hbβ hc hcκ u f heq => ?_⟩
  -- On `B(x, ρ)` the coefficients are elliptic and bounded, in the sense of `ellipticCLMSet`.
  have hellB : ∀ y ∈ (B : Set E), A y ∈ ellipticCLMSet lam Λ := fun y hy =>
    mem_ellipticCLMSet_of_le_inner_of_norm_le (hell y hy) (hAΛ y hy)
  -- A cut-off supported in `B(x, ρ) ⊆ Ω` puts `ψ u` in `W^{1,p}_0(Ω)`.
  have hu : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
        =ᵐ[volume.restrict (Omega : Set E)] fun y => ψ y * Wkp.value 2 u y := by
    intro ψ hψ hψc hψB
    obtain ⟨M, hM, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
    refine ⟨⟨_, W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp_top hψ hM
      (fun y _ => hψM y) (fun y _ => hgradM y) hψc (hψB.trans hρΩ) (Wkp.firstOrder 1 u)⟩, ?_⟩
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun y _ => hψM y) (fun y _ => hgradM y)
      (Wkp.firstOrder 1 u)] with y hy
    rw [hy, smul_eq_mul, Wkp.value_firstOrder]
  simpa only [inter_eq_right.2 (hKρ.trans hρΩ)] using
    hC hli hellB hη hb hbβ hc hcκ u f hu heq

/-- *The interior Calderón–Zygmund estimate with lower-order terms, for VMO coefficients.* Let
$`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be open and let the ball $`B(x, \rho)`
lie in $`\Omega`. Let {lean}`A` be a field of endomorphisms of $`\mathbb{R}^{n+1}` of vanishing mean
oscillation, bounded by {lean}`Λ` and elliptic with constant $`\lambda > 0` at every point of
$`B(x, \rho)`, and let {lean}`b` and $`c` be measurable with $`\|b\| \le \beta` and
$`|c| \le \kappa` almost everywhere on $`\Omega`. Then for every compact $`K \subseteq B(x, \rho)`
there is a constant $`C` such that every $`u \in W^{2,p}(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies
$`\|D^2u\|_{L^p(K)} \le C (\|f\|_{L^p(\Omega)} + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.
This is the estimate near a flat boundary portion
({name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_memVMO_of_inter_eq`) on a ball inside
$`\Omega` and inside a half-space, which meets no boundary of $`\Omega`. -/
theorem exists_lpNorm_iteratedGradient_le_of_memVMO_of_ball_subset {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ}
    (hρΩ : ball x ρ ⊆ (Omega : Set E)) {K : Set E} (hK : IsCompact K) (hKρ : K ⊆ ball x ρ)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y ∈ ball x ρ, ‖A y‖ ≤ Λ)
    {lam : ℝ} (hlam : 0 < lam) (hell : ∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ)
    {b : E → E} {β : ℝ} (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 u x) +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c₀ x * Wkp.value 2 u x = f x) →
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K) ≤
        C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ := exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset hp
    hp_top hρΩ hK hKρ Λ hlam β κ
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hA).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C, hC⟩ := hunif hr₀
  exact ⟨C, hC hA.memBMO.locallyIntegrable hAΛ hell hη hb hbβ hc hcκ⟩

/-! ### The estimate on the whole half-space -/

/-- The arithmetic of the absorption: a bound $`D \le B F + 2 B r^{-1} G + 2 B r^{-2} U` together
with the interpolation inequality $`G \le \varepsilon D + (4 N^2 / \varepsilon) U` at the step
$`\varepsilon = r / (4 B + 1)` gives $`D \le (6 B + 16 B N^2 (4 B + 1)) (F + r^{-2} U)`. -/
private theorem le_mul_add_of_le_add_mul_of_le_add {B N r D F G U : ℝ} (hB : 0 ≤ B) (hr : 0 < r)
    (hD0 : 0 ≤ D) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hD : D ≤ B * F + 2 * B * (r⁻¹ * G) + 2 * B * ((r ^ 2)⁻¹ * U))
    (hG : G ≤ r / (4 * B + 1) * D + 4 * N ^ 2 / (r / (4 * B + 1)) * U) :
    D ≤ (6 * B + 16 * B * N ^ 2 * (4 * B + 1)) * (F + (r ^ 2)⁻¹ * U) := by
  have hB1 : 0 < 4 * B + 1 := by linarith
  have h₁ : r⁻¹ * (r / (4 * B + 1)) = 1 / (4 * B + 1) := by field_simp
  have h₂ : r⁻¹ * (4 * N ^ 2 / (r / (4 * B + 1))) = 4 * N ^ 2 * (4 * B + 1) * (r ^ 2)⁻¹ := by
    field_simp
  have h₃ : 2 * B * (1 / (4 * B + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hB1]
    linarith
  set V := (r ^ 2)⁻¹ * U
  have hV : 0 ≤ V := by positivity
  -- The gradient term is at most `D / 2 + 8 B N² (4 B + 1) V`.
  have hGr : 2 * B * (r⁻¹ * G) ≤ 1 / 2 * D + 8 * B * N ^ 2 * (4 * B + 1) * V := by
    calc 2 * B * (r⁻¹ * G)
        ≤ 2 * B * (r⁻¹ * (r / (4 * B + 1) * D + 4 * N ^ 2 / (r / (4 * B + 1)) * U)) := by
          gcongr
      _ = 2 * B * (r⁻¹ * (r / (4 * B + 1))) * D +
            2 * B * (r⁻¹ * (4 * N ^ 2 / (r / (4 * B + 1)))) * U := by ring
      _ = 2 * B * (1 / (4 * B + 1)) * D + 8 * B * N ^ 2 * (4 * B + 1) * V := by
          rw [h₁, h₂]
          ring
      _ ≤ 1 / 2 * D + 8 * B * N ^ 2 * (4 * B + 1) * V := by gcongr
  nlinarith [mul_nonneg hB hF, mul_nonneg hB hV,
    mul_nonneg (mul_nonneg (mul_nonneg hB (sq_nonneg N)) hB1.le) hF,
    mul_nonneg (mul_nonneg (mul_nonneg hB (sq_nonneg N)) hB1.le) hV]

/-- *The estimate on one ball, collected.* If on the ball $`B(y, r_0)`

$`\|D^2u\|_{L^p(H \cap B(y, r_0/2))} \le C_1 (\|f\| + r_0^{-1} \|\nabla u\| + r_0^{-2} \|u\|)`,
norms on $`H \cap B(y, r_0)`,

then the same holds for the extensions by zero off {lean}`H`, with the lower-order terms collected
in the single function $`h = r_0^{-1} |\nabla u| + r_0^{-2} |u|` at the price of a factor $`2`. -/
private theorem eLpNorm_indicator_norm_le_of_lpNorm_inter_ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C₁ : ℝ≥0} {r₀ : ℝ} (hr₀ : 0 < r₀) {H : Opens E} (u : Wkp volume H p 2)
    (f : Lp ℝ p (volume.restrict (H : Set E))) {y : E}
    (hloc : lpNorm (Wkp.iteratedGradient 1 u) p
        (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) ≤
      C₁ * (lpNorm f p (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        r₀⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
          (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        (r₀ ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict ((H : Set E) ∩ ball y r₀)))) :
    eLpNorm ((H : Set E).indicator fun x => ‖Wkp.iteratedGradient 1 u x‖) p
        (volume.restrict (ball y (r₀ / 2))) ≤
      ENNReal.ofReal C₁ *
          eLpNorm ((H : Set E).indicator f) p (volume.restrict (ball y (2 * (r₀ / 2)))) +
        ENNReal.ofReal (2 * C₁) * eLpNorm ((H : Set E).indicator fun x =>
          r₀⁻¹ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x‖ +
            (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u x‖) p (volume.restrict (ball y (2 * (r₀ / 2)))) := by
  have hHm : MeasurableSet (H : Set E) := H.isOpen.measurableSet
  set G := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  set U := Wkp.value 2 u
  rw [show 2 * (r₀ / 2) = r₀ by ring]
  simp only [eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    Measure.restrict_restrict hHm]
  set μB := volume.restrict ((H : Set E) ∩ ball y r₀)
  have hsub : μB ≤ volume.restrict (H : Set E) := Measure.restrict_mono inter_subset_left le_rfl
  have hG : MemLp G p μB := (Lp.memLp G).mono_measure hsub
  have hU : MemLp U p μB := (Lp.memLp U).mono_measure hsub
  have hh : MemLp (fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) p μB :=
    (hG.norm.const_mul _).add (hU.norm.const_mul _)
  have hDm : MemLp (Wkp.iteratedGradient 1 u) p (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  -- Each lower-order term is at most the `Lᵖ` norm of `h`.
  have hle {c : ℝ} (hc : 0 ≤ c) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] {g : E → K}
      (hg : ∀ x, c * ‖g x‖ ≤ r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) :
      c * lpNorm g p μB ≤ lpNorm (fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) p μB := by
    rw [← lpNorm_const_smul_of_nonneg hc]
    exact lpNorm_mono_real hh fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
      exact hg x
  have hGh := hle (K := IteratedGradient E 0) (g := G) (inv_nonneg.2 hr₀.le) fun x =>
    le_add_of_nonneg_right (by positivity)
  have hUh := hle (K := ℝ) (g := U) (by positivity) fun x => le_add_of_nonneg_left (by positivity)
  have key : lpNorm (Wkp.iteratedGradient 1 u) p
      (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) ≤ C₁ * lpNorm f p μB +
        2 * C₁ * lpNorm (fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖) p μB := by
    refine hloc.trans ?_
    nlinarith [C₁.coe_nonneg]
  simpa (disch := first | positivity | exact mul_nonneg (by positivity) lpNorm_nonneg) only
    [eLpNorm_norm _ hDm.aestronglyMeasurable, ofReal_lpNorm hDm,
      ofReal_lpNorm ((Lp.memLp f).mono_measure hsub), ofReal_lpNorm hh, ENNReal.ofReal_add,
      ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * C₁)]
    using ENNReal.ofReal_le_ofReal key

/-- *From the estimate on balls to the global estimate.* Let $`H \subseteq \mathbb{R}^{n+1}` be open
and $`u \in W^{2,p}(H)`, $`1 \le p < \infty`. If, on every ball $`B(y, r_0)`,

$`\|D^2u\|_{L^p(H \cap B(y, r_0/2))} \le C_1 (\|f\| + r_0^{-1} \|\nabla u\| + r_0^{-2} \|u\|)`,
norms on $`H \cap B(y, r_0)`,

then $`\|D^2u\|_{L^p(H)} \le B \|f\| + 2 B r_0^{-1} \|\nabla u\| + 2 B r_0^{-2} \|u\|` with
$`B = 2 \cdot 2^{n+1} C_1`, norms on {lean}`H`. -/
private theorem norm_iteratedGradient_le_of_lpNorm_inter_ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {C₁ : ℝ≥0} {r₀ : ℝ} (hr₀ : 0 < r₀) {H : Opens E} (u : Wkp volume H p 2)
    (f : Lp ℝ p (volume.restrict (H : Set E)))
    (hloc : ∀ y, lpNorm (Wkp.iteratedGradient 1 u) p
        (volume.restrict ((H : Set E) ∩ ball y (r₀ / 2))) ≤
      C₁ * (lpNorm f p (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        r₀⁻¹ * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
          (volume.restrict ((H : Set E) ∩ ball y r₀)) +
        (r₀ ^ 2)⁻¹ * lpNorm (Wkp.value 2 u) p (volume.restrict ((H : Set E) ∩ ball y r₀)))) :
    ‖Wkp.iteratedGradient 1 u‖ ≤ 2 * 2 ^ (n + 1) * C₁ * ‖f‖ +
      2 * (2 * 2 ^ (n + 1) * C₁) * (r₀⁻¹ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) +
      2 * (2 * 2 ^ (n + 1) * C₁) * ((r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  have hHm : MeasurableSet (H : Set E) := H.isOpen.measurableSet
  set D := Wkp.iteratedGradient 1 u
  set G := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  set U := Wkp.value 2 u
  set h : E → ℝ := fun x => r₀⁻¹ * ‖G x‖ + (r₀ ^ 2)⁻¹ * ‖U x‖
  have hh : MemLp h p (volume.restrict (H : Set E)) :=
    ((Lp.memLp G).norm.const_mul _).add ((Lp.memLp U).norm.const_mul _)
  -- Sum the ball estimates over the whole space.
  have hcov := eLpNorm_le_of_ae_eLpNorm_restrict_ball_le_add (μ := volume) (Fact.out : 1 ≤ p)
    hp_top ((aestronglyMeasurable_indicator_iff hHm).2 (Lp.aestronglyMeasurable D).norm)
    ((aestronglyMeasurable_indicator_iff hHm).2 (Lp.aestronglyMeasurable f))
    ((aestronglyMeasurable_indicator_iff hHm).2 hh.aestronglyMeasurable) one_le_two
    (half_pos hr₀) (Filter.Eventually.of_forall fun y =>
      eLpNorm_indicator_norm_le_of_lpNorm_inter_ball_le hr₀ u f (hloc y))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet,
    eLpNorm_norm _ (Lp.aestronglyMeasurable D), finrank_euclideanSpace_fin] at hcov
  have hf' : eLpNorm f p (volume.restrict (H : Set E)) ≠ ⊤ := Lp.eLpNorm_ne_top f
  have hh' : eLpNorm h p (volume.restrict (H : Set E)) ≠ ⊤ := hh.eLpNorm_ne_top
  have hcov' := ENNReal.toReal_mono (by finiteness) hcov
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh'),
    ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_two, ENNReal.toReal_ofReal C₁.coe_nonneg,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * C₁), ENNReal.toReal_ofNat] at hcov'
  -- The `Lᵖ` norm of `h` on `H` is at most `r₀⁻¹ ‖∇u‖ + r₀⁻² ‖u‖`.
  have hhn : lpNorm h p (volume.restrict (H : Set E)) ≤ r₀⁻¹ * ‖G‖ + (r₀ ^ 2)⁻¹ * ‖U‖ := by
    refine (lpNorm_add_le ((Lp.memLp G).norm.const_mul _) Fact.out).trans ?_
    rw [Lp.norm_eq_lpNorm_of_ae_eq .rfl, Lp.norm_eq_lpNorm_of_ae_eq .rfl]
    gcongr <;>
      exact lpNorm_le_mul_lpNorm_of_ae_le_mul ((Lp.aestronglyMeasurable _).norm.const_mul _)
        (Lp.memLp _) (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)])
  rw [Lp.norm_eq_lpNorm_of_ae_eq .rfl, Lp.norm_eq_lpNorm_of_ae_eq .rfl]
  refine (toReal_eLpNorm.symm.trans_le hcov').trans ?_
  rw [toReal_eLpNorm, toReal_eLpNorm]
  have : (0 : ℝ) ≤ 2 * 2 ^ (n + 1) * C₁ := by positivity
  nlinarith [lpNorm_nonneg (f := (f : E → ℝ)) (p := p) (μ := volume.restrict (H : Set E))]

/-- *The Calderón–Zygmund estimate on a half-space, explicit in the VMO modulus.* Let
$`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C` and $`\delta > 0`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous in general,
whose operators $`a(x)` are locally integrable and uniformly elliptic with the constants
$`\lambda, \Lambda`, and let $`r_0 > 0` be a radius at which the VMO modulus satisfies
$`\eta_a(16 r_0) \le \delta`. Then for every half-space
$`H = \{x \mid c_0 < \langle x, \nu\rangle\}` with $`\nu \ne 0`, every $`u \in W^{2,p}(H)` vanishing
on the boundary hyperplane, in the sense that its first-order part lies in $`W^{1,p}_0(H)`, with
$`\sum_{ij} a_{ij} \partial_i\partial_j u = f \in L^p(H)` almost everywhere on $`H` satisfies

$`\|D^2u\|_{L^p(H)} \le C (\|f\|_{L^p(H)} + r_0^{-2} \|u\|_{L^p(H)})`.

This is the half-space counterpart of the whole-space estimate
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le`. -/
theorem exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
      LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
      vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
        ENNReal.ofReal δ →
      ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C₁, δ, hδ, hmain⟩ :=
    exists_lpNorm_iteratedGradient_inter_ball_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  -- `B` is the constant of the global estimate with the gradient still on the right side.
  set B : ℝ≥0 := 2 * 2 ^ (n + 1) * C₁
  refine ⟨6 * B + 16 * B * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * (4 * B + 1), δ, hδ,
    fun {a r₀} hli hell hr₀ hη {H ν c₀} hν hH u hu f heq => ?_⟩
  have hD := norm_iteratedGradient_le_of_lpNorm_inter_ball_le hp_top hr₀ u f
    (fun y => hmain (x₀ := y) hli (hell.mono_set (subset_univ _)) hη hν hH rfl u
      (fun ψ hψ hψc _ => by
        obtain ⟨v, hv⟩ := W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu
        exact ⟨v, hv.trans (by simp)⟩)
      f (ae_restrict_of_ae_restrict_of_subset inter_subset_left heq))
  -- Absorb the gradient by the interpolation inequality with the step `r₀ / (4 B + 1)`.
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt hp_top hν hH hu
    (show 0 < r₀ / (4 * B + 1) by positivity)
  rw [finrank_euclideanSpace_fin] at hG
  push_cast at hG
  have hB : (B : ℝ) = 2 * 2 ^ (n + 1) * C₁ := by simp [B]
  rw [← hB] at hD
  push_cast
  exact le_mul_add_of_le_add_mul_of_le_add B.coe_nonneg hr₀ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hD hG

/-- *The Calderón–Zygmund estimate on a half-space for coefficients of vanishing mean oscillation.*
Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There is a constant $`C`, depending only on
{lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let $`a` be a
coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with the constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is a radius
$`r_0 > 0` such that for every half-space $`H = \{x \mid c_0 < \langle x, \nu\rangle\}` with
$`\nu \ne 0`, every $`u \in W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that its
first-order part lies in $`W^{1,p}_0(H)`, with
$`\sum_{ij} a_{ij} \partial_i\partial_j u = f \in L^p(H)` almost everywhere on $`H` satisfies

$`\|D^2u\|_{L^p(H)} \le C (\|f\|_{L^p(H)} + r_0^{-2} \|u\|_{L^p(H)})`.

There is such a radius $`r_0`, independent of $`H`; any radius with $`\eta_a(16 r_0) \le \delta`
works in {name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt`, which
states the estimate for a given $`r_0`. This is the half-space counterpart of the whole-space
estimate {name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`. -/
theorem exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {H : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp volume H p 2, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p (volume.restrict (H : Set E)),
        (∀ᵐ x ∂volume.restrict (H : Set E),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖Wkp.iteratedGradient 1 u‖ ≤ C * (‖f‖ + (r₀ ^ 2)⁻¹ * ‖Wkp.value 2 u‖) := by
  obtain ⟨C, δ, hδ, hC⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨r₀, hr₀, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

section Normalized

open Wkp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Normalizing the lower-order terms and the equation.* Dividing {lean}`A`, {lean}`b`, $`c` and
{lean}`f` by $`\lambda > 0` keeps {lean}`u` a solution of
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f`, and turns the bounds
$`\|b\| \le \beta \lambda` and $`|c| \le \kappa \lambda` into $`\|b\| \le \beta` and
$`|c| \le \kappa`. -/
theorem inv_smul_coefficients_of_le_mul {Omega : Opens E} {lam : ℝ} (hlam : 0 < lam)
    {A : E → E →L[ℝ] E} {b : E → E} {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam)
    {c₀ : E → ℝ} {κ : ℝ} (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam)
    {u : Wkp volume Omega p 2} {f : Lp ℝ p (volume.restrict (Omega : Set E))}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) :
    (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖(lam⁻¹ • b) x‖ ≤ β) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), |lam⁻¹ * c₀ x| ≤ κ) ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E ((lam⁻¹ • A) x ∘L iteratedGradient 1 u x) +
          ⟪(lam⁻¹ • b) x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ +
            lam⁻¹ * c₀ x * value 2 u x = (lam⁻¹ • f) x := by
  have hlam' : 0 < lam⁻¹ := inv_pos.2 hlam
  refine ⟨hbβ.mono fun x hx => ?_, hcκ.mono fun x hx => ?_,
    (heq.and (Lp.coeFn_smul lam⁻¹ f)).mono fun x ⟨hx, hfx⟩ => ?_⟩
  · rw [Pi.smul_apply, norm_inv_smul_le_iff hlam, mul_comm]
    exact hx
  · rw [abs_mul, abs_of_pos hlam', inv_mul_le_iff₀ hlam, mul_comm]
    exact hx
  · simp only [hfx, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.smul_comp, map_smul,
      real_inner_smul_left, ← hx]
    ring

/-- *The $`W^{2,p}` estimate near a flat boundary portion, uniformly in the VMO modulus, with
constants depending on the coefficients only through the ellipticity ratio.* Let $`1 < p < \infty`
and fix a bound {lean}`ratio` on the ellipticity ratio. There is a threshold $`\delta > 0`,
depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following property. Let
$`H = \{x \mid c_0 < \langle x, \nu\rangle\}` with $`\nu \ne 0` be a half-space of
$`\mathbb{R}^{n+1}`, let $`\Omega` and $`U` be open with $`\Omega \cap U = H \cap U`, let
$`K \subseteq U` be compact, and fix a radius $`r_0 > 0` and bounds $`\beta`, $`\gamma`. Then there
is a constant $`C`, depending only on these data, such that for every $`\lambda > 0`, every locally
integrable field $`A` of endomorphisms of $`\mathbb{R}^{n+1}` which is elliptic with constant
$`\lambda` and bounded by $`\mathrm{ratio} \cdot \lambda` at every point of $`U`, in the sense of
{name}`TauCeti.PDE.ellipticCLMSet`, and whose VMO modulus satisfies
$`\eta_A(r_0) \le \lambda \delta`, and for all $`b` and $`c` measurable with
$`\|b\| \le \beta \lambda` and $`|c| \le \gamma \lambda` almost everywhere on $`\Omega`, every
$`u \in W^{2,p}(\Omega)` with $`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` compactly
supported in $`U` and solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|D^2u\|_{L^p(\Omega \cap K)} \le C (\|f\|_{L^p(\Omega)} / \lambda + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

This is the normalized form of
{name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {H Omega U : Opens E} {ν : E} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → (Omega : Set E) ∩ U = (H : Set E) ∩ U →
      ∀ {K : Set E}, IsCompact K → K ⊆ U → ∀ {r₀ : ℝ}, 0 < r₀ → ∀ β γ : ℝ,
      ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam → ∀ {A : E → E →L[ℝ] E}, LocallyIntegrable A volume →
        (∀ x ∈ (U : Set E), A x ∈ ellipticCLMSet lam (ratio * lam)) →
        vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c x| ≤ γ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∃ v : W1p0 volume Omega p, W1p.value (v : W1p volume Omega p)
            =ᵐ[volume.restrict (Omega : Set E)] fun x => ψ x * value 2 u x) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict ((Omega : Set E) ∩ K)) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  -- The estimate for ellipticity constant `1`, applied to the coefficients and data divided by `λ`.
  obtain ⟨δ, hδ, hunif⟩ :=
    exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_inter_eq (n := n) hp hp_top one_pos ratio
  refine ⟨δ, hδ, fun {H Omega U ν c₀} hν hH hΩU {K} hK hKU {r₀} hr₀ β γ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hν hH hΩU hK hKU hr₀ β γ
  refine ⟨C, fun {lam} hlam {A} hli hell hη {b c} hb hbβ hc hcγ u f hu0 heq => ?_⟩
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcγ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcγ heq
  -- Dividing by `λ` maps `ellipticCLMSet λ (ratio * λ)` into `ellipticCLMSet 1 ratio`.
  have hell' : ∀ x ∈ (U : Set E), (lam⁻¹ • A) x ∈ ellipticCLMSet 1 ratio := fun x hx => by
    have h := smul_mem_ellipticCLMSet (inv_nonneg.2 hlam.le) (hell x hx)
    rwa [inv_mul_cancel₀ hlam.ne', mul_comm ratio, inv_mul_cancel_left₀ hlam.ne', ← Pi.smul_apply]
      at h
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c := fun x => lam⁻¹ * c x) (hli.smul lam⁻¹)
    hell' hη' (hb.const_smul _) hbβ' (hc.const_mul _) hcγ' u _ hu0 heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

/-- *The interior Calderón–Zygmund estimate with lower-order terms, uniformly in the VMO modulus,
with constants depending on the coefficients only through the ellipticity ratio.* Let
$`1 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be open, let the ball $`B(x, \rho)` lie
in $`\Omega`, let $`K \subseteq B(x, \rho)` be compact, and fix a bound {lean}`ratio` on the
ellipticity ratio and bounds {lean}`β`, {lean}`κ`. There is a threshold $`\delta > 0` such that for
every radius $`r_0 > 0` there is a constant $`C` with the following property. Let $`\lambda > 0`,
let $`A` be a locally integrable field of endomorphisms of $`\mathbb{R}^{n+1}`, bounded by
$`\mathrm{ratio} \cdot \lambda` and elliptic with constant $`\lambda` at every point of
$`B(x, \rho)`, with VMO modulus $`\eta_A(r_0) \le \lambda \delta`, and let $`b` and $`c` be
measurable with $`\|b\| \le \beta \lambda` and $`|c| \le \kappa \lambda` almost everywhere on
$`\Omega`. Then every $`u \in W^{2,p}(\Omega)` solving
$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f \in L^p(\Omega)` almost
everywhere on $`\Omega` satisfies

$`\|D^2u\|_{L^p(K)} \le C (\|f\|_{L^p(\Omega)} / \lambda + \|\nabla u\|_{L^p(\Omega)} + \|u\|_{L^p(\Omega)})`.

This is the normalized form of
{name}`TauCeti.PDE.exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset`. -/
theorem exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset_of_le_mul (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} {x : E} {ρ : ℝ} (hρΩ : ball x ρ ⊆ (Omega : Set E))
    {K : Set E} (hK : IsCompact K) (hKρ : K ⊆ ball x ρ) (ratio : ℝ≥0) (β κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r₀ : ℝ}, 0 < r₀ → ∃ C : ℝ, ∀ {lam : ℝ}, 0 < lam →
      ∀ {A : E → E →L[ℝ] E}, LocallyIntegrable A volume →
      (∀ y ∈ ball x ρ, ‖A y‖ ≤ ratio * lam) →
      (∀ y ∈ ball x ρ, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) →
      vmoModulus A volume r₀ ≤ ENNReal.ofReal (lam * δ) →
      ∀ {b : E → E} {c₀ : E → ℝ}, AEStronglyMeasurable b (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β * lam) →
        AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)) →
        (∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ * lam) →
      ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
            ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
        lpNorm (iteratedGradient 1 u) p (volume.restrict K) ≤
          C * (‖f‖ / lam + ‖iteratedGradient 0 (lowerOrder 1 u)‖ + ‖value 2 u‖) := by
  obtain ⟨δ, hδ, hunif⟩ := exists_lpNorm_iteratedGradient_le_of_vmoModulus_le_of_ball_subset hp
    hp_top hρΩ hK hKρ ratio one_pos β κ
  refine ⟨δ, hδ, fun {r₀} hr₀ => ?_⟩
  obtain ⟨C, hC⟩ := hunif hr₀
  refine ⟨C, fun {lam} hlam {A} hli hAΛ hell hη {b c₀} hb hbβ hc hcκ u f heq => ?_⟩
  obtain ⟨hAΛ', hell'⟩ := inv_smul_principal_of_le_mul hlam hAΛ hell
  have hη' := vmoModulus_inv_smul_le hlam (hη.trans_eq (ENNReal.ofReal_mul hlam.le))
  obtain ⟨hbβ', hcκ', heq'⟩ := inv_smul_coefficients_of_le_mul hlam hbβ hcκ heq
  have key := hC (A := lam⁻¹ • A) (b := lam⁻¹ • b) (c₀ := fun x => lam⁻¹ * c₀ x) (hli.smul lam⁻¹)
    hAΛ' hell' hη' (hb.const_smul _) hbβ' (hc.const_mul _) hcκ' u _ heq'
  rwa [norm_inv_smul_of_nonneg hlam.le] at key

end Normalized

end PDE

end TauCeti
