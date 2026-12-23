/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.TorsionFunction.Ball
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsion function of the unit ball as a weak solution

Let $`B` be the unit ball of $`\mathbb{R}^n`, $`n \ge 1`, and $`v(x) = (1 - \|x\|^2) / (2n)` its
torsion function ({name}`TauCeti.PDE.ballTorsionFunction`). This file identifies $`v` with the
Lax–Milgram solution of the Dirichlet problem $`-\Delta u = 1` in $`B`, $`u = 0` on $`\partial B`,
and computes its norms in $`H^1(B)`:

* an element $`u \in H^1_0(B)` is the weak solution of $`-\Delta u = 1` exactly when it equals $`v`
  almost everywhere
  ({forward}`TauCeti.PDE.isWeakSolutionDirichlet_iff_value_ae_eq_ballTorsionFunction`);
* if $`u \in H^1(B)` equals $`v`, then $`\|\nabla u\|^2_{L^2} = |B| / (n (n + 2))`
  ({forward}`TauCeti.PDE.norm_gradient_sq_of_value_ae_eq_ballTorsionFunction`) and
  $`\|u\|^2_{L^2} = 2 |B| / (n^2 (n + 2) (n + 4))`
  ({forward}`TauCeti.PDE.norm_value_sq_of_value_ae_eq_ballTorsionFunction`).

The domain is any $`\Omega` of type {name}`TopologicalSpace.Opens` of $`\mathbb{R}^n` whose
underlying set is the unit ball, so the statements apply to whichever bundling of the ball a caller
uses. The norms are radial integrals, computed from the moments $`\int_B \|x\|^s = n / (n + s) |B|`
({name}`TauCeti.integral_norm_rpow_ball`). Their sum is $`\|u\|^2_{H^1}`, the left side of the a
priori bound $`\|u\|_{H^1} \le \|f\|_{L^2} / C` for a coercivity constant $`C` of the energy form on
$`H^1_0(B)`.

More generally, on $`\mathbb{R}^n` = {name}`EuclideanSpace` over $`\mathbb{R}` indexed by $`\iota`,
$`n = \operatorname{card} \iota`, the file records the $`H^1` facts about $`v` that its weak
formulation needs:

* on every bounded open set it is represented by an element of $`H^1` whose weak gradient is its
  classical gradient $`-x / n` ({forward}`TauCeti.PDE.exists_w1p_value_ae_eq_ballTorsionFunction`);
* the precise representative of the gradient of such an element is $`-x / n`
  ({forward}`TauCeti.PDE.eqOn_preciseRepresentative_gradient_ballTorsionFunction`);
* on every open set, for $`n \ge 1`, such an element solves $`-\Delta u = 1` weakly with a scalar
  datum: $`\int_{\Omega} \nabla u \cdot \nabla\varphi = \int_{\Omega} \varphi` for every test
  function $`\varphi`
  ({forward (full := TauCeti.PDE.energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction)}`energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.1.2, §6.2.1–§6.2.2.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 8.2.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The radial moments $`\int_B \|x\|^s = (n + 1) |B| / (n + 1 + s)` of the unit ball $`B` of
$`\mathbb{R}^{n+1}`, for $`s \ge 0`. -/
private theorem integral_ball_norm_rpow {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖x‖ ^ s =
      (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) / (n + 1 + s) := by
  rw [integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    zero_le_one, finrank_euclideanSpace_fin, Real.one_rpow]
  push_cast
  ring

/-- *The weak solution of $`-\Delta u = 1` on the unit ball is the torsion function.* On the unit
ball $`B` of $`\mathbb{R}^{n+1}`, an element $`u \in H^1_0(B)` solves $`-\Delta u = 1` in $`B`,
$`u = 0` on $`\partial B`, weakly exactly when it equals $`(1 - \|x\|^2) / (2(n + 1))` almost
everywhere. -/
theorem isWeakSolutionDirichlet_iff_value_ae_eq_ballTorsionFunction
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ => 1)
    (u : W1p0 volume Omega 2) :
    IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u ↔
      W1p.value (u : W1p volume Omega 2)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          ballTorsionFunction (Fin (n + 1)) := by
  have hw : ContDiff ℝ 2 (ballTorsionFunction (Fin (n + 1))) := contDiff_ballTorsionFunction
  have hw0 : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ballTorsionFunction (Fin (n + 1)) x = 0 := fun x hx => by
    rw [hΩ, frontier_ball 0 one_ne_zero] at hx
    exact ballTorsionFunction_eq_zero_of_mem_sphere hx
  have hfΔ : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      -Δ (ballTorsionFunction (Fin (n + 1))) := by
    filter_upwards [hf] with x hx
    rw [hx, Pi.neg_apply, laplacian_ballTorsionFunction, neg_neg]
  -- Every weak solution is the classical solution `v`.
  have key {v : W1p0 volume Omega 2} (hv : IsWeakSolutionDirichlet (fun _ => 1) 0 0 f v) :=
    hv.value_ae_eq_of_contDiffOn hΩ.le hw.contDiffOn hw.continuous.continuousOn hw0 hfΔ
  refine ⟨key, fun hu => ?_⟩
  -- Conversely, `u` has the value of the Lax–Milgram solution, so it is that solution.
  obtain ⟨u₀, hu₀, -⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hΩ.le f
  have huu₀ : u = u₀ := Subtype.ext (W1p.ext_value (Lp.ext (hu.trans (key hu₀).symm)))
  exact huu₀ ▸ hu₀

/-- *The Dirichlet energy of the torsion function of the unit ball.* If $`u \in H^1(B)` equals the
torsion function $`(1 - \|x\|^2) / (2(n + 1))` of the unit ball $`B` of $`\mathbb{R}^{n+1}`, then
$`\|\nabla u\|^2_{L^2(B)} = |B| / ((n + 1)(n + 3))`. -/
theorem norm_gradient_sq_of_value_ae_eq_ballTorsionFunction
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1) {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      ballTorsionFunction (Fin (n + 1))) :
    ‖W1p.gradient u‖ ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) / ((n + 1) * (n + 3)) := by
  rw [Lp.norm_sq_eq_integral_of_ae_eq
    (W1p.gradient_ae_eq_of_contDiffOn u contDiff_ballTorsionFunction.contDiffOn hu), hΩ]
  simp_rw [gradient_ballTorsionFunction, norm_smul, mul_pow]
  rw [integral_const_mul]
  simp_rw [← Real.rpow_two ‖_‖]
  rw [integral_ball_norm_rpow zero_le_two]
  simp only [norm_neg, norm_inv, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs,
    Real.rpow_two]
  rw [abs_of_pos (by positivity)]
  field_simp
  ring

/-- *The $`L^2` norm of the torsion function of the unit ball.* If $`u \in H^1(B)` equals the
torsion function $`(1 - \|x\|^2) / (2(n + 1))` of the unit ball $`B` of $`\mathbb{R}^{n+1}`, then
$`\|u\|^2_{L^2(B)} = 2 |B| / ((n + 1)^2 (n + 3)(n + 5))`. -/
theorem norm_value_sq_of_value_ae_eq_ballTorsionFunction
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1) {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      ballTorsionFunction (Fin (n + 1))) :
    ‖W1p.value u‖ ^ 2 = 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) /
      ((n + 1) ^ 2 * (n + 3) * (n + 5)) := by
  have hint {r : ℝ} (hr : 0 ≤ r) :
      Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖ ^ r) (volume.restrict (ball 0 1)) :=
    integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  -- The square of the torsion function is a combination of the radial moments of order `0, 2, 4`.
  have hsq (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖ballTorsionFunction (Fin (n + 1)) x‖ ^ 2 =
      (4 * ((n : ℝ) + 1) ^ 2)⁻¹ * (‖x‖ ^ (0 : ℝ) - 2 * ‖x‖ ^ (2 : ℝ) + ‖x‖ ^ (4 : ℝ)) := by
    rw [Real.norm_eq_abs, sq_abs, ballTorsionFunction_apply, Fintype.card_fin, Real.rpow_zero,
      Real.rpow_ofNat, Real.rpow_ofNat]
    push_cast
    field_simp
    ring
  rw [Lp.norm_sq_eq_integral_of_ae_eq hu, hΩ]
  simp_rw [hsq]
  rw [integral_const_mul,
    integral_add (f := fun x => ‖x‖ ^ (0 : ℝ) - 2 * ‖x‖ ^ (2 : ℝ))
      ((hint le_rfl).sub ((hint zero_le_two).const_mul 2)) (hint zero_le_four),
    integral_sub (hint le_rfl) ((hint zero_le_two).const_mul 2), integral_const_mul]
  rw [integral_ball_norm_rpow le_rfl, integral_ball_norm_rpow zero_le_two,
    integral_ball_norm_rpow zero_le_four]
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- On a bounded open set, the torsion function of the unit ball is represented by an element of
$`H^1(\Omega)` whose weak gradient is its classical gradient $`-x / n`. -/
theorem exists_w1p_value_ae_eq_ballTorsionFunction {Ω : Opens (EuclideanSpace ℝ ι)}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) :
    ∃ u : W1p volume Ω 2, W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction ι ∧
      W1p.gradient u =ᵐ[volume.restrict Ω] fun x => -(Fintype.card ι : ℝ)⁻¹ • x := by
  simpa [gradient_ballTorsionFunction_eq] using
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2) isOpen_univ
      contDiff_ballTorsionFunction.contDiffOn hΩ.isCompact_closure subset_closure (subset_univ _)

/-- The precise representative of the gradient of the torsion function is its classical gradient
$`-x / n` on the open set. -/
theorem eqOn_preciseRepresentative_gradient_ballTorsionFunction
    {Ω : Opens (EuclideanSpace ℝ ι)} {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction ι) :
    EqOn (preciseRepresentative volume (W1p.gradient u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
      (fun x => -(Fintype.card ι : ℝ)⁻¹ • x) Ω := by
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    ((Lp.memLp (W1p.gradient u)).locallyIntegrableOn (by norm_num)) ?_
    (continuous_const_smul _).continuousOn
  simpa [gradient_ballTorsionFunction_eq] using
    W1p.gradient_ae_eq_of_contDiffOn u contDiff_ballTorsionFunction.contDiffOn hu

/-- *The torsion function solves $`-\Delta u = 1` weakly, with a scalar datum.* In dimension
$`n \ge 1`, on every open set {lean}`Ω`, an element of $`H^1(\Omega)` equal to the torsion function
satisfies $`\int_{\Omega} \nabla u \cdot \nabla\varphi = \int_{\Omega} \varphi` for every test
function {lean}`φ`. -/
theorem energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction
    [Nonempty ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)} {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction ι)
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, φ x := by
  rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul hu,
    contDiff_ballTorsionFunction.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => φ.zero_on_compl hx]
  simp [← integral_neg]

end PDE

end TauCeti
