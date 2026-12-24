/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
public import TauCeti.Analysis.PDE.TorsionFunction.Ball
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.PDE.TorsionFunction.WeakSolution
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# A divergence datum for the torsion function of the ball

On $`\mathbb{R}^{n+1}` the vector field $`F(x) = x_0 e_0`
({forward (full := TauCeti.Examples.TorsionDivergenceDatum.coordinateField)}`coordinateField`) has
divergence $`1`
({forward (full := TauCeti.Examples.TorsionDivergenceDatum.hasWeakDivergenceOn_coordinateField)}`hasWeakDivergenceOn_coordinateField`).
So the right-hand side of Poisson's equation $`-\Delta u = 1` can be written either as a scalar
datum or as the divergence of $`F`, and the interior Schauder estimate for divergence-form
equations,

$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G`, the weak form
$`\int \langle a \nabla u, \nabla\varphi\rangle = \int \langle G, \nabla\varphi\rangle + \int f \varphi`,

applies to a solution with the datum in either slot: $`f = 1` and $`G = 0`, or $`f = 0` and
$`G = -F`. The test case is the torsion function $`u(x) = (1 - \|x\|^2) / (2 (n + 1))` of the unit
ball ({name}`TauCeti.PDE.ballTorsionFunction`), which solves $`-\Delta u = 1`. On every bounded open
set it is represented by an element of $`H^1`
({name}`TauCeti.PDE.exists_w1p_value_ae_eq_ballTorsionFunction`), and on every open set such an
element solves the equation weakly in both forms: with the scalar datum
{name}`TauCeti.PDE.energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction`
and with the divergence datum
{forward (full := TauCeti.Examples.TorsionDivergenceDatum.energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_inner_neg_coordinateField)}`energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_inner_neg_coordinateField`.

On the closed ball $`\operatorname{closedBall}(x_0, R)` with
$`B_{2R} = \operatorname{ball}(x_0, 2R) \subseteq \Omega`, the estimate bounds the $`\beta`-Hölder
constant of $`\nabla u` on $`\operatorname{closedBall}(x_0, R)` by
$`C (D + R^{-(n+1)/2-\beta} \|\nabla u\|_{L^2(\Omega)})`, where $`D` is the data term. The two
placements give data terms of the same order $`R^{1-\beta}`:

* *The field slot*
  ({forward (full := TauCeti.Examples.TorsionDivergenceDatum.exists_holderOnWith_preciseRepresentative_gradient_divergenceDatum)}`exists_holderOnWith_preciseRepresentative_gradient_divergenceDatum`).
  $`G = -F` is $`1`-Lipschitz, so for $`\beta \le \alpha \le 1` it is $`\alpha`-Hölder on $`B_{2R}`
  with constant $`(4R)^{1-\alpha}`, and with this constant the data term
  $`[G]_{\alpha} R^{\alpha-\beta}` is $`4^{1-\alpha} R^{1-\beta}`.
* *The scalar slot*
  ({forward (full := TauCeti.Examples.TorsionDivergenceDatum.exists_holderOnWith_preciseRepresentative_gradient_scalarDatum)}`exists_holderOnWith_preciseRepresentative_gradient_scalarDatum`).
  For $`2 \le q \le \infty` with $`\beta \le 1 - (n + 1) / q`, the data term
  $`R^{1-(n+1)/q-\beta} \|1\|_{L^q(B_{2R})}` is $`(\omega 2^{n+1})^{1/q} R^{1-\beta}`, with
  $`\omega` the volume of the unit ball: the gain $`R^{(n+1)/q}` of the norm of the constant datum
  exactly offsets the loss $`R^{-(n+1)/q}` in the exponent.

With $`\alpha = 1` and $`q = \infty` both data terms are exactly $`R^{1-\beta}`. This is the scaling
of the left-hand side: the best $`\beta`-Hölder constant of the gradient $`-x / (n + 1)` on a closed
ball of radius $`R` is $`(2R)^{1-\beta} / (n + 1)`, attained at antipodal points.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.32 (the interior $`C^{1,\alpha}` estimate in divergence form).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (Schauder estimates for equations in
  divergence form).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
  TauCeti.PDE
open scoped ENNReal NNReal Distributions Gradient RealInnerProductSpace

namespace TauCeti.Examples.TorsionDivergenceDatum

variable {n : ℕ}

/-! ### The field $`x_0 e_0` -/

/-- The vector field $`F(x) = x_0 e_0` on $`\mathbb{R}^{n+1}`, whose divergence is $`1`. -/
def coordinateField (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  x 0 • EuclideanSpace.single 0 1

@[simp]
theorem coordinateField_apply (x : EuclideanSpace ℝ (Fin (n + 1))) :
    coordinateField n x = x 0 • EuclideanSpace.single 0 1 :=
  (rfl)

/-- The field $`x_0 e_0` is $`1`-Lipschitz. -/
theorem lipschitzWith_coordinateField : LipschitzWith 1 (coordinateField n) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [dist_eq_norm, coordinateField_apply, ← sub_smul, norm_smul] using
    PiLp.norm_apply_le (x - y) 0

/-- *The divergence of $`x_0 e_0` is $`1`:* $`\int \langle F, \nabla\varphi\rangle = -\int \varphi`
for every test function $`\varphi`.
-/
theorem hasWeakDivergenceOn_coordinateField (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasWeakDivergenceOn volume Ω (coordinateField n) fun _ => 1 := by
  set ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h := (ℓ.contDiff.contDiffOn (s := Ω)).hasWeakFDerivOn_fderiv (μ := volume)
  rw [show fderiv ℝ ℓ = fun _ => ℓ from funext fun _ => ℓ.fderiv] at h
  rw [show coordinateField n = fun x => x 0 • EuclideanSpace.single 0 1 from
    funext coordinateField_apply]
  simpa [ℓ] using
    (hasWeakFDerivOn_iff.1 h (EuclideanSpace.single 0 1)).hasWeakDivergenceOn_smul_const

/-! ### The torsion function with the divergence datum -/

/-- *The torsion function solves $`-\Delta u = \operatorname{div} F` weakly, with the divergence
datum $`F = x_0 e_0`.* On every open set {lean}`Ω`, an element of $`H^1(\Omega)` equal to the
torsion function satisfies
$`\int_{\Omega} \nabla u \cdot \nabla\varphi = \int_{\Omega} \langle-F, \nabla\varphi\rangle` for
every test function {lean}`φ`: it is the weak solution of $`-\Delta u = -\operatorname{div} G` with
$`G = -F`. -/
theorem energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_inner_neg_coordinateField
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction (Fin (n + 1)))
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪-coordinateField n x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫ := by
  rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction hu,
    φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => φ.zero_on_compl hx]
  simp only [inner_neg_left, integral_neg,
    (hasWeakDivergenceOn_coordinateField Ω).integral_inner_gradient_eq_neg_integral_mul φ,
    mul_one, neg_neg]

/-! ### The Schauder estimate with the datum in either slot -/

/-- *The Schauder estimate for the torsion function, with the datum in the field slot.* Let
$`0 < \beta < 1` and $`\beta \le \alpha \le 1`. There is $`C \ge 0` such that for every open
$`\Omega \subseteq \mathbb{R}^{n+1}` and every $`u \in H^1(\Omega)` equal to the torsion function,
if $`\operatorname{ball}(x_0, 2R) \subseteq \Omega` then the precise representative of $`\nabla u`
is {lean}`β`-Hölder on $`\operatorname{closedBall}(x_0, R)` with constant
$`C (4^{1-\alpha} R^{1-\beta} + R^{-(n+1)/2-\beta} \|\nabla u\|_{L^2(\Omega)})`. The first term is
the data term $`[G]_{\alpha} R^{\alpha-\beta}` of the general estimate for $`G = -x_0 e_0`, which is
{lean}`α`-Hölder on $`\operatorname{ball}(x_0, 2R)` with constant $`(4R)^{1-\alpha}`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_divergenceDatum
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω 2},
      W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction (Fin (n + 1)) →
      ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R → ball x₀ (2 * R) ⊆ Ω →
        HolderOnWith (C * (4 ^ (1 - (α : ℝ)) * R ^ (1 - (β : ℝ)) +
            R ^ (-(((n : ℝ) + 1) / 2 + β)) * ‖W1p.gradient u‖)).toNNReal β
          (preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          (closedBall x₀ R) := by
  obtain ⟨C, hC, h⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
      (n := n) hβ hβ1 hβα (q := ⊤) le_top (by simpa using hβ1.le) (lam := 1) (Lam := 1) (M := 0)
  refine ⟨C, hC, fun {Ω u} hu {x₀ R} hR hΩ => ?_⟩
  have hball : thickening R (closedBall x₀ R) = ball x₀ (2 * R) := by
    rw [thickening_closedBall hR hR.le, two_mul]
  -- The field `G = -F` is `1`-Lipschitz, so `α`-Hölder on `ball x₀ (2R)`, of diameter at most
  -- `4R`, with constant `(4R)^{1-α}`.
  have hG : HolderOnWith (1 * (4 * R).toNNReal ^ (1 - (α : ℝ))) α
      (-coordinateField n) (thickening R (closedBall x₀ R)) := by
    have hF : LipschitzWith 1 (-coordinateField n) := by
      simpa using (lipschitzWith_coordinateField (n := n)).neg
    refine hball ▸ (hF.lipschitzOnWith.holderOnWith.of_le (fun x hx y hy => ?_) hα1)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((dist_triangle_right x y x₀).trans ?_)
    linarith [mem_ball.1 hx, mem_ball.1 hy]
  have hH := h (uniformlyEllipticOn_const_one_one _)
    ((holderWith_zero_iff.2 fun _ _ => rfl).holderOnWith _) hG (by simp) (f := 0) MemLp.zero
    (fun φ => by
      rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_inner_neg_coordinateField hu]
      simp)
    hR (hball ▸ hΩ)
  have hK : ((1 * (4 * R).toNNReal ^ (1 - (α : ℝ)) : ℝ≥0) : ℝ) * R ^ ((α : ℝ) - β) =
      4 ^ (1 - (α : ℝ)) * R ^ (1 - (β : ℝ)) := by
    -- The powers of `R` combine: `R^{1-α} R^{α-β} = R^{1-β}`.
    have hRe : R ^ (1 - (α : ℝ)) * R ^ ((α : ℝ) - β) = R ^ (1 - (β : ℝ)) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    rw [← hRe]
    simp (disch := positivity) only [one_mul, NNReal.coe_rpow, Real.coe_toNNReal, Real.mul_rpow]
    ring
  simpa only [hK, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] using hH

/-- *The Schauder estimate for the torsion function, with the datum in the scalar slot.* Let
$`0 < \beta < 1`, $`2 \le q \le \infty` and $`\beta \le 1 - (n + 1) / q`, where
$`(n + 1) / \infty = 0`, and let $`\omega` be the volume of the unit ball. There is $`C \ge 0` such
that for every open $`\Omega \subseteq \mathbb{R}^{n+1}` and every $`u \in H^1(\Omega)` equal to the
torsion function, if $`\operatorname{ball}(x_0, 2R) \subseteq \Omega` then the precise
representative of $`\nabla u` is {lean}`β`-Hölder on $`\operatorname{closedBall}(x_0, R)` with
constant $`C ((\omega 2^{n+1})^{1/q} R^{1-\beta} + R^{-(n+1)/2-\beta} \|\nabla u\|_{L^2(\Omega)})`.
The first term is the data term $`R^{1-(n+1)/q-\beta} \|1\|_{L^q(\operatorname{ball}(x_0, 2R))}` of
the general estimate for $`f = 1`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_scalarDatum
    {β : ℝ≥0} {q : ℝ≥0∞} (hβ : 0 < β) (hβ1 : β < 1) (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω 2},
      W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction (Fin (n + 1)) →
      ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R → ball x₀ (2 * R) ⊆ Ω →
        HolderOnWith (C * ((volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
              2 ^ (n + 1)) ^ (1 / q.toReal) * R ^ (1 - (β : ℝ)) +
            R ^ (-(((n : ℝ) + 1) / 2 + β)) * ‖W1p.gradient u‖)).toNNReal β
          (preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          (closedBall x₀ R) := by
  obtain ⟨C, hC, h⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
      (n := n) hβ hβ1 le_rfl hq hβq (lam := 1) (Lam := 1) (M := 0)
  refine ⟨C, hC, fun {Ω u} hu {x₀ R} hR hΩ => ?_⟩
  have hball : thickening R (closedBall x₀ R) = ball x₀ (2 * R) := by
    rw [thickening_closedBall hR hR.le, two_mul]
  have : IsFiniteMeasure (volume.restrict (ball x₀ (2 * R))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hH := h (uniformlyEllipticOn_const_one_one _)
    ((holderWith_zero_iff.2 fun _ _ => rfl).holderOnWith _)
    ((holderWith_zero_iff.2 fun _ _ => rfl).holderOnWith _) (G := 0) (by simp) (f := fun _ => 1)
    (hball ▸ memLp_const 1)
    (fun φ => by
      rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction hu]
      simp)
    hR (hball ▸ hΩ)
  -- The `Lᵠ` norm of `1` on `ball x₀ (2R)` is `(ω (2R)^{n+1})^{1/q}`, and its factor
  -- `R^{(n+1)/q}` cancels the loss `R^{-(n+1)/q}` in the exponent.
  have hD : R ^ (1 - ((n : ℝ) + 1) / q.toReal - β) *
      (eLpNorm (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (1 : ℝ)) q
        (volume.restrict (thickening R (closedBall x₀ R)))).toReal =
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * 2 ^ (n + 1)) ^
        (1 / q.toReal) * R ^ (1 - (β : ℝ)) := by
    -- The powers of `R` combine: `R^{1-(n+1)/q-β} (R^{n+1})^{1/q} = R^{1-β}`.
    have hRe : R ^ (1 - ((n : ℝ) + 1) / q.toReal - β) * (R ^ (n + 1)) ^ (1 / q.toReal) =
        R ^ (1 - (β : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
      congr 1
      push_cast
      ring
    rw [hball, Measure.toReal_eLpNorm_const_ball volume (1 : ℝ) (lt_of_lt_of_le two_pos hq).ne' x₀
      (by positivity), norm_one, one_mul, finrank_euclideanSpace_fin, ← hRe, mul_pow]
    simp (disch := positivity) only [Real.mul_rpow]
    ring
  simpa only [hD, inner_zero_left, integral_zero, zero_add, NNReal.coe_zero, zero_mul] using hH

end TauCeti.Examples.TorsionDivergenceDatum
