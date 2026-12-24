/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Integrable
public import TauCeti.Combinatorics.Tiling.Lozenge.Lattice
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel $`G_w` inverts the Kasteleyn matrix of the plane

For liquid type weights $`w = (w_1, w_2, w_3)`, the kernel
$`G_w(d) = (4\pi^2)^{-1} \iint_{[0,2\pi]^2} e^{i(d_1\theta + d_2\varphi)} / P_w(\theta, \varphi) \, d\theta \, d\varphi`
({name}`TauCeti.lozengeKernel`) satisfies
$`w_3 G_w(d) + w_2 G_w(d + e_1) + w_1 G_w(d - e_2) = [d = 0]`
({forward}`TauCeti.IsLiquidWeights.lozengeKernel_three_term`, and
{forward}`TauCeti.lozengeKernel_three_term_of_integrableOn` whenever $`1 / P_w` is integrable on the
torus and $`P_w \ne 0` almost everywhere on it): the three terms combine the integrands into
$`e^{i(d_1\theta + d_2\varphi)} P_w / P_w`, which is $`e^{i(d_1\theta + d_2\varphi)}` off the zeros
of $`P_w`, a null set whenever $`w_2, w_3 \ne 0`
({forward}`TauCeti.ae_lozengeCharFun_ne_zero_of_ne_zero`), and the Fourier integral of that
exponential over the torus is $`4\pi^2 [d = 0]`.

The Kasteleyn matrix of the plane has an entry $`w_k` at $`(W(u), B(v'))` when the two faces share
an edge of direction $`k`, and $`0` otherwise. The white face $`W(u)` meets the black faces across
its three edges {name}`TauCeti.TriFace.edge` $`k` of $`W(u)` ({name}`TauCeti.TriFace.edge`), and the
black face $`B(v'')` the white faces across its three edges. So the three-term identity says that
$`K^{-1}_{\infty}(B(v'), W(v)) = G_w(v' - v)` is a two-sided inverse of the Kasteleyn matrix:
$`\Sigma_{v'} K(W(u), B(v')) G_w(v' - v) = [u = v]`
({forward}`TauCeti.IsLiquidWeights.sum_edge_lozengeKernel`) and
$`\Sigma_u G_w(v' - u) K(W(u), B(v'')) = [v' = v'']`
({forward}`TauCeti.IsLiquidWeights.sum_lozengeKernel_edge`), each sum running over the three edges
of the fixed face.

The orthogonality relation used is
$`\iint_{(0,2\pi]^2} e^{i(d_1\theta + d_2\varphi)} \, d\theta \, d\varphi = 4\pi^2 [d = 0]`
({name}`TauCeti.setIntegral_cexp_intCast_mul_add_intCast_mul_mul_I`).

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Theorem 4.11.
* R. Kenyon, _Local statistics of lattice dimers_, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997).
* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009),
  Section 6.1.
* R. Kenyon, A. Okounkov, S. Sheffield, _Dimers and amoebae_, Ann. of Math. 163 (2006),
  Theorem 4.3.
-/

public section

noncomputable section

open Complex Set MeasureTheory

namespace TauCeti

variable {w₁ w₂ w₃ : ℝ}

/-- For $`w_2, w_3 \ne 0`, $`P_w` is almost everywhere nonzero on $`\mathbb{R}^2`: at a zero,
$`\cos \theta = (w_1^2 - w_2^2 - w_3^2) / (2 w_2 w_3)`, a null set of $`\theta`. -/
theorem ae_lozengeCharFun_ne_zero_of_ne_zero (h₂ : w₂ ≠ 0) (h₃ : w₃ ≠ 0) :
    ∀ᵐ p : ℝ × ℝ, lozengeCharFun w₁ w₂ w₃ p.1 p.2 ≠ 0 := by
  have hnull : volume ({θ : ℝ | Real.cos θ = (w₁ ^ 2 - w₂ ^ 2 - w₃ ^ 2) / (2 * w₂ * w₃)} ×ˢ
      (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_setOf_cos_eq, zero_mul]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) hnull)
  exact ⟨cos_eq_of_lozengeCharFun_eq_zero h₂ h₃ (not_not.1 hp), mem_univ _⟩

/-- Off the zeros of $`P_w`, the integrands of $`G_w(d)`, $`G_w(d + e_1)` and $`G_w(d - e_2)`
combine with the weights {lean}`w₃`, {lean}`w₂`, {lean}`w₁` into $`e^{i(d_1\theta + d_2\varphi)}`.
-/
private theorem lozengeKernel_integrand_three_term (d : ℤ × ℤ) {p : ℝ × ℝ}
    (hp : lozengeCharFun w₁ w₂ w₃ p.1 p.2 ≠ 0) :
    (w₃ : ℂ) * (exp ((d.1 * p.1 + d.2 * p.2 : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ p.1 p.2) +
        w₂ * (exp (((d + (1, 0)).1 * p.1 + (d + (1, 0)).2 * p.2 : ℝ) * I) /
          lozengeCharFun w₁ w₂ w₃ p.1 p.2) +
        w₁ * (exp (((d - (0, 1)).1 * p.1 + (d - (0, 1)).2 * p.2 : ℝ) * I) /
          lozengeCharFun w₁ w₂ w₃ p.1 p.2) =
      exp ((d.1 * p.1 + d.2 * p.2 : ℝ) * I) := by
  set E := exp ((d.1 * p.1 + d.2 * p.2 : ℝ) * I)
  have e1 : exp (((d + (1, 0)).1 * p.1 + (d + (1, 0)).2 * p.2 : ℝ) * I) = E * exp (p.1 * I) := by
    rw [← exp_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  have e2 : exp (((d - (0, 1)).1 * p.1 + (d - (0, 1)).2 * p.2 : ℝ) * I) =
      E * exp (-(p.2 * I)) := by
    rw [← exp_add]; congr 1; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  rw [e1, e2, ← div_mul_cancel₀ E hp]
  rw [lozengeCharFun_def] at hp ⊢
  field_simp

/-- Whenever $`1 / P_w` is integrable on the torus, a combination
$`a G_w(d_0) + b G_w(d_1) + c G_w(d_2)` is $`(4\pi^2)^{-1}` times the integral of the same
combination of the integrands. -/
private theorem lozengeKernel_linear_combination
    (hP : IntegrableOn (fun p : ℝ × ℝ => (lozengeCharFun w₁ w₂ w₃ p.1 p.2)⁻¹)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)))
    (a b c : ℂ) (d₀ d₁ d₂ : ℤ × ℤ) :
    a * lozengeKernel w₁ w₂ w₃ d₀ + b * lozengeKernel w₁ w₂ w₃ d₁ +
        c * lozengeKernel w₁ w₂ w₃ d₂ =
      ((4 * Real.pi ^ 2)⁻¹ : ℝ) • ∫ p in Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi),
        (a * (exp ((d₀.1 * p.1 + d₀.2 * p.2 : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ p.1 p.2) +
          b * (exp ((d₁.1 * p.1 + d₁.2 * p.2 : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ p.1 p.2) +
          c * (exp ((d₂.1 * p.1 + d₂.2 * p.2 : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ p.1 p.2)) := by
  have hint := integrableOn_lozengeKernel_integrand_of_integrableOn hP
  rw [integral_add (((hint d₀).const_mul a).fun_add ((hint d₁).const_mul b))
      ((hint d₂).const_mul c), integral_add ((hint d₀).const_mul a) ((hint d₁).const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [lozengeKernel_def, real_smul]
  ring

/-- *The three-term identity*, for any type weights for which $`1 / P_w` is integrable on the
torus and $`P_w` is almost everywhere nonzero there: liquid weights, but also the frozen weights
$`(1, 1, 3)`, where $`P_w` does not vanish. For $`d \in \mathbb{Z}^2`,
$`w_3 G_w(d) + w_2 G_w(d + e_1) + w_1 G_w(d - e_2) = [d = 0]`. -/
theorem lozengeKernel_three_term_of_integrableOn
    (hP : IntegrableOn (fun p : ℝ × ℝ => (lozengeCharFun w₁ w₂ w₃ p.1 p.2)⁻¹)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)))
    (hP₀ : ∀ᵐ p ∂volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)),
      lozengeCharFun w₁ w₂ w₃ p.1 p.2 ≠ 0) (d : ℤ × ℤ) :
    (w₃ : ℂ) * lozengeKernel w₁ w₂ w₃ d + w₂ * lozengeKernel w₁ w₂ w₃ (d + (1, 0)) +
        w₁ * lozengeKernel w₁ w₂ w₃ (d - (0, 1)) =
      if d = 0 then 1 else 0 := by
  rw [lozengeKernel_linear_combination hP,
    integral_congr_ae (hP₀.mono fun p hp => lozengeKernel_integrand_three_term d hp),
    setIntegral_cexp_intCast_mul_add_intCast_mul_mul_I]
  split_ifs
  · rw [real_smul]
    push_cast
    field_simp
  · exact smul_zero _

/-- *The three-term identity.* For liquid weights and $`d \in \mathbb{Z}^2`,
$`w_3 G_w(d) + w_2 G_w(d + e_1) + w_1 G_w(d - e_2) = [d = 0]`. -/
theorem IsLiquidWeights.lozengeKernel_three_term (hw : IsLiquidWeights w₁ w₂ w₃) (d : ℤ × ℤ) :
    (w₃ : ℂ) * lozengeKernel w₁ w₂ w₃ d + w₂ * lozengeKernel w₁ w₂ w₃ (d + (1, 0)) +
        w₁ * lozengeKernel w₁ w₂ w₃ (d - (0, 1)) =
      if d = 0 then 1 else 0 :=
  lozengeKernel_three_term_of_integrableOn hw.integrableOn_inv_lozengeCharFun
    (ae_restrict_of_ae (ae_lozengeCharFun_ne_zero_of_ne_zero hw.pos_snd.ne' hw.pos_thd.ne')) d

/-- *$`G_w` is a right inverse of the Kasteleyn matrix.* For liquid weights, summing
$`K(W(u), B(v')) G_w(v' - v)` over the three black faces $`B(v')` adjacent to $`W(u)`, across the
edges $`\operatorname{edge}_k(W(u))` of weight $`w_k`, gives $`[u = v]`. -/
theorem IsLiquidWeights.sum_edge_lozengeKernel (hw : IsLiquidWeights w₁ w₂ w₃)
    (u v : ℤ × ℤ) :
    ∑ k : Fin 3, (![w₁, w₂, w₃] k : ℂ) *
        lozengeKernel w₁ w₂ w₃ ((TriFace.edge ⟨u, true⟩ k).blackFace.v - v) =
      if u = v then 1 else 0 := by
  have h := hw.lozengeKernel_three_term (u - v)
  simp only [sub_eq_zero] at h
  simp only [Fin.sum_univ_three, TriFace.edge_mk_true, TriEdge.blackFace_mk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_ne_one, one_ne_zero,
    Fin.reduceEq, ↓reduceIte]
  rw [sub_right_comm u (0, 1) v, add_sub_right_comm u (1, 0) v]
  linear_combination h

/-- *$`G_w` is a left inverse of the Kasteleyn matrix.* For liquid weights, summing
$`G_w(v' - u) K(W(u), B(v''))` over the three white faces $`W(u)` adjacent to $`B(v'')`, across the
edges $`\operatorname{edge}_k(B(v''))` of weight $`w_k`, gives $`[v' = v'']`. -/
theorem IsLiquidWeights.sum_lozengeKernel_edge (hw : IsLiquidWeights w₁ w₂ w₃)
    (v' v'' : ℤ × ℤ) :
    ∑ k : Fin 3, lozengeKernel w₁ w₂ w₃ (v' - (TriFace.edge ⟨v'', false⟩ k).whiteFace.v) *
        (![w₁, w₂, w₃] k : ℂ) =
      if v' = v'' then 1 else 0 := by
  have h := hw.lozengeKernel_three_term (v' - v'')
  simp only [sub_eq_zero] at h
  simp only [Fin.sum_univ_three, TriFace.edge_mk_false, TriEdge.whiteFace_mk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_ne_one, one_ne_zero,
    Fin.reduceEq, ↓reduceIte]
  rw [sub_add_eq_sub_sub v' v'' (0, 1), sub_sub_eq_add_sub, add_sub_right_comm v' (1, 0) v'']
  linear_combination h

end TauCeti
