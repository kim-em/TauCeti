/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Meyers.Example
import scripts.DocRoles

set_option doc.verso true

/-!
# Hopf's lemma fails for measurable divergence-form coefficients

Hopf's boundary-point lemma says that a supersolution of an elliptic equation which attains a strict
minimum at a boundary point admitting an interior ball leaves that minimum at a linear rate: its
inward difference quotients there are bounded below by a positive constant. For $`C^2` subsolutions
of operators in non-divergence form with bounded drift this holds with no regularity of the
principal coefficients
({name (scope := "TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma")}`TauCeti.PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`).
For weak solutions of divergence-form equations $`\operatorname{div}(a \nabla u) = 0` the lemma
needs some continuity of $`a` at the boundary point, such as the Hölder continuity assumed by
Rosales. This file shows that uniform ellipticity and measurability of $`a` alone do not suffice,
for every ellipticity ratio $`\Lambda > 1`.

For $`s > 1` take Meyers' coefficient field {forward_lean}`a = TauCeti.PDE.meyersCoefficient s`,
which in polar coordinates is $`e_r \otimes e_r + s^2 e_{\theta} \otimes e_{\theta}`, and the
function {forward_lean}`u = TauCeti.PDE.meyersSolution s`, $`u(x) = \|x\|^{s - 1} x_0`, which is
$`r^s \cos \theta` with the angle measured from $`e_0`. Let $`\Omega` be a bounded open set in the
half-plane $`0 < x_0`, for instance the half disc $`\{\|x\| < 1,\ 0 < x_0\}`, whose boundary point
$`0` has the interior disc of radius $`1 / 2` centred at $`e_0 / 2`, with inward normal $`e_0`.
Then:

* $`a` is uniformly elliptic with constants $`1` and $`s^2`
  ({name}`TauCeti.PDE.uniformlyEllipticOn_meyersCoefficient_of_one_le`);
* $`u` lies in $`H^1(\Omega)` and is a weak solution of $`\operatorname{div}(a \nabla u) = 0` on
  $`\Omega` ({name}`TauCeti.PDE.energyFormH1_meyersCoefficient_eq_zero`);
* $`u` is continuous, vanishes at $`0` and is positive on $`\Omega`;
* but $`u(t e_0) = t^s`, so the inward difference quotients $`u(t e_0) / t` tend to $`0`
  ({forward}`TauCeti.PDE.tendsto_meyersSolution_smul_single_zero_div`).

The coefficient is smooth away from the origin; what fails is its continuity at the boundary point:
it has no limit at $`0` within the half-plane
({name}`TauCeti.PDE.not_exists_tendsto_meyersCoefficient`). Nor does the example contradict the
non-divergence lemma: on $`\Omega` the function $`u` is smooth and
$`\operatorname{div}(a \nabla u) = a^{ij} \partial_i \partial_j u + (\operatorname{div} a) \cdot \nabla u`,
but the drift $`\operatorname{div} a = (1 - s^2) x / \|x\|^2` is unbounded near the boundary point.

## Main declarations

* {forward}`TauCeti.PDE.tendsto_meyersSolution_smul_single_zero_div`: for $`\mu > 1`, the difference
  quotients of Meyers' solution at the origin in the direction $`e_0` tend to $`0`.
* {forward}`TauCeti.PDE.exists_uniformlyEllipticOn_energyFormH1_eq_zero_tendsto_div`: *Hopf's lemma
  fails for measurable coefficients*, for every ellipticity ratio $`\Lambda > 1`.

## References

* E. Hopf, _A remark on linear elliptic differential equations of second order_, Proc. Amer.
  Math. Soc. 3 (1952), 791–793.
* L. Rosales, _Generalizing Hopf's boundary point lemma_, arXiv:1806.07003, Theorem 4.1.
* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 189–206, §5 (the
  coefficient field).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti

namespace PDE

variable {n : ℕ} {μ : ℝ}

/-- *Meyers' solution leaves the origin superlinearly.* For $`\mu > 1` the difference quotients
$`u(t e_0) / t = t^{\mu - 1}` of Meyers' solution at the origin in the direction $`e_0` tend to $`0`
as $`t \to 0^+`. -/
theorem tendsto_meyersSolution_smul_single_zero_div (hμ : 1 < μ) :
    Tendsto (fun t : ℝ => meyersSolution μ (t • EuclideanSpace.single (0 : Fin (n + 2)) 1) / t)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t ^ (μ - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : μ - 1 ≠ 0)] using
      ((continuous_id.rpow_const fun _ => Or.inr (by linarith : 0 ≤ μ - 1)).tendsto
        (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [meyersSolution_smul_single_zero ht, Real.rpow_sub_one (ne_of_gt ht)]

/-- *Hopf's lemma fails for measurable divergence-form coefficients.* Let $`\Lambda > 1` and let
$`\Omega \subseteq \mathbb{R}^2` be a bounded open set in the half-plane $`0 < x_0`, for instance
the half disc, whose boundary point $`0` has an interior disc with inward normal $`e_0`. Then there
is a strongly measurable coefficient field $`a`, uniformly elliptic on {lean}`Ω` with constants $`1`
and {lean}`Λ`, and a weak solution $`u \in H^1(\Omega)` of $`\operatorname{div}(a \nabla u) = 0` on
{lean}`Ω` with a continuous representative {forward_lean}`ū` that is positive on {lean}`Ω` and
vanishes at $`0`, such that the inward difference quotients $`\bar{u}(t e_0) / t` tend to $`0` as
$`t \to 0^+`. So the conclusion of Hopf's lemma, a positive lower bound for these quotients, fails.
The field is Meyers' coefficient with $`s = \sqrt{\Lambda}` ({name}`TauCeti.PDE.meyersCoefficient`),
which has no limit at $`0` within the half-plane
({name}`TauCeti.PDE.not_exists_tendsto_meyersCoefficient`). -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq_zero_tendsto_div {Λ : ℝ} (hΛ : 1 < Λ)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {x | 0 < x 0}) :
    ∃ a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ, StronglyMeasurable a ∧
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) a 1 Λ ∧
      ∃ (u : W1p volume Ω 2) (ū : EuclideanSpace ℝ (Fin 2) → ℝ),
        W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] ū ∧
        (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) = 0) ∧
        Continuous ū ∧ ū 0 = 0 ∧ (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), 0 < ū x) ∧
        Tendsto (fun t : ℝ => ū (t • EuclideanSpace.single 0 1) / t) (𝓝[>] 0) (𝓝 0) := by
  have hs : 1 < √Λ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hs0 : 0 < √Λ := zero_lt_one.trans hs
  obtain ⟨u, hu⟩ := exists_w1p_value_ae_eq_meyersSolution hs0 (p := 2) (by norm_num) hb
    (by simp only [ENNReal.toReal_ofNat]; linarith)
  refine ⟨meyersCoefficient √Λ, stronglyMeasurable_meyersCoefficient, ?_, u, meyersSolution √Λ,
    hu, energyFormH1_meyersCoefficient_eq_zero hs0 u hu, continuous_meyersSolution hs0,
    meyersSolution_zero, fun x hx => meyersSolution_pos (hΩ hx),
    tendsto_meyersSolution_smul_single_zero_div hs⟩
  simpa [Real.sq_sqrt (zero_le_one.trans hΛ.le)] using
    uniformlyEllipticOn_meyersCoefficient_of_one_le hs.le (Ω : Set (EuclideanSpace ℝ (Fin 2)))

end PDE

end TauCeti
