/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NumeratorLimit
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Transform.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# The concatenation law for the infinite-time scattering data

For a potential $`q` square-integrable on $`[0, \infty)`, a time $`s \ge 0` and
$`\operatorname{Im} z > 0`, write $`(a_1, b_1) = (a(s, z), b(s, z))` for the scattering functions of
$`q` at time $`s`, $`a_1^\#(z) = \operatorname{conj}(a_1(s, \operatorname{conj}(z)))`,
$`b_1^\#(z) = \operatorname{conj}(b_1(s, \operatorname{conj}(z)))`, and $`(a_2, b_2, \rho_2)` for
the infinite-time data $`a(\infty, z)`, $`b(\infty, z)`, $`\rho(\infty, z)` of the tail potential
$`q(s + \cdot)`. The finite-time concatenation law ({name}`TauCeti.diracScatteringA_eq_add`,
{name}`TauCeti.diracScatteringB_eq_add`) passes to the limit $`t \to \infty`:

* $`a(\infty, z) = e^{2isz} b_2 b_1^\# + a_2 a_1` ({forward}`TauCeti.diracScatteringALimit_eq_add`);
* $`b(\infty, z) = e^{2isz} b_2 a_1^\# + a_2 b_1` ({forward}`TauCeti.diracScatteringBLimit_eq_add`);
* $`a(\infty, z) = a_2 a_1 (1 + e^{2isz} \rho_2 b_1^\# / a_1)`
  ({forward}`TauCeti.diracScatteringALimit_eq_mul_one_add`);
* $`\rho(\infty, z) = (e^{2isz} \rho_2 a_1^\# / a_1 + \rho(s, z)) / (1 + e^{2isz} \rho_2 b_1^\# / a_1)`
  ({forward}`TauCeti.diracScatteringRhoLimit_eq_add_div`).

All of these are proved here for $`\operatorname{Im} z > 0`. Their boundary form, obtained at a real
point $`x` by replacing $`a_1^\#`, $`b_1^\#` with $`\operatorname{conj}(a_1)`,
$`\operatorname{conj}(b_1)`, is proved for almost every $`x` in
{module -checked}`TauCeti.Analysis.ODE.DiracSystem.Scattering.Concatenation.Boundary`: with
$`u = e^{2isx} \operatorname{conj}(a_1) / a_1`,
$`a(\infty) = a_2 a_1 (1 + u \rho_2 \operatorname{conj}(\rho_1))`
({name (scope := "TauCeti.Analysis.ODE.DiracSystem.Scattering.Concatenation.Boundary")}`TauCeti.ae_diracScatteringABoundary_eq_mul_one_add`)
and $`\rho(\infty) = (u \rho_2 + \rho_1) / (1 + u \rho_2 \operatorname{conj}(\rho_1))`
({name (scope := "TauCeti.Analysis.ODE.DiracSystem.Scattering.Concatenation.Boundary")}`TauCeti.ae_diracNonlinearFourierBoundary_eq_add_div`),
and the boundary defect equals the defect of the tail
({name (scope := "TauCeti.Analysis.ODE.DiracSystem.Scattering.Concatenation.Boundary")}`TauCeti.ae_norm_diracScatteringABoundary_sq_mul_one_sub_eq`).

The tail potential is again square-integrable on $`[0, \infty)`
({name}`MeasureTheory.MemLp.comp_add_left_restrict_Ici_of_nonneg`).

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {s : ℝ} {z : ℂ}

/-- Passing a concatenation law to the limit: if $`F t \to L`, $`B t \to \beta`, $`A t \to \alpha`
and eventually $`F(t) = e B(t - s) c + A(t - s) d`, then $`L = e \beta c + \alpha d`. -/
private theorem eq_add_of_tendsto (s : ℝ) {F B A : ℝ → ℂ} {L β α e c d : ℂ}
    (hF : Tendsto F atTop (𝓝 L)) (hB : Tendsto B atTop (𝓝 β)) (hA : Tendsto A atTop (𝓝 α))
    (h : ∀ᶠ t in atTop, F t = e * B (t - s) * c + A (t - s) * d) :
    L = e * β * c + α * d := by
  have hsub := tendsto_atTop_add_const_right atTop (-s) tendsto_id
  refine tendsto_nhds_unique hF ((((hB.comp hsub).const_mul e).mul_const c).add
    ((hA.comp hsub).mul_const d) |>.congr' ?_)
  filter_upwards [h] with t ht
  simp [ht, sub_eq_add_neg]

variable (hq : MemLp q 2 (volume.restrict (Ici 0))) (hs : 0 ≤ s) (hz : 0 < z.im)
include hq hs hz

/-- *Concatenation law for $`a(\infty, \cdot)`.* For $`s \ge 0` and $`\operatorname{Im} z > 0`,
$`a(\infty, z) = e^{2isz} b_2(\infty, z) b_1^\#(s, z) + a_2(\infty, z) a_1(s, z)`, where
$`(a_1, b_1)` are the scattering functions of {lean}`q`,
$`b_1^\#(s, z) = \operatorname{conj}(b_1(s, \operatorname{conj}(z)))` and $`(a_2, b_2)` are the
infinite-time data of the tail potential $`q(s + \cdot)`. -/
theorem diracScatteringALimit_eq_add :
    diracScatteringALimit q z =
      exp (2 * I * (s * z)) * diracScatteringBLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringB q s (conj z)) +
        diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringA q s z := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
  refine eq_add_of_tendsto s (tendsto_diracScatteringA hq hz) (tendsto_diracScatteringB hq₂ hz)
    (tendsto_diracScatteringA hq₂ hz) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact diracScatteringA_eq_add (hq.integrableOn_Icc_of_Ici one_le_two) ⟨hs, ht⟩ z

/-- *Concatenation law for $`b(\infty, \cdot)`.* For $`s \ge 0` and $`\operatorname{Im} z > 0`,
$`b(\infty, z) = e^{2isz} b_2(\infty, z) a_1^\#(s, z) + a_2(\infty, z) b_1(s, z)`, where
$`(a_1, b_1)` are the scattering functions of {lean}`q`,
$`a_1^\#(s, z) = \operatorname{conj}(a_1(s, \operatorname{conj}(z)))` and $`(a_2, b_2)` are the
infinite-time data of the tail potential $`q(s + \cdot)`. -/
theorem diracScatteringBLimit_eq_add :
    diracScatteringBLimit q z =
      exp (2 * I * (s * z)) * diracScatteringBLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringA q s (conj z)) +
        diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringB q s z := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hs
  refine eq_add_of_tendsto s (tendsto_diracScatteringB hq hz) (tendsto_diracScatteringB hq₂ hz)
    (tendsto_diracScatteringA hq₂ hz) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact diracScatteringB_eq_add (hq.integrableOn_Icc_of_Ici one_le_two) ⟨hs, ht⟩ z

/-- *Factorization of $`a(\infty, \cdot)`.* For $`s \ge 0` and $`\operatorname{Im} z > 0`,
$`a(\infty, z) = a_2(\infty, z) a_1(s, z) (1 + e^{2isz} \rho_2(\infty, z) b_1^\#(s, z) / a_1(s, z))`,
with the notation of {name}`TauCeti.diracScatteringALimit_eq_add` and $`\rho_2` the infinite-time
reflection ratio of the tail. -/
theorem diracScatteringALimit_eq_mul_one_add :
    diracScatteringALimit q z =
      diracScatteringALimit (fun u ↦ q (s + u)) z * diracScatteringA q s z *
        (1 + exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringB q s (conj z)) / diracScatteringA q s z) := by
  have ha :=
    diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) hs hz.le
  rw [diracScatteringALimit_eq_add hq hs hz, diracScatteringBLimit_def]
  field_simp
  ring

/-- *Concatenation law for the non-linear Fourier transform.* For $`s \ge 0` and
$`\operatorname{Im} z > 0`,
$`\rho(\infty, z) = (e^{2isz} \rho_2(\infty, z) a_1^\#(s, z) / a_1(s, z) + \rho(s, z)) / (1 + e^{2isz} \rho_2(\infty, z) b_1^\#(s, z) / a_1(s, z))`,
where $`\rho(s, z) = b_1(s, z) / a_1(s, z)` and $`\rho_2` is the infinite-time reflection ratio of
the tail potential $`q(s + \cdot)`. -/
theorem diracScatteringRhoLimit_eq_add_div :
    diracScatteringRhoLimit q z =
      (exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
            conj (diracScatteringA q s (conj z)) / diracScatteringA q s z +
          diracScatteringRho q s z) /
        (1 + exp (2 * I * (s * z)) * diracScatteringRhoLimit (fun u ↦ q (s + u)) z *
          conj (diracScatteringB q s (conj z)) / diracScatteringA q s z) := by
  have ha :=
    diracScatteringA_ne_zero_of_im_nonneg (hq.integrableOn_Icc_of_Ici one_le_two) hs hz.le
  have hA := diracScatteringALimit_eq_mul_one_add hq hs hz
  have hA₀ := diracScatteringALimit_ne_zero q z
  rw [hA] at hA₀
  rw [diracScatteringRhoLimit_eq_div, hA, diracScatteringBLimit_eq_add hq hs hz,
    diracScatteringBLimit_def, diracScatteringRho_def]
  field_simp

end TauCeti
