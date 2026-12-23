/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Integral.Kernel.Pairing
import TauCeti.MeasureTheory.Integral.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The non-endpoint $`TT^*` argument

Let $`U(t) : H \to L^2(X, \mu)`, $`t \in \mathbb{R}`, be a family of bounded operators from a
Hilbert space into an $`L^2` space, for instance a unitary propagator $`\exp(it\Delta)` on
$`H = L^2(\mathbb{R}^n)`. Strichartz estimates bound $`t \mapsto U(t) f` in the mixed norm
$`L^q_t L^r_x`. By duality, they are equivalent to bounds on $`\int U(s)^* F(s)\,ds` in $`H` for
$`F` in the dual mixed norm $`L^{q'}_t L^{r'}_x`, and the $`TT^*` argument reduces those to the time
pairings $`U(s) U(t)^*`:

$`\|\int U(s)^* F(s)\,ds\|^2 = \iint \langle U(s)^* F(s), U(t)^* F(t)\rangle\,ds\,dt = \iint \langle F(s), U(s) U(t)^* F(t)\rangle\,ds\,dt`.

Suppose these pairings decay like $`|s - t|^{-2 / q}` from $`L^{r'}` to $`L^r`:

$`\|U(s) U(t)^* g\|_r \le A |s - t|^{-2 / q} \|g\|_{r'}`,  $`s \ne t`.

For a family with the energy bound $`\|U(t)\| \le 1` and the dispersive bound
$`\|U(s) U(t)^* g\|_\infty \le |s - t|^{-\sigma} \|g\|_1`, Riesz–Thorin interpolation gives this
with $`2 / q = \sigma (1 - 2 / r)`, which is exactly the condition
$`1 / q + \sigma / r = \sigma / 2` that $`(q, r)` be $`\sigma`-admissible. For the Schrödinger
propagator on $`\mathbb{R}^n`, $`\sigma = n / 2`.

Hölder's inequality in space then bounds each pairing by
$`A |s - t|^{-2 / q} \|F(s)\|_{r'} \|G(t)\|_{r'}`, and when $`2 < q < \infty` the time integral of
this kernel is a fractional integral of order $`1 - 2 / q` on $`\mathbb{R}`. The
Hardy–Littlewood–Sobolev inequality maps $`L^{q'}` to $`L^q` under it, and in its bilinear form
({name}`TauCeti.exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le`) the double integral is at
most $`C A \|F\|_{L^{q'} L^{r'}} \|G\|_{L^{q'} L^{r'}}`, with $`C` independent of the family $`U`,
of $`A` and of $`F` and $`G`. The bound is on the double integral of the absolute values of the
pairings, so it also controls every truncation of the double integral, for instance to $`s < t`,
which is the form taken by retarded (Duhamel) estimates.

The mixed norm of a function $`F : \mathbb{R} \to L^2(X, \mu)` is written
$`\operatorname{eLpNorm}(s \mapsto \operatorname{eLpNorm}(F(s), r', \mu), p, \operatorname{volume})`;
for almost everywhere strongly measurable $`F` the inner norm is an almost everywhere measurable
function of time ({name}`MeasureTheory.AEStronglyMeasurable.aemeasurable_eLpNorm_Lp`).

The endpoint $`q = 2`, where the time kernel $`|s - t|^{-1}` is not locally integrable and
Hardy–Littlewood–Sobolev fails, needs the Keel–Tao argument instead.

At the other end, $`q = \infty`, only the pairings at equal times matter. A single bounded operator
$`U` with $`\|U U^* g\|_r \le A \|g\|_{r'}` satisfies
$`\|U^* g\|^2 = \langle g, U U^* g\rangle \le A \|g\|_{r'}^2`, so $`U^*` maps $`L^{r'}` to $`H` with
norm at most $`A^{1 / 2}`; for a family $`U(t)` with this bound at every time, Minkowski's
inequality in time gives the dual and homogeneous estimates with $`L^1` in time on the dual side.

## Main declarations

* {forward}`TauCeti.exists_lintegral_lintegral_enorm_inner_le`: the bilinear estimate
  $`\iint |\langle F(s), T(s, t) G(t)\rangle|\,ds\,dt \le C A \|F\|_{L^{q'} L^{r'}} \|G\|_{L^{q'} L^{r'}}`
  for any two-time family $`T(s, t)` decaying like $`A |s - t|^{-2 / q}` from $`L^{r'}` to $`L^r`.
* {forward}`TauCeti.enorm_inner_le_of_eLpNorm_le_rpow`: a single pairing of such a family,
  $`|\langle f, T(s, t) g\rangle| \le A |s - t|^{-\gamma} \|f\|_{r'} \|g\|_{r'}`.
* {forward}`TauCeti.exists_lintegral_lintegral_enorm_inner_adjoint_le`: the bilinear $`TT^*`
  estimate
  $`\iint |\langle U(s)^* F(s), U(t)^* G(t)\rangle|\,ds\,dt \le C A \|F\|_{L^{q'} L^{r'}} \|G\|_{L^{q'} L^{r'}}`.
* {forward}`TauCeti.enorm_integral_setIntegral_Iio_le_lintegral_lintegral_enorm`: the truncation to
  $`s < t` of a pairing integral is bounded by the full integral of its absolute value, which
  reduces retarded estimates to the bilinear one.
* {forward}`TauCeti.enorm_integral_le_sqrt_mul_of_enorm_integral_inner_le`: $`TT^*` for a time
  integral, a bound on $`\iint \langle u(s), u(t)\rangle\,ds\,dt` bounds $`\|\int u\|`.
* {forward}`TauCeti.exists_enorm_integral_adjoint_le`: the dual homogeneous estimate
  $`\|\int U(s)^* F(s)\,ds\| \le C A^{1 / 2} \|F\|_{L^{q'} L^{r'}}`.
* {forward}`TauCeti.exists_enorm_integral_inner_apply_le`: the homogeneous estimate in weak form,
  $`|\int \langle U(t) f, G(t)\rangle\,dt| \le C A^{1 / 2} \|f\| \|G\|_{L^{q'} L^{r'}}`.
* {forward}`TauCeti.enorm_adjoint_apply_le`: the $`TT^*` argument for a single operator,
  $`\|U^* g\| \le A^{1 / 2} \|g\|_{r'}`.
* {forward}`TauCeti.enorm_integral_adjoint_le_eLpNorm_one` and
  {forward}`TauCeti.enorm_integral_inner_apply_le_eLpNorm_one`: the dual and homogeneous estimates
  at $`q = \infty`, $`\|\int U(s)^* F(s)\,ds\| \le A^{1 / 2} \|F\|_{L^1 L^{r'}}` and
  $`|\int \langle U(t) f, G(t)\rangle\,dt| \le A^{1 / 2} \|f\| \|G\|_{L^1 L^{r'}}`.
* {forward}`TauCeti.enorm_integral_adjoint_le_eLpNorm_one_of_enorm_le`: the dual estimate at the
  energy pair $`(\infty, 2)` from the energy estimate $`\|U(t)\| \le M`,
  $`\|\int U(s)^* F(s)\,ds\| \le M \|F\|_{L^1 L^2}`.
* {forward}`TauCeti.integrable_adjoint_apply`: the dual integrands $`t \mapsto U(t)^* F(t)` of an
  integrable $`F` are integrable when $`\|U(t)\| \le M`.

## References

* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980.
* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
* J. Ginibre and G. Velo, *The global Cauchy problem for the nonlinear Schrödinger equation
  revisited*, Ann. Inst. H. Poincaré Anal. Non Linéaire 2 (1985), 309–327.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace TauCeti

variable {𝕜 X E H : Type*} [RCLike 𝕜] {mX : MeasurableSpace X} {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {r r' : ℝ≥0∞} [r'.HolderConjugate r]

/-- A single pairing of a decaying two-time family: Hölder's inequality in space and the decay
$`\|T(s, t) g\|_r \le A |s - t|^{-\gamma} \|g\|_{r'}` bound $`|\langle f, T(s, t) g\rangle|` by
$`A |s - t|^{-\gamma} \|f\|_{r'} \|g\|_{r'}`. -/
theorem enorm_inner_le_of_eLpNorm_le_rpow {T : ℝ → ℝ → Lp E 2 μ → Lp E 2 μ} {A : ℝ≥0∞} {γ : ℝ}
    (hT : ∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
      eLpNorm (T s t g) r μ ≤ A * ‖s - t‖ₑ ^ (-γ) * eLpNorm g r' μ)
    {s t : ℝ} (hst : s ≠ t) (f g : Lp E 2 μ) :
    ‖⟪f, T s t g⟫_𝕜‖ₑ ≤ A * ‖s - t‖ₑ ^ (-γ) * eLpNorm f r' μ * eLpNorm g r' μ := by
  rw [L2.inner_def]
  calc _ ≤ eLpNorm f r' μ * eLpNorm (T s t g) r μ := enorm_integral_inner_le
    _ ≤ eLpNorm f r' μ * (A * ‖s - t‖ₑ ^ (-γ) * eLpNorm g r' μ) := by
        gcongr
        exact hT s t hst g
    _ = _ := by ring

/-- *The bilinear estimate for a decaying two-time family.* Let $`2 < q < \infty` with Hölder
conjugate {lean}`p`, and let $`T(s, t)` act on $`L^2(X, \mu)` with decay from $`L^{r'}` to $`L^r`,
$`\|T(s, t) g\|_r \le A |s - t|^{-2 / q} \|g\|_{r'}` for $`s \ne t`. Then for almost everywhere
strongly measurable $`F, G : \mathbb{R} \to L^2(X, \mu)`,

$`\iint |\langle F(s), T(s, t) G(t)\rangle|\,ds\,dt \le C A \|F\|_{L^p L^{r'}} \|G\|_{L^p L^{r'}}`,

with $`C` independent of the family $`T`, of $`A` and of $`F` and $`G`. The time pairings
$`T(s, t) = U(s) U(t)^*` of the $`TT^*` argument are one instance
({forward}`TauCeti.exists_lintegral_lintegral_enorm_inner_adjoint_le`); Duhamel kernels such as
$`T(s, t) = W(s - t) P` for a propagator $`W` and a fixed operator $`P` are another. Since the
integrand is the absolute value of the pairing, the same bound holds for the integral over any
part of the $`(s, t)` plane, such as $`s < t`. -/
theorem exists_lintegral_lintegral_enorm_inner_le {p q : ℝ≥0} (hq : 2 < q)
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ (T : ℝ → ℝ → Lp E 2 μ → Lp E 2 μ) (A : ℝ≥0∞),
      (∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
        eLpNorm (T s t g) r μ ≤ A * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ) →
      ∀ F G : ℝ → Lp E 2 μ, AEStronglyMeasurable F → AEStronglyMeasurable G →
        ∫⁻ s, ∫⁻ t, ‖⟪F s, T s t (G t)⟫_𝕜‖ₑ ≤
          C * A * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p *
            eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_two.trans hq
  -- The time exponents fit the bilinear Hardy–Littlewood–Sobolev inequality of order
  -- `1 - 2 / q` on `ℝ`, whose kernel is `|s - t| ^ (-2 / q)`.
  have hpq' : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (1 - 2 / q) / Module.finrank ℝ ℝ := by
    have h := hpq.coe.inv_add_inv_eq_one
    rw [Module.finrank_self, Nat.cast_one, div_one]
    field_simp at h ⊢
    linarith
  obtain ⟨C, hC⟩ := exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le (volume : Measure ℝ)
    (α := 1 - 2 / q) (by rw [sub_pos, div_lt_one hq0]; exact_mod_cast hq) hpq.lt hpq' hpq
  rw [Module.finrank_self, Nat.cast_one, sub_sub_cancel_left] at hC
  refine ⟨C, fun T A hT F G hF hG => ?_⟩
  calc ∫⁻ s, ∫⁻ t, ‖⟪F s, T s t (G t)⟫_𝕜‖ₑ
      ≤ ∫⁻ s, ∫⁻ t,
          eLpNorm (F s) r' μ * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * (A * eLpNorm (G t) r' μ) := by
        refine lintegral_mono fun s ↦ lintegral_mono_ae ?_
        -- The diagonal `t = s` is a null set.
        filter_upwards [ae_iff.2 (by simp : volume {t : ℝ | ¬ t ≠ s} = 0)] with t ht
        exact (enorm_inner_le_of_eLpNorm_le_rpow hT (Ne.symm ht) _ _).trans_eq (by ring)
    _ ≤ C * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p *
          eLpNorm (fun t ↦ A * eLpNorm (G t) r' μ) p := by
        -- Hardy–Littlewood–Sobolev in time, for the mixed-norm profiles of `F` and `A G`.
        exact hC _ _ (hF.aemeasurable_eLpNorm_Lp .rfl r')
          ((hG.aemeasurable_eLpNorm_Lp .rfl r').const_mul A)
    _ = _ := by
        rw [eLpNorm_const_mul_ennreal_of_pos (by exact_mod_cast hpq.pos)]
        ring

/-- The reduction of a retarded estimate to the bilinear one: the pairing integrated over the
region $`s < t` is bounded by the integral of its absolute value over the whole $`(s, t)` plane. -/
theorem enorm_integral_setIntegral_Iio_le_lintegral_lintegral_enorm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → ℝ → V) :
    ‖∫ t, ∫ s in Set.Iio t, f s t‖ₑ ≤ ∫⁻ t, ∫⁻ s, ‖f s t‖ₑ :=
  enorm_integral_setIntegral_le_lintegral_lintegral f

variable [CompleteSpace E]

/-- A single time pairing: Hölder's inequality in space and the decay of $`U(s) U(t)^*` bound
$`|\langle U(s)^* f, U(t)^* g\rangle|` by $`A |s - t|^{-\gamma} \|f\|_{r'} \|g\|_{r'}`. -/
theorem enorm_inner_adjoint_le {U : ℝ → H →L[𝕜] Lp E 2 μ} {A : ℝ≥0∞} {γ : ℝ}
    (hU : ∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
      eLpNorm (U s (((U t)†) g)) r μ ≤ A * ‖s - t‖ₑ ^ (-γ) * eLpNorm g r' μ)
    {s t : ℝ} (hst : s ≠ t) (f g : Lp E 2 μ) :
    ‖⟪((U s)†) f, ((U t)†) g⟫_𝕜‖ₑ ≤ A * ‖s - t‖ₑ ^ (-γ) * eLpNorm f r' μ * eLpNorm g r' μ := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact enorm_inner_le_of_eLpNorm_le_rpow (T := fun s t g ↦ U s (((U t)†) g)) hU hst f g

/-- *The $`TT^*` argument at a single time.* If $`U : H \to L^2(X, \mu)` is bounded and $`U U^*`
maps $`L^{r'}` to $`L^r`, $`\|U U^* g\|_r \le A \|g\|_{r'}` for every $`g \in L^2(X, \mu)`, then
$`U^*` maps $`L^{r'}` to {lean}`H`: $`\|U^* g\| \le A^{1 / 2} \|g\|_{r'}`. Indeed
$`\|U^* g\|^2 = \langle g, U U^* g\rangle \le \|g\|_{r'} \|U U^* g\|_r` by Hölder's inequality in
space. -/
theorem enorm_adjoint_apply_le {U : H →L[𝕜] Lp E 2 μ} {A : ℝ≥0∞}
    (hU : ∀ g : Lp E 2 μ, eLpNorm (U ((U†) g)) r μ ≤ A * eLpNorm g r' μ) (g : Lp E 2 μ) :
    ‖(U†) g‖ₑ ≤ A ^ (2⁻¹ : ℝ) * eLpNorm g r' μ := by
  have hsq : ‖(U†) g‖ₑ ^ (2 : ℝ) ≤ A * eLpNorm g r' μ * eLpNorm g r' μ := by
    calc ‖(U†) g‖ₑ ^ (2 : ℝ) = ‖⟪(U†) g, (U†) g⟫_𝕜‖ₑ := by
          rw [inner_self_eq_norm_sq_to_K, eNorm_pow, ← ENNReal.rpow_natCast]
          simp
      _ = ‖∫ x, ⟪g x, U ((U†) g) x⟫_𝕜 ∂μ‖ₑ := by
          rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
      _ ≤ eLpNorm g r' μ * eLpNorm (U ((U†) g)) r μ := enorm_integral_inner_le
      _ ≤ eLpNorm g r' μ * (A * eLpNorm g r' μ) := by
          gcongr
          exact hU g
      _ = _ := by ring
  have hrhs : (A ^ (2⁻¹ : ℝ) * eLpNorm g r' μ) ^ (2 : ℝ) =
      A * eLpNorm g r' μ * eLpNorm g r' μ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two]
    ring
  rwa [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, hrhs]

/-- *The bilinear $`TT^*` estimate.* Let $`2 < q < \infty` with Hölder conjugate {lean}`p`, and let
$`U(t) : H \to L^2(X, \mu)` be bounded operators whose time pairings decay from $`L^{r'}` to $`L^r`,
$`\|U(s) U(t)^* g\|_r \le A |s - t|^{-2 / q} \|g\|_{r'}` for $`s \ne t`. Then for almost everywhere
strongly measurable $`F, G : \mathbb{R} \to L^2(X, \mu)`,

$`\iint |\langle U(s)^* F(s), U(t)^* G(t)\rangle|\,ds\,dt \le C A \|F\|_{L^p L^{r'}} \|G\|_{L^p L^{r'}}`,

with $`C` independent of the family $`U`, of $`A` and of $`F` and $`G`. This is the case
$`T(s, t) = U(s) U(t)^*` of {name}`TauCeti.exists_lintegral_lintegral_enorm_inner_le`. Since the
integrand is the absolute value of the pairing, the same bound holds for the integral over any
part of the $`(s, t)` plane, such as $`s < t`. -/
theorem exists_lintegral_lintegral_enorm_inner_adjoint_le {p q : ℝ≥0} (hq : 2 < q)
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ (U : ℝ → H →L[𝕜] Lp E 2 μ) (A : ℝ≥0∞),
      (∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
        eLpNorm (U s (((U t)†) g)) r μ ≤ A * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ) →
      ∀ F G : ℝ → Lp E 2 μ, AEStronglyMeasurable F → AEStronglyMeasurable G →
        ∫⁻ s, ∫⁻ t, ‖⟪((U s)†) (F s), ((U t)†) (G t)⟫_𝕜‖ₑ ≤
          C * A * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p *
            eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p := by
  obtain ⟨C, hC⟩ := exists_lintegral_lintegral_enorm_inner_le (𝕜 := 𝕜) (E := E) (μ := μ)
    (r := r) (r' := r') hq hpq
  refine ⟨C, fun U A hU F G hF hG => ?_⟩
  simp_rw [ContinuousLinearMap.adjoint_inner_left]
  exact hC (fun s t g ↦ U s (((U t)†) g)) A hU F G hF hG

/-- The dual integrands of an integrable family are integrable: for bounded operators
$`U(t) : H \to L^2(X, \mu)`, $`\|U(t)\| \le M`, depending measurably on $`t`, and an integrable
$`F : \mathbb{R} \to L^2(X, \mu)`, the function $`t \mapsto U(t)^* F(t)` is integrable. -/
theorem integrable_adjoint_apply {U : ℝ → H →L[𝕜] Lp E 2 μ} {M : ℝ≥0} (hM : ∀ t, ‖U t‖ₑ ≤ M)
    (hUm : ∀ G : ℝ → Lp E 2 μ, AEStronglyMeasurable G →
      AEStronglyMeasurable fun t ↦ ((U t)†) (G t))
    {F : ℝ → Lp E 2 μ} (hF : Integrable F) : Integrable fun t ↦ ((U t)†) (F t) :=
  (hF.norm.const_mul M).mono' (hUm _ hF.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ContinuousLinearMap.norm_adjoint_apply_le_of_enorm_le (hM t) _)

variable [NormedSpace ℝ H]

omit [CompleteSpace E] in
/-- *$`TT^*` for a time integral.* For an integrable $`u : \mathbb{R} \to H`, $`\|\int u\|^2` is the
integral of the pairings $`\langle u(s), u(t)\rangle` over the plane, so a bound
$`|\iint \langle u(s), u(t)\rangle\,ds\,dt| \le C a^2` gives $`\|\int u\| \le \sqrt{C} a`. -/
theorem enorm_integral_le_sqrt_mul_of_enorm_integral_inner_le {u : ℝ → H} (hu : Integrable u)
    {C : ℝ≥0} {a : ℝ≥0∞}
    (h : ‖∫ z, ⟪u z.1, u z.2⟫_𝕜 ∂(volume.prod volume)‖ₑ ≤ C * a * a) :
    ‖∫ t, u t‖ₑ ≤ NNReal.sqrt C * a := by
  have hsq : ‖∫ t, u t‖ₑ ^ (2 : ℝ) ≤ C * a * a := by
    calc ‖∫ t, u t‖ₑ ^ (2 : ℝ) = ‖⟪∫ s, u s, ∫ t, u t⟫_𝕜‖ₑ := by
          rw [inner_self_eq_norm_sq_to_K, eNorm_pow, ← ENNReal.rpow_natCast]
          simp
      _ = ‖∫ z, ⟪u z.1, u z.2⟫_𝕜 ∂(volume.prod volume)‖ₑ := by
          rw [inner_integral_integral_eq_integral_prod hu hu]
      _ ≤ C * a * a := h
  have hrhs : ((NNReal.sqrt C : ℝ≥0∞) * a) ^ (2 : ℝ) = C * a * a := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two, ENNReal.rpow_two,
      ← ENNReal.coe_pow, NNReal.sq_sqrt, sq]
    ring
  rwa [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, hrhs]

/-- *The dual homogeneous $`TT^*` estimate.* Let $`2 < q < \infty` with Hölder conjugate {lean}`p`,
and let $`U(t) : H \to L^2(X, \mu)` be bounded operators with
$`\|U(s) U(t)^* g\|_r \le A |s - t|^{-2 / q} \|g\|_{r'}` for $`s \ne t`. Then for every almost
everywhere strongly measurable $`F : \mathbb{R} \to L^2(X, \mu)`,

$`\|\int U(s)^* F(s)\,ds\| \le C A^{1 / 2} \|F\|_{L^p L^{r'}}`,

with $`C` independent of the family $`U`, of $`A` and of $`F`. No integrability of
$`s \mapsto U(s)^* F(s)` is assumed: without it the Bochner integral is $`0`. -/
theorem exists_enorm_integral_adjoint_le {p q : ℝ≥0} (hq : 2 < q) (hpq : p.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ (U : ℝ → H →L[𝕜] Lp E 2 μ) (A : ℝ≥0∞),
      (∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
        eLpNorm (U s (((U t)†) g)) r μ ≤ A * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ) →
      ∀ F : ℝ → Lp E 2 μ, AEStronglyMeasurable F →
        ‖∫ s, ((U s)†) (F s)‖ₑ ≤
          C * A ^ (2⁻¹ : ℝ) * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p := by
  obtain ⟨C, hC⟩ := exists_lintegral_lintegral_enorm_inner_adjoint_le (𝕜 := 𝕜) (H := H)
    (E := E) (μ := μ) (r := r) (r' := r') hq hpq
  refine ⟨NNReal.sqrt C, fun U A hU F hF => ?_⟩
  by_cases hUF : Integrable fun s ↦ ((U s)†) (F s)
  swap
  · rw [integral_undef hUF, eNorm_zero]
    exact zero_le
  set a := eLpNorm (fun s ↦ eLpNorm (F s) r' μ) p
  have hA : A ^ (2⁻¹ : ℝ) * A ^ (2⁻¹ : ℝ) = A := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  -- `TT*`, with `A ^ (1 / 2) a` in place of `a`.
  rw [mul_assoc]
  refine enorm_integral_le_sqrt_mul_of_enorm_integral_inner_le (𝕜 := 𝕜) hUF ?_
  calc _ ≤ ∫⁻ z, ‖⟪((U z.1)†) (F z.1), ((U z.2)†) (F z.2)⟫_𝕜‖ₑ ∂(volume.prod volume) :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ s, ∫⁻ t, ‖⟪((U s)†) (F s), ((U t)†) (F t)⟫_𝕜‖ₑ :=
        lintegral_prod _ (hUF.inner_fst_snd hUF).aestronglyMeasurable.eNorm
    _ ≤ C * A * a * a := hC U A hU F F hF hF
    _ = C * (A ^ (2⁻¹ : ℝ) * a) * (A ^ (2⁻¹ : ℝ) * a) := by
        nth_rw 1 [← hA]
        ring

/-- *The homogeneous $`TT^*` estimate in weak form.* Let $`2 < q < \infty` with Hölder conjugate
{lean}`p`, and let $`U(t) : H \to L^2(X, \mu)` be bounded operators with
$`\|U(s) U(t)^* g\|_r \le A |s - t|^{-2 / q} \|g\|_{r'}` for $`s \ne t`. Then for every $`f \in H`
and every almost everywhere strongly measurable $`G : \mathbb{R} \to L^2(X, \mu)` for which
$`t \mapsto U(t)^* G(t)` is integrable,

$`|\int \langle U(t) f, G(t)\rangle\,dt| \le C A^{1 / 2} \|f\| \|G\|_{L^p L^{r'}}`,

with $`C` independent of the family $`U`, of $`A`, of $`f` and of $`G`. This is the estimate
$`\|U(\cdot) f\|_{L^q L^r} \le C A^{1 / 2} \|f\|` tested against $`G`. -/
theorem exists_enorm_integral_inner_apply_le {p q : ℝ≥0} (hq : 2 < q)
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ≥0, ∀ (U : ℝ → H →L[𝕜] Lp E 2 μ) (A : ℝ≥0∞),
      (∀ s t, s ≠ t → ∀ g : Lp E 2 μ,
        eLpNorm (U s (((U t)†) g)) r μ ≤ A * ‖s - t‖ₑ ^ (-(2 / q : ℝ)) * eLpNorm g r' μ) →
      ∀ (f : H) (G : ℝ → Lp E 2 μ), AEStronglyMeasurable G →
        Integrable (fun t ↦ ((U t)†) (G t)) →
        ‖∫ t, ⟪U t f, G t⟫_𝕜‖ₑ ≤
          C * A ^ (2⁻¹ : ℝ) * ‖f‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p := by
  obtain ⟨C, hC⟩ := exists_enorm_integral_adjoint_le (𝕜 := 𝕜) (H := H) (E := E) (μ := μ)
    (r := r) (r' := r') hq hpq
  refine ⟨C, fun U A hU f G hG hUG => ?_⟩
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [integral_inner hUG]
  calc _ ≤ ‖f‖ₑ * ‖∫ t, ((U t)†) (G t)‖ₑ := eNorm_inner_le_eNorm _ _
    _ ≤ ‖f‖ₑ * (C * A ^ (2⁻¹ : ℝ) * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p) := by
        gcongr
        exact hC U A hU G hG
    _ = _ := by ring

/-- *The dual $`TT^*` estimate at $`q = \infty`.* Let $`U(t) : H \to L^2(X, \mu)` be bounded
operators with $`\|U(t) U(t)^* g\|_r \le A \|g\|_{r'}` for every time $`t` and every
$`g \in L^2(X, \mu)`. Then for every almost everywhere strongly measurable
$`F : \mathbb{R} \to L^2(X, \mu)`,

$`\|\int U(s)^* F(s)\,ds\| \le A^{1 / 2} \|F\|_{L^1 L^{r'}}`.

Unlike the estimates for $`2 < q < \infty`, this needs no decay of the pairings $`U(s) U(t)^*` for
$`s \ne t`: the bound at equal times and Minkowski's inequality suffice. -/
theorem enorm_integral_adjoint_le_eLpNorm_one {U : ℝ → H →L[𝕜] Lp E 2 μ} {A : ℝ≥0∞}
    (hU : ∀ t (g : Lp E 2 μ), eLpNorm (U t (((U t)†) g)) r μ ≤ A * eLpNorm g r' μ)
    {F : ℝ → Lp E 2 μ} (hF : AEStronglyMeasurable F) :
    ‖∫ s, ((U s)†) (F s)‖ₑ ≤ A ^ (2⁻¹ : ℝ) * eLpNorm (fun s ↦ eLpNorm (F s) r' μ) 1 := by
  calc ‖∫ s, ((U s)†) (F s)‖ₑ ≤ ∫⁻ s, ‖((U s)†) (F s)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s, A ^ (2⁻¹ : ℝ) * eLpNorm (F s) r' μ :=
        lintegral_mono fun s ↦ enorm_adjoint_apply_le (hU s) (F s)
    _ = _ := by
        have h := hF.aemeasurable_eLpNorm_Lp .rfl r'
        rw [lintegral_const_mul'' _ h, eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable]
        simp only [eNorm_eq_self]

/-- *The dual estimate at the energy pair $`(\infty, 2)`.* For bounded operators
$`U(t) : H \to L^2(X, \mu)` with the energy estimate $`\|U(t)\| \le M` and every almost everywhere
strongly measurable $`F : \mathbb{R} \to L^2(X, \mu)`,

$`\|\int U(s)^* F(s)\,ds\| \le M \|F\|_{L^1 L^2}`.

This is {name}`TauCeti.enorm_integral_adjoint_le_eLpNorm_one` with $`r = 2`, where the energy
estimate gives $`\|U(t) U(t)^* g\|_2 \le M^2 \|g\|_2`. -/
theorem enorm_integral_adjoint_le_eLpNorm_one_of_enorm_le {U : ℝ → H →L[𝕜] Lp E 2 μ} {M : ℝ≥0}
    (hM : ∀ t, ‖U t‖ₑ ≤ M) {F : ℝ → Lp E 2 μ} (hF : AEStronglyMeasurable F) :
    ‖∫ s, ((U s)†) (F s)‖ₑ ≤ M * eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 := by
  have hU (t : ℝ) (g : Lp E 2 μ) :
      eLpNorm (U t (((U t)†) g)) 2 μ ≤ (M : ℝ≥0∞) ^ 2 * eLpNorm g 2 μ := by
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, sq, mul_assoc]
    calc _ ≤ ‖U t‖ₑ * ‖((U t)†) g‖ₑ := (U t).le_opENorm _
      _ ≤ M * (M * ‖g‖ₑ) := by
          gcongr
          · exact hM t
          · refine (((U t)†).le_opENorm g).trans ?_
            gcongr
            exact (ContinuousLinearMap.adjoint.eNorm_map _).trans_le (hM t)
  refine (enorm_integral_adjoint_le_eLpNorm_one hU hF).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [NormedSpace ℝ H] in
/-- *The homogeneous $`TT^*` estimate at $`q = \infty`*, in weak form. Let
$`U(t) : H \to L^2(X, \mu)` be bounded operators with $`\|U(t) U(t)^* g\|_r \le A \|g\|_{r'}` for
every time $`t` and every $`g \in L^2(X, \mu)`. Then for every $`f \in H` and every almost
everywhere strongly measurable $`G : \mathbb{R} \to L^2(X, \mu)`,

$`|\int \langle U(t) f, G(t)\rangle\,dt| \le A^{1 / 2} \|f\| \|G\|_{L^1 L^{r'}}`.

This is the estimate $`\|U(\cdot) f\|_{L^{\infty} L^r} \le A^{1 / 2} \|f\|` tested against
{lean}`G`. -/
theorem enorm_integral_inner_apply_le_eLpNorm_one {U : ℝ → H →L[𝕜] Lp E 2 μ} {A : ℝ≥0∞}
    (hU : ∀ t (g : Lp E 2 μ), eLpNorm (U t (((U t)†) g)) r μ ≤ A * eLpNorm g r' μ) (f : H)
    {G : ℝ → Lp E 2 μ} (hG : AEStronglyMeasurable G) :
    ‖∫ t, ⟪U t f, G t⟫_𝕜‖ₑ ≤ A ^ (2⁻¹ : ℝ) * ‖f‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) 1 := by
  calc ‖∫ t, ⟪U t f, G t⟫_𝕜‖ₑ ≤ ∫⁻ t, ‖⟪U t f, G t⟫_𝕜‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t, A ^ (2⁻¹ : ℝ) * ‖f‖ₑ * eLpNorm (G t) r' μ := by
        refine lintegral_mono fun t ↦ ?_
        rw [← ContinuousLinearMap.adjoint_inner_right]
        calc _ ≤ ‖f‖ₑ * ‖((U t)†) (G t)‖ₑ := eNorm_inner_le_eNorm _ _
          _ ≤ ‖f‖ₑ * (A ^ (2⁻¹ : ℝ) * eLpNorm (G t) r' μ) := by
              gcongr
              exact enorm_adjoint_apply_le (hU t) (G t)
          _ = _ := by ring
    _ = _ := by
        have h := hG.aemeasurable_eLpNorm_Lp .rfl r'
        rw [lintegral_const_mul'' _ h, eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable]
        simp only [eNorm_eq_self]

end TauCeti
