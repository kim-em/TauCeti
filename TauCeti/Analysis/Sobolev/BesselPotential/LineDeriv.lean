/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.FourierWeight
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import scripts.DocRoles

set_option doc.verso true

/-!
# Directional derivatives on $`H^s` and the Plancherel identity for the norms

For a complex Hilbert space $`F`, the directional derivative
{name}`BesselPotentialSpace.lineDerivCLM`, a continuous ℂ-linear map
$`H^{r+1,p}(E, F) \to H^{r,p}(E, F)`, at $`p = 2`, between
Mathlib's Bessel-potential spaces $`H^s(E, F) = H^{s,2}(E, F)`, has norm at most $`2\pi \|m\|`. This
file proves this bound and the exact Plancherel identity relating the norms of consecutive orders:
for $`u \in H^{r+1}(E, F)` and every orthonormal basis $`(e_i)` of $`E`,

$`\|u\|^2_{H^{r+1}} = \|u\|^2_{H^r} + (2\pi)^{-2} \sum_i \|\partial_{e_i} u\|^2_{H^r}`

({forward}`BesselPotentialSpace.norm_sq_eq_norm_inclusion_sq_add_mul_sum_norm_lineDerivCLM_sq`).

At $`r = 0`, where $`H^0 = L^2`, this reads
$`\|u\|^2_{H^1} = \|u\|^2_{L^2} + (2\pi)^{-2} \sum_i \|\partial_i u\|^2_{L^2}`, the form
{name}`BesselPotentialSpace.norm_sq_eq_norm_sq_add_mul_sum_norm_sq` of
{module}`TauCeti.Analysis.Sobolev.BesselPotential.Schwartz` for elements of $`H^1` given by $`L^2`
functions. Applied at every order $`r`, the identity relates consecutive orders of the whole
Bessel-potential scale; on Schwartz functions it is
{name}`SchwartzMap.norm_toBesselPotentialSpaceCLM_add_one_sq`. The factor $`(2\pi)^{-2}` comes from
Mathlib's normalization of the Fourier transform: the Bessel potential is the multiplier
$`(1 + \|\xi\|^2)^{s/2}`, not $`(1 + 4\pi^2 \|\xi\|^2)^{s/2}`, while $`\partial_m` has the symbol
$`2\pi i \langle \xi, m \rangle`.

## The argument

On the Fourier side, with $`\mathcal{F} u` the function {name}`BesselPotentialSpace.fourierFun` of
$`u` and $`\langle\xi\rangle = (1 + \|\xi\|^2)^{1/2}`, Plancherel's formula
{name}`BesselPotentialSpace.norm_sq_eq_integral_one_add_norm_sq_rpow_mul_norm_fourierFun_sq` gives
$`\|u\|^2_{H^{r+1}} = \int \langle\xi\rangle^{2r+2} \|\mathcal{F} u\|^2`. The Fourier transforms of
$`u` and $`\partial_m u` regarded in $`H^r` are, volume-almost everywhere, $`\mathcal{F} u` and
$`2\pi i \langle \xi, m \rangle \mathcal{F} u` ({name}`BesselPotentialSpace.fourierFun_inclusion`,
{forward}`BesselPotentialSpace.fourierFun_lineDerivCLM`), so their squared $`H^r` norms are
$`\int \langle\xi\rangle^{2r} \|\mathcal{F} u\|^2` and
$`\int 4\pi^2 \langle \xi, m \rangle^2 \langle\xi\rangle^{2r} \|\mathcal{F} u\|^2`. Parseval's
identity $`\sum_i \langle \xi, e_i \rangle^2 = \|\xi\|^2` in $`E` makes the weights add up to
$`\langle\xi\rangle^{2r} (1 + \|\xi\|^2) = \langle\xi\rangle^{2r+2}`.

## Main declarations

* {forward}`TauCeti.besselLineDerivSymbol`: the normalized symbol
  $`2\pi i \langle \xi, m \rangle \langle\xi\rangle^{-1}` of $`\partial_m : H^{r+1} \to H^r`,
  bounded by $`2\pi \|m\|` ({forward}`TauCeti.norm_besselLineDerivSymbol_le`). It acts between
  weighted Fourier transforms: it takes the order-$`r + 1` weighted Fourier transform
  $`\langle\xi\rangle^{r+1} \mathcal{F} u` to the order-$`r` weighted Fourier transform
  $`\langle\xi\rangle^r \mathcal{F}(\partial_m u)`.
* {forward}`BesselPotentialSpace.coeFn_fourier_toLp_lineDerivCLM`: at $`p = 2`, volume-almost
  everywhere, the Fourier transform of {name}`BesselPotentialSpace.toLp` of $`\partial_m u` (the
  order-$`r` weighted Fourier transform of $`\partial_m u`) is
  {forward}`TauCeti.besselLineDerivSymbol` applied to $`m` times the Fourier transform of
  {name}`BesselPotentialSpace.toLp` of $`u` (the order-$`r + 1` weighted Fourier transform of
  $`u`); on tempered distributions this is
  {forward}`TemperedDistribution.smulLeftCLM_fourier_lineDerivOp_eq`. On the unweighted
  Fourier transforms {name}`BesselPotentialSpace.fourierFun`, $`\partial_m` is volume-almost
  everywhere multiplication by $`2\pi i \langle \xi, m \rangle`
  ({forward}`BesselPotentialSpace.fourierFun_lineDerivCLM`), so the Laplacian is multiplication by
  $`-4\pi^2 \|\xi\|^2` ({forward}`BesselPotentialSpace.fourierFun_laplacianCLM`).
* {forward}`BesselPotentialSpace.norm_lineDerivCLM_le`,
  {forward}`BesselPotentialSpace.norm_lineDerivCLM_apply_le`:
  $`\|\partial_m u\|_{H^r} \le 2\pi \|m\| \|u\|_{H^{r+1}}`.
* {forward}`BesselPotentialSpace.norm_sq_eq_norm_inclusion_sq_add_mul_sum_norm_lineDerivCLM_sq`: the
  Plancherel identity for the norms of consecutive orders.
* {forward}`BesselPotentialSpace.inner_inclusionLp_lineDerivCLM_right_eq_neg_left`: integration by
  parts, $`\langle f, \partial_m g \rangle_{L^2} = -\langle \partial_m f, g \rangle_{L^2}` for
  $`f, g \in H^{r+1}` with $`r \ge 0`.

## References

* M. Taylor, _Partial Differential Equations I_, Chapter 4, Section 1.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter V, §3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace LineDeriv Real InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace TauCeti

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normalized Fourier symbol $`2\pi i \langle \xi, m \rangle \langle\xi\rangle^{-1}` of
$`\partial_m : H^{r+1} \to H^r`, where $`\langle\xi\rangle = (1 + \|\xi\|^2)^{1/2}`: the symbol
$`2\pi i \langle \xi, m \rangle` of $`\partial_m` times the Bessel weight of order $`-1`. It acts
between weighted Fourier transforms, taking the order-$`r + 1` weighted Fourier transform
$`\langle\xi\rangle^{r+1} \mathcal{F} u` to the order-$`r` weighted Fourier transform
$`\langle\xi\rangle^r \mathcal{F}(\partial_m u)`; on the unweighted Fourier transform
$`\mathcal{F} u` the symbol of $`\partial_m` is $`2\pi i \langle \xi, m \rangle`. -/
def besselLineDerivSymbol (m : E) : E → ℂ := fun x ↦
  (2 * π * Complex.I) * ((inner ℝ x m : ℝ) : ℂ) * (((1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The defining equation of {name}`besselLineDerivSymbol`. -/
theorem besselLineDerivSymbol_apply (m x : E) :
    besselLineDerivSymbol m x =
      (2 * π * Complex.I) * ((inner ℝ x m : ℝ) : ℂ) *
        (((1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ) :=
  (rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol of $`\partial_m : H^{r+1} \to H^r` has temperate growth. -/
theorem hasTemperateGrowth_besselLineDerivSymbol (m : E) :
    (besselLineDerivSymbol m).HasTemperateGrowth := by
  unfold besselLineDerivSymbol
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The squared modulus of the symbol of $`\partial_m : H^{r+1} \to H^r` is
$`4\pi^2 \langle \xi, m \rangle^2 (1 + \|\xi\|^2)^{-1}`. -/
theorem norm_besselLineDerivSymbol_sq (m x : E) :
    ‖besselLineDerivSymbol m x‖ ^ 2 = (2 * π) ^ 2 * inner ℝ x m ^ 2 * (1 + ‖x‖ ^ 2)⁻¹ := by
  -- The squared Bessel weight of order `-1` is `(1 + ‖ξ‖²)⁻¹`.
  have hw : ((1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) / 2)) ^ 2 = (1 + ‖x‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  simp [besselLineDerivSymbol_apply, mul_pow, hw, abs_of_pos Real.pi_pos]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol of $`\partial_m : H^{r+1} \to H^r` is bounded by $`2\pi \|m\|`. -/
theorem norm_besselLineDerivSymbol_le (m x : E) : ‖besselLineDerivSymbol m x‖ ≤ 2 * π * ‖m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [norm_besselLineDerivSymbol_sq]
  have h₁ : inner ℝ x m ^ 2 ≤ ‖m‖ ^ 2 * (1 + ‖x‖ ^ 2) := by
    rw [← sq_abs]
    calc |inner ℝ x m| ^ 2 ≤ (‖x‖ * ‖m‖) ^ 2 := by
          gcongr
          exact abs_real_inner_le_norm x m
      _ ≤ ‖m‖ ^ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖m‖]
  calc (2 * π) ^ 2 * inner ℝ x m ^ 2 * (1 + ‖x‖ ^ 2)⁻¹
      ≤ (2 * π) ^ 2 * (‖m‖ ^ 2 * (1 + ‖x‖ ^ 2)) * (1 + ‖x‖ ^ 2)⁻¹ := by gcongr
    _ = (2 * π * ‖m‖) ^ 2 := by field_simp

end TauCeti

namespace TemperedDistribution

/-- The weighted Fourier transform of $`\partial_m f` at order {lean}`r` is the symbol
$`2\pi i \langle \xi, m \rangle \langle\xi\rangle^{-1}` times the weighted Fourier transform of
{lean}`f` at order $`r + 1`. -/
theorem smulLeftCLM_fourier_lineDerivOp_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {r : ℝ} (f : 𝓢'(E, G)) (m : E) :
    smulLeftCLM G (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) (𝓕 (∂_{m} f)) =
      smulLeftCLM G (TauCeti.besselLineDerivSymbol m)
        (smulLeftCLM G (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((r + 1) / 2) : ℝ) : ℂ)) (𝓕 f)) := by
  have hm : (fun x : E ↦ ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  -- The Bessel weight of order `r + 1` times the symbol is `2πi ⟪ξ, m⟫` times the weight of
  -- order `r`.
  have hsymb : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((r + 1) / 2) : ℝ) : ℂ)) *
      TauCeti.besselLineDerivSymbol m =
      (2 * π * Complex.I) • ((fun x : E ↦ ((inner ℝ x m : ℝ) : ℂ)) *
        fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)) := by
    ext x
    have hw := TauCeti.one_add_norm_sq_rpow_add x (r + 1) (-1)
    rw [add_neg_cancel_right] at hw
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, TauCeti.besselLineDerivSymbol_apply, hw,
      Complex.ofReal_mul]
    ring
  rw [fourier_lineDerivOp_eq, map_smul, smulLeftCLM_smulLeftCLM_apply hm (by fun_prop),
    smulLeftCLM_smulLeftCLM_apply (by fun_prop)
      (TauCeti.hasTemperateGrowth_besselLineDerivSymbol m),
    hsymb, smulLeftCLM_smul (by fun_prop), smul_apply]

end TemperedDistribution

namespace BesselPotentialSpace

variable {r : ℝ}

/-- On the weighted Fourier side, $`\partial_m : H^{r+1} \to H^r` is multiplication by the
normalized symbol $`2\pi i \langle \xi, m \rangle \langle\xi\rangle^{-1}`: volume-almost everywhere,
the Fourier transform of {lean}`(lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top m u).toLp`,
the order-{lean}`r` weighted Fourier transform of $`\partial_m u`, is
{forward}`TauCeti.besselLineDerivSymbol` applied to $`m` times the Fourier transform of
{lean}`u.toLp`, the order-$`r + 1` weighted Fourier transform of {lean}`u`. -/
theorem coeFn_fourier_toLp_lineDerivCLM (m : E) (u : H^{r + 1}(E, F)) :
    ⇑(𝓕 (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top m u).toLp :
        Lp F 2 (volume : Measure E)) =ᵐ[volume] fun x ↦
      TauCeti.besselLineDerivSymbol m x • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) x := by
  rw [← Lp.toTemperedDistribution_eq_smulLeftCLM_iff
      (TauCeti.hasTemperateGrowth_besselLineDerivSymbol m),
    toTemperedDistribution_fourier_toLp, toTemperedDistribution_fourier_toLp,
    toDistr_lineDerivCLM, smulLeftCLM_fourier_lineDerivOp_eq]

/-- At $`p = 2`, $`\|\partial_m u\|_{H^r} \le 2\pi \|m\| \|u\|_{H^{r+1}}`. -/
theorem norm_lineDerivCLM_apply_le (m : E) (u : H^{r + 1}(E, F)) :
    ‖lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top m u‖ ≤ 2 * π * ‖m‖ * ‖u‖ := by
  rw [← norm_fourier_toLp_eq, ← norm_fourier_toLp_eq u]
  exact Lp.norm_le_mul_norm_of_ae_le_mul ((coeFn_fourier_toLp_lineDerivCLM m u).mono fun x hx ↦ by
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (TauCeti.norm_besselLineDerivSymbol_le m x) (norm_nonneg _))

/-- At $`p = 2`, $`\partial_m : H^{r+1} \to H^r` has operator norm at most $`2\pi \|m\|`. -/
theorem norm_lineDerivCLM_le (m : E) :
    ‖(lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top m :
      H^{r + 1}(E, F) →L[ℂ] H^{r}(E, F))‖ ≤ 2 * π * ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_lineDerivCLM_apply_le m)

/-- On the Fourier side, $`\partial_m` is multiplication by its symbol
$`2\pi i \langle \xi, m \rangle`: for $`u \in H^{r+1}(E, F)`, the Fourier transform of
$`\partial_m u \in H^r` is, volume-almost everywhere, $`2\pi i \langle \xi, m \rangle` times that of
{lean}`u`. -/
theorem fourierFun_lineDerivCLM (m : E) (u : H^{r + 1}(E, F)) :
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top m u).fourierFun =ᵐ[volume] fun x ↦
      ((2 * π * Complex.I) * ((inner ℝ x m : ℝ) : ℂ)) • u.fourierFun x := by
  filter_upwards [coeFn_fourier_toLp_lineDerivCLM m u] with x hx
  simp only [fourierFun_apply, hx, smul_smul, TauCeti.besselLineDerivSymbol_apply, neg_add,
    TauCeti.one_add_norm_sq_rpow_add]
  push_cast
  ring_nf

/-- *The Fourier transform of the Laplacian*:
$`\mathcal{F}(\Delta u) = -4\pi^2 \|\xi\|^2 \mathcal{F} u`. -/
theorem fourierFun_laplacianCLM (u : H^{r + 2}(E, F)) :
    ∀ᵐ ξ ∂volume, (laplacianCLM r u).fourierFun ξ =
      ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) • u.fourierFun ξ := by
  set b := stdOrthonormalBasis ℝ E
  set u' : H^{r + 1 + 1}(E, F) := u.copy (r + 1 + 1) (by ring)
  have hd (i : Fin (Module.finrank ℝ E)) : ∀ᵐ ξ ∂volume,
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
        (lineDerivCLM (s := r + 1) ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) u')).fourierFun ξ =
        ((2 * π * Complex.I) * ((⟪ξ, b i⟫_ℝ : ℝ) : ℂ)) ^ 2 • u.fourierFun ξ := by
    filter_upwards [fourierFun_lineDerivCLM (b i)
      (lineDerivCLM (s := r + 1) ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) u'),
      fourierFun_lineDerivCLM (b i) u'] with ξ h₁ h₂
    rw [h₁, h₂, fourierFun_copy, smul_smul, sq]
  rw [laplacianCLM_eq_sum_lineDerivCLM b u]
  filter_upwards [fourierFun_sum Finset.univ fun i ↦ lineDerivCLM ENNReal.one_lt_two
    ENNReal.ofNat_ne_top (b i) (lineDerivCLM (s := r + 1) ENNReal.one_lt_two
      ENNReal.ofNat_ne_top (b i) u'), ae_all_iff.2 hd] with ξ h₁ h₂
  rw [h₁, Finset.sum_congr rfl fun i _ ↦ h₂ i, ← Finset.sum_smul]
  congr 1
  have hsum : ∑ i, ((⟪ξ, b i⟫_ℝ : ℝ) : ℂ) ^ 2 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast b.sum_sq_inner_left ξ
  simp_rw [mul_pow, ← Finset.mul_sum, hsum]
  push_cast
  linear_combination (4 * π ^ 2 * ‖ξ‖ ^ 2 : ℂ) * Complex.I_sq

/-- *The Plancherel identity for Bessel-potential norms.* For $`u \in H^{r+1}(E, F)` and every
orthonormal basis $`(e_i)` of {lean}`E`,

$`\|u\|^2_{H^{r+1}} = \|u\|^2_{H^r} + (2\pi)^{-2} \sum_i \|\partial_{e_i} u\|^2_{H^r}`.

The factor $`(2\pi)^{-2}` comes from Mathlib's normalization of the Fourier transform, under which
$`\partial_m` has the symbol $`2\pi i \langle \xi, m \rangle` while the Bessel potential has the
symbol $`(1 + \|\xi\|^2)^{s/2}`. -/
theorem norm_sq_eq_norm_inclusion_sq_add_mul_sum_norm_lineDerivCLM_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : H^{r + 1}(E, F)) :
    ‖u‖ ^ 2 = ‖inclusion (r := r) (by linarith) u‖ ^ 2 +
      (2 * π)⁻¹ ^ 2 * ∑ i, ‖lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) u‖ ^ 2 := by
  have hint (v : H^{r}(E, F)) := integrable_one_add_norm_sq_rpow_mul_norm_fourierFun_sq v
  simp only [norm_sq_eq_integral_one_add_norm_sq_rpow_mul_norm_fourierFun_sq]
  rw [← integral_finsetSum _ fun i _ ↦ hint _, ← integral_const_mul,
    ← integral_add (hint _) ((integrable_finsetSum _ fun i _ ↦ hint _).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [fourierFun_inclusion (r := r) (by linarith) u,
    Filter.eventually_all.2 fun i ↦ fourierFun_lineDerivCLM (b i) u] with x hincl hderiv
  have hterm (i : ι) :
      ‖((2 * π * Complex.I) * ((inner ℝ x (b i) : ℝ) : ℂ)) • u.fourierFun x‖ ^ 2 =
        (2 * π) ^ 2 * ‖u.fourierFun x‖ ^ 2 * inner ℝ x (b i) ^ 2 := by
    simp [norm_smul, mul_pow, abs_of_pos Real.pi_pos]
    ring
  -- Parseval's identity `∑ᵢ ⟪ξ, eᵢ⟫² = ‖ξ‖²` makes the weights add up to `(1 + ‖ξ‖²)^{r+1}`.
  simp only [hincl, hderiv, hterm, ← Finset.mul_sum, b.sum_sq_inner_left,
    Real.rpow_add_one (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)]
  field_simp

/-- *Integration by parts on $`H^{r+1}`.* For $`r \ge 0` and $`f, g \in H^{r+1}(E, F)`, the
directional derivative is skew-adjoint for the $`L^2` inner product:
$`\langle f, \partial_m g \rangle_{L^2} = -\langle \partial_m f, g \rangle_{L^2}`. On the Fourier
side $`\partial_m` is multiplication by the imaginary symbol $`2\pi i \langle \xi, m \rangle`. -/
theorem inner_inclusionLp_lineDerivCLM_right_eq_neg_left (hr : 0 ≤ r) (m : E)
    (f g : H^{r + 1}(E, F)) :
    ⟪inclusionLp (by linarith) f,
      inclusionLp hr (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top m g)⟫_ℂ =
      -⟪inclusionLp hr (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top m f),
        inclusionLp (by linarith) g⟫_ℂ := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq (inclusionLp hr _), L2.inner_def,
    L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_inclusionLp hr (lineDerivCLM _ _ m f),
    coeFn_fourier_inclusionLp hr (lineDerivCLM _ _ m g),
    coeFn_fourier_inclusionLp (by linarith) f, coeFn_fourier_inclusionLp (by linarith) g,
    fourierFun_lineDerivCLM m f, fourierFun_lineDerivCLM m g] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, inner_smul_left, inner_smul_right]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

end BesselPotentialSpace

