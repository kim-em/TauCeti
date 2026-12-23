/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Classical
public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Adjoint
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.Analysis.Fourier.Parametric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of coordinates for pseudodifferential operators

Let $`\kappa` be a diffeomorphism of $`\mathbb{R}^n` and $`a` a symbol of order $`m` vanishing at
positions outside a compact set $`K`. In the coordinates $`x` with $`z = \kappa x`, the operator
$`\operatorname{Op}(a)` acting on functions cut off by $`\psi` becomes

$`u \mapsto \operatorname{Op}(a) ((\psi u) \circ \kappa^{-1}) \circ \kappa`.

This file shows that it is again a pseudodifferential operator $`\operatorname{Op}(b)`, for a symbol
$`b` of order $`m` whose leading term is the pullback of $`a` by the cotangent map of $`\kappa`:

$`b(x, \xi) = \psi(x) a(\kappa x, (D\kappa(x)^*)^{-1} \xi)` modulo symbols of order $`m - 1`.

If $`a` is a classical symbol, then so is $`b`, and its principal symbol is
$`\psi(x) \sigma(a)(\kappa x, (D\kappa(x)^*)^{-1} \xi)`. When the target space $`W` is complete,
$`b` is the left symbol of an amplitude, so its full asymptotic expansion is given by the amplitude
calculus; when $`W` is not complete, all the quantizations involved are $`0`.

The hypothesis is that the averaged derivative $`\Phi(x, y) = \int_0^1 D\kappa(y + t (x - y)) \, dt`
of $`\kappa` along the segment from $`y` to $`x` ($`\operatorname{hadamardFactor}(\kappa, y, x)`) is
invertible for $`\kappa x \in K` and $`y` in the support of $`\psi`, where $`D\kappa` is invertible.
It holds whenever these sets are small enough, since $`\Phi(x, x) = D\kappa(x)`
({name}`ContDiff.exists_mem_nhds_isUnit_hadamardFactor`); this is how operators on manifolds are
localized to charts.

## Kuranishi's trick

Since $`\kappa x - \kappa y = \Phi(x, y) (x - y)`, the phase of the transported operator is
$`\langle \kappa x - \kappa y, \eta \rangle = \langle x - y, \Phi^* \eta \rangle`. After the
substitution $`\eta = M \xi` with $`M = (\Phi^{-1})^*`, it is the amplitude quantization of

$`c(x, y, \xi) = \psi(y) |\det D\kappa(y)| |\det M(x, y)| a(\kappa x, M(x, y) \xi)`,

an amplitude of order $`m` with proper input support ({name}`TauCeti.Symbol.compAmplitude`). For a
complete $`W`, its left symbol $`b` ({name}`TauCeti.Amplitude.leftSymbol`) satisfies
$`b \sim \sum_k \operatorname{leftTerm}(c, k)`. The restriction $`c(x, x, \xi)` to the diagonal, the
leading term of this expansion, is the pullback of $`a` described above, since
$`M(x, x) = (D\kappa(x)^*)^{-1}`. The amplitude actually used cuts $`M = (\Phi^{-1})^*` off away
from the diagonal, but near the diagonal it is the Kuranishi amplitude
{name}`TauCeti.kuranishiCoefficient` of κ, ψ and a, which involves no choices; so the terms of the
expansion depend only on $`a`, $`\kappa` and $`\psi`
({name (scope := "TauCeti.Analysis.Pseudodifferential.CoordinateChange.Expansion")}`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq`).

The oscillatory integrals do not converge absolutely, so the substitution is carried out for the
regularized symbols $`\rho(\eta / t) a(z, \eta)` with a compactly supported $`\rho` equal to $`1` at
$`0`, for which all integrals converge absolutely, and $`t \to \infty`. On the amplitude side the
regularization becomes $`\rho(M(x, y) \xi / t)`, whose position derivatives are bounded uniformly in
$`t`.

## Families of changes of coordinates

The construction is carried out for a family $`\kappa_p` of homeomorphisms depending smoothly on a
parameter $`p` in a finite-dimensional space, with $`p` in a compact set $`C`: the cutoffs and the
frequency map are chosen smooth in $`(x, y, p)` jointly, so that the amplitudes $`c_p` form the
family {name}`TauCeti.Symbol.compAmplitudeFamily`, whose estimates are uniform in $`p` and whose
jets are jointly continuous in $`p`. These are the hypotheses under which the amplitudes can be
integrated over a compact parameter space, as for the averages of an operator over a compact group
acting by diffeomorphisms. A single change of coordinates is the constant family.

## Main definitions

* {forward}`TauCeti.kuranishiCoefficient` of κ, ψ and f: the Kuranishi amplitude
  $`\psi(y) |\det D\kappa(y)| |\det N(x, y)| f(\kappa x, N(x, y) \xi)`, with
  $`N(x, y) = (\Phi(x, y)^{-1})^*`. It only depends on $`\kappa` locally near the diagonal
  ({forward}`Filter.EventuallyEq.kuranishiCoefficient`), and it is smooth when all the averaged
  derivatives of $`\kappa` are invertible ({forward}`TauCeti.contDiff_kuranishiCoefficient`).

## Main results

* {forward}`TauCeti.exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily`: Kuranishi's
  trick for a family $`\kappa_p` with $`p` in a compact set, with the frequency map $`M(x, y, p)`
  and the weight $`g(x, y, p)` smooth in $`p` and chosen once for all the symbols vanishing outside
  $`K`.
* {forward}`TauCeti.ClassicalSymbol.coefficient_term_zero_compAmplitudeFamily_self`: for such data,
  the leading term of the amplitude of a classical symbol $`a` at $`p` restricts on the diagonal to
  $`\psi(x) \sigma(a)(\kappa_p x, (D\kappa_p(x)^*)^{-1} \xi)`.
* {forward}`TauCeti.exists_forall_quantizeSchwartzValue_comp_eq_compAmplitude`: Kuranishi's trick,
  with the frequency map $`M` and the weight $`g` chosen once for all the symbols vanishing outside
  $`K`; near the diagonal the amplitude is the Kuranishi amplitude.
* {forward}`TauCeti.Symbol.exists_amplitude_quantizeSchwartzValue_comp_eq`: the transported operator
  is the quantization of the amplitude $`g(x, y) \cdot a(\kappa x, M(x, y) \xi)`
  ({name}`TauCeti.Symbol.compAmplitude`), for data $`M` and $`g` with $`g(x, x) = \psi(x)` wherever
  $`\kappa x \in K`, and $`M(x, x) = (D\kappa(x)^*)^{-1}` wherever also
  $`x \in \operatorname{tsupport}(\psi)`.
* {forward}`TauCeti.Symbol.exists_quantizeSchwartzValue_comp_eq`: the transported operator is
  $`\operatorname{Op}(b)` for a symbol $`b` of order $`m` with
  $`b(x, \xi) - \psi(x) a(\kappa x, (D\kappa(x)^*)^{-1} \xi)` of order $`m - 1`.
* {forward}`TauCeti.ClassicalSymbol.exists_quantizeSchwartzValue_comp_eq`: if $`a` is classical, so
  is $`b`, and its principal symbol is $`\psi(x) \sigma(a)(\kappa x, (D\kappa(x)^*)^{-1} \xi)`: the
  principal symbol transforms by the cotangent map of $`\kappa`. For a complete $`W`, the
  homogeneous terms of $`b` come from those of $`a` through
  {name}`TauCeti.ClassicalAmplitude.leftSymbol`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1,
  Theorem 18.1.17 and its proof.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Module Filter Set
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-! ### The change of variables in absolutely convergent integrals -/

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace W] in
private theorem fourierChar_smul_fourierChar_smul (a b : ℝ) (w : W) :
    𝐞 a • 𝐞 b • w = 𝐞 (a + b) • w := by
  rw [smul_smul, ← AddChar.map_add_eq_mul]

omit [CompleteSpace V] [CompleteSpace W] in
/-- *The frequency substitution at a fixed position.* For an invertible continuous linear map
{lean}`N`, the frequency integral of $`\zeta \mapsto e(\langle \zeta, a \rangle) A(\zeta) w` equals
$`|\det N|` times the integral of the same integrand with $`N \zeta` substituted for $`\zeta`:
$`\int e(\langle \zeta, a \rangle) A(\zeta) w \, d\zeta = |\det N| \int e(\langle N \zeta, a \rangle) A(N \zeta) w \, d\zeta`.
This is the whole-space, translation-free case of {name}`LinearMap.integral_image_affine`, whose
image is the whole space since {lean}`N` is surjective. -/
private theorem integral_fourierChar_smul_apply_eq_abs_det_smul {N : E →L[ℝ] E} (hN : IsUnit N)
    (a : E) (A : E → V →L[ℂ] W) (w : V) :
    ∫ ζ, 𝐞 ⟪ζ, a⟫ • A ζ w = |N.det| • ∫ ζ, 𝐞 ⟪N ζ, a⟫ • A (N ζ) w := by
  have hs : Function.Surjective N := by
    obtain ⟨T, rfl⟩ := hN
    exact fun y ↦ ⟨_, by
      simpa only [ContinuousLinearEquiv.unitsEquiv_apply] using
        (ContinuousLinearEquiv.unitsEquiv ℝ E T).apply_symm_apply y⟩
  have h := LinearMap.integral_image_affine (N : E →ₗ[ℝ] E) 0 (fun ζ ↦ 𝐞 ⟪ζ, a⟫ • A ζ w) univ
    volume
  simpa only [zero_add, ContinuousLinearMap.coe_coe, image_univ_of_surjective hs,
    Measure.restrict_univ, integral_smul] using h

omit [CompleteSpace W] in
/-- *Transport of a quantization with compactly supported coefficient.* Let {lean}`κ` be a $`C^1`
homeomorphism of {lean}`E`, {lean}`A` a continuous compactly supported coefficient of the frequency,
{lean}`ψ` a continuous compactly supported cutoff and {lean}`N` a continuous family of linear maps.
Suppose that $`v \circ \kappa = \psi \cdot u` and that
$`\langle N(y) \zeta, \Phi(y) h \rangle = \langle \zeta, h \rangle` for all $`\zeta`, $`h` and all
$`y` in the topological support {lean}`tsupport ψ`, which makes $`N(y)` invertible there; here
$`\Phi(y) = \operatorname{hadamardFactor}(\kappa, y, x)` satisfies
$`\kappa x - \kappa y = \Phi(y) (x - y)`. Then the Bochner integral
$`\int e(\langle \zeta, \kappa x \rangle) A(\zeta) (\mathcal{F} v(\zeta)) \, d\zeta` equals the
corresponding integral for the amplitude
$`(y, \zeta) \mapsto \psi(y) |\det D\kappa(y)| |\det N(y)| A(N(y) \zeta)` at {lean}`x`. The identity
is between totalized Bochner integrals: when {lean}`W` is complete, the continuity and compact
support assumptions make both integrals converge absolutely; otherwise both are $`0`. -/
private theorem integral_fourierChar_smul_apply_fourier_comp_eq {κ : E ≃ₜ E}
    (hκ : ContDiff ℝ 1 κ) (x : E) {A : E → V →L[ℂ] W} (hA : Continuous A)
    (hAc : HasCompactSupport A) {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {N : E → E →L[ℝ] E} (hN : Continuous N)
    (hNΦ : ∀ y ∈ tsupport ψ, ∀ ζ h, ⟪N y ζ, hadamardFactor κ y x h⟫ = ⟪ζ, h⟫)
    {u v : 𝓢(E, V)} (huv : ∀ y, v (κ y) = ψ y • u y) :
    ∫ ζ, 𝐞 ⟪ζ, κ x⟫ • A ζ (𝓕 v ζ) =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦
        ((ψ y * |(fderiv ℝ κ y).det| * |(N y).det|) • A (N y ζ)) (u y)) ζ := by
  -- Both sides are `W`-valued integrals, which vanish when `W` is not complete.
  by_cases hW : CompleteSpace W
  swap
  · rw [integral_of_not_completeSpace hW, integral_of_not_completeSpace hW]
  -- `N(y)` is injective, since `⟪N(y) ζ, Φ(y) ζ⟫ = ‖ζ‖ ^ 2`, hence invertible.
  have hNu : ∀ y ∈ tsupport ψ, IsUnit (N y) := fun y hy ↦ by
    have hinj : Function.Injective (N y) := (injective_iff_map_eq_zero (N y)).2 fun ζ hζ ↦ by
      simpa [hζ] using (hNΦ y hy ζ ζ).symm
    exact (N y).isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective (f := (N y : E →ₗ[ℝ] E)).1 hinj⟩
  set s : E → ℝ := fun y ↦ ψ y * |(fderiv ℝ κ y).det| * |(N y).det|
  have hs : Continuous s := (hψ.mul ((ContinuousLinearMap.continuous_det.comp
    (hκ.continuous_fderiv one_ne_zero)).abs)).mul (ContinuousLinearMap.continuous_det.comp hN).abs
  -- The integrand of the left side on `E × E`, in the frequency `ζ` and the position `y'`.
  set f : E → E → W := fun ζ y' ↦ 𝐞 ⟪ζ, κ x - y'⟫ • A ζ (v y')
  have hf_cont : Continuous (Function.uncurry f) :=
    (Real.continuous_fourierChar.comp (continuous_fst.inner
      (continuous_const.sub continuous_snd))).smul
      (isBoundedBilinearMap_apply.continuous.comp ((hA.comp continuous_fst).prodMk
        (v.continuous.comp continuous_snd)))
  have hf_int : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine ((hA.norm.integrable_of_hasCompactSupport hAc.norm).mul_prod
      v.integrable.norm).mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simp only [Function.uncurry, f, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    exact (A q.1).le_opNorm _
  -- The integrand of the right side, in the position `y` and the frequency `ζ`.
  set k : E → E → W := fun y ζ ↦ 𝐞 ⟪ζ, x - y⟫ • (s y • A (N y ζ)) (u y)
  have hk_cont : Continuous (Function.uncurry k) :=
    (Real.continuous_fourierChar.comp (continuous_snd.inner
      (continuous_const.sub continuous_fst))).smul
      (isBoundedBilinearMap_apply.continuous.comp (((hs.comp continuous_fst).smul
        (hA.comp (isBoundedBilinearMap_apply.continuous.comp ((hN.comp continuous_fst).prodMk
          continuous_snd)))).prodMk (u.continuous.comp continuous_fst)))
  have hk_supp : HasCompactSupport (Function.uncurry k) := by
    set T : Set E := (fun q : E × E ↦ Ring.inverse (N q.1) q.2) '' (tsupport ψ ×ˢ tsupport A)
    have hT : IsCompact T := (hψc.prod hAc).image_of_continuousOn fun q hq ↦
      (((hN.comp continuous_fst).continuousAt.ringInverse (hNu q.1 hq.1)).clm_apply
        continuous_snd.continuousAt).continuousWithinAt
    refine HasCompactSupport.intro (hψc.prod hT) fun q hq ↦ ?_
    by_contra hne
    have hψq : ψ q.1 ≠ 0 := fun h0 ↦ hne (by simp [Function.uncurry, k, s, h0])
    have hAq : A (N q.1 q.2) ≠ 0 := fun h0 ↦ hne (by simp [Function.uncurry, k, h0])
    have hy : q.1 ∈ tsupport ψ := subset_tsupport _ hψq
    exact hq ⟨hy, ⟨(q.1, N q.1 q.2), ⟨hy, subset_tsupport _ hAq⟩,
      ContinuousLinearMap.ringInverse_apply_apply (hNu _ hy) _⟩⟩
  have hk_int : Integrable (Function.uncurry k) (volume.prod volume) :=
    hk_cont.integrable_of_hasCompactSupport hk_supp
  -- The left side is the iterated integral of `f`.
  have h1 : ∫ ζ, 𝐞 ⟪ζ, κ x⟫ • A ζ (𝓕 v ζ) = ∫ ζ, ∫ y', f ζ y' := by
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only
    rw [← SchwartzMap.fourier_postcompCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq,
      Circle.smul_def, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
    simp only [f, SchwartzMap.postcompCLM_apply, ← Circle.smul_def,
      fourierChar_smul_fourierChar_smul, real_inner_comm, sub_eq_add_neg, inner_add_right,
      inner_neg_right]
  -- Change of variables `y' = κ y`, then `ζ = N(y) ζ'` for each `y`.
  have h3 : ∫ y', ∫ ζ, f ζ y' = ∫ y, |(fderiv ℝ κ y).det| • ∫ ζ, f ζ (κ y) := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun y _ ↦ ((hκ.differentiable one_ne_zero) y).hasFDerivAt.hasFDerivWithinAt)
      κ.injective.injOn (fun y' ↦ ∫ ζ, f ζ y')
    rw [image_univ_of_surjective κ.surjective] at h
    simpa only [Measure.restrict_univ] using h
  have h4 : ∀ y, |(fderiv ℝ κ y).det| • ∫ ζ, f ζ (κ y) = ∫ ζ, k y ζ := by
    intro y
    by_cases hy : ψ y = 0
    · simp [f, k, s, huv, hy]
    have hy' : y ∈ tsupport ψ := subset_tsupport _ hy
    simp only [f]
    rw [integral_fourierChar_smul_apply_eq_abs_det_smul (hNu y hy'), smul_smul, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    have hΦ := ContDiff.sub_eq_hadamardFactor_apply κ hκ y x
    simp only [k, s, huv, hΦ, hNΦ y hy', ContinuousLinearMap.map_smul_of_tower,
      smul_apply, smul_comm _ (𝐞 _), smul_smul]
    ring_nf
  -- The right side is the iterated integral of `k`.
  have h6 : ∀ ζ, ∫ y, k y ζ = 𝐞 ⟪ζ, x⟫ • 𝓕 (fun y ↦ (s y • A (N y ζ)) (u y)) ζ := by
    intro ζ
    rw [Real.fourier_eq, Circle.smul_def, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [k, ← Circle.smul_def, fourierChar_smul_fourierChar_smul,
      real_inner_comm, sub_eq_add_neg, inner_add_right, inner_neg_right]
  rw [h1, integral_integral_swap hf_int, h3, integral_congr_ae (ae_of_all _ h4),
    integral_integral_swap hk_int]
  exact integral_congr_ae (ae_of_all _ h6)

end ChangeOfVariables

/-! ### Removing the regularization on the amplitude side -/

section Limit

variable {m : ℝ}

omit [CompleteSpace V] [CompleteSpace W] in
/-- The derivatives of $`y \mapsto r(y) \cdot c(x, y, \xi) (u y)` are bounded by
$`B \langle\xi\rangle^m` on the input support of {lean}`c`, if the derivatives of {lean}`r` are
bounded there. -/
private theorem exists_norm_iteratedFDeriv_smul_apply_le {c : Amplitude n V W m}
    (hc : c.HasProperInputSupport) (x : CoordinateSpace n) (u : 𝓢(CoordinateSpace n, V))
    {L : Set (CoordinateSpace n)} {ι : Type*} {r : ι → CoordinateSpace n → ℝ}
    (hr : ∀ i, ContDiff ℝ ∞ (r i)) (k : ℕ) {R : ℕ → ℝ}
    (hR : ∀ j ≤ k, ∀ i, ∀ y ∈ L, ‖iteratedFDeriv ℝ j (r i) y‖ ≤ R j) :
    ∃ B, ∀ i, ∀ y ∈ L, ∀ ξ,
      ‖iteratedFDeriv ℝ k (fun y ↦ r i y • c.coefficient (x, y, ξ) (u y)) y‖ ≤
        B * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  choose D hD0 hD using fun l : ℕ ↦ hc.exists_norm_iteratedFDeriv_slice_le
    (isCompact_singleton (x := x)) l
  choose G _ hG using fun j ↦
    Amplitude.exists_norm_iteratedFDeriv_slice_apply_le (W := W) (m := m) u j hD0
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * R i * G (k - i),
    fun i₀ y hy ξ ↦ ?_⟩
  have hg := c.contDiff_coefficient_slice_apply x ξ u
  -- The derivatives of `y ↦ c(x, y, ξ) (u y)`.
  have hgj : ∀ j, ‖iteratedFDeriv ℝ j (fun y ↦ c.coefficient (x, y, ξ) (u y)) y‖ ≤
      G j * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := fun j ↦ hG j c x y ξ fun l _ ↦ hD l x rfl y ξ
  refine (norm_iteratedFDeriv_smul_le (hr i₀) hg y (n := k) (by simp)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := hR i hi' i₀ y hy
  have h2 := hgj (k - i)
  have hR0 : 0 ≤ R i := (norm_nonneg _).trans h1
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (r i₀) y‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun y ↦ c.coefficient (x, y, ξ) (u y)) y‖
      ≤ (k.choose i : ℝ) * R i * (G (k - i) * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by gcongr
    _ = (k.choose i : ℝ) * R i * G (k - i) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by ring

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Removing a uniformly bounded regularization.* Let {lean}`c` be an amplitude vanishing for input
positions outside a compact set {lean}`L`, and let $`r t (y, \xi)` be smooth in $`y`, with
derivatives bounded on {lean}`L` uniformly in $`t \ge 1` and $`\xi`, and tending to $`1` as
$`t \to \infty`. Then the quantization of $`r t \cdot c` at {lean}`x` tends to that of {lean}`c`. -/
private theorem tendsto_quantizeAmplitudeValue_smul {c : Amplitude n V W m}
    (hc : c.HasProperInputSupport) (x : CoordinateSpace n) (u : 𝓢(CoordinateSpace n, V))
    {L : Set (CoordinateSpace n)} (hL : IsCompact L)
    (hLc : ∀ y ∉ L, ∀ ξ, c.coefficient (x, y, ξ) = 0)
    {r : ℝ → CoordinateSpace n → CoordinateSpace n → ℝ}
    (hr : ∀ t ξ, ContDiff ℝ ∞ fun y ↦ r t y ξ)
    (hrc : ∀ t, Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ r t q.1 q.2)
    (hrb : ∀ k, ∃ R, ∀ t, 1 ≤ t → ∀ y ∈ L, ∀ ξ,
      ‖iteratedFDeriv ℝ k (fun y ↦ r t y ξ) y‖ ≤ R)
    (hr1 : ∀ y ξ, Tendsto (fun t ↦ r t y ξ) atTop (𝓝 1)) :
    Tendsto (fun t ↦ quantizeAmplitudeValue (fun p ↦ r t p.2.1 p.2.2 • c.coefficient p) u x)
      atTop (𝓝 (quantizeAmplitudeValue c.coefficient u x)) := by
  choose R hR using hrb
  -- The family of cutoffs, indexed by `t ≥ 1` and the frequency.
  have hρ : ∀ i : {t : ℝ // 1 ≤ t} × CoordinateSpace n, ContDiff ℝ ∞ (fun y ↦ r i.1 y i.2) :=
    fun i ↦ hr i.1 i.2
  have hρR : ∀ k, ∀ j ≤ k, ∀ i : {t : ℝ // 1 ≤ t} × CoordinateSpace n, ∀ y ∈ L,
      ‖iteratedFDeriv ℝ j (fun y ↦ r i.1 y i.2) y‖ ≤ R j :=
    fun _ j _ i y hy ↦ hR j i.1 i.1.property y hy i.2
  choose B hB using fun p ↦ exists_norm_iteratedFDeriv_smul_apply_le hc x u hρ p (hρR p)
  -- The input slices at the frequency `ξ = 2π ζ`, and their Fourier transforms.
  obtain ⟨g, hg⟩ : ∃ g : ℝ → CoordinateSpace n → CoordinateSpace n → W,
      g = fun t ζ y ↦ r t y ((2 * π) • ζ) • c.coefficient (x, y, (2 * π) • ζ) (u y) := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : CoordinateSpace n → CoordinateSpace n → W,
      g₀ = fun ζ y ↦ c.coefficient (x, y, (2 * π) • ζ) (u y) := ⟨_, rfl⟩
  have hgL : ∀ t ζ, ∀ y ∉ L, g t ζ y = 0 := fun t ζ y hy ↦ by simp [hg, hLc y hy]
  have hg₀L : ∀ ζ, ∀ y ∉ L, g₀ ζ y = 0 := fun ζ y hy ↦ by simp [hg₀, hLc y hy]
  have hgT : ∀ t ζ, tsupport (g t ζ) ⊆ L := fun t ζ ↦
    closure_minimal (Function.support_subset_iff'.2 (hgL t ζ)) hL.isClosed
  have hgs : ∀ t ζ, ContDiff ℝ ∞ (g t ζ) := fun t ζ ↦ by
    rw [hg]
    exact (hr t _).smul (c.contDiff_coefficient_slice_apply x _ u)
  -- The Fourier transforms of the slices decay like `⟨ζ⟩ ^ (-s)` with `s > n`, uniformly in
  -- `t ≥ 1`.
  obtain ⟨C, s, hs, hC⟩ := exists_norm_fourier_le_of_tsupport_subset
    (f := fun (t : {t : ℝ // 1 ≤ t}) ζ ↦ g t ζ) (fun t ζ ↦ hgs t ζ) hL.measure_lt_top.ne
    (fun t ζ ↦ hgT t ζ) fun p ↦ ⟨B p, fun t ζ y hy ↦ by
      simpa only [hg] using hB p (t, (2 * π) • ζ) y hy ((2 * π) • ζ)⟩
  -- The integrands converge pointwise.
  have hg₀c : ∀ ζ, Continuous (g₀ ζ) := by
    intro ζ
    have hcs : Continuous fun y ↦ c.coefficient (x, y, (2 * π) • ζ) :=
      c.contDiff_coefficient.continuous.comp (by fun_prop)
    rw [hg₀]
    exact hcs.clm_apply u.continuous
  have hlim : ∀ ζ, Tendsto (fun t ↦ 𝐞 ⟪ζ, x⟫ • 𝓕 (g t ζ) ζ) atTop
      (𝓝 (𝐞 ⟪ζ, x⟫ • 𝓕 (g₀ ζ) ζ)) := by
    intro ζ
    refine tendsto_const_nhds.smul ?_
    simp only [Real.fourier_eq]
    have hg₀i : Integrable (g₀ ζ) :=
      (hg₀c ζ).integrable_of_hasCompactSupport (HasCompactSupport.intro hL (hg₀L ζ))
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ R 0 * ‖g₀ ζ y‖) ?_ ?_
      (hg₀i.norm.const_mul _) ?_
    · exact .of_forall fun t ↦ ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).smul
          ((hgs t ζ).continuous)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with t ht
      refine .of_forall fun y ↦ ?_
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      by_cases hy : y ∈ L
      · have h0 := hR 0 t ht y hy ((2 * π) • ζ)
        rw [norm_iteratedFDeriv_zero] at h0
        rw [hg, hg₀]
        simp only [norm_smul]
        exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      · simp [hgL t ζ y hy, hg₀L ζ y hy]
    · refine .of_forall fun y ↦ ?_
      have := (hr1 y ((2 * π) • ζ)).smul_const (c.coefficient (x, y, (2 * π) • ζ) (u y))
      rw [one_smul] at this
      rw [hg, hg₀]
      exact tendsto_const_nhds.smul this
  have key : ∀ t, quantizeAmplitudeValue (fun p ↦ r t p.2.1 p.2.2 • c.coefficient p) u x =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (g t ζ) ζ := fun t ↦ by
    rw [quantizeAmplitudeValue_def, hg]
    simp only [smul_apply]
  have key₀ : quantizeAmplitudeValue c.coefficient u x = ∫ ζ, 𝐞 ⟪ζ, x⟫ • 𝓕 (g₀ ζ) ζ := by
    rw [quantizeAmplitudeValue_def, hg₀]
  simp only [key, key₀]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((integrable_rpow_neg_one_add_norm_sq hs).const_mul C) (.of_forall hlim)
  · refine .of_forall fun t ↦ ?_
    have hgc : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ g t q.2 q.1 := by
      have h1 : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
          r t q.1 ((2 * π) • q.2) :=
        (hrc t).comp (continuous_fst.prodMk (continuous_snd.const_smul (2 * π)))
      have h2 : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
          c.coefficient (x, q.1, (2 * π) • q.2) :=
        c.contDiff_coefficient.continuous.comp
          (continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.const_smul (2 * π))))
      rw [hg]
      exact h1.smul (h2.clm_apply (u.continuous.comp continuous_fst))
    -- The Fourier transforms of the slices are the diagonal of a jointly continuous integral.
    have hcont : Continuous fun ζ ↦ 𝓕 (g t ζ) ζ := by
      simp only [Real.fourier_eq, Circle.smul_def]
      exact (continuous_integral_fourierChar_smul (K := L) (g := fun q ↦ g t q.2 q.1) hgc hL
        fun y hy ζ ↦ hgL t ζ y hy).comp (continuous_id.prodMk continuous_id)
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      hcont).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun ζ ↦ ?_
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    exact hC ⟨t, ht⟩ ζ

end Limit

/-! ### The symbol side and the regularizing cutoffs -/

section Main

variable {m : ℝ}

/-- The regularizing cutoffs $`\rho(t^{-1} w)` tend to {lean}`ρ 0 = 1` as $`t \to \infty`. -/
private theorem tendsto_cutoff_inv_smul {ρ : CoordinateSpace n → ℝ} (hρ : Continuous ρ)
    (hρ0 : ρ 0 = 1) (w : CoordinateSpace n) :
    Tendsto (fun t : ℝ ↦ ρ (t⁻¹ • w)) atTop (𝓝 1) := by
  rw [← hρ0]
  refine hρ.continuousAt.tendsto.comp ?_
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Removing the regularization on the symbol side.* For a compactly supported continuous {lean}`ρ`
with {lean}`ρ 0 = 1`, the quantizations of the regularized coefficients $`\rho(\xi / t) a(z, \xi)`
tend to the quantization of {lean}`a` as $`t \to \infty`. -/
private theorem tendsto_integral_cutoff_smul_quantizeSchwartzValue' (a : Symbol n V W m)
    (z : CoordinateSpace n) (v : 𝓢(CoordinateSpace n, V)) {ρ : CoordinateSpace n → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hρ0 : ρ 0 = 1) :
    Tendsto (fun t : ℝ ↦ ∫ ζ, 𝐞 ⟪ζ, z⟫ •
        (ρ (t⁻¹ • (2 * π) • ζ) • a.coefficient (z, (2 * π) • ζ)) (𝓕 v ζ))
      atTop (𝓝 (quantizeSchwartzValue a.coefficient v z)) := by
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice z
  obtain ⟨Rρ, hRρ⟩ := hρ.bounded_above_of_compact_support hρc
  have hint := integrable_quantizeSchwartzValue_integrand
    (a.continuous_coefficient_slice z).aestronglyMeasurable hC (𝓕 v)
  rw [quantizeSchwartzValue_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun ζ ↦ Rρ *
    ‖𝐞 ⟪ζ, z⟫ • a.coefficient (z, (2 * π) • ζ) (𝓕 v ζ)‖) ?_ ?_ (hint.norm.const_mul _) ?_
  · refine .of_forall fun t ↦ Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      (((hρ.comp ((continuous_const_smul _).comp (continuous_const_smul _))).smul
        ((a.continuous_coefficient_slice z).comp (continuous_const_smul _))).clm_apply
        (𝓕 v).continuous)
  · refine .of_forall fun t ↦ .of_forall fun ζ ↦ ?_
    simp only [Circle.smul_def, norm_smul, smul_apply, Circle.norm_coe, one_mul]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm ▸ (hRρ _)) (norm_nonneg _)
  · refine .of_forall fun ζ ↦ ?_
    have h2 := (tendsto_cutoff_inv_smul hρ hρ0 ((2 * π) • ζ)).smul_const
      (a.coefficient (z, (2 * π) • ζ))
    rw [one_smul] at h2
    exact tendsto_const_nhds.smul
      (((ContinuousLinearMap.apply ℂ W (𝓕 v ζ)).continuous.tendsto _).comp h2)

/-- *Uniform bounds for the regularizing cutoffs.* If {lean}`ρ` vanishes outside the unit ball and
$`M(x, y)` is invertible for $`y` in a compact set {lean}`L`, the position derivatives of
$`y \mapsto \rho(t^{-1} M(x, y) \xi)` are bounded on {lean}`L` uniformly in $`t` and $`\xi`. -/
private theorem exists_norm_iteratedFDeriv_cutoff_le
    {M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {ρ : CoordinateSpace n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρs : ∀ η, 1 ≤ ‖η‖ → ρ η = 0) (x : CoordinateSpace n) {L : Set (CoordinateSpace n)}
    (hL : IsCompact L) (hLM : ∀ y ∈ L, IsUnit (M (x, y))) (k : ℕ) :
    ∃ R, ∀ t : ℝ, ∀ y ∈ L, ∀ ξ,
      ‖iteratedFDeriv ℝ k (fun y ↦ ρ (t⁻¹ • M (x, y) ξ)) y‖ ≤ R := by
  -- The cutoffs are slices `y ↦ h((x, ζ), y)` of `h((x, ζ), y) = ρ(M(x, y) ζ)`.
  set h : (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n → ℝ :=
    fun q ↦ ρ (M (q.1.1, q.2) q.1.2)
  have hh : ContDiff ℝ ∞ h := hρ.comp ((hM.comp (by fun_prop)).clm_apply (by fun_prop))
  have hMx : Continuous fun y ↦ M (x, y) := hM.continuous.comp (by fun_prop)
  set Q := (fun q : CoordinateSpace n × CoordinateSpace n ↦
    ((x, Ring.inverse (M (x, q.1)) q.2), q.1)) '' (L ×ˢ Metric.closedBall 0 1)
  have hQ : IsCompact Q := (hL.prod (isCompact_closedBall 0 1)).image_of_continuousOn
    fun q hq ↦ ((continuousAt_const.prodMk
      (((hMx.comp continuous_fst).continuousAt.ringInverse (hLM q.1 hq.1)).clm_apply
        continuous_snd.continuousAt)).prodMk continuous_fst.continuousAt).continuousWithinAt
  obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn
    (hh.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨max R 0, fun t y hy ξ ↦ ?_⟩
  set ζ := t⁻¹ • ξ
  have e : (fun y ↦ ρ (t⁻¹ • M (x, y) ξ)) = fun y ↦ h ((x, ζ), y) := by
    funext y
    simp [h, ζ, map_smul]
  rw [e]
  by_cases hζ : ‖M (x, y) ζ‖ ≤ 1
  · refine (ContDiffAt.norm_iteratedFDeriv_prod_right_le (p := (x, ζ)) (x := y) hh.contDiffAt k
      (by simp)).trans ((hR _ ?_).trans (le_max_left _ _))
    exact ⟨(y, M (x, y) ζ), ⟨hy, by simpa using hζ⟩,
      by simp [ContinuousLinearMap.ringInverse_apply_apply (hLM y hy)]⟩
  · -- Near `y` the argument of `ρ` stays outside the unit ball, so the slice vanishes there.
    have hev : (fun y ↦ h ((x, ζ), y)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      have hopen : IsOpen {y' | 1 < ‖M (x, y') ζ‖} :=
        isOpen_lt continuous_const ((hMx.clm_apply continuous_const).norm)
      filter_upwards [hopen.mem_nhds (not_le.1 hζ)] with y' hy'
      exact hρs _ hy'.le
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']
      simp

omit [CompleteSpace V] [CompleteSpace W] in
/-- *The Kuranishi amplitude* of a coefficient $`f(z, \eta)` under the change of coordinates
$`z = \kappa x`, cut off by {lean}`ψ`: the function

$`(x, y, \xi) \mapsto \psi(y) |\det D\kappa(y)| |\det N(x, y)| f(\kappa x, N(x, y) \xi)`,

where $`N(x, y) = (\Phi(x, y)^{-1})^*` is the inverse adjoint of the averaged derivative
$`\Phi(x, y) = \operatorname{hadamardFactor}(\kappa, y, x)` of {lean}`κ` on the segment from $`y` to
$`x` ({name}`Ring.inverse` gives $`0` where $`\Phi(x, y)` is not invertible). It depends only on
{lean}`κ`, {lean}`ψ` and {lean}`f`. The amplitude of a change of coordinates built by Kuranishi's
trick agrees with it near every point $`(x, x, \xi)` of the diagonal
({forward}`TauCeti.exists_forall_quantizeSchwartzValue_comp_eq_compAmplitude`), so the terms of the
expansion of the transformed symbol are computed from it alone. -/
def kuranishiCoefficient (κ : CoordinateSpace n → CoordinateSpace n) (ψ : CoordinateSpace n → ℝ)
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  (ψ p.2.1 * (|(fderiv ℝ κ p.2.1).det| *
      |(ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ p.2.1 p.1))).det|)) •
    f (κ p.1, ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ p.2.1 p.1)) p.2.2)

omit [CompleteSpace V] [CompleteSpace W] in
@[simp]
theorem kuranishiCoefficient_apply (κ : CoordinateSpace n → CoordinateSpace n)
    (ψ : CoordinateSpace n → ℝ) (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (x y ξ : CoordinateSpace n) :
    kuranishiCoefficient κ ψ f (x, y, ξ) =
      (ψ y * (|(fderiv ℝ κ y).det| *
          |(ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ y x))).det|)) •
        f (κ x, ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ y x)) ξ) :=
  (rfl)

omit [CompleteSpace V] [CompleteSpace W] in
/-- If {lean}`κ₁` and {lean}`κ₂` agree near {lean}`x`, their Kuranishi amplitudes agree near
$`(x, x, \xi)`: the amplitude at $`(x', y, \xi')` only involves $`\kappa` near $`x'` and $`y` and on
the segment between them. -/
theorem _root_.Filter.EventuallyEq.kuranishiCoefficient
    {κ₁ κ₂ : CoordinateSpace n → CoordinateSpace n} {x : CoordinateSpace n} (h : κ₁ =ᶠ[𝓝 x] κ₂)
    (ψ : CoordinateSpace n → ℝ) (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (ξ : CoordinateSpace n) :
    kuranishiCoefficient κ₁ ψ f =ᶠ[𝓝 (x, x, ξ)] kuranishiCoefficient κ₂ ψ f := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hd : ∀ y ∈ Metric.ball x r, fderiv ℝ κ₁ y = fderiv ℝ κ₂ y := fun y hy ↦
    EventuallyEq.fderiv_eq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hB)
  have hΦ : ∀ x' ∈ Metric.ball x r, ∀ y ∈ Metric.ball x r,
      hadamardFactor κ₁ y x' = hadamardFactor κ₂ y x' := fun x' hx' y hy ↦ by
    simp only [hadamardFactor_eq_integral_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦
      hd _ ((convex_ball x r).add_smul_sub_mem hy hx' ht)
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds x hr)
    (prod_mem_nhds (Metric.ball_mem_nhds x hr) univ_mem)] with ⟨x', y, η⟩ ⟨hx', hy, _⟩
  simp only [kuranishiCoefficient_apply, hd y hy, hΦ x' hx' y hy, hB x' hx']

omit [CompleteSpace V] [CompleteSpace W] in
/-- For a smooth map {lean}`κ` all of whose Hadamard factors are invertible (in particular all of
whose derivatives $`D\kappa(y) = \Phi(y, y)` are), the Kuranishi amplitude of a smooth coefficient
is smooth.
-/
theorem contDiff_kuranishiCoefficient {κ : CoordinateSpace n → CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ κ) (hκΦ : ∀ x y, IsUnit (hadamardFactor κ y x)) {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (kuranishiCoefficient κ ψ f) := by
  -- The frequency map `N(x, y) = (Φ(x, y)⁻¹)*` is smooth, hence so is the weight.
  have hN : ContDiff ℝ ∞ fun w : CoordinateSpace n × CoordinateSpace n ↦
      ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ w.2 w.1)) :=
    contDiff_iff_contDiffAt.2 fun w ↦ (((ContDiff.contDiff_hadamardFactor_uncurry κ hκ).comp
      (contDiff_snd.prodMk contDiff_fst)).contDiffAt.inverse (hκΦ _ _)).adjoint
  have hw := ((hψ.comp contDiff_snd).mul_abs_det
    ((hκ.fderiv_right (m := ∞) (by simp)).comp contDiff_snd) fun w _ ↦
      by simpa using hκΦ w.2 w.2).mul_abs_det hN fun w _ ↦
    ContinuousLinearMap.isUnit_adjoint_iff.2 (hκΦ _ _).ringInverse
  have hp : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n ↦
      (p.1, p.2.1) := by fun_prop
  convert (hw.comp hp).smul (hf.comp ((hκ.comp contDiff_fst).prodMk
    ((hN.comp hp).clm_apply (contDiff_snd.comp contDiff_snd)))) using 1
  exact funext fun ⟨x', y, η⟩ ↦ by simp [mul_assoc]

omit [CompleteSpace V] [CompleteSpace W] in
/-- *The amplitude of a change of coordinates near the diagonal.* Let {lean}`a` vanish at positions
outside a closed set {lean}`K`, let $`\varphi = 1` near $`\kappa^{-1} K`, and let
$`M = (\Phi^{-1})^*` on $`\operatorname{supp}(\varphi) \times L` for a neighbourhood {lean}`L` of
the support of {lean}`ψ`, where $`\Phi(x, y) = \operatorname{hadamardFactor}(\kappa, y, x)`. Then
the amplitude $`g(x, y) \cdot a(\kappa x, M(x, y) \xi)` with weight
$`g(x, y) = \varphi(x) \psi(y) |\det D\kappa(y)| |\det M(x, y)|` is the Kuranishi amplitude
{name}`TauCeti.kuranishiCoefficient` of κ, ψ and a near every point $`(x, x, \xi)` of the diagonal:
near positions {lean}`x` with {lean}`κ x ∉ K` or $`x \notin \operatorname{supp}(\psi)` both vanish,
and elsewhere $`\varphi = 1` and $`M = (\Phi^{-1})^*` nearby. -/
private theorem coefficient_compAmplitude_eventuallyEq_kuranishiCoefficient {m : ℝ}
    (a : Symbol n V W m) {K : Set (CoordinateSpace n)} (hK : IsClosed K)
    (haK : ∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0) {κ : CoordinateSpace n → CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ κ) {φ ψ : CoordinateSpace n → ℝ} (hφ1 : κ ⁻¹' K ⊆ interior (φ ⁻¹' {1}))
    {L : Set (CoordinateSpace n)} (hψL : tsupport ψ ⊆ interior L)
    {M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) (hML : ∀ w ∈ tsupport φ ×ˢ L,
      M w = ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ w.2 w.1)))
    {g : CoordinateSpace n × CoordinateSpace n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w))
    (hgdef : g = fun w ↦ (φ w.1 * ψ w.2) * (|(fderiv ℝ κ w.2).det| * |(M w).det|))
    (x ξ : CoordinateSpace n) :
    (a.compAmplitude hκ hM hg hgc hgM).coefficient =ᶠ[𝓝 (x, x, ξ)]
      kuranishiCoefficient κ ψ a.coefficient := by
  have hfst : Tendsto (fun p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n ↦ p.1)
      (𝓝 (x, x, ξ)) (𝓝 x) := continuous_fst.tendsto _
  have hsnd : Tendsto (fun p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n ↦ p.2.1)
      (𝓝 (x, x, ξ)) (𝓝 x) := (continuous_fst.comp continuous_snd).tendsto _
  by_cases hx : κ x ∈ K
  swap
  · filter_upwards [hfst.eventually ((hK.isOpen_compl.preimage hκ.continuous).mem_nhds hx)] with
      ⟨x', y, η⟩ hp
    simp only [Symbol.coefficient_compAmplitude, kuranishiCoefficient_apply, haK _ hp, smul_zero]
  by_cases hxψ : x ∈ tsupport ψ
  · filter_upwards [hfst.eventually (isOpen_interior.mem_nhds (hφ1 hx)),
      hsnd.eventually (isOpen_interior.mem_nhds (hψL hxψ))] with ⟨x', y, η⟩ hp1 hp2
    have h1 : φ x' = 1 := interior_subset hp1
    have hpL : (x', y) ∈ tsupport φ ×ˢ L :=
      ⟨subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero),
        interior_subset hp2⟩
    rw [Symbol.coefficient_compAmplitude, kuranishiCoefficient_apply, hgdef]
    dsimp only
    rw [h1, one_mul, hML _ hpL]
  · filter_upwards [hsnd.eventually (notMem_tsupport_iff_eventuallyEq.1 hxψ)] with ⟨x', y, η⟩ hp
    rw [Symbol.coefficient_compAmplitude, kuranishiCoefficient_apply, hgdef]
    simp [show ψ y = 0 from hp]

/-- On the diagonal, the weight $`g(x, x) = \psi(x)` and the frequency map
$`M(x, x) = (D\kappa(x)^*)^{-1}` of a change of coordinates turn
$`g(x, x) \cdot f(\kappa x, M(x, x) \xi)` into
$`\psi(x) \cdot f(\kappa x, (D\kappa(x)^*)^{-1} \xi)`, for any function {lean}`f` vanishing at
positions outside {lean}`K`.
-/
private theorem smul_apply_eq_of_diagonal_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : CoordinateSpace n × CoordinateSpace n → F) {K : Set (CoordinateSpace n)}
    (hf : ∀ z ∉ K, ∀ η, f (z, η) = 0) {κ : CoordinateSpace n → CoordinateSpace n}
    {ψ : CoordinateSpace n → ℝ}
    {M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    {g : CoordinateSpace n × CoordinateSpace n → ℝ} (hg₁ : ∀ x, κ x ∈ K → g (x, x) = ψ x)
    (hM₁ : ∀ x, κ x ∈ K → x ∈ tsupport ψ →
      M (x, x) = ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)))
    (x ξ : CoordinateSpace n) :
    g (x, x) • f (κ x, M (x, x) ξ) =
      ψ x • f (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ) := by
  by_cases hx : κ x ∈ K
  · by_cases hψx : ψ x = 0
    · simp [hg₁ x hx, hψx]
    · rw [hg₁ x hx, hM₁ x hx (subset_tsupport _ hψx)]
  · simp [hf _ hx]

omit [CompleteSpace W] in
/-- *The change of variables for a regularized symbol.* In the setting of Kuranishi's trick at the
output position {lean}`x`, with $`\kappa x \in K`, let {lean}`ρ` be continuous and vanish outside
the unit ball. For $`t > 0` the regularized symbol $`\rho(t^{-1} \eta) a(\kappa x, \eta)` has
compact support in $`\eta`, so all integrals converge absolutely, and the substitution
$`\eta = M(x, y) \xi` turns its quantization at {lean}`κ x` into the quantization at {lean}`x` of
the regularized amplitude $`\rho(t^{-1} M(x, y) \xi) c(x, y, \xi)`. -/
private theorem quantizeAmplitudeValue_cutoff_smul_eq_integral (a : Symbol n V W m)
    (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    {c : Amplitude n V W m} {x : CoordinateSpace n} (hM : Continuous fun y ↦ M (x, y))
    (hcx : ∀ y ξ, c.coefficient (x, y, ξ) =
      (ψ y * (|(fderiv ℝ κ y).det| * |(M (x, y)).det|)) • a.coefficient (κ x, M (x, y) ξ))
    (hΦ : ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x) ∧
      M (x, y) = ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ y x)))
    {ρ : CoordinateSpace n → ℝ} (hρ : Continuous ρ) (hρs : ∀ η, 1 ≤ ‖η‖ → ρ η = 0) {t : ℝ}
    (ht : 0 < t) {u v : 𝓢(CoordinateSpace n, V)} (huv : ∀ y, v (κ y) = ψ y • u y) :
    quantizeAmplitudeValue (fun p ↦ ρ (t⁻¹ • M (x, p.2.1) p.2.2) • c.coefficient p) u x =
      ∫ ζ, 𝐞 ⟪ζ, κ x⟫ • (ρ (t⁻¹ • (2 * π) • ζ) • a.coefficient (κ x, (2 * π) • ζ)) (𝓕 v ζ) := by
  have hA : Continuous fun ζ : CoordinateSpace n ↦
      ρ (t⁻¹ • (2 * π) • ζ) • a.coefficient (κ x, (2 * π) • ζ) :=
    (hρ.comp ((continuous_const_smul _).comp (continuous_const_smul _))).smul
      ((a.continuous_coefficient_slice _).comp (continuous_const_smul _))
  have hAc : HasCompactSupport fun ζ : CoordinateSpace n ↦
      ρ (t⁻¹ • (2 * π) • ζ) • a.coefficient (κ x, (2 * π) • ζ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : CoordinateSpace n) (t / (2 * π)))
      fun ζ hζ ↦ ?_
    rw [hρs _ ?_, zero_smul]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hζ
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
      Real.norm_of_nonneg (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hζ
    calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
      _ ≤ t⁻¹ * (2 * π * ‖ζ‖) := by gcongr; linarith
  rw [integral_fourierChar_smul_apply_fourier_comp_eq (hκ.of_le (by simp)) x hA hAc hψ hψc
    hM (fun y hy ζ h ↦ by
      rw [(hΦ y hy).2, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.ringInverse_apply_apply (hΦ y hy).1]) huv,
    quantizeAmplitudeValue_def]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  congr 1
  refine congrArg (fun f : CoordinateSpace n → W ↦ 𝓕 f ζ) (funext fun y ↦ ?_)
  simp only [hcx, map_smul, smul_apply, smul_smul]
  congr 1
  ring

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Kuranishi's trick at one output position.* Let {lean}`κ` be a smooth homeomorphism of
$`\mathbb{R}^n`, {lean}`a` a symbol vanishing at positions outside {lean}`K`, {lean}`ψ` a smooth
compactly supported cutoff and $`M(x, y)` a smooth family of linear maps. Let {lean}`c` be an
amplitude with proper input support which, at the output position {lean}`x`, is
$`c(x, y, \xi) = \psi(y) |\det D\kappa(y)| |\det M(x, y)| a(\kappa x, M(x, y) \xi)` with
$`M(x, y) = (\Phi(x, y)^{-1})^*` for the averaged derivative
$`\Phi(x, y) = \operatorname{hadamardFactor}(\kappa, y, x)`, invertible for $`y` in the support of
{lean}`ψ`; when {lean}`κ x ∉ K` it suffices that {lean}`c` vanish at {lean}`x`. Then, whenever
$`v \circ \kappa = \psi \cdot u`, $`\operatorname{Op}(a) v (\kappa x) = \operatorname{Op}(b) u (x)`
for the left symbol $`b` of {lean}`c`. -/
private theorem quantizeSchwartzValue_comp_eq_leftSymbol (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (haK : ∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0)
    (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {c : Amplitude n V W m} (hc : c.HasProperInputSupport)
    {x : CoordinateSpace n} (hc0 : κ x ∉ K → ∀ y ξ, c.coefficient (x, y, ξ) = 0)
    (hcx : κ x ∈ K → ∀ y ξ, c.coefficient (x, y, ξ) =
      (ψ y * (|(fderiv ℝ κ y).det| * |(M (x, y)).det|)) • a.coefficient (κ x, M (x, y) ξ))
    (hΦ : κ x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x) ∧
      M (x, y) = ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor κ y x)))
    (u v : 𝓢(CoordinateSpace n, V)) (huv : ∀ y, v (κ y) = ψ y • u y) :
    quantizeSchwartzValue a.coefficient v (κ x) =
      quantizeSchwartzValue (c.leftSymbol hc).coefficient u x := by
  -- Both sides are `0` when `V` is incomplete, where `𝓕 u = 𝓕 v = 0`, or when `W` is.
  by_cases hV : CompleteSpace V
  swap
  · simp [quantizeSchwartzValue_def, SchwartzMap.fourier_eq_zero_of_not_completeSpace hV]
  by_cases hW : CompleteSpace W
  swap
  · simp only [quantizeSchwartzValue_def, integral_of_not_completeSpace hW]
  rw [Amplitude.quantizeSchwartzValue_leftSymbol hc]
  by_cases hx : κ x ∈ K
  swap
  · -- Both sides vanish, since `a(κ x, ·) = 0`.
    simp [quantizeSchwartzValue_def, quantizeAmplitudeValue_def, hc0 hx, haK _ hx,
      Real.fourier_eq]
  -- A cutoff `ρ` with `ρ 0 = 1`, vanishing outside the unit ball, regularizes the symbol.
  obtain ⟨ρ, hρ, -, hρ1, hρc, hρU⟩ := IsCompact.exists_contDiff_cutoff
    (isCompact_singleton (x := (0 : CoordinateSpace n))) Metric.isOpen_ball
    (by simp : {(0 : CoordinateSpace n)} ⊆ Metric.ball 0 1)
  have hρ0 : ρ 0 = 1 := interior_subset (hρ1 rfl)
  have hρs : ∀ η, 1 ≤ ‖η‖ → ρ η = 0 := fun η hη ↦ image_eq_zero_of_notMem_tsupport
    fun h ↦ (not_lt.2 hη) (by simpa using hρU h)
  have hMu : ∀ y ∈ tsupport ψ, IsUnit (M (x, y)) := fun y hy ↦ (hΦ hx y hy).2 ▸
    ContinuousLinearMap.isUnit_adjoint_iff.2 (hΦ hx y hy).1.ringInverse
  -- The amplitude side: the regularized amplitudes `ρ(t⁻¹ M(x, y) ξ) c(x, y, ξ)`.
  have hRHS := tendsto_quantizeAmplitudeValue_smul hc x u hψc
    (fun y hy ξ ↦ by
      have : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hcx hx, this])
    (r := fun t y ξ ↦ ρ (t⁻¹ • M (x, y) ξ))
    (fun t ξ ↦ hρ.comp ((((hM.comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const).const_smul t⁻¹)))
    (fun t ↦ hρ.continuous.comp ((((hM.continuous.comp (continuous_const.prodMk
      continuous_fst)).clm_apply continuous_snd).const_smul t⁻¹)))
    (fun k ↦ (exists_norm_iteratedFDeriv_cutoff_le hM hρ hρs x hψc hMu k).imp
      fun _ hR t _ ↦ hR t)
    (fun y ξ ↦ tendsto_cutoff_inv_smul hρ.continuous hρ0 (M (x, y) ξ))
  -- The symbol side: the regularized symbols `ρ(t⁻¹ η) a(z, η)`.
  have hLHS := tendsto_integral_cutoff_smul_quantizeSchwartzValue' a (κ x) v hρ.continuous
    hρc hρ0
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  -- For fixed `t` all integrals converge absolutely, and the change of variables applies.
  exact quantizeAmplitudeValue_cutoff_smul_eq_integral a κ hκ hψ.continuous hψc
    (hM.continuous.comp (continuous_const.prodMk continuous_id)) (hcx hx) (hΦ hx) hρ.continuous
    hρs ht huv

/-- *The data of Kuranishi's trick for a family.* Let $`\kappa_p` be homeomorphisms of
$`\mathbb{R}^n`, smooth in $`(x, p)` jointly with inverses continuous in $`(z, p)`, and let
{lean}`C`, {lean}`K` and $`\operatorname{supp}(\psi)` be compact. Suppose that for $`p \in C`,
$`D\kappa_p` is invertible on $`\operatorname{supp}(\psi)`, and the averaged derivative
$`\Phi(x, y, p) = \operatorname{hadamardFactor}(\kappa(p), y, x)` is invertible whenever
$`\kappa_p x \in K` and $`y \in \operatorname{supp}(\psi)`. Then there are a smooth compactly
supported cutoff $`\varphi(x, p)` equal to one near the pairs with $`p \in C` and
$`\kappa_p x \in K`, a compact neighbourhood $`L` of $`\operatorname{supp}(\psi)`, and a smooth
family $`M(x, y, p)` of linear maps, such that for $`(x, p) \in \operatorname{supp}(\varphi)` and
$`y \in L`, $`\Phi(x, y, p)` and $`D\kappa_p(y)` are invertible and
$`M(x, y, p) = (\Phi(x, y, p)^{-1})^*`. -/
private theorem exists_cutoff_eq_adjoint_ringInverse_hadamardFactor_family {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) {C : Set P} (hC : IsCompact C)
    (κ : P → CoordinateSpace n ≃ₜ CoordinateSpace n)
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ κ q.2 q.1)
    (hκs : Continuous fun q : CoordinateSpace n × P ↦ (κ q.2).symm q.1)
    {ψ : CoordinateSpace n → ℝ} (hψc : HasCompactSupport ψ)
    (hκ' : ∀ p ∈ C, ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ (κ p) y))
    (hΦ : ∀ p ∈ C, ∀ x, κ p x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor (κ p) y x)) :
    ∃ (φ : CoordinateSpace n × P → ℝ) (L : Set (CoordinateSpace n))
      (M : (CoordinateSpace n × CoordinateSpace n) × P →
        CoordinateSpace n →L[ℝ] CoordinateSpace n),
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ p ∈ C, ∀ x, κ p x ∈ K → (x, p) ∈ interior (φ ⁻¹' {1})) ∧
      tsupport ψ ⊆ interior L ∧ ContDiff ℝ ∞ M ∧
      ∀ p x y, (x, p) ∈ tsupport φ → y ∈ L → IsUnit (hadamardFactor (κ p) y x) ∧
        IsUnit (fderiv ℝ (κ p) y) ∧
        M ((x, y), p) = ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor (κ p) y x)) := by
  have hΦs : ContDiff ℝ ∞ fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦
      hadamardFactor (κ w.2) w.1.2 w.1.1 :=
    (ContDiff.contDiff_hadamardFactor_param (f := fun p ↦ κ p) (hκ.comp (by fun_prop :
      ContDiff ℝ ∞ fun q : P × CoordinateSpace n ↦ (q.2, q.1)))).comp
      (by fun_prop : ContDiff ℝ ∞ fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦
        (w.2, w.1.2, w.1.1))
  -- The compact set `S` of the pairs `(x, p)` with `p ∈ C` and `κ_p x ∈ K`.
  set S : Set (CoordinateSpace n × P) :=
    (fun q : CoordinateSpace n × P ↦ ((κ q.2).symm q.1, q.2)) '' (K ×ˢ C)
  have hS : IsCompact S := (hK.prod hC).image (hκs.prodMk continuous_snd)
  have hSC : ∀ q ∈ S, q.2 ∈ C ∧ κ q.2 q.1 ∈ K := by
    rintro _ ⟨⟨z, p⟩, ⟨hz, hp⟩, rfl⟩
    simpa using ⟨hp, hz⟩
  -- Neighbourhoods `U` of `S` and `U'` of `supp ψ` on which `Φ` and `Dκ` are invertible.
  have he : Continuous fun s : (CoordinateSpace n × P) × CoordinateSpace n ↦
      ((s.1.1, s.2), s.1.2) := by fun_prop
  have hO : IsOpen {s : (CoordinateSpace n × P) × CoordinateSpace n |
      IsUnit (hadamardFactor (κ s.1.2) s.2 s.1.1) ∧ IsUnit (hadamardFactor (κ s.1.2) s.2 s.2)} :=
    (Units.isOpen.preimage (hΦs.continuous.comp he)).inter
      (Units.isOpen.preimage (hΦs.continuous.comp (by fun_prop : Continuous
        fun s : (CoordinateSpace n × P) × CoordinateSpace n ↦ ((s.2, s.2), s.1.2))))
  obtain ⟨U, U', hU, hU', hSU, hψU', hUU'⟩ := generalized_tube_lemma hS hψc hO
    fun s hs ↦ ⟨hΦ _ (hSC s.1 hs.1).1 _ (hSC s.1 hs.1).2 _ hs.2,
      (hadamardFactor_self (κ s.1.2) s.2).symm ▸ hκ' _ (hSC s.1 hs.1).1 _ hs.2⟩
  obtain ⟨φ, hφ, -, hφ1, hφc, hφU⟩ := hS.exists_contDiff_cutoff hU hSU
  obtain ⟨L, hL, hψL, hLU'⟩ := exists_compact_between hψc hU' hψU'
  have hUΦ (p : P) (x y : CoordinateSpace n) (hx : (x, p) ∈ tsupport φ) (hy : y ∈ L) :=
    hUU' (a := ((x, p), y)) ⟨hφU hx, hLU' hy⟩
  -- The frequency map `M = (Φ⁻¹)*` on the compact set where `(x, p) ∈ supp φ` and `y ∈ L`.
  obtain ⟨M, hM, -, -, -, hMS⟩ := ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (n := ⊤)
    (f := fun w ↦ ContinuousLinearMap.adjoint (Ring.inverse (hadamardFactor (κ w.2) w.1.2 w.1.1)))
    (fun w hw ↦ (hΦs.contDiffAt.inverse hw).adjoint.contDiffWithinAt)
    ((hφc.prod hL).image he) (Units.isOpen.preimage hΦs.continuous)
    (by rintro _ ⟨s, hs, rfl⟩; exact (hUΦ _ _ _ hs.1 hs.2).1)
  exact ⟨φ, L, M, hφ, hφc, fun p hp x hx ↦ hφ1 ⟨(κ p x, p), ⟨hx, hp⟩, by simp⟩, hψL, hM,
    fun p x y hx hy ↦ ⟨(hUΦ p x y hx hy).1, hadamardFactor_self (κ p) y ▸ (hUΦ p x y hx hy).2,
      (hMS _ ⟨((x, p), y), ⟨hx, hy⟩, rfl⟩).eq_of_nhds⟩⟩

/-- *The weight of Kuranishi's trick for a family.* The weight
$`g(x, y, p) = \varphi(x, p) \psi(y) |\det D\kappa_p(y)| |\det M(x, y, p)|` is smooth with compact
support, and $`M(x, y, p)` is invertible on its support, if {lean}`φ`, {lean}`ψ`, {lean}`κ` and
{lean}`M` are smooth, {lean}`φ` and {lean}`ψ` have compact supports, and $`D\kappa_p(y)` and
$`M(x, y, p)` are invertible for $`(x, p) \in \operatorname{supp}(\varphi)` and
$`y \in \operatorname{supp}(\psi)`. -/
private theorem contDiff_hasCompactSupport_weight_family {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {κ : P → CoordinateSpace n → CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ κ q.2 q.1) {φ : CoordinateSpace n × P → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {ψ : CoordinateSpace n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) (hu : ∀ p x y, (x, p) ∈ tsupport φ → y ∈ tsupport ψ →
      IsUnit (fderiv ℝ (κ p) y) ∧ IsUnit (M ((x, y), p)))
    {g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}
    (hgdef : g = fun w ↦ (φ (w.1.1, w.2) * ψ w.1.2) *
      (|(fderiv ℝ (κ w.2) w.1.2).det| * |(M w).det|)) :
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ w ∈ tsupport g, IsUnit (M w) := by
  have hD : ContDiff ℝ ∞ fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦
      fderiv ℝ (κ w.2) w.1.2 :=
    ContDiff.fderiv (f := fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦ κ w.2)
      (hκ.comp (by fun_prop : ContDiff ℝ ∞ fun r : ((CoordinateSpace n × CoordinateSpace n) × P) ×
        CoordinateSpace n ↦ (r.2, r.1.2)))
      (by fun_prop : ContDiff ℝ ∞ fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦ w.1.2)
      (by simp)
  -- The weight is supported where `(x, p) ∈ supp φ` and `y ∈ supp ψ`, a compact set `T`.
  set T : Set ((CoordinateSpace n × CoordinateSpace n) × P) :=
    {w | (w.1.1, w.2) ∈ tsupport φ ∧ w.1.2 ∈ tsupport ψ}
  have hTcl : IsClosed T := ((isClosed_tsupport _).preimage (by fun_prop)).inter
    ((isClosed_tsupport _).preimage (by fun_prop))
  have he : Continuous fun s : (CoordinateSpace n × P) × CoordinateSpace n ↦
      ((s.1.1, s.2), s.1.2) := by fun_prop
  have hT : IsCompact T := ((hφc.prod hψc).image he).of_isClosed_subset hTcl
    fun w hw ↦ ⟨((w.1.1, w.2), w.1.2), hw, rfl⟩
  have hφψ : tsupport (fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦
      φ (w.1.1, w.2) * ψ w.1.2) ⊆ T :=
    closure_minimal (fun w hw ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hw),
      subset_tsupport _ (right_ne_zero_of_mul hw)⟩) hTcl
  have hgT : tsupport g ⊆ T := by
    rw [hgdef]
    exact tsupport_mul_subset_left.trans hφψ
  refine ⟨?_, hT.of_isClosed_subset (isClosed_tsupport _) hgT,
    fun w hw ↦ (hu w.2 w.1.1 w.1.2 (hgT hw).1 (hgT hw).2).2⟩
  have hu' (w) (hw : w ∈ tsupport fun w : (CoordinateSpace n × CoordinateSpace n) × P ↦
      φ (w.1.1, w.2) * ψ w.1.2) := hu w.2 w.1.1 w.1.2 (hφψ hw).1 (hφψ hw).2
  rw [hgdef]
  simp_rw [← mul_assoc]
  exact (((hφ.comp (by fun_prop)).mul (hψ.comp (by fun_prop))).mul_abs_det hD
    fun w hw ↦ (hu' w hw).1).mul_abs_det hM fun w hw ↦ (hu' w (tsupport_mul_subset_left hw)).2

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Kuranishi's trick for a family of changes of coordinates.* Let $`\kappa_p` be homeomorphisms of
$`\mathbb{R}^n` depending on a parameter $`p` in a finite-dimensional real normed space {lean}`P`,
smooth in $`(x, p)` jointly, with inverses $`(z, p) \mapsto \kappa_p^{-1} z` continuous. Let
{lean}`C` be a compact set of parameters, {lean}`K` a compact set and {lean}`ψ` a smooth compactly
supported cutoff. Suppose that for $`p \in C` the derivative $`D\kappa_p` is invertible on the
support of {lean}`ψ`, and the averaged derivative $`\operatorname{hadamardFactor}(\kappa(p), y, x)`
of $`\kappa_p` on the segment from $`y` to $`x` is invertible whenever $`\kappa_p x \in K` and $`y`
lies in the support of {lean}`ψ`. Then there are a smooth family $`M(x, y, p)` of linear maps and a
smooth weight $`g(x, y, p)` with compact support in $`(x, y, p)`, with $`M` invertible on the
support of $`g`, such that for every $`p \in C` and *every* symbol $`a` vanishing at positions
outside {lean}`K`, whenever $`v \circ \kappa_p = \psi \cdot u`,

$`\operatorname{Op}(a) v (\kappa_p x) = \operatorname{Op}(b_p) u (x)` for the left symbol $`b_p` of
the amplitude $`c_p(x, y, \xi) = g(x, y, p) \cdot a(\kappa_p x, M(x, y, p) \xi)`
({name}`TauCeti.Symbol.compAmplitudeFamily`).

For $`p \in C`, on the diagonal $`g(x, x, p) = \psi(x)` and $`M(x, x, p) = (D\kappa_p(x)^*)^{-1}`
(the latter on the support of {lean}`ψ`) wherever $`\kappa_p x \in K`, and near every point
$`(x, x, \xi)` of the diagonal the amplitude $`c_p` is the Kuranishi amplitude
{name}`TauCeti.kuranishiCoefficient` of κ p, ψ and a. Since the data are smooth in $`p`, the
amplitudes $`c_p` have the parameter-uniform estimates and jointly continuous jets under which they
can be integrated over a compact parameter space; the case of a single change of coordinates is
{forward}`TauCeti.exists_forall_quantizeSchwartzValue_comp_eq_compAmplitude`. -/
theorem exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) {C : Set P} (hC : IsCompact C)
    (κ : P → CoordinateSpace n ≃ₜ CoordinateSpace n)
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ κ q.2 q.1)
    (hκs : Continuous fun q : CoordinateSpace n × P ↦ (κ q.2).symm q.1)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hκ' : ∀ p ∈ C, ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ (κ p) y))
    (hΦ : ∀ p ∈ C, ∀ x, κ p x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor (κ p) y x)) :
    ∃ (M : (CoordinateSpace n × CoordinateSpace n) × P →
        CoordinateSpace n →L[ℝ] CoordinateSpace n)
      (g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ) (hM : ContDiff ℝ ∞ M)
      (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w)),
      (∀ p ∈ C, ∀ x, κ p x ∈ K → g ((x, x), p) = ψ x) ∧
      (∀ p ∈ C, ∀ x, κ p x ∈ K → x ∈ tsupport ψ →
        M ((x, x), p) = ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ p) x))) ∧
      (∀ {m : ℝ} (a : Symbol n V W m), (∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0) → ∀ p ∈ C,
        ∀ x ξ, (a.compAmplitudeFamily hκ hM hg hgc hgM p).coefficient =ᶠ[𝓝 (x, x, ξ)]
          kuranishiCoefficient (κ p) ψ a.coefficient) ∧
      ∀ {m : ℝ} (a : Symbol n V W m), (∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0) → ∀ p ∈ C,
        ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y, v (κ p y) = ψ y • u y) → ∀ x,
          quantizeSchwartzValue a.coefficient v (κ p x) =
            quantizeSchwartzValue ((a.compAmplitudeFamily hκ hM hg hgc hgM p).leftSymbol
              (a.hasProperInputSupport_compAmplitudeFamily hκ hM hg hgc hgM p)).coefficient
              u x := by
  obtain ⟨φ, L, M, hφ, hφc, hφ1, hψL, hM, hU⟩ :=
    exists_cutoff_eq_adjoint_ringInverse_hadamardFactor_family hK hC κ hκ hκs hψc hκ' hΦ
  have hU' (p : P) {x y : CoordinateSpace n} (hx : (x, p) ∈ tsupport φ) (hy : y ∈ tsupport ψ) :=
    hU p x y hx (interior_subset (hψL hy))
  have hφ1' : ∀ p ∈ C, ∀ x, κ p x ∈ K → φ (x, p) = 1 := fun p hp x hx ↦
    interior_subset (hφ1 p hp x hx)
  have hφx : ∀ p ∈ C, ∀ x, κ p x ∈ K → (x, p) ∈ tsupport φ := fun p hp x hx ↦
    subset_tsupport _ (Function.mem_support.2 (by rw [hφ1' p hp x hx]; exact one_ne_zero))
  -- The weight `g(x, y, p) = φ(x, p) ψ(y) |det Dκ_p(y)| |det M(x, y, p)|`.
  obtain ⟨g, hgdef⟩ : ∃ g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ,
      g = fun w ↦ (φ (w.1.1, w.2) * ψ w.1.2) * (|(fderiv ℝ (κ w.2) w.1.2).det| * |(M w).det|) :=
    ⟨_, rfl⟩
  obtain ⟨hg, hgc, hgM⟩ := contDiff_hasCompactSupport_weight_family (κ := fun p ↦ κ p) hκ hφ hφc
    hψ hψc hM (fun p x y hx hy ↦ ⟨(hU' p hx hy).2.1, (hU' p hx hy).2.2 ▸
      ContinuousLinearMap.isUnit_adjoint_iff.2 (hU' p hx hy).1.ringInverse⟩) hgdef
  refine ⟨M, g, hM, hg, hgc, hgM, fun p hp x hx ↦ ?_, fun p hp x hx hxψ ↦ ?_,
    fun {m} a haK p hp x ξ ↦ ?_, fun {m} a haK p hp u v huv x ↦ ?_⟩
  · -- On the diagonal `φ = 1`, `M = (Dκ_p(x)⁻¹)*` and `|det Dκ_p(x)| |det M| = 1`.
    rw [hgdef]
    by_cases hψx : ψ x = 0
    · simp [hψx]
    have h := hU' p (hφx p hp x hx) (subset_tsupport _ hψx)
    rw [hadamardFactor_self] at h
    simp only
    rw [h.2.2, hφ1' p hp x hx, ← abs_mul, ContinuousLinearMap.det_mul_det_adjoint_ringInverse h.1]
    simp
  · rw [(hU' p (hφx p hp x hx) hxψ).2.2, hadamardFactor_self]
  · -- Near the diagonal, the amplitude at `p` is the Kuranishi amplitude of `κ_p`.
    rw [Symbol.compAmplitudeFamily_eq_compAmplitude]
    refine coefficient_compAmplitude_eventuallyEq_kuranishiCoefficient a hK.isClosed haK _
      (φ := fun x ↦ φ (x, p)) (fun x hx ↦ preimage_interior_subset_interior_preimage
        (f := fun x ↦ (x, p)) (t := φ ⁻¹' {1}) (by fun_prop) (hφ1 p hp x hx)) hψL _
      (fun w hw ↦ (hU p w.1 w.2 (tsupport_comp_subset_preimage (f := fun x ↦ (x, p)) φ
        (by fun_prop) hw.1) hw.2).2.2) _ _ _ ?_ x ξ
    rw [hgdef]
  · -- At `x`, the amplitude at `p` vanishes, or is the Kuranishi amplitude of `κ_p`.
    exact quantizeSchwartzValue_comp_eq_leftSymbol a haK (κ p) (hκ.comp (contDiff_prodMk_left p))
      hψ hψc (hM.comp (contDiff_prodMk_left p)) _ (fun hx y ξ ↦ by simp [haK _ hx])
      (fun hx y ξ ↦ by simp [hgdef, hφ1' p hp x hx])
      (fun hx y hy ↦ ⟨(hU' p (hφx p hp x hx) hy).1, (hU' p (hφx p hp x hx) hy).2.2⟩) u v huv

omit [CompleteSpace V] [CompleteSpace W] in
/-- *The leading term of a transported classical symbol on the diagonal.* Let {lean}`a` be a
classical symbol vanishing at positions outside {lean}`K`, and suppose that at the parameter
{lean}`p` the data of the amplitudes $`g(x, y, p) \cdot a(\kappa(x, p), M(x, y, p) \xi)`
({name}`TauCeti.ClassicalSymbol.compAmplitudeFamily`) satisfy $`g(x, x, p) = \psi(x)` and
$`M(x, x, p) = (D\kappa_p(x)^*)^{-1}` (the latter on the support of {lean}`ψ`) wherever
$`\kappa(x, p) \in K`, as Kuranishi's trick provides
({name}`TauCeti.exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily`). Then the leading
term of the amplitude at {lean}`p` restricts on the diagonal to the pullback
$`\psi(x) \sigma(a)(\kappa(x, p), (D\kappa_p(x)^*)^{-1} \xi)` of the principal symbol of {lean}`a`
by the cotangent map. -/
theorem ClassicalSymbol.coefficient_term_zero_compAmplitudeFamily_self {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (a : ClassicalSymbol n V W m)
    {K : Set (CoordinateSpace n)} (haK : ∀ z ∉ K, ∀ η, a.toSymbol.coefficient (z, η) = 0)
    {κ : CoordinateSpace n × P → CoordinateSpace n} (hκ : ContDiff ℝ ∞ κ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w))
    {ψ : CoordinateSpace n → ℝ} {p : P} (hg₁ : ∀ x, κ (x, p) ∈ K → g ((x, x), p) = ψ x)
    (hM₁ : ∀ x, κ (x, p) ∈ K → x ∈ tsupport ψ →
      M ((x, x), p) = ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x ↦ κ (x, p)) x)))
    (x ξ : CoordinateSpace n) :
    ((a.compAmplitudeFamily hκ hM hg hgc hgM p).term 0).coefficient ((x, x), ξ) =
      ψ x • a.principal.coefficient (κ (x, p),
        ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x ↦ κ (x, p)) x)) ξ) := by
  rw [ClassicalSymbol.coefficient_term_compAmplitudeFamily, ← ClassicalSymbol.coefficient_principal]
  exact smul_apply_eq_of_diagonal_eq (κ := fun x ↦ κ (x, p)) (g := fun w ↦ g (w, p))
    (M := fun w ↦ M (w, p)) a.principal.coefficient
    (fun z hz ξ ↦ a.coefficient_principal_eq_zero_of_forall (haK z hz) ξ) hg₁ hM₁ x ξ

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Kuranishi's trick.* Let {lean}`κ` be a smooth homeomorphism of $`\mathbb{R}^n`, {lean}`K` a
compact set, and {lean}`ψ` a smooth compactly supported cutoff such that $`D\kappa` is invertible on
the support of {lean}`ψ`. Suppose the averaged derivative
$`\operatorname{hadamardFactor}(\kappa, y, x)` of {lean}`κ` on the segment from $`y` to $`x` is
invertible whenever $`\kappa x \in K` and $`y` lies in the support of {lean}`ψ`. Then there are a
smooth family $`M(x, y)` of linear maps and a smooth compactly supported weight $`g(x, y)`, with
$`M(x, y)` invertible on the support of $`g`, such that for *every* symbol $`a` vanishing at
positions outside {lean}`K`, whenever $`v \circ \kappa = \psi \cdot u`,

$`\operatorname{Op}(a) v (\kappa x) = \operatorname{Op}(b) u (x)` for the left symbol $`b` of the
amplitude $`c(x, y, \xi) = g(x, y) \cdot a(\kappa x, M(x, y) \xi)`
({name}`TauCeti.Symbol.compAmplitude`),

and on the diagonal $`g(x, x) = \psi(x)` and $`M(x, x) = (D\kappa(x)^*)^{-1}` (the latter on the
support of {lean}`ψ`) wherever $`\kappa x \in K`. Near every point $`(x, x, \xi)` of the diagonal,
the amplitude $`c` is the Kuranishi amplitude {name}`TauCeti.kuranishiCoefficient` of κ, ψ and a,
which does not depend on the choice of $`M` and $`g`. The data $`M` and $`g` do not depend on $`a`
or its order, so the transported operators of all the symbols vanishing outside {lean}`K` are left
quantizations of amplitudes of the same form;
{forward}`TauCeti.Symbol.exists_amplitude_quantizeSchwartzValue_comp_eq` is the statement for a
single symbol. -/
theorem exists_forall_quantizeSchwartzValue_comp_eq_compAmplitude {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hκ' : ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ κ y))
    (hΦ : ∀ x, κ x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x)) :
    ∃ (M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n)
      (g : CoordinateSpace n × CoordinateSpace n → ℝ) (hM : ContDiff ℝ ∞ M) (hg : ContDiff ℝ ∞ g)
      (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w)),
      (∀ x, κ x ∈ K → g (x, x) = ψ x) ∧
      (∀ x, κ x ∈ K → x ∈ tsupport ψ →
        M (x, x) = ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x))) ∧
      (∀ {m : ℝ} (a : Symbol n V W m), (∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0) → ∀ x ξ,
        (a.compAmplitude hκ hM hg hgc hgM).coefficient =ᶠ[𝓝 (x, x, ξ)]
          kuranishiCoefficient κ ψ a.coefficient) ∧
      ∀ {m : ℝ} (a : Symbol n V W m), (∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0) →
        ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y, v (κ y) = ψ y • u y) → ∀ x,
          quantizeSchwartzValue a.coefficient v (κ x) =
            quantizeSchwartzValue ((a.compAmplitude hκ hM hg hgc hgM).leftSymbol
              (a.hasProperInputSupport_compAmplitude hκ hM hg hgc hgM)).coefficient u x := by
  -- The constant family `p ↦ κ` over the parameter space `ℝ`, at the parameter `0`.
  obtain ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, hloc, hop⟩ :=
    exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily (V := V) (W := W) hK
      (isCompact_singleton (x := (0 : ℝ))) (fun _ ↦ κ) (hκ.comp contDiff_fst)
      (κ.symm.continuous.comp continuous_fst) hψ hψc (fun _ _ ↦ hκ') (fun _ _ ↦ hΦ)
  refine ⟨fun w ↦ M (w, 0), fun w ↦ g (w, 0), hM.comp (contDiff_prodMk_left 0),
    hg.comp (contDiff_prodMk_left 0), hgc.comp_prodMk_left 0, fun w hw ↦ hgM _
      (tsupport_comp_subset_preimage (f := fun w ↦ (w, (0 : ℝ))) g (by fun_prop) hw),
    fun x hx ↦ hg₁ 0 rfl x hx, fun x hx hxψ ↦ hM₁ 0 rfl x hx hxψ,
    fun {m} a haK x ξ ↦ ?_, fun {m} a haK u v huv x ↦ ?_⟩
  · simpa only [Symbol.compAmplitudeFamily_eq_compAmplitude] using hloc a haK 0 rfl x ξ
  · simpa only [Symbol.compAmplitudeFamily_eq_compAmplitude] using hop a haK 0 rfl u v huv x

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Changes of coordinates for pseudodifferential operators.* Let {lean}`κ` be a smooth
homeomorphism of $`\mathbb{R}^n`, {lean}`a` a symbol of order {lean}`m` vanishing at positions
outside a compact set {lean}`K`, and {lean}`ψ` a smooth compactly supported cutoff such that
$`D\kappa` is invertible on the support of {lean}`ψ`. Suppose the averaged derivative
$`\operatorname{hadamardFactor}(\kappa, y, x)` of {lean}`κ` on the segment from $`y` to $`x` is
invertible whenever $`\kappa x \in K` and $`y` lies in the support of {lean}`ψ`. Then there are a
smooth family $`M(x, y)` of linear maps and a smooth compactly supported weight $`g(x, y)`, with
$`M(x, y)` invertible on the support of $`g`, such that, whenever $`v \circ \kappa = \psi \cdot u`,

$`\operatorname{Op}(a) v (\kappa x) = \operatorname{Op}(b) u (x)` for the left symbol $`b` of the
amplitude $`c(x, y, \xi) = g(x, y) \cdot a(\kappa x, M(x, y) \xi)`
({name}`TauCeti.Symbol.compAmplitude`),

and on the diagonal $`g(x, x) = \psi(x)` and $`M(x, x) = (D\kappa(x)^*)^{-1}` (the latter on the
support of {lean}`ψ`) wherever $`\kappa x \in K`; so the restriction of $`c` to the diagonal is
$`\psi(x) a(\kappa x, (D\kappa(x)^*)^{-1} \xi)`. Near every point of the diagonal, $`c` is the
Kuranishi amplitude {lean}`TauCeti.kuranishiCoefficient κ ψ a.coefficient`. In particular the
operator $`u \mapsto \operatorname{Op}(a) ((\psi u) \circ \kappa^{-1}) \circ \kappa` is the
quantization of a symbol of order {lean}`m`. When {lean}`W` is complete, the full asymptotic
expansion of $`b` is $`b \sim \sum_k \operatorname{leftTerm}(c, k)`
({name}`TauCeti.Amplitude.isAsymptoticSum_leftSymbol`), whose terms are computed from the Kuranishi
amplitude alone
({name (scope := "TauCeti.Analysis.Pseudodifferential.CoordinateChange.Expansion")}`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_quantizeSchwartzValue_comp_eq`);
otherwise both quantizations are $`0`. -/
theorem Symbol.exists_amplitude_quantizeSchwartzValue_comp_eq (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0)
    (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hκ' : ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ κ y))
    (hΦ : ∀ x, κ x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x)) :
    ∃ (M : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n →L[ℝ] CoordinateSpace n)
      (g : CoordinateSpace n × CoordinateSpace n → ℝ) (hM : ContDiff ℝ ∞ M) (hg : ContDiff ℝ ∞ g)
      (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w)),
      (∀ x, κ x ∈ K → g (x, x) = ψ x) ∧
      (∀ x, κ x ∈ K → x ∈ tsupport ψ →
        M (x, x) = ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x))) ∧
      (∀ x ξ, (a.compAmplitude hκ hM hg hgc hgM).coefficient =ᶠ[𝓝 (x, x, ξ)]
        kuranishiCoefficient κ ψ a.coefficient) ∧
      ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y, v (κ y) = ψ y • u y) → ∀ x,
        quantizeSchwartzValue a.coefficient v (κ x) =
          quantizeSchwartzValue ((a.compAmplitude hκ hM hg hgc hgM).leftSymbol
            (a.hasProperInputSupport_compAmplitude hκ hM hg hgc hgM)).coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, hloc, hop⟩ :=
    exists_forall_quantizeSchwartzValue_comp_eq_compAmplitude (V := V) (W := W) hK κ hκ hψ hψc hκ'
      hΦ
  exact ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, hloc a haK, hop a haK⟩

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Changes of coordinates, the leading term.* Under the hypotheses of
{name}`TauCeti.Symbol.exists_amplitude_quantizeSchwartzValue_comp_eq`, the transported operator
$`u \mapsto \operatorname{Op}(a) ((\psi u) \circ \kappa^{-1}) \circ \kappa` is
$`\operatorname{Op}(b)` for a symbol $`b` of order {lean}`m` with

$`b(x, \xi) = \psi(x) a(\kappa x, (D\kappa(x)^*)^{-1} \xi) + r(x, \xi)`

for a symbol $`r` of order $`m - 1`: the principal part of $`b` is the pullback of {lean}`a` by the
cotangent map of {lean}`κ`. -/
theorem Symbol.exists_quantizeSchwartzValue_comp_eq (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.coefficient (z, η) = 0)
    (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hκ' : ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ κ y))
    (hΦ : ∀ x, κ x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x)) :
    ∃ b : Symbol n V W m, (∃ r : Symbol n V W (m - 1), ∀ x ξ, b.coefficient (x, ξ) =
        ψ x • a.coefficient (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ) +
          r.coefficient (x, ξ)) ∧
      ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y, v (κ y) = ψ y • u y) → ∀ x,
        quantizeSchwartzValue a.coefficient v (κ x) = quantizeSchwartzValue b.coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, -, hop⟩ :=
    a.exists_amplitude_quantizeSchwartzValue_comp_eq hK haK κ hκ hψ hψc hκ' hΦ
  have hdiag := smul_apply_eq_of_diagonal_eq a.coefficient haK hg₁ hM₁
  -- For an incomplete `W` both quantizations are `0`, and the restriction of the amplitude to the
  -- diagonal will do.
  by_cases hW : CompleteSpace W
  swap
  · refine ⟨(a.compAmplitude hκ hM hg hgc hgM).diagonal, ⟨0, fun x ξ ↦ ?_⟩, fun u v _ x ↦ ?_⟩
    · simp [hdiag x ξ]
    · simp only [quantizeSchwartzValue_def, integral_of_not_completeSpace hW]
  have hc := a.hasProperInputSupport_compAmplitude hκ hM hg hgc hgM
  refine ⟨_, ⟨Symbol.inclusion (by simp)
    ((a.compAmplitude hκ hM hg hgc hgM).leftRemainder hc 1), fun x ξ ↦ ?_⟩, hop⟩
  rw [Amplitude.leftSymbol_eq_diagonal_add_leftRemainder_one hc]
  simp [hdiag x ξ]

omit [CompleteSpace V] [CompleteSpace W] in
/-- *Changes of coordinates for classical symbols.* Under the hypotheses of
{name}`TauCeti.Symbol.exists_amplitude_quantizeSchwartzValue_comp_eq`, if {lean}`a` is a classical
symbol, then the transported operator
$`u \mapsto \operatorname{Op}(a) ((\psi u) \circ \kappa^{-1}) \circ \kappa` is
$`\operatorname{Op}(b)` for a classical symbol $`b` of order {lean}`m`, and *the principal symbol
transforms by the cotangent map*:

$`\sigma(b)(x, \xi) = \psi(x) \sigma(a)(\kappa x, (D\kappa(x)^*)^{-1} \xi)`. -/
theorem ClassicalSymbol.exists_quantizeSchwartzValue_comp_eq (a : ClassicalSymbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.toSymbol.coefficient (z, η) = 0)
    (κ : CoordinateSpace n ≃ₜ CoordinateSpace n) (hκ : ContDiff ℝ ∞ κ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hκ' : ∀ y ∈ tsupport ψ, IsUnit (fderiv ℝ κ y))
    (hΦ : ∀ x, κ x ∈ K → ∀ y ∈ tsupport ψ, IsUnit (hadamardFactor κ y x)) :
    ∃ b : ClassicalSymbol n V W m, (∀ x ξ, b.principal.coefficient (x, ξ) =
        ψ x • a.principal.coefficient
          (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ)) ∧
      ∀ u v : 𝓢(CoordinateSpace n, V), (∀ y, v (κ y) = ψ y • u y) → ∀ x,
        quantizeSchwartzValue a.toSymbol.coefficient v (κ x) =
          quantizeSchwartzValue b.toSymbol.coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, -, hop⟩ :=
    a.toSymbol.exists_amplitude_quantizeSchwartzValue_comp_eq hK haK κ hκ hψ hψc hκ' hΦ
  have hdiag := smul_apply_eq_of_diagonal_eq a.principal.coefficient
    (fun z hz ξ ↦ a.coefficient_principal_eq_zero_of_forall (haK z hz) ξ) hg₁ hM₁
  -- For an incomplete `W` both quantizations are `0`, and the restriction of the amplitude to the
  -- diagonal will do.
  by_cases hW : CompleteSpace W
  swap
  · refine ⟨(a.compAmplitude hκ hM hg hgc hgM).diagonal, fun x ξ ↦ ?_, fun u v _ x ↦ ?_⟩
    · rw [← hdiag x ξ]
      simp [ClassicalSymbol.coefficient_principal]
    · simp only [quantizeSchwartzValue_def, integral_of_not_completeSpace hW]
  refine ⟨(a.compAmplitude hκ hM hg hgc hgM).leftSymbol
    (a.hasProperInputSupport_compAmplitude hκ hM hg hgc hgM), fun x ξ ↦ ?_, fun u v huv x ↦ ?_⟩
  · rw [ClassicalSymbol.coefficient_principal_leftSymbol_compAmplitude]
    exact hdiag x ξ
  · rw [hop u v huv x]
    simp

end Main

end TauCeti
