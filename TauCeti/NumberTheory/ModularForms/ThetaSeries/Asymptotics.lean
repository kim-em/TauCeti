/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import TauCeti.Algebra.Module.ZLattice.GaussSum
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta series near the cusps $`0` and $`a / c`

Let $`L` be a full lattice in a real inner product space $`E` of even dimension $`n = 2k`. This file
computes the leading behaviour of the theta series of $`L` and of its translates as the variable
approaches a rational point of the boundary of $`\mathbb{H}`.

*The cusp $`0`.* Let $`\varepsilon \to 0` in $`\mathbb{H}` in such a way that
$`\operatorname{im}(-1/\varepsilon) = \operatorname{im}(\varepsilon) / |\varepsilon|^2 \to \infty`;
this is the filter {lean}`Filter.comap (ModularGroup.S • ·) UpperHalfPlane.atImInfty`, the preimage
of {name}`UpperHalfPlane.atImInfty` under the involution $`S : \tau \mapsto -1/\tau`. The real part
of $`\varepsilon` may vary along the way. Then for every $`v : E`,

$`\varepsilon^k \theta_{v+L}(\varepsilon) \to i^k \operatorname{covol}(L)^{-1}`.

This is the inversion law {name}`ZLattice.thetaCoset_S_smul` read at $`\tau = -1/\varepsilon`: since
$`\varepsilon \tau = -1`,
$`\varepsilon^k \theta_{v+L}(\varepsilon) = i^k \operatorname{covol}(L)^{-1} \sum_{m \in L^\vee} e(\langle v, m\rangle) \exp(\pi i \|m\|^2 \tau)`,
and as $`im \tau \to \infty` every term of the sum tends to $`0`, except the term $`1` of $`m = 0`.

*The cusps $`a / c`.* Let $`L` be even, $`a \in \mathbb{Z}` and $`c` a positive integer. Splitting
$`L` into its classes $`y + cL`, the factor $`\exp(\pi i \|x\|^2 a / c)` is the same for all
$`x \in y + cL`, namely the Gauss summand $`e(a \|y\|^2 / (2c))` of {name}`ZLattice.gaussTerm`, so

$`\Theta_L(a/c + \tau) = \sum_{y \in L/cL} e(a \|y\|^2 / (2c)) \theta_{y+cL}(\tau)`.

More generally, for $`\gamma \in L^\vee` the factor is $`e(a \|\gamma + y\|^2 / (2c))` on the class
$`\gamma + y + cL` of the coset $`\gamma + L`, and $`\theta_{\gamma+L}(a/c + \tau)` splits in the
same way into the series $`\theta_{\gamma+y+cL}(\tau)`.

Since $`\operatorname{covol}(cL) = c^{2k} \operatorname{covol}(L)`, the asymptotic at the cusp $`0`
applied to each lattice coset $`y + cL` gives
$`\varepsilon^k \Theta_L(a/c + \varepsilon) \to i^k G_L(a, c) / (c^{2k} \operatorname{covol}(L))`,
where $`G_L(a, c)` is the Gauss sum {name}`ZLattice.gaussSum`. Along the imaginary axis
$`\varepsilon = i t` this reads

$`t^k \Theta_L(a/c + i t) \to G_L(a, c) / (c^{2k} \operatorname{covol}(L))` as $`t \to 0^+`.

Both statements hold, with the same proof, for any lattice $`M` with $`cL \le M \le L^\vee` in place
of $`L`: since $`L` is even and $`\langle y, \ell\rangle \in \mathbb{Z}` for $`y \in M` and
$`\mathcal{l} \in L`, the factor $`\exp(\pi i \|x\|^2 a / c)` is constant on $`y + cL`, equal to
$`e(a \|y\|^2 / (2c))`. For $`M = L^\vee` at a cusp $`b / a` this gives

$`\Theta_{L^\vee}(b/a + \tau) = \sum_{y \in L^\vee/aL} e(b \|y\|^2 / (2a)) \theta_{y+aL}(\tau)`,

and
$`\varepsilon^k \Theta_{L^\vee}(b/a + \varepsilon) \to i^k \left(\sum_{y \in L^\vee/aL} e(b \|y\|^2 / (2a))\right) / (a^{2k} \operatorname{covol}(L))`.

Comparing the limit at $`a/c` with the one obtained from the inversion law at $`a/c + i t`, which
moves the point near the cusp $`-c/a` of the dual theta series, is the analytic proof of the
reciprocity law for the Gauss sums of an even lattice
({name (scope := "TauCeti.NumberTheory.ModularForms.ThetaSeries.Reciprocity")}`ZLattice.IsEven.gaussSum_eq_mul_dualGaussSum`).
The statement is additive, not multiplicative: $`G_L(a, c)` may vanish while $`\Theta_L(a/c + i t)`
does not.

## Main statements

* {forward}`ZLattice.tendsto_pow_mul_thetaCoset_comap_S`,
  {forward}`ZLattice.tendsto_pow_mul_thetaSeries_comap_S`:
  $`\varepsilon^k \theta_{v+L}(\varepsilon) \to i^k \operatorname{covol}(L)^{-1}` as $`\varepsilon`
  tends to the cusp $`0`.
* {forward}`ZLattice.IsEven.thetaSeries_vadd_eq_sum_of_le`,
  {forward}`ZLattice.IsEven.tendsto_pow_mul_thetaSeries_vadd_comap_S_of_le`: the splitting of
  $`\Theta_M(a/c + \tau)` into theta series of translates of $`cL`, and the asymptotic of
  $`\Theta_M` at the cusp $`a / c`, for any lattice $`M` with $`cL \le M \le L^\vee`.
* {forward}`ZLattice.IsEven.thetaCoset_vadd_eq_sum`,
  {forward}`ZLattice.IsEven.thetaSeries_vadd_eq_sum`: the splitting of
  $`\theta_{\gamma+L}(a/c + \tau)`, for $`\gamma \in L^\vee`, and of $`\Theta_L(a/c + \tau)` into
  theta series of translates of $`cL`, weighted by Gauss summands.
* {forward}`ZLattice.IsEven.tendsto_pow_mul_thetaSeries_vadd_comap_S`,
  {forward}`ZLattice.IsEven.tendsto_pow_mul_thetaSeries_nhdsGT`: the asymptotic of $`\Theta_L` at
  the cusp $`a / c`.
* {forward}`ZLattice.IsEven.thetaSeries_dual_vadd_eq_sum`,
  {forward}`ZLattice.IsEven.tendsto_pow_mul_thetaSeries_dual_vadd_comap_S`: the splitting of
  $`\Theta_{L^\vee}(b/a + \tau)` into theta series of translates of $`aL`, and the asymptotic of
  $`\Theta_{L^\vee}` at the cusp $`b / a`.

## References

* B. Schoeneberg, _Elliptic Modular Functions_, Springer, 1974, Chapter IX.
* J. Milnor and D. Husemoller, _Symmetric Bilinear Forms_, Springer, 1973, Appendix 4.
-/

public section

open Complex Filter Module
open UpperHalfPlane (atImInfty coe_vadd modular_S_smul ofComplex ofComplex_apply_of_im_pos)
open scoped Pointwise Real RealInnerProductSpace Topology UpperHalfPlane

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {k : ℕ}

/-- *Theta series of a translate near the cusp $`0`*: if $`\dim E = 2k`, then for $`v : E`,
$`\varepsilon^k \theta_{v+L}(\varepsilon) \to i^k \operatorname{covol}(L)^{-1}` as
$`\varepsilon \to 0` with $`im (-1/\varepsilon) \to \infty`.
-/
theorem tendsto_pow_mul_thetaCoset_comap_S (hk : finrank ℝ E = 2 * k) (v : E) :
    Tendsto (fun ε : ℍ ↦ (ε : ℂ) ^ k * thetaCoset L v ε)
      (comap (ModularGroup.S • ·) atImInfty) (𝓝 (I ^ k * (covolume L : ℂ)⁻¹)) := by
  set F : ℍ → ℂ := fun τ ↦ ∑' m : dual L, cexp (2 * π * I * (⟪v, (m : E)⟫ : ℝ)) *
      cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ)
  -- The character `e(⟪v, m⟫)` has norm `1`, so `F τ` tends at `i∞` to its term `1` at `m = 0`.
  have hF : Tendsto F atImInfty (𝓝 1) := by
    classical
    have h := tendsto_tsum_mul_thetaTerm_atImInfty (dual L) 0
      (fun m ↦ cexp (2 * π * I * (⟪v, (m : E)⟫ : ℝ))) (fun m ↦ by simp [Complex.norm_exp])
      (ZLattice.summable_exp_neg_mul_norm_add_sq (dual L) (c := π * 1) (by positivity) 0)
    simpa only [zero_add, ZeroMemClass.coe_eq_zero, tsum_ite_eq, ZeroMemClass.coe_zero,
      inner_zero_right, ofReal_zero, mul_zero, exp_zero] using h
  -- With `τ = -1/ε`, the inversion law gives `ε^k θ_{v+L}(ε) = i^k (covol L)⁻¹ F τ`.
  have key (ε : ℍ) : (ε : ℂ) ^ k * thetaCoset L v ε =
      I ^ k * (covolume L : ℂ)⁻¹ * F (ModularGroup.S • ε) := by
    have hθ := thetaCoset_S_smul L hk v (ModularGroup.S • ε)
    rw [ModularGroup.S_smul_S_smul] at hθ
    have hετ : (ε : ℂ) * ((ModularGroup.S • ε : ℍ) : ℂ) = -1 := by
      simp only [modular_S_smul, UpperHalfPlane.coe_mk]
      rw [inv_neg, mul_neg, mul_inv_cancel₀ ε.ne_zero]
    rw [hθ]
    calc _ = (covolume L : ℂ)⁻¹ * ((-I) ^ k * ((ε : ℂ) * ((ModularGroup.S • ε : ℍ) : ℂ)) ^ k) *
            F (ModularGroup.S • ε) := by rw [mul_pow]; ring
      _ = _ := by rw [hετ, ← mul_pow, neg_mul_neg, mul_one]; ring
  have h := (hF.comp (tendsto_comap (f := (ModularGroup.S • · : ℍ → ℍ)))).const_mul
    (I ^ k * (covolume L : ℂ)⁻¹)
  rw [mul_one] at h
  exact h.congr fun ε ↦ (key ε).symm

/-- *Theta series near the cusp $`0`*: if $`\dim E = 2k`, then
$`\varepsilon^k \Theta_L(\varepsilon) \to i^k \operatorname{covol}(L)^{-1}` as $`\varepsilon \to 0`
with $`im (-1/\varepsilon) \to \infty`. -/
theorem tendsto_pow_mul_thetaSeries_comap_S (hk : finrank ℝ E = 2 * k) :
    Tendsto (fun ε : ℍ ↦ (ε : ℂ) ^ k * thetaSeries L ε)
      (comap (ModularGroup.S • ·) atImInfty) (𝓝 (I ^ k * (covolume L : ℂ)⁻¹)) := by
  simpa using tendsto_pow_mul_thetaCoset_comap_S L hk 0

namespace IsEven

variable {L}

omit [MeasurableSpace E] [BorelSpace E] in
/-- *Splitting the theta series of a dual coset at the cusp $`a / c`.* For an even lattice
{lean}`L`, $`\gamma \in L^\vee`, $`a \in \mathbb{Z}` and a positive integer {lean}`c`,
$`\theta_{\gamma+L}(a/c + \tau) = \sum_{y \in L/cL} e(a \|\gamma\|^2 / (2c)) e((a \|y\|^2 / 2 + \langle y, a \gamma\rangle) / c) \theta_{\gamma+y+cL}(\tau)`:
on each class $`\gamma + y + cL` the factor $`\exp(\pi i \|x\|^2 a / c)` is
$`e(a \|\gamma + y\|^2 / (2c))`, which is $`e(a \|\gamma\|^2 / (2c))` times the twisted Gauss
summand of $`y` at $`a \gamma \in L^\vee`. -/
theorem thetaCoset_vadd_eq_sum (hL : IsEven L) (a : ℤ) (c : ℕ) [NeZero c] (γ : dual L) (τ : ℍ) :
    thetaCoset L γ (((a : ℝ) / c) +ᵥ τ) = ∑ y : L ⧸ ((c : ℝ) • L).submoduleOf L,
      cexp (2 * π * I * ((a * ‖(γ : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) * gaussTerm L hL a c (a • γ) y *
        thetaCoset ((c : ℝ) • L) ((γ : E) + (Quotient.out y : L)) τ := by
  rw [← (hasSum_thetaCoset_add_out L (natCast_smul_le L c) _ _).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hc : (c : ℝ) ≠ 0 := NeZero.ne _
  rw [thetaCoset_vadd_eq_mul _ _ (fun w hw ↦ ?_)]
  · congr 1
    conv_rhs => rw [← Submodule.Quotient.mk_out y]
    rw [gaussTerm_mk, ← exp_add]
    congr 1
    simp only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, norm_add_sq_real,
      real_inner_comm (γ : E)]
    push_cast
    field_simp
    ring
  · -- For `w = c u`, `(‖x + w‖² - ‖x‖²) a / c = 2 a ⟪x, u⟫ + a c ‖u‖²` with `x = γ + y`, an even
    -- integer since `⟪γ, u⟫` and `⟪y, u⟫` are integers.
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hw
    obtain ⟨i, hi⟩ := isIntegral_iff.mp hL.isIntegral _ (Quotient.out y).property _ hu
    obtain ⟨i', hi'⟩ := mem_dual.mp γ.property _ hu
    obtain ⟨j, hj⟩ := isEven_iff.mp hL _ hu
    refine ⟨a * i' + a * i + a * c * j, ?_⟩
    rw [norm_add_sq_real, norm_smul, inner_smul_right, inner_add_left, hi, hi', mul_pow, hj,
      Real.norm_natCast]
    push_cast
    field_simp
    ring

omit [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- *Splitting a theta series at the cusp $`a / c` over an intermediate lattice.* Let {lean}`L` be
even, $`a \in \mathbb{Z}`, {lean}`c` a natural number and {lean}`M` a lattice with
$`cL \le M \le L^\vee`. If {lean}`g` is a function on $`M / cL` taking the value
$`e(a \|v\|^2 / (2c))` at the class of each $`v \in M`, then
$`\Theta_M(a/c + \tau) = \sum_{y \in M/cL} g(y) \theta_{y+cL}(\tau)`: since
$`\langle M, L\rangle \subseteq \mathbb{Z}` and {lean}`L` is even, the factor
$`\exp(\pi i \|x\|^2 a / c)` is constant on each class $`y + cL`. -/
theorem thetaSeries_vadd_eq_sum_of_le (hL : IsEven L) {M : Submodule ℤ E} [DiscreteTopology M]
    {c : ℕ} (hcM : (c : ℝ) • L ≤ M) (hM : M ≤ dual L)
    [Fintype (M ⧸ ((c : ℝ) • L).submoduleOf M)] (a : ℤ) {g : M ⧸ ((c : ℝ) • L).submoduleOf M → ℂ}
    (hg : ∀ v : M, g (Submodule.Quotient.mk v) =
      cexp (2 * π * I * ((a * ‖(v : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ))) (τ : ℍ) :
    thetaSeries M (((a : ℝ) / c) +ᵥ τ) =
      ∑ y, g y * thetaCoset ((c : ℝ) • L) ((Quotient.out y : M) : E) τ := by
  rw [← (hasSum_thetaCoset_out M hcM _).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [thetaCoset_vadd_eq_mul _ _ (fun w hw ↦ ?_)]
  · congr 1
    conv_rhs => rw [← Submodule.Quotient.mk_out y]
    rw [hg]
    congr 1
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    push_cast
    field_simp
  · rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by simp⟩
    have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    -- For `w = c u`, `(‖γ + w‖² - ‖γ‖²) a / c = 2 a ⟪γ, u⟫ + a c ‖u‖²`, an even integer.
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hw
    obtain ⟨i, hi⟩ := mem_dual.mp (hM (Quotient.out y).property) _ hu
    obtain ⟨j, hj⟩ := isEven_iff.mp hL _ hu
    refine ⟨a * i + a * c * j, ?_⟩
    rw [norm_add_sq_real, norm_smul, inner_smul_right, hi, mul_pow, hj, Real.norm_natCast]
    push_cast
    field_simp
    ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- *Splitting a theta series at the cusp $`a / c`.* For an even lattice {lean}`L`,
$`a \in \mathbb{Z}` and a positive integer {lean}`c`,
$`\Theta_L(a/c + \tau) = \sum_{y \in L/cL} e(a \|y\|^2 / (2c)) \theta_{y+cL}(\tau)`: on each class
$`y + cL` the factor $`\exp(\pi i \|x\|^2 a / c)` is the Gauss summand of $`y`. -/
theorem thetaSeries_vadd_eq_sum (hL : IsEven L) (a : ℤ) (c : ℕ) [NeZero c] (τ : ℍ) :
    thetaSeries L (((a : ℝ) / c) +ᵥ τ) = ∑ y : L ⧸ ((c : ℝ) • L).submoduleOf L,
      gaussTerm L hL a c 0 y * thetaCoset ((c : ℝ) • L) ((Quotient.out y : L) : E) τ :=
  thetaSeries_vadd_eq_sum_of_le hL (natCast_smul_le L c)
    (isIntegral_iff_le_dual.mp hL.isIntegral) a (fun v ↦ by
      rw [gaussTerm_mk, ZeroMemClass.coe_zero, inner_zero_right, add_zero, div_div]) τ

omit [MeasurableSpace E] [BorelSpace E] in
/-- *Splitting the theta series of the dual lattice at the cusp $`b / a`.* For an even lattice
{lean}`L`, $`b \in \mathbb{Z}` and a natural number {lean}`a`,
$`\Theta_{L^\vee}(b/a + \tau) = \sum_{y \in L^\vee/aL} e(b \|y\|^2 / (2a)) \theta_{y+aL}(\tau)`: on
each class $`y + aL` the factor $`\exp(\pi i \|x\|^2 b / a)` is the dual Gauss summand of $`y`. -/
theorem thetaSeries_dual_vadd_eq_sum (hL : IsEven L) (b : ℤ) (a : ℕ)
    [Fintype (dual L ⧸ ((a : ℝ) • L).submoduleOf (dual L))] (τ : ℍ) :
    thetaSeries (dual L) (((b : ℝ) / a) +ᵥ τ) =
      ∑ y : dual L ⧸ ((a : ℝ) • L).submoduleOf (dual L),
        dualGaussTerm L hL b a y * thetaCoset ((a : ℝ) • L) ((Quotient.out y : dual L) : E) τ :=
  thetaSeries_vadd_eq_sum_of_le hL
    ((natCast_smul_le L a).trans (isIntegral_iff_le_dual.mp hL.isIntegral)) le_rfl b
    (dualGaussTerm_mk hL b a) τ

variable (hL : IsEven L)
include hL

/-- *Theta series near the cusp $`a / c` over an intermediate lattice*: if $`\dim E = 2k`, {lean}`L`
is even, $`a \in \mathbb{Z}`, {lean}`c` is a positive integer, $`cL \le M \le L^\vee`, and {lean}`g`
is a function on $`M / cL` taking the value $`e(a \|v\|^2 / (2c))` at the class of each $`v \in M`,
then
$`\varepsilon^k \Theta_M(a/c + \varepsilon) \to i^k \left(\sum_{y \in M/cL} g(y)\right) / (c^{2k} \operatorname{covol}(L))`
as $`\varepsilon \to 0` with $`im (-1/\varepsilon) \to \infty`. -/
theorem tendsto_pow_mul_thetaSeries_vadd_comap_S_of_le (hk : finrank ℝ E = 2 * k)
    {M : Submodule ℤ E} {c : ℕ} [NeZero c] (hcM : (c : ℝ) • L ≤ M)
    (hM : M ≤ dual L)
    [Fintype (M ⧸ ((c : ℝ) • L).submoduleOf M)] (a : ℤ) {g : M ⧸ ((c : ℝ) • L).submoduleOf M → ℂ}
    (hg : ∀ v : M, g (Submodule.Quotient.mk v) =
      cexp (2 * π * I * ((a * ‖(v : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ))) :
    Tendsto (fun ε : ℍ ↦ (ε : ℂ) ^ k * thetaSeries M (((a : ℝ) / c) +ᵥ ε))
      (comap (ModularGroup.S • ·) atImInfty)
      (𝓝 (I ^ k * (∑ y, g y) / ((c : ℂ) ^ (2 * k) * covolume L))) := by
  have : DiscreteTopology M :=
    DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology (dual L))) hM
  have h := tendsto_finsetSum (Finset.univ (α := M ⧸ ((c : ℝ) • L).submoduleOf M)) fun y _ ↦
    (tendsto_pow_mul_thetaCoset_comap_S ((c : ℝ) • L) hk ((Quotient.out y : M) : E)).const_mul
      (g y)
  simp_rw [thetaSeries_vadd_eq_sum_of_le hL hcM hM a hg]
  convert h using 2 with ε
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  · rw [← Finset.sum_mul, covolume_natCast_smul L c MeasureTheory.volume, hk]
    push_cast
    field_simp

/-- *Theta series of an even lattice near the cusp $`a / c`*: if $`\dim E = 2k`, then for
$`a \in \mathbb{Z}` and a positive integer {lean}`c`,
$`\varepsilon^k \Theta_L(a/c + \varepsilon) \to i^k G_L(a, c) / (c^{2k} \operatorname{covol}(L))` as
$`\varepsilon \to 0` with $`im (-1/\varepsilon) \to \infty`, where $`G_L(a, c)` is the Gauss sum of
{lean}`L`. -/
theorem tendsto_pow_mul_thetaSeries_vadd_comap_S (hk : finrank ℝ E = 2 * k) (a : ℤ) (c : ℕ)
    [NeZero c] :
    Tendsto (fun ε : ℍ ↦ (ε : ℂ) ^ k * thetaSeries L (((a : ℝ) / c) +ᵥ ε))
      (comap (ModularGroup.S • ·) atImInfty)
      (𝓝 (I ^ k * gaussSum L hL a c / ((c : ℂ) ^ (2 * k) * covolume L))) := by
  rw [gaussSum_def]
  exact tendsto_pow_mul_thetaSeries_vadd_comap_S_of_le hL hk (natCast_smul_le L c)
    (isIntegral_iff_le_dual.mp hL.isIntegral) a (g := gaussTerm L hL a c 0) fun v ↦ by
      rw [gaussTerm_mk, ZeroMemClass.coe_zero, inner_zero_right, add_zero, div_div]

/-- *The dual theta series of an even lattice near the cusp $`b / a`*: if $`\dim E = 2k`, then for
$`b \in \mathbb{Z}` and a positive integer {lean}`a`,
$`\varepsilon^k \Theta_{L^\vee}(b/a + \varepsilon) \to i^k \left(\sum_{y \in L^\vee/aL} e(b \|y\|^2 / (2a))\right) / (a^{2k} \operatorname{covol}(L))`
as $`\varepsilon \to 0` with $`im (-1/\varepsilon) \to \infty`. -/
theorem tendsto_pow_mul_thetaSeries_dual_vadd_comap_S (hk : finrank ℝ E = 2 * k) (b : ℤ) (a : ℕ)
    [NeZero a] [Fintype (dual L ⧸ ((a : ℝ) • L).submoduleOf (dual L))] :
    Tendsto (fun ε : ℍ ↦ (ε : ℂ) ^ k * thetaSeries (dual L) (((b : ℝ) / a) +ᵥ ε))
      (comap (ModularGroup.S • ·) atImInfty)
      (𝓝 (I ^ k * dualGaussSum L hL b a / ((a : ℂ) ^ (2 * k) * covolume L))) := by
  rw [dualGaussSum_def]
  exact tendsto_pow_mul_thetaSeries_vadd_comap_S_of_le hL hk
    ((natCast_smul_le L a).trans (isIntegral_iff_le_dual.mp hL.isIntegral)) le_rfl b
    (dualGaussTerm_mk hL b a)

/-- *Theta series of an even lattice on a vertical line*: if $`\dim E = 2k`, then for
$`a \in \mathbb{Z}` and a positive integer {lean}`c`,
$`t^k \Theta_L(a/c + i t) \to G_L(a, c) / (c^{2k} \operatorname{covol}(L))` as $`t \to 0^+`, where
$`G_L(a, c)` is the Gauss sum of {lean}`L`. -/
theorem tendsto_pow_mul_thetaSeries_nhdsGT (hk : finrank ℝ E = 2 * k) (a : ℤ) (c : ℕ)
    [NeZero c] :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ k * thetaSeries L (ofComplex (a / c + I * t)))
      (𝓝[>] 0) (𝓝 (gaussSum L hL a c / ((c : ℂ) ^ (2 * k) * covolume L))) := by
  -- The path `t ↦ i t` tends to the cusp `0`: `im (-1/(i t)) = 1/t`.
  have hpath : Tendsto (fun t : ℝ ↦ ofComplex (I * t)) (𝓝[>] 0)
      (comap (ModularGroup.S • ·) atImInfty) := by
    rw [tendsto_comap_iff, UpperHalfPlane.atImInfty, tendsto_comap_iff]
    refine tendsto_inv_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Function.comp_apply, Function.comp_apply, modular_S_smul, UpperHalfPlane.mk_im,
      ofComplex_apply_of_im_pos (by simpa using ht)]
    simp [Complex.inv_im, Complex.normSq_apply]
  have h := ((tendsto_pow_mul_thetaSeries_vadd_comap_S hL hk a c).comp hpath).const_mul
    (I ^ k)⁻¹
  have hlim : gaussSum L hL a c / ((c : ℂ) ^ (2 * k) * covolume L) =
      (I ^ k)⁻¹ * (I ^ k * gaussSum L hL a c / ((c : ℂ) ^ (2 * k) * covolume L)) := by
    field_simp [pow_ne_zero k I_ne_zero]
  rw [hlim]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have him : 0 < (I * t).im := by simpa using ht
  have hvadd : ofComplex (a / c + I * t) = ((a : ℝ) / c) +ᵥ ofComplex (I * t) := by
    have him' : 0 < (a / c + I * t : ℂ).im := by simpa using ht
    ext
    rw [coe_vadd, ofComplex_apply_of_im_pos him', ofComplex_apply_of_im_pos him,
      UpperHalfPlane.coe_mk]
    push_cast
    ring
  rw [Function.comp_apply, hvadd, ofComplex_apply_of_im_pos him, mul_pow]
  field_simp [pow_ne_zero k I_ne_zero]

end IsEven

end ZLattice
