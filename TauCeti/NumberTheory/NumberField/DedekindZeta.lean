/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LSeries.SumCoeff
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dedekind zeta function across the line $`\operatorname{Re} s = 1`

Let $`K` be a number field of degree $`d = [K : \mathbb{Q}]`. The number of nonzero integral ideals
of $`\mathcal{O} K` of absolute norm at most $`x` is $`\rho x + O(x^{1 - 1 / d})`, where $`\rho` is
{name}`NumberField.dedekindZeta_residue` of $`K`: summing the ray class ideal counts over the
classes of the trivial modulus recovers the total count, and every class has the same main term.

By partial summation this power saving continues the Dedekind zeta function across the line
$`\operatorname{Re} s = 1`, with a single simple pole there. Comparing the Dirichlet coefficients of
$`\zeta_K` with $`\rho` times those of the Riemann zeta function, the difference has partial sums
$`O(n^{1 - 1 / d})`, so its $`L`-series continues holomorphically to
$`\operatorname{Re} s > 1 - 1 / d`; and $`\zeta(s) - 1 / (s - 1)` is entire (Mathlib's
{name (scope := "Mathlib.NumberTheory.Harmonic.ZetaAsymp")}`riemannZeta₀`). Hence
$`\zeta_K(s) - \rho / (s - 1)` agrees on $`\operatorname{Re} s > 1` with a function holomorphic on
$`\operatorname{Re} s > 1 - 1 / d`.

Deleting finitely many Euler factors multiplies $`\zeta_K` by the entire function
$`\prod_{\mathfrak{p} \in S} (1 - N(\mathfrak{p})^{-s})`, so the Dedekind zeta function with the
Euler factors at a finite set $`S` of primes deleted has the same kind of continuation, with residue
$`\rho \prod_{\mathfrak{p} \in S} (1 - N(\mathfrak{p})^{-1})` at its simple pole $`s = 1`. This is
the $`L`-series of the trivial member of a family of ideal weights with bad primes $`S`, such as the
trivial Galois character of a Galois extension, whose bad primes are the ramified ones.

The continuation has no zeros on the line $`\operatorname{Re} s = 1`. Off the pole this is the
classical $`3-4-1` argument: the Euler product gives
$`1 \le \|\zeta_K(\sigma)^3 \zeta_K(\sigma + it)^4 \zeta_K(\sigma + 2it)\|` for $`\sigma > 1`, which
a zero at $`1 + it` would contradict as $`\sigma \to 1^+`. It is the case of the trivial weight of
the criterion {name}`TauCeti.UnitaryIdealWeight.ne_zero_of_eqOn_LSeries` for unitary ideal weights,
whose pointwise square is again the trivial weight, so $`\zeta_K` itself supplies the continuation
of the square's $`L`-series. Consequently $`(s - 1) \zeta_K(s)` continues holomorphically to
$`\operatorname{Re} s > 1 - 1 / d` without zeros on $`\operatorname{Re} s \ge 1`, and
$`-\zeta_K'(s) / \zeta_K(s) - 1 / (s - 1)`, the negative logarithmic derivative of $`\zeta_K(s)`
with its pole removed, extends continuously from $`\operatorname{Re} s > 1` to
$`\operatorname{Re} s \ge 1`. This is the boundary behaviour a Tauberian theorem needs to count
prime ideals.

## Main results

* {forward}`TauCeti.setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re`: the closed
  half-plane $`\operatorname{Re} s \ge 1` lies in the half-plane of continuation.
* {forward}`TauCeti.isBigO_card_idealsLE_sub`: the number of nonzero integral ideals of norm at most
  $`x` is $`\rho x + O(x^{1 - 1 / [K : \mathbb{Q}]})`.
* {forward}`TauCeti.exists_differentiableOn_eq_dedekindZeta_sub`: $`\zeta_K(s) - \rho / (s - 1)`
  extends holomorphically from $`\operatorname{Re} s > 1` to
  $`\operatorname{Re} s > 1 - 1 / [K : \mathbb{Q}]`.
* {forward}`TauCeti.exists_differentiableOn_eq_LSeries_ofBadPrimes_sub`: the same for the Dedekind
  zeta function with the Euler factors at a finite set of primes deleted, with the correspondingly
  corrected residue.
* {forward}`TauCeti.ne_zero_of_eqOn_dedekindZeta`: a continuation of $`\zeta_K` differentiable at a
  point $`s \ne 1` of the line $`\operatorname{Re} s = 1` does not vanish there.
* {forward}`TauCeti.exists_continuousOn_eq_neg_deriv_dedekindZeta_div_sub`:
  $`-\zeta_K'(s) / \zeta_K(s) - 1 / (s - 1)` extends continuously from $`\operatorname{Re} s > 1` to
  $`\operatorname{Re} s \ge 1`.

## References

* S. Lang, _Algebraic Number Theory_, Chapter VI and Chapter VIII, §3.
* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §5.
* G. Tenenbaum, _Introduction to Analytic and Probabilistic Number Theory_, Chapter II.1.
* H. Davenport, _Multiplicative Number Theory_, Chapter 4, for the $`3-4-1` argument.
* The regularization by $`(s - 1) \zeta_K(s)` follows Mathlib's
  {name (scope := "Mathlib.NumberTheory.LSeries.DirichletContinuation")}`DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁`
  ({module -checked}`Mathlib.NumberTheory.LSeries.DirichletContinuation`).
-/

public section

open Asymptotics Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors Topology

namespace TauCeti

/-- The closed half-plane $`\operatorname{Re} s \ge 1` lies in the half-plane of the Dedekind zeta
continuation. -/
theorem setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re
    (K : Type*) [Field K] [NumberField K] :
    {s : ℂ | 1 ≤ s.re} ⊆ {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
  fun _ hs ↦
    (sub_lt_self (1 : ℝ) (one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))).trans_le hs

variable (K : Type*) [Field K] [NumberField K]

-- The nonzero integral ideals of norm at most `x` are those prime to the trivial modulus.
private theorem card_idealsLE_eq_sum_rayClassIdealCountingFunction
    [Fintype (RayClassGroup (Modulus.one K))] (x : ℝ) :
    (idealsLE K x).card =
      ∑ c : RayClassGroup (Modulus.one K), rayClassIdealCountingFunction (Modulus.one K) c x := by
  rw [sum_rayClassIdealCountingFunction, ← Nat.card_eq_finsetCard]
  -- An ideal is prime to the trivial modulus exactly when it is nonzero.
  have hmem (I : Ideal (𝓞 K)) :
      I ∈ (Ideal (𝓞 K))⁰ ↔ I ∈ integralIdealsPrimeTo (Modulus.one K) := by
    simp [mem_nonZeroDivisors_iff_ne_zero, NumberFieldArithmetic.mem_integralIdealsAway_iff]
  exact Nat.card_congr <| Equiv.subtypeEquiv (Equiv.subtypeEquivRight hmem) fun _ ↦ mem_normLE _

/-- *The ideal count with a power saving.* The number of nonzero integral ideals of {lean}`𝓞 K` of
absolute norm at most $`x` is
$`\operatorname{dedekindZeta\_residue}(K) \cdot x + O(x^{1 - 1 / [K : \mathbb{Q}]})`. -/
theorem isBigO_card_idealsLE_sub :
    (fun x : ℝ ↦ ((idealsLE K x).card : ℝ) - dedekindZeta_residue K * x) =O[atTop]
      fun x : ℝ ↦ x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  -- Each of the `#Cl(K)` classes of the trivial modulus has main term `ρ / #Cl(K)`.
  have hmain : ∑ _c : RayClassGroup (Modulus.one K), rayClassIdealMainTerm (Modulus.one K) =
      dedekindZeta_residue K := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      rayClassIdealMainTerm_eq, Modulus.support_one, Finset.prod_empty, mul_one,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have heq (x : ℝ) : ((idealsLE K x).card : ℝ) - dedekindZeta_residue K * x =
      ∑ c : RayClassGroup (Modulus.one K),
        ((rayClassIdealCountingFunction (Modulus.one K) c x : ℝ) -
          rayClassIdealMainTerm (Modulus.one K) * x) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmain,
      card_idealsLE_eq_sum_rayClassIdealCountingFunction, Nat.cast_sum]
  simp_rw [heq]
  exact IsBigO.fun_sum fun c _ ↦ isBigO_rayClassIdealCountingFunction_sub (Modulus.one K) c

-- The partial sums of the Dirichlet coefficients of `ζ_K` are `ρ n + O(n ^ (1 - 1 / [K : ℚ]))`.
private theorem isBigO_sum_Icc_dedekindZetaCoeff_sub :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (dedekindZetaCoeff K k : ℂ) -
        (dedekindZeta_residue K : ℂ) * n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  -- The partial sums of the coefficients of `ζ_K` count the ideals of norm at most `n`.
  have hcount (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (dedekindZetaCoeff K k : ℂ) =
      ((idealsLE K n).card : ℂ) := by
    rw [card_idealsLE_eq_sum_Icc_dedekindZetaCoeff, Nat.floor_natCast, Nat.cast_sum]
  have hsum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (dedekindZetaCoeff K k : ℂ) -
      (dedekindZeta_residue K : ℂ) * n =
      (((idealsLE K n).card : ℝ) - dedekindZeta_residue K * n : ℝ) := by
    simp [hcount]
  simp_rw [hsum, one_div]
  exact Complex.isBigO_ofReal_left.mpr
    ((isBigO_card_idealsLE_sub K).comp_tendsto tendsto_natCast_atTop_atTop)

/-- *The Dedekind zeta function across $`\operatorname{Re} s = 1`.* There is a function holomorphic
on the half-plane $`\operatorname{Re} s > 1 - 1 / [K : \mathbb{Q}]` that agrees with
$`\zeta_K(s) - \rho / (s - 1)` on $`\operatorname{Re} s > 1`, where $`\rho` is
{name}`NumberField.dedekindZeta_residue` of $`K`. So $`\zeta_K` continues meromorphically to
$`\operatorname{Re} s > 1 - 1 / [K : \mathbb{Q}]`, with a single pole, simple with residue $`\rho`,
at $`s = 1`. -/
theorem exists_differentiableOn_eq_dedekindZeta_sub : ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s - dedekindZeta_residue K / (s - 1) := by
  obtain ⟨G, hG, hGζ⟩ := TauCeti.LSeries.exists_differentiableOn_eq_LSeries_sub_div_of_isBigO _ _
    (isBigO_sum_Icc_dedekindZetaCoeff_sub K)
    fun s hs ↦ (LSeriesSummable_dedekindZetaCoeff_iff K).mpr hs
  exact ⟨G, hG, fun s hs ↦ by rw [hGζ s hs, dedekindZeta_eq_LSeries_dedekindZetaCoeff]⟩

/-- *The Dedekind zeta function with finitely many Euler factors deleted, across
$`\operatorname{Re} s = 1`.* For a finite set {lean}`S` of primes of {lean}`𝓞 K`, there is a
function holomorphic on the half-plane $`\operatorname{Re} s > 1 - 1 / [K : \mathbb{Q}]` that agrees
on $`\operatorname{Re} s > 1` with $`L_S(s) - \rho_S / (s - 1)`. Here $`L_S` is the $`L`-series of
the indicator of the ideals prime to {lean}`S`, that is
$`\zeta_K(s) \prod_{\mathfrak{p} \in S} (1 - N(\mathfrak{p})^{-s})`, and $`\rho_S = `
{lean}`dedekindZeta_residue K` $`\cdot \prod_{\mathfrak{p} \in S} (1 - N(\mathfrak{p})^{-1})` is its
residue at $`s = 1`. -/
theorem exists_differentiableOn_eq_LSeries_ofBadPrimes_sub (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = LSeries (normCoeff K
          (MultiplicativeIdealWeight.ofBadPrimes (S : Set (HeightOneSpectrum (𝓞 K)))
            S.finite_toSet).toIdealArithmeticFunction) s -
        dedekindZeta_residue K * (∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-1 : ℂ))) /
          (s - 1) := by
  obtain ⟨G, hG, hGζ⟩ := exists_differentiableOn_eq_dedekindZeta_sub K
  set E : ℂ → ℂ := fun s ↦ ∏ P ∈ S, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
  have hE : Differentiable ℂ E := Differentiable.fun_finsetProd fun P _ ↦
    (differentiable_id.neg.const_cpow (Or.inl P.natCast_absNorm_ne_zero)).const_sub 1
  -- `L_S = ζ_K E = G E + ρ E / (s - 1)`, and `E(s) / (s - 1) = E(1) / (s - 1) + dslope E 1 s`.
  refine ⟨fun s ↦ G s * E s + dedekindZeta_residue K * dslope E 1 s,
    (hG.mul hE.differentiableOn).add ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      hE.differentiableOn |>.const_mul _ |>.mono (Set.subset_univ _)), fun s hs ↦ ?_⟩
  have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  dsimp only
  rw [hGζ s hs, LSeries_ofBadPrimes S hs, dslope_of_ne _ (sub_ne_zero.mp hs0), slope_def_field]
  simp only [E]
  ring

variable {K} in
/-- *The Dedekind zeta function has no zeros on the line $`\operatorname{Re} s = 1` away from its
pole.* If {lean}`f` agrees with $`\zeta_K` on $`\operatorname{Re} s > 1` and is complex
differentiable at a point $`s \ne 1` with $`\operatorname{Re} s = 1`, then {lean}`f s ≠ 0`. By
{name}`exists_differentiableOn_eq_dedekindZeta_sub`, such an {lean}`f` exists: the meromorphic
continuation of $`\zeta_K`. -/
theorem ne_zero_of_eqOn_dedekindZeta {f : ℂ → ℂ} {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1)
    (hf : DifferentiableAt ℂ f s) (hfζ : Set.EqOn f (dedekindZeta K) {z | 1 < z.re}) :
    f s ≠ 0 := by
  obtain ⟨G, hG, hGζ⟩ := exists_differentiableOn_eq_dedekindZeta_sub K
  -- `ζ_K` continues to `T = G + ρ / (s - 1)`, which is continuous at `2s - 1 ≠ 1`.
  set T : ℂ → ℂ := fun z ↦ G z + dedekindZeta_residue K / (z - 1)
  have hs₂1 : 2 * s - 1 ≠ 1 := fun h ↦ hs1 (by linear_combination h / 2)
  have hT : ContinuousAt T (2 * s - 1) := by
    have hmem : {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} ∈ 𝓝 (2 * s - 1) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K
          (show 1 ≤ (2 * s - 1).re by norm_num [hs]))
    exact (hG.differentiableAt hmem).continuousAt.add
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hs₂1))
  have hTζ : Set.EqOn T (dedekindZeta K) {z | 1 < z.re} := fun z hz ↦ by
    simp only [T, hGζ z hz, sub_add_cancel]
  -- `ζ_K` is the `L`-series of the trivial unitary weight, whose pointwise square is itself; so
  -- the `3-4-1` criterion for unitary weights applies, with `T` continuing the square's series.
  have hζ : LSeries (normCoeff K (1 : UnitaryIdealWeight K).toIdealArithmeticFunction) =
      dedekindZeta K := by
    funext z
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_one, dedekindZeta_eq_LSeries_normCoeff_one]
  exact (1 : UnitaryIdealWeight K).ne_zero_of_eqOn_LSeries hs hf (by rwa [hζ]) hT
    (by rwa [one_pow, hζ])

/-- *The regularized logarithmic derivative of the Dedekind zeta function.* The function
$`-\zeta_K'(s) / \zeta_K(s) - 1 / (s - 1)` extends from $`\operatorname{Re} s > 1` to a function
continuous on $`\operatorname{Re} s \ge 1`: the pole of $`\zeta_K` at $`s = 1` is simple, and
$`\zeta_K` has no zeros on $`\operatorname{Re} s \ge 1`. -/
theorem exists_continuousOn_eq_neg_deriv_dedekindZeta_div_sub : ∃ G : ℂ → ℂ,
    ContinuousOn G {s | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
      G s = -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1) := by
  obtain ⟨G, hG, hGζ⟩ := exists_differentiableOn_eq_dedekindZeta_sub K
  set U := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUs {s : ℂ} (hs : 1 ≤ s.re) : U ∈ 𝓝 s :=
    hU.mem_nhds (setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K hs)
  set ρ : ℂ := (dedekindZeta_residue K : ℂ)
  -- `H(s) = (s - 1) ζ_K(s)` continues holomorphically to `U`, with value `ρ` at `s = 1`.
  set H : ℂ → ℂ := fun s ↦ (s - 1) * G s + ρ
  have hH : DifferentiableOn ℂ H U := ((differentiableOn_id.sub_const 1).mul hG).add_const ρ
  have hsub {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  have hHζ {s : ℂ} (hs : 1 < s.re) : H s = (s - 1) * dedekindZeta K s := by
    simp only [H, hGζ s hs]
    field_simp [hsub hs]
    ring
  -- `H` does not vanish on `Re s ≥ 1`.
  have hH0 {s : ℂ} (hs : 1 ≤ s.re) : H s ≠ 0 := by
    rcases hs.lt_or_eq with hs | hs
    · rw [hHζ hs]
      exact mul_ne_zero (hsub hs) (dedekindZeta_ne_zero_of_one_lt_re hs)
    rcases eq_or_ne s 1 with rfl | hs1
    · simpa [H, ρ] using dedekindZeta_residue_ne_zero K
    -- Elsewhere on the line, `H(s) / (s - 1)` is a continuation of `ζ_K` differentiable at `s`.
    have hne := ne_zero_of_eqOn_dedekindZeta (K := K) (f := fun z ↦ H z / (z - 1)) hs.symm hs1
      ((hH.differentiableAt (hUs hs.le)).div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hs1))
      fun z (hz : 1 < z.re) ↦ by simp only [hHζ hz, mul_div_cancel_left₀ _ (hsub hz)]
    exact fun h ↦ hne (by simp [h])
  refine ⟨fun s ↦ -logDeriv H s, ?_, fun s hs ↦ ?_⟩
  · simp only [logDeriv_apply]
    exact (((hH.deriv hU).continuousOn.mono
      (setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K)).div
      (hH.continuousOn.mono (setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K))
      fun _ hs ↦ hH0 hs).neg
  -- On `Re s > 1`, `ζ_K = H / (s - 1)` near `s`, so `ζ_K'/ζ_K = H'/H - 1 / (s - 1)`.
  have hL : logDeriv (dedekindZeta K) s = logDeriv (H / fun z ↦ z - 1) s :=
    (logDeriv_congr_nhds <| eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs) fun z (hz : 1 < z.re) ↦ by
        simp only [Pi.div_apply, hHζ hz, mul_div_cancel_left₀ _ (hsub hz)]).eq_of_nhds
  dsimp only
  rw [neg_div, ← logDeriv_apply, hL, logDeriv_div (g := fun z ↦ z - 1) s (hH0 hs.le) (hsub hs)
    (hH.differentiableAt (hUs hs.le)) (differentiableAt_id.sub_const 1), logDeriv_apply (· - 1),
    deriv_sub_const, deriv_id'']
  ring

end TauCeti
