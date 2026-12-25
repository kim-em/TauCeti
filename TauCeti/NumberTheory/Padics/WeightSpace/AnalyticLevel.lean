/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.NumberTheory.Padics.WeightSpace.LocallyAlgebraic
import TauCeti.NumberTheory.Padics.Exp.IntegralSeries
import TauCeti.NumberTheory.Padics.Exp.Disc
import TauCeti.RingTheory.PowerSeries.Restricted.ModuleSubst
import Mathlib.Analysis.Normed.Algebra.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# The analytic level of a weight

Put $`q = p^k` with {forward_lean}`k = TauCeti.padicUnitsDepth p`, let $`\gamma = \exp q` be the
generator of $`1 + q\mathbb{Z}_p`, and let $`r_j = p^{-1 / ((p - 1) p^j)}` be the radii
{forward_lean}`TauCeti.amiceRadius p j`, so that $`r_0 = p^{-1 / (p - 1)}` is the radius of
convergence of the $`p`-adic exponential. A weight $`\kappa : \mathbb{Z}_p^x \to K^x` has coordinate
$`T_{\kappa} = \kappa(\gamma) - 1`, and on $`1 + q\mathbb{Z}_p` it is the binomial character
$`\exp(q s) \mapsto (1 + T_{\kappa})^s` of the logarithmic coordinate $`s \in \mathbb{Z}_p`
({name}`TauCeti.WeightSpace.principalChar`).

For $`h = k + j`, analyticity of $`\kappa` on the discs of level $`h` of $`\mathbb{Z}_p^x` is
governed by the condition $`\|\kappa(\exp (p^h)) - 1\| < r_0`; this file studies that condition.
Here $`\exp (p^h) = \gamma^{p^j}` ({name}`TauCeti.coe_padicUnitsGenerator_pow_prime_pow`). For a
multiplicative ultrametric norm the following are equivalent:

* $`\|\kappa(\exp (p^h)) - 1\| < r_0`;
* $`\|T_{\kappa}\| < r_j = p^{-q / (p^h (p - 1))}`
  ({forward}`TauCeti.WeightSpace.norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff`);
* when the coefficients are complete, the character $`s \mapsto \kappa(\exp(q s))` is analytic on
  the discs of level $`j` of the logarithmic coordinate $`s \in \mathbb{Z}_p`
  ({forward}`TauCeti.WeightSpace.exists_eval_eq_principalChar_iff`);
* when the coefficients are complete, $`\kappa` itself is analytic on the unit discs of level $`h`,
  the cosets of $`1 + p^h\mathbb{Z}_p` in $`\mathbb{Z}_p^x`: it agrees on $`\mathbb{Z}_p^x` with the
  evaluation of a vector of the analytic stage $`\operatorname{LA}_h(K)`
  ({forward}`TauCeti.WeightSpace.exists_eval_eq_weight_iff`).

The first equivalence is {name}`TauCeti.norm_one_add_pow_sub_one_lt_iff` applied to
$`t = T_{\kappa}`, since $`\kappa(\gamma^{p^j}) = (1 + T_{\kappa})^{p^j}`; the second is Amice's
criterion {name}`TauCeti.AnalyticStage.exists_eval_eq_addChar_iff` for additive characters.

The third passes between the unit discs and the logarithmic coordinate. For any complete ultrametric
normed $`\mathbb{Z}_p`-algebra, multiplicative or not, $`\kappa` is analytic on the unit discs of
level $`h = k + j` exactly when its principal part at depth $`j`, $`s \mapsto \kappa(\exp(p^h s))`,
is analytic on all of $`\mathbb{Z}_p`
({forward}`TauCeti.WeightSpace.exists_eval_eq_iff_exists_eval_eq_principalChar_mul`). On the disc of
a unit $`a`, write $`x = a (1 + p^h v)`; then $`\kappa(x) = \kappa(a) \kappa(\exp (p^h \sigma(v)))`
with $`\sigma(v) = \log(1 + p^h(v)) / p^h`, and conversely
$`\kappa(\exp(p^h s)) = \kappa(1 + p^h \tau(s))` with $`\tau(s) = (\exp(p^h(s)) - 1) / p^h`. Because
$`h \ge k`, both changes of variable are restricted series with coefficients in $`\mathbb{Z}_p`
({name}`TauCeti.exists_isRestricted_pow_mul_evalAt_eq_log`,
{name}`TauCeti.exists_isRestricted_one_add_pow_mul_evalAt_eq_exp`), and substituting such a series
into a restricted series gives a restricted series ({name}`PowerSeries.hasSum_pow_smul_substCoeff`).
The principal part at depth $`j` is the binomial character of $`\kappa(\gamma^{p^j}) - 1`, so
Amice's criterion at level $`0` and the first equivalence finish the proof.

The level must be a unit level $`h \ge k`: at $`p = 2`, the sign weight
$`x \mapsto \varepsilon(x \bmod 4)` has coordinate $`0`, but it is not analytic on the single unit
disc $`1 + 2\mathbb{Z}_2` of level $`1`, since a restricted series that takes the value $`1` at
infinitely many points of $`\mathbb{Z}_2` is constant (Strassmann's theorem).

For field-valued weights, $`\|T_{\kappa}\| < 1` and $`r_j \to 1`, so every weight satisfies these
conditions at all large levels
({forward}`TauCeti.WeightSpace.eventually_norm_coord_lt_amiceRadius`). The same holds over every
complete ultrametric normed $`\mathbb{Z}_p`-algebra with multiplicative norm that is also a normed
$`\mathbb{Q}_p`-module ($`\|r \cdot x\| = \|r\| \|x\|`), so such a weight is analytic on the unit
discs of all large levels ({forward}`TauCeti.WeightSpace.eventually_exists_eval_eq_weight`). For
locally algebraic weights the level is controlled by the conductor:

* if $`\psi` is trivial on $`1 + p^{k + j} \mathbb{Z}_p`, then the weight $`x \mapsto x^m \psi(x)`
  satisfies the condition at level $`k + j`, for every $`m \in \mathbb{Z}`
  ({forward}`TauCeti.WeightSpace.norm_coord_inclusion_zpow_mul_lt_amiceRadius`). This includes the
  trivial finite-order character and the smallest level $`h = k`;
* if $`\kappa` has exact conductor $`p^{k + j + 1}`, then $`\|T_{\kappa}\| = r_j`
  ({name}`TauCeti.WeightSpace.norm_coord_eq_rpow`), so the condition holds at level $`k + i` exactly
  when $`j < i` ({forward}`TauCeti.WeightSpace.norm_coord_lt_amiceRadius_iff`): the conductor bound
  is sharp.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §§I.3–I.4 and §I.6.
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §§3–4.
-/

public section

open Filter Topology

namespace TauCeti.WeightSpace

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Analyticity on the unit discs and in the logarithmic coordinate -/

section UnitDiscs

/-- The principal unit $`\exp(q(p^j, s))` is $`\exp (p^{k + j} s)`, where $`q = p^k`. -/
private theorem coe_unitsPrincipalLogEquiv_symm_pow_mul (j : ℕ) (s : ℤ_[p]) :
    ((((unitsPrincipalLogEquiv p).symm (.ofAdd ((p : ℤ_[p]) ^ j * s)) : ℤ_[p]ˣ) : ℤ_[p]) :
      ℚ_[p]) = NormedSpace.exp ((p : ℚ_[p]) ^ (padicUnitsDepth p + j) * s) := by
  rw [coe_unitsPrincipalLogEquiv_symm_apply, toAdd_ofAdd, pow_add, mul_assoc]
  simp

variable {K : Type*} [NormedRing K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]
  (S : Type*) [Semiring S] [Module S K] [ContinuousConstSMul S K] [SMulCommClass ℤ_[p] S K]

/-- If {lean}`κ` is analytic on the cosets of $`1 + p^m \mathbb{Z}_p`, $`m = k + j`, then the
principal part at depth {lean}`j` is analytic on $`\mathbb{Z}_p`:
$`\kappa(\exp(p^m s)) = \kappa(1 + p^m \tau(s))` is the expansion of {lean}`κ` on the disc of $`1`,
composed with the integral series $`\tau(s) = (\exp(p^m(s)) - 1) / p^m`. -/
private theorem exists_eval_eq_principalChar_mul_of_eval_eq {κ : WeightSpace p K} {j m : ℕ}
    (hm_def : padicUnitsDepth p + j = m) (hm0 : m ≠ 0) {τ : PowerSeries ℤ_[p]}
    (hτ : τ.IsRestricted 1)
    (hτev : ∀ s : ℤ_[p],
      1 + (p : ℚ_[p]) ^ m * ((τ.evalAt s : ℤ_[p]) : ℚ_[p]) = NormedSpace.exp ((p : ℚ_[p]) ^ m * s))
    {f : AnalyticStage p m K} (hf : ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x) :
    ∃ g : AnalyticStage p 0 K, ∀ s : ℤ_[p],
      AnalyticStage.eval S g s = κ.principalChar ((p : ℤ_[p]) ^ j * s) := by
  have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow hm0 hp.out.one_lt⟩
  have hc := AnalyticStage.tendsto_apply_mk f 1
  have hτc := PowerSeries.tendsto_substCoeff hτ hc
  refine ⟨AnalyticStage.ofDiscs (fun _ ↦ τ.substCoeff fun n ↦ f (1, n)) (fun _ ↦ hτc),
    fun s ↦ ?_⟩
  have hg := AnalyticStage.hasSum_eval_zero S
    (AnalyticStage.ofDiscs (fun _ ↦ τ.substCoeff fun n ↦ f (1, n)) (fun _ ↦ hτc)) s
  simp only [AnalyticStage.ofDiscs_apply] at hg
  rw [hg.unique (PowerSeries.hasSum_pow_smul_substCoeff hτ hc s)]
  -- The principal unit `exp (pᵐ s)` is `1 + pᵐ τ(s)`, a point of the disc of `1`.
  have hX : (((unitsPrincipalLogEquiv p).symm (.ofAdd ((p : ℤ_[p]) ^ j * s)) : ℤ_[p]ˣ) :
      ℤ_[p]) = ((1 : ZMod (p ^ m)).val : ℤ_[p]) + (p : ℤ_[p]) ^ m * τ.evalAt s := by
    refine PadicInt.ext ?_
    rw [ZMod.val_one, coe_unitsPrincipalLogEquiv_symm_pow_mul, hm_def, ← hτev]
    simp
  rw [principalChar_apply, ← hf, hX]
  exact (AnalyticStage.hasSum_eval_natCast_val_add_mul S f 1 _).tsum_eq

/-- A point $`U + p^m w` of the disc of a unit {lean}`U`, $`m = k + j`, is $`U (1 + p^m v)` with
$`v = U^{-1} w`, and $`1 + p^m v = \exp (p^m \sigma(v))` is the principal unit with logarithmic
coordinate $`p^j \sigma(v)`, where $`p^m \sigma(v) = \log(1 + p^m v)`. -/
private theorem eq_mul_unitsPrincipalLogEquiv_symm {j m : ℕ} (hm_def : padicUnitsDepth p + j = m)
    (hm : 1 < (p - 1) * m) {σ : PowerSeries ℤ_[p]}
    (hσev : ∀ w : ℤ_[p],
      (p : ℚ_[p]) ^ m * ((σ.evalAt w : ℤ_[p]) : ℚ_[p]) = NormedSpace.log (1 + (p : ℚ_[p]) ^ m * w))
    {x U : ℤ_[p]ˣ} {w : ℤ_[p]} (hx : (U : ℤ_[p]) + (p : ℤ_[p]) ^ m * w = x) :
    x = U * ((unitsPrincipalLogEquiv p).symm
      (.ofAdd ((p : ℤ_[p]) ^ j * σ.evalAt ((U⁻¹ : ℤ_[p]ˣ).val * w))) : ℤ_[p]ˣ) := by
  set v := (U⁻¹ : ℤ_[p]ˣ).val * w
  have hY : (((unitsPrincipalLogEquiv p).symm (.ofAdd ((p : ℤ_[p]) ^ j * σ.evalAt v)) :
      ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ m * v := by
    refine PadicInt.ext ?_
    rw [coe_unitsPrincipalLogEquiv_symm_pow_mul, hm_def, hσev,
      exp_log_of_norm_sub_one_lt (p := p)]
    · simp
    rw [add_sub_cancel_left]
    exact norm_p_pow_mul_lt_amiceRadius_zero hm v
  refine Units.ext ?_
  rw [Units.val_mul, hY, ← hx]
  linear_combination (-((p : ℤ_[p]) ^ m * w)) * Units.mul_inv U

/-- If the principal part of {lean}`κ` at depth {lean}`j` is analytic on $`\mathbb{Z}_p`, then
{lean}`κ` is analytic on the cosets of $`1 + p^m \mathbb{Z}_p`, $`m = k + j`: on the disc of a unit
$`a`, $`\kappa(a (1 + p^m v)) = \kappa(a) \kappa(\exp(p^m \sigma(v)))`, with the integral series
$`\sigma(v) = \log(1 + p^m(v)) / p^m` and $`v = a^{-1} w`. -/
private theorem exists_eval_eq_of_eval_eq_principalChar_mul {κ : WeightSpace p K} {j m : ℕ}
    (hm_def : padicUnitsDepth p + j = m) (hm : 1 < (p - 1) * m) {σ : PowerSeries ℤ_[p]}
    (hσ : σ.IsRestricted 1)
    (hσev : ∀ w : ℤ_[p],
      (p : ℚ_[p]) ^ m * ((σ.evalAt w : ℤ_[p]) : ℚ_[p]) = NormedSpace.log (1 + (p : ℚ_[p]) ^ m * w))
    {g : AnalyticStage p 0 K}
    (hg : ∀ s : ℤ_[p], AnalyticStage.eval S g s = κ.principalChar ((p : ℤ_[p]) ^ j * s)) :
    ∃ f : AnalyticStage p m K, ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x := by
  classical
  have hc := AnalyticStage.tendsto_apply_mk g 0
  have hres : ∀ u : ℤ_[p]ˣ, (PowerSeries.rescale (u⁻¹ : ℤ_[p]ˣ).val σ).IsRestricted 1 :=
    fun u ↦ hσ.rescale_of_le zero_le_one (by simp)
  -- On the disc of a unit `a`, the coefficients of `w ↦ κ(a) κ(exp (pᵐ σ(a⁻¹ w)))`; on the other
  -- discs, zero.
  set d : ZMod (p ^ m) → ℕ → K := fun a ↦
    if hu : IsUnit (a.val : ℤ_[p]) then fun n ↦ (κ hu.unit : K) *
      (PowerSeries.rescale (hu.unit⁻¹ : ℤ_[p]ˣ).val σ).substCoeff (fun n ↦ g (0, n)) n
    else 0 with hd_def
  have hdu : ∀ a (hu : IsUnit (a.val : ℤ_[p])), d a = fun n ↦ (κ hu.unit : K) *
      (PowerSeries.rescale (hu.unit⁻¹ : ℤ_[p]ˣ).val σ).substCoeff (fun n ↦ g (0, n)) n :=
    fun a hu ↦ by rw [hd_def]; exact dite_eq_left hu
  have hd : ∀ a, Tendsto (d a) cofinite (𝓝 0) := fun a ↦ by
    by_cases hu : IsUnit (a.val : ℤ_[p])
    · rw [hdu a hu, ← mul_zero (κ hu.unit : K)]
      exact (PowerSeries.tendsto_substCoeff (hres hu.unit) hc).const_mul _
    · have hda : d a = 0 := by rw [hd_def]; exact dite_eq_right hu
      rw [hda]
      exact tendsto_const_nhds
  refine ⟨AnalyticStage.ofDiscs d hd, fun x ↦ ?_⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  set a := PadicInt.toZModPow m (x : ℤ_[p])
  have hu := PadicInt.isUnit_natCast_val_toZModPow hm0 x
  generalize hw : ((PadicInt.discHomeomorph p m).symm (x : ℤ_[p])).2 = w
  have hx : (a.val : ℤ_[p]) + (p : ℤ_[p]) ^ m * w = x := by
    rw [← hw]
    exact PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm m (x : ℤ_[p])
  generalize hU : hu.unit = U
  have hUa : (U : ℤ_[p]) = a.val := by rw [← hU, IsUnit.unit_spec]
  generalize hv : (U⁻¹ : ℤ_[p]ˣ).val * w = v
  have hxUY := eq_mul_unitsPrincipalLogEquiv_symm hm_def hm hσev (hUa ▸ hx)
  rw [hv] at hxUY
  -- Compare the two expansions of `κ` on the disc of `a`.
  have hev := (PowerSeries.hasSum_pow_smul_substCoeff (hres U) hc w).mul_left (κ U : K)
  rw [PowerSeries.evalAt_rescale, smul_eq_mul, hv, (AnalyticStage.hasSum_eval_zero S g _).tsum_eq,
    hg, principalChar_apply] at hev
  have hsum := AnalyticStage.hasSum_eval_apply S (AnalyticStage.ofDiscs d hd) x
  rw [hw] at hsum
  rw [hsum.unique (hev.congr_fun fun n ↦ ?_), hxUY, map_mul κ, Units.val_mul]
  rw [AnalyticStage.ofDiscs_apply, hdu a hu, hU, mul_smul_comm]

/-- *Analyticity on the unit discs is analyticity in the logarithmic coordinate.* Let $`q = p^k`
with {forward_lean}`k = padicUnitsDepth p`. A weight {lean}`κ` with values in a complete ultrametric
normed $`\mathbb{Z}_p`-algebra agrees on $`\mathbb{Z}_p^x` with the evaluation of a vector of the
analytic stage $`\operatorname{LA}_{k+j}(K)`, that is, it is analytic on the cosets of
$`1 + p^{k + j} \mathbb{Z}_p`, exactly when its principal part at depth {lean}`j`,
$`s \mapsto \kappa(\exp (p^{k + j} s))`, is the evaluation of a vector of $`\operatorname{LA}_0(K)`,
that is, it is analytic on all of $`\mathbb{Z}_p`. The norm need not be multiplicative. -/
theorem exists_eval_eq_iff_exists_eval_eq_principalChar_mul (κ : WeightSpace p K) (j : ℕ) :
    (∃ f : AnalyticStage p (padicUnitsDepth p + j) K,
        ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x) ↔
      ∃ g : AnalyticStage p 0 K, ∀ s : ℤ_[p],
        AnalyticStage.eval S g s = κ.principalChar ((p : ℤ_[p]) ^ j * s) := by
  have hm : 1 < (p - 1) * (padicUnitsDepth p + j) :=
    one_lt_sub_one_mul_padicUnitsDepth.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hm0 : padicUnitsDepth p + j ≠ 0 := (padicUnitsDepth_pos (p := p)).trans_le
    (Nat.le_add_right _ _) |>.ne'
  -- Name the level `m = k + j`, so that the changes of variable are stated at `pᵐ`.
  generalize hm_def : padicUnitsDepth p + j = m at hm hm0 ⊢
  obtain ⟨σ, hσ, hσev⟩ := exists_isRestricted_pow_mul_evalAt_eq_log hm
  obtain ⟨τ, hτ, hτev⟩ := exists_isRestricted_one_add_pow_mul_evalAt_eq_exp hm
  exact ⟨fun ⟨f, hf⟩ ↦ exists_eval_eq_principalChar_mul_of_eval_eq S hm_def hm0 hτ hτev hf,
    fun ⟨g, hg⟩ ↦ exists_eval_eq_of_eval_eq_principalChar_mul S hm_def hm hσ hσev hg⟩

end UnitDiscs

section NormMulClass

variable {K : Type*} [NormedRing K] [NormMulClass K] [NormOneClass K] [Module ℚ_[p] K]
  [NormSMulClass ℚ_[p] K] [IsUltrametricDist K]

/-- *The analytic level of a weight in terms of its coordinate.* For a multiplicative
ultrametric norm, $`\|\kappa(\gamma^{p^j}) - 1\| < r_0` exactly when $`\|T_{\kappa}\| < r_j`. Here
$`\gamma^{p^j} = \exp (p^{k + j})`, where $`q = p^k`, and $`r_j = p^{-q / (p^{k + j} (p - 1))}`.
-/
theorem norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff (κ : WeightSpace p K) (j : ℕ) :
    ‖(κ (padicUnitsGenerator p ^ p ^ j) : K) - 1‖ < amiceRadius p 0 ↔
      ‖κ.coord‖ < amiceRadius p j := by
  rw [apply_padicUnitsGenerator_pow, norm_one_add_pow_sub_one_lt_iff]

variable [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [CompleteSpace K]
  (S : Type*) [Semiring S] [Module S K] [ContinuousConstSMul S K] [SMulCommClass ℤ_[p] S K]

/-- *Analyticity of the principal part of a weight.* For complete coefficients with a multiplicative
ultrametric norm, the character $`s \mapsto \kappa(\exp(q s))` of $`\mathbb{Z}_p` is the evaluation
of a coefficient vector in the analytic stage $`\operatorname{LA}_j(K)` exactly when
$`\|T_{\kappa}\| < r_j`. -/
theorem exists_eval_eq_principalChar_iff (κ : WeightSpace p K) {j : ℕ} :
    (∃ f : AnalyticStage p j K, ⇑(AnalyticStage.eval S f) = κ.principalChar) ↔
      ‖κ.coord‖ < amiceRadius p j := by
  rw [principalChar_eq_addChar_of_value_at_one]
  exact AnalyticStage.exists_eval_eq_addChar_iff S κ.tendsto_coord_pow

/-- *The analytic level of a weight on the units.* Let {lean}`K` be a complete ultrametric normed
$`\mathbb{Z}_p`-algebra with multiplicative norm that is also a normed $`\mathbb{Q}_p`-module
($`\|r \cdot x\| = \|r\| \|x\|`), such as a complete normed field over $`\mathbb{Q}_p`, let
$`q = p^k` with {forward_lean}`k = padicUnitsDepth p`, and let {lean}`κ` be a {lean}`K`-valued
weight. Then {lean}`κ` agrees on $`\mathbb{Z}_p^x` with the evaluation of a vector of the analytic
stage $`\operatorname{LA}_{h+k}(K)`, that is, {lean}`κ` is analytic on the cosets of
$`1 + p^{h + k} \mathbb{Z}_p`, exactly when $`\|T_{\kappa}\| < r_h`, equivalently
$`\|\kappa(\exp (p^{h + k})) - 1\| < r_0`
({name}`TauCeti.WeightSpace.norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff`). The stage level is
the unit level $`h + k`, while the radius is that of the principal level {lean}`h`. -/
theorem exists_eval_eq_weight_iff (h : ℕ) (κ : WeightSpace p K) :
    (∃ f : AnalyticStage p (h + padicUnitsDepth p) K,
        ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x) ↔
      ‖κ.coord‖ < amiceRadius p h := by
  have hr := κ.tendsto_apply_padicUnitsGenerator_pow_sub_one_pow h
  calc
    -- Pass to the principal part at depth `h` by the change of variable on the unit discs,
    -- after writing the stage level `h + k` as `k + h`, the form used by the helper.
    _ ↔ ∃ g : AnalyticStage p 0 K, ∀ s : ℤ_[p],
          AnalyticStage.eval S g s = κ.principalChar ((p : ℤ_[p]) ^ h * s) := by
      rw [Nat.add_comm h]
      exact exists_eval_eq_iff_exists_eval_eq_principalChar_mul S κ h
    -- The principal part at depth `h` is the binomial character of `κ(γ ^ (p ^ h)) - 1`.
    _ ↔ ∃ g : AnalyticStage p 0 K, ⇑(AnalyticStage.eval S g) =
          PadicInt.addChar_of_value_at_one ((κ (padicUnitsGenerator p ^ p ^ h) : K) - 1) hr := by
      simp only [funext_iff, principalChar_pow_mul_eq_addChar_of_value_at_one]
    -- Amice's criterion at level `0`.
    _ ↔ ‖(κ (padicUnitsGenerator p ^ p ^ h) : K) - 1‖ < amiceRadius p 0 :=
      AnalyticStage.exists_eval_eq_addChar_iff S hr
    _ ↔ ‖κ.coord‖ < amiceRadius p h := norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff κ h

/-- *Every weight is analytic on the cosets of $`1 + p^{h + k} \mathbb{Z}_p` for all large $`h`*,
where $`q = p^k`: its coordinate has norm less than one, and the radii $`r_h` tend to one. -/
theorem eventually_exists_eval_eq_weight (κ : WeightSpace p K) :
    ∀ᶠ h in atTop, ∃ f : AnalyticStage p (h + padicUnitsDepth p) K,
      ∀ x : ℤ_[p]ˣ, AnalyticStage.eval S f x = κ x := by
  filter_upwards [tendsto_amiceRadius.eventually (lt_mem_nhds (norm_coord_lt_one κ))] with h hh
  exact (exists_eval_eq_weight_iff S h κ).mpr hh

end NormMulClass

/-- *Every field-valued weight has an analytic level.* Over a normed division ring that is a
normed $`\mathbb{Q}_p`-algebra, $`\|T_{\kappa}\| < r_j` for all large $`j`. -/
theorem eventually_norm_coord_lt_amiceRadius {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℚ_[p] K] (κ : WeightSpace p K) :
    ∀ᶠ j in atTop, ‖κ.coord‖ < amiceRadius p j :=
  tendsto_amiceRadius.eventually (lt_mem_nhds (norm_coord_lt_one_of_normedAlgebra κ))

section Field

variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- *The conductor bound for locally algebraic weights.* If {lean}`ψ` is trivial on
$`1 + p^{k + j} \mathbb{Z}_p`, where $`q = p^k`, then for every $`m \in \mathbb{Z}` the coordinate
of the weight $`x \mapsto x^m \psi(x)` satisfies $`\|T\| < r_j`: the weight satisfies the
analyticity condition at every level $`h \ge k` at which {lean}`ψ` is trivial on
$`1 + p^h\mathbb{Z}_p`. -/
theorem norm_coord_inclusion_zpow_mul_lt_amiceRadius (m : ℤ) {ψ : WeightSpace p K} {j : ℕ}
    (hψ : unitsPrincipal p (padicUnitsDepth p + j) ≤ ψ.toMonoidHom.ker) :
    ‖(inclusion K ^ m * ψ).coord‖ < amiceRadius p j := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have hu : padicUnitsGenerator p ^ p ^ j ∈ unitsPrincipal p (padicUnitsDepth p + j) :=
    pow_pow_mem_unitsPrincipal (padicUnitsDepth_pos p) padicUnitsGenerator_mem_unitsPrincipal j
  have hum := Subgroup.zpow_mem _ hu m
  -- `ψ` is trivial at `γ ^ (p ^ j)`, so the weight takes the value `(γ ^ (p ^ j)) ^ m` there,
  -- which is congruent to `1` modulo `p ^ (k + j)`.
  have hψu : ψ (padicUnitsGenerator p ^ p ^ j) = 1 := hψ hu
  rw [← norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff, mul_apply, hψu,
    mul_one, ContinuousMonoidHom.zpow_apply, ← map_zpow, norm_coe_inclusion_apply_sub_one]
  refine (mem_unitsPrincipal_iff_norm.mp hum).trans_lt
    (lt_of_le_of_lt ?_ (zpow_neg_lt_amiceRadius_zero one_lt_sub_one_mul_padicUnitsDepth))
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)

/-- *The analytic level of a weight of exact conductor $`p^{k + j + 1}`*, where $`q = p^k`:
$`\|T_{\kappa}\| < r_i` exactly when $`j < i`, so the weight satisfies the analyticity condition at
level $`k + i` exactly when $`k + i` is at least the exponent $`k + j + 1` of its conductor. -/
theorem norm_coord_lt_amiceRadius_iff (κ : WeightSpace p K) {i j : ℕ}
    (h : unitsPrincipal p (padicUnitsDepth p + j + 1) ≤ κ.toMonoidHom.ker)
    (h' : ¬unitsPrincipal p (padicUnitsDepth p + j) ≤ κ.toMonoidHom.ker) :
    ‖κ.coord‖ < amiceRadius p i ↔ j < i := by
  -- `norm_coord_eq_rpow` in radius notation: `‖T_κ‖ = r_j`.
  have hr : ‖κ.coord‖ = amiceRadius p j := by
    rw [norm_coord_eq_rpow κ h h', amiceRadius_def]
    push_cast [Nat.cast_sub hp.out.one_le]
    ring_nf
  rw [hr, strictMono_amiceRadius.lt_iff_lt]

end Field

end TauCeti.WeightSpace
