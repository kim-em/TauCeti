/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.Analysis.PSeries
public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Character
public import TauCeti.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`q`-expansion of Eisenstein series with character

For Dirichlet characters $`\psi` modulo $`u` and $`\varphi` modulo $`v` and a weight $`k \ge 3` with
$`\psi(-1) \varphi(-1) = (-1)^k`, we compute the $`q`-expansion of the Eisenstein series with
character
$`G_k^{\psi,\varphi}(z) = \sum_{(c, d) \in \mathbb{Z}^2} \psi(c) \varphi^{-1}(d) (c v z + d)^{-k}`
({name}`TauCeti.EisensteinSeries.charEisensteinSeriesMF`). Its constant coefficient is
$`\psi(0) \sum_{d \in \mathbb{Z}} \varphi^{-1}(d) d^{-k}`, and for $`n \ge 1` its $`n`-th
coefficient is $`2 (-2\pi i)^k / ((k-1)! v^k) \sum_{c m = n} \psi(c) \hat{\varphi}(m) m^{k-1}`,
where $`\hat{\varphi}(m) = \sum_{r \bmod v} \varphi^{-1}(r) e^{2\pi i r m / v}`. When $`\varphi` is
primitive, $`\hat{\varphi}(m) = g(\varphi^{-1}) \varphi(m)` with $`g(\varphi^{-1})` the Gauss sum,
so the $`n`-th coefficient is a constant multiple of the twisted divisor sum
$`\sigma_{k-1}^{\psi,\varphi}(n) = \sum_{d \mid n} \psi(n/d) \varphi(d) d^{k-1}`.

The analytic input is a Lipschitz formula along residue classes: for any
$`f \colon \mathbb{Z}/v\mathbb{Z} \to \mathbb{C}`,
$`\sum_{n \in \mathbb{Z}} f(n) (z + n)^{-k} = (-2\pi i)^k / ((k-1)! v^k) \sum_{m \ge 1} \mathcal{F}f(-m) m^{k-1} e^{2\pi i m z / v}`,
obtained by applying Mathlib's {name}`EisensteinSeries.qExpansion_identity_pnat` to each residue
class of $`n` modulo $`v`. The rows $`c` and $`-c` of $`G_k^{\psi,\varphi}` contribute equally by
the parity condition, the row $`c = 0` gives the constant term, and the remaining double series is
regrouped by $`n = c m` ({name}`HasSum.sum_divisorsAntidiagonal`).

This computation only uses that the series is the sum over $`c \in \mathbb{Z}` of its rows
$`\psi(c) \sum_d \varphi^{-1}(d) (c v z + d)^{-k}`, and the rows form a summable family for every
$`k \ge 2`. We therefore state it for any modular form whose values are these sums of rows
({forward}`TauCeti.EisensteinSeries.qExpansion_coeff_of_apply_eq_tsum_charRow`), so that it also
applies in weight two, where the double series does not converge absolutely.

The same Lipschitz formula gives the expansion of every weighted Eisenstein series
$`G_W(z) = \sum_{x \in \mathbb{Z}^2} W(x \bmod N) (x_0 z + x_1)^{-k}` of level $`\Gamma(N)` in
$`e^{2\pi i z / N}`
({forward}`TauCeti.EisensteinSeries.qExpansion_coeff_of_coe_eq_weightedEisensteinSeries`). Here no
parity condition relates the rows $`c` and $`-c`; they are folded together into the residue function
$`d \mapsto W(c, d) + (-1)^k W(-c, -d)`. Since slashing by $`\operatorname{SL}_2(\mathbb{Z})` only
changes the weight $`W`, this gives the expansions of $`G_W` at every cusp. The row-sum version
{forward (full := TauCeti.EisensteinSeries.qExpansion_coeff_of_apply_eq_tsum_weightedRow)}`qExpansion_coeff_of_apply_eq_tsum_weightedRow`
only requires convergence of the individual rows and of their sum, and also applies in weight two.

The coefficient-identification argument follows Mathlib's
{name}`EisensteinSeries.E_qExpansion_coeff`.

## Main definitions

* {forward}`TauCeti.EisensteinSeries.charRow`: the row
  $`\psi(c) \sum_d \varphi^{-1}(d) (c v z + d)^{-k}` of $`G_k^{\psi,\varphi}`.

## Main results

* {forward}`TauCeti.EisensteinSeries.qExpansion_identity_zmod`: the Lipschitz formula for a function
  of residues modulo $`v`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_coeff_of_hasSum_pnat`: the coefficients of a modular
  form whose difference from a constant is a double series $`\sum_{c, m \ge 1} K w(c, m) q^{c m}`.
* {forward}`TauCeti.EisensteinSeries.charRow_eq_zero_of_lt_two`: for $`k < 2` every row vanishes.
* {forward}`TauCeti.EisensteinSeries.summable_charRow`: the rows are summable (for $`k \ge 2` they
  decay exponentially, for $`k < 2` they vanish).
* {forward}`TauCeti.EisensteinSeries.qExpansion_coeff_of_apply_eq_tsum_charRow`,
  {forward}`TauCeti.EisensteinSeries.qExpansion_coeff_of_apply_eq_tsum_charRow_of_isPrimitive`: the
  coefficients of a modular form of weight $`k \ge 2` which is the sum of these rows.
* {forward}`TauCeti.EisensteinSeries.hasSum_charRow_charEisensteinSeriesMF`: for $`k \ge 3`,
  $`G_k^{\psi,\varphi}` is the sum of its rows.
* {forward}`TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff`: the coefficients of
  $`G_k^{\psi,\varphi}`.
* {forward}`TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff_of_isPrimitive`: for
  primitive $`\varphi`, the nonconstant coefficients are
  $`2 (-2\pi i)^k g(\varphi^{-1}) / ((k-1)! v^k)` times the twisted divisor sums.
* {forward}`TauCeti.EisensteinSeries.qExpansion_coeff_of_apply_eq_tsum_weightedRow`: the folded-row
  formula for weight $`k \ge 2`, without absolute convergence of the double series.
* {forward}`TauCeti.EisensteinSeries.qExpansion_coeff_of_coe_eq_weightedEisensteinSeries`: the
  coefficients at the period $`N` of a modular form whose values are those of a weighted Eisenstein
  series of weight $`k \ge 3`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.5,
  Theorem 4.5.1.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §7.1.
-/

public section

noncomputable section

open Complex ZMod EisensteinSeries ModularForm CongruenceSubgroup
open Matrix.SpecialLinearGroup (mapGL)
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauCeti.EisensteinSeries

/-! ### The Lipschitz formula along residue classes -/

variable {v : ℕ} [NeZero v]

/-- The point $`(z + r) / v` of the upper half-plane. -/
private def residuePoint (v : ℕ) [NeZero v] (z : ℍ) (r : ℕ) : ℍ :=
  ⟨((z : ℂ) + r) / v, by
    simpa [Complex.div_natCast_im] using div_pos z.coe_im_pos (Nat.cast_pos.mpr (NeZero.pos v))⟩

private lemma coe_residuePoint (z : ℍ) (r : ℕ) :
    (residuePoint v z r : ℂ) = ((z : ℂ) + r) / v :=
  rfl

/-- The Lipschitz formula along one residue class modulo {lean}`v`. -/
private lemma tsum_residue (z : ℍ) {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ∑' q : ℤ, ((z : ℂ) + (q * v + r : ℤ)) ^ (-(k : ℤ)) =
      (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' m : ℕ+,
        (m : ℂ) ^ (k - 1) * cexp (2 * π * I * residuePoint v z r) ^ (m : ℕ) := by
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have H := qExpansion_identity_pnat (k := k - 1) (by omega) (residuePoint v z r)
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at H
  have hterm (q : ℤ) : ((z : ℂ) + (q * v + r : ℤ)) ^ (-(k : ℤ)) =
      ((v : ℂ) ^ k)⁻¹ * (1 / ((residuePoint v z r : ℂ) + q) ^ k) := by
    have : (z : ℂ) + (q * v + r : ℤ) = v * ((residuePoint v z r : ℂ) + q) := by
      rw [coe_residuePoint]
      push_cast
      field_simp
      ring
    rw [this, zpow_neg, zpow_natCast, mul_pow, mul_inv, one_div]
  simp_rw [hterm, tsum_mul_left, H]
  field_simp

/-- *The Lipschitz formula along residue classes.* For a function {lean}`f` of residues modulo
{lean}`v`, a weight $`k \ge 2` and {lean}`z` in the upper half-plane,
$`\sum_{n \in \mathbb{Z}} f(n) (z + n)^{-k} = (-2\pi i)^k / ((k-1)! v^k) \sum_{m \ge 1} \mathcal{F}f(-m) m^{k-1} e^{2\pi i m z / v}`,
where $`\mathcal{F}f(-m) = \sum_{r \bmod v} f(r) e^{2\pi i r m / v}` is the discrete Fourier
transform of {lean}`f`. For $`v = 1` this is {lean}`f 0` times Mathlib's
{name}`EisensteinSeries.qExpansion_identity_pnat`.
-/
theorem qExpansion_identity_zmod (f : ZMod v → ℂ) {k : ℕ} (hk : 2 ≤ k) (z : ℍ) :
    ∑' n : ℤ, f n * ((z : ℂ) + n) ^ (-(k : ℤ)) =
      (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' m : ℕ+,
        𝓕 f (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) * cexp (2 * π * I * z / v) ^ (m : ℕ) := by
  -- the series converges absolutely, as `f` is bounded
  have hS : Summable fun n : ℤ ↦ f n * ((z : ℂ) + n) ^ (-(k : ℤ)) := by
    have h0 : Summable fun n : ℤ ↦ ‖((z : ℂ) + n) ^ (-(k : ℤ))‖ :=
      summable_norm_iff.mpr <| (linear_right_summable (z : ℂ) 1 (k := k) (by omega)).congr
        fun n ↦ by simp [zpow_neg]
    refine (h0.mul_left (∑ x, ‖f x‖)).of_norm_bounded fun n ↦ ?_
    rw [norm_mul]
    gcongr
    exact Finset.single_le_sum (f := fun x ↦ ‖f x‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ _)
  -- split `n = q v + r` according to the residue `r` of `n` modulo `v`
  let e : Fin v × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv v).symm
  have he (p : Fin v × ℤ) : e p = p.2 * v + (p.1 : ℕ) := by
    simp [e]
  have hprod := (e.summable_iff.mpr hS).tsum_prod
  simp only [Function.comp_def] at hprod
  rw [← e.tsum_eq, hprod, tsum_fintype]
  simp_rw [he]
  have hf (r : Fin v) (q : ℤ) : f ((q * v + (r : ℕ) : ℤ) : ZMod v) = f ((r : ℕ) : ZMod v) := by
    push_cast
    simp
  simp_rw [hf, tsum_mul_left, tsum_residue z hk]
  have hsum (r : Fin v) : Summable fun m : ℕ+ ↦
      (m : ℂ) ^ (k - 1) * cexp (2 * π * I * residuePoint v z (r : ℕ)) ^ (m : ℕ) := by
    have := (summable_pow_mul_cexp (k - 1) 1 (residuePoint v z r)).comp_injective
      PNat.coe_injective
    simpa [Function.comp_def] using this
  simp_rw [mul_left_comm (f _), ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun r _ ↦ ((hsum r).mul_left (f r)).mul_left _]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  -- the residue `r` contributes the additive character `r m / v` to the exponential
  have hexp (r : Fin v) : cexp (2 * π * I * residuePoint v z (r : ℕ)) ^ (m : ℕ) =
      stdAddChar (-(((r : ℕ) : ZMod v) * -(m : ZMod v))) * cexp (2 * π * I * z / v) ^ (m : ℕ) := by
    have hrm : -(((r : ℕ) : ZMod v) * -(m : ZMod v)) = (((r : ℕ) * m : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hrm, stdAddChar_coe, coe_residuePoint, ← Complex.exp_natCast_mul,
      ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hbij : Function.Bijective fun r : Fin v ↦ ((r : ℕ) : ZMod v) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun j ↦ ⟨⟨j.val, j.val_lt⟩, by simp⟩, by simp [ZMod.card]⟩
  rw [dft_apply, Finset.sum_mul, Finset.sum_mul,
    ← Fintype.sum_bijective _ hbij (fun r : Fin v ↦ _) _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hexp, smul_eq_mul]
  ring

/-! ### Reading coefficients off a double series -/

/-- *Reading $`q`-coefficients off a double series.* If $`f \tau - V` is the sum over $`c, k \ge 1`
of $`K w(c, k) q_h^{c k}`, then the constant $`q_h`-coefficient of {lean}`f` is {lean}`V` and for
$`n \ge 1` its {lean}`n`-th coefficient is $`K \sum_{c k = n} w(c, k)`: the double series is
regrouped by $`n = c k` ({name}`HasSum.sum_divisorsAntidiagonal`). Every Eisenstein series expansion
in this file and in weight one is read off through this. -/
theorem qExpansion_coeff_of_hasSum_pnat {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [ModularFormClass F Γ k] {f : F} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (V K : ℂ) (w : ℕ → ℕ → ℂ)
    (hf : ∀ τ : ℍ, HasSum (fun p : ℕ+ × ℕ+ ↦
      K * w p.1 p.2 * Function.Periodic.qParam h τ ^ ((p.1 : ℕ) * p.2)) (f τ - V)) (n : ℕ) :
    (qExpansion h f).coeff n =
      if n = 0 then V else K * ∑ x ∈ n.divisorsAntidiagonal, w x.1 x.2 := by
  set a : ℕ → ℂ := fun n ↦ ∑ x ∈ n.divisorsAntidiagonal, w x.1 x.2 with ha
  refine (ModularFormClass.qExpansion_coeff_unique (c := fun n ↦ if n = 0 then V else K * a n)
    hh hΓ (fun τ ↦ ?_) n).symm
  set q := Function.Periodic.qParam h τ
  -- regroup the double series by `n = c k`; each group carries `q ^ n`
  have hgroup (n : ℕ+) : ∑ x ∈ (n : ℕ).divisorsAntidiagonal, K * w x.1 x.2 * q ^ (x.1 * x.2) =
      K * a n * q ^ (n : ℕ) := by
    rw [ha, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
  have H := (hf τ).sum_divisorsAntidiagonal (f := fun c k ↦ K * w c k * q ^ (c * k))
  simp_rw [hgroup] at H
  have H' := (hasSum_pnat_iff (f := fun n : ℕ ↦ K * a n * q ^ n)).mp H
  convert! H'.add (hasSum_ite_eq 0 V) using 1
  · ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [a]
    · simp [hm]
  · simp [a]

/-! ### The Eisenstein series with character -/

section Character

variable {u v N : ℕ} [NeZero v] [NeZero N] (ψ : DirichletCharacter ℂ u)
  (φ : DirichletCharacter ℂ v) {k : ℕ}

omit [NeZero v] in
/-- The row {lean}`c` of the Eisenstein series with character $`G_k^{\psi,\varphi}`, weighted by
$`\psi(c)`: $`\psi(c) \sum_{d \in \mathbb{Z}} \varphi^{-1}(d) (c v z + d)^{-k}`. For $`k \ge 2` the
rows are summable ({forward}`summable_charRow`), and $`G_k^{\psi,\varphi}(z)` is their sum: for
$`k \ge 3` when $`u v \mid N` ({forward}`hasSum_charRow_charEisensteinSeriesMF`), and for $`k = 2`,
where the double series does not converge absolutely, when {lean}`ψ` and {lean}`φ` are not both
trivial
({name (scope := "TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.QExpansion")}`TauCeti.EisensteinSeries.hasSum_charRow_charG2MF`).
-/
def charRow (k : ℕ) (z : ℍ) (c : ℤ) : ℂ :=
  ψ c * ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ))

omit [NeZero v] in
lemma charRow_def (k : ℕ) (z : ℍ) (c : ℤ) :
    charRow ψ φ k z c = ψ c * ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) :=
  (rfl)

omit [NeZero v] in
/-- The weights $`\psi(a) \varphi^{-1}(b)` of the Eisenstein series with character have norm at most
$`1`. -/
lemma norm_apply_mul_inv_apply_le_one (a : ZMod u) (b : ZMod v) : ‖ψ a * φ⁻¹ b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (DirichletCharacter.norm_le_one _ _) (DirichletCharacter.norm_le_one _ _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- *Only the rows $`v c` contribute.* Weight the term $`(c, d)` of the Eisenstein series by
$`\psi(c / v) \varphi^{-1}(d)` if $`v \mid c` and by $`0` otherwise. The row $`a` of the weighted
double series vanishes unless $`v \mid a`, and its row $`v c` is {forward_lean}`charRow ψ φ k z c`,
so its rows sum to {lean}`s` exactly when the {forward_lean}`charRow ψ φ k z c` do. -/
lemma hasSum_charRow_iff (k : ℕ) (z : ℍ) {s : ℂ} :
    HasSum (charRow ψ φ k z) s ↔ HasSum (fun c : ℤ ↦ ∑' d : ℤ,
      (if (v : ℤ) ∣ c then ψ ((c / v : ℤ) : ZMod u) * φ⁻¹ (d : ZMod v) else 0) *
        eisSummand k ![c, d] z) s := by
  have hv : (v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne v)
  set R : ℤ → ℂ := fun c ↦ ∑' d : ℤ,
    (if (v : ℤ) ∣ c then ψ ((c / v : ℤ) : ZMod u) * φ⁻¹ (d : ZMod v) else 0) *
      eisSummand k ![c, d] z with hR
  have hRv : R ∘ (fun c : ℤ ↦ (v : ℤ) * c) = charRow ψ φ k z := by
    ext c
    simp [charRow_def, hR, eisSummand, Int.mul_ediv_cancel_left _ hv, ← tsum_mul_left, mul_assoc]
  rw [← hRv]
  refine (mul_right_injective₀ hv).hasSum_iff fun a ha ↦ ?_
  have hdvd : ¬ (v : ℤ) ∣ a := fun ⟨c, hc⟩ ↦ ha ⟨c, hc.symm⟩
  simp [hR, hdvd]

omit [NeZero v] in
/-- Negating the row index {lean}`c` multiplies the row sum by $`\varphi^{-1}(-1) (-1)^k`. -/
private lemma tsum_row_neg (z : ℍ) (c : ℤ) :
    ∑' d : ℤ, φ⁻¹ d * (((v * -c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) =
      φ⁻¹ (-1) * (-1) ^ k * ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) := by
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  have h : ((v * -c : ℤ) : ℂ) * z + ((-d : ℤ) : ℂ) = -(((v * c : ℤ) : ℂ) * z + d) := by
    push_cast
    ring
  rw [Equiv.neg_apply, h, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_pow, mul_inv,
    Int.cast_neg, ← neg_one_mul (d : ZMod v), map_mul]
  have h1 : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by
    rw [← inv_pow]
    norm_num
  rw [h1]
  ring

omit [NeZero v] in
/-- The row $`c = 0` is $`\psi(0) \sum_{d \in \mathbb{Z}} \varphi^{-1}(d) d^{-k}`. -/
@[simp]
lemma charRow_zero (k : ℕ) (z : ℍ) :
    charRow ψ φ k z 0 = ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ)) := by
  simp [charRow_def]

omit [NeZero v] in
/-- Negating the row index {lean}`c` multiplies the row by $`\psi(-1) \varphi^{-1}(-1) (-1)^k`. -/
lemma charRow_neg (z : ℍ) (c : ℤ) :
    charRow ψ φ k z (-c) = ψ (-1) * φ⁻¹ (-1) * (-1) ^ k * charRow ψ φ k z c := by
  rw [charRow_def, charRow_def, tsum_row_neg φ z, Int.cast_neg, ← neg_one_mul (c : ZMod u),
    map_mul]
  ring

/-- The row sum at $`c \ge 1`, by the Lipschitz formula along residue classes modulo {lean}`v`. -/
private lemma tsum_row_pnat (hk : 2 ≤ k) (z : ℍ) (c : ℕ+) :
    ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) =
      (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' m : ℕ+,
        𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) * cexp (2 * π * I * z) ^ (c * m : ℕ) := by
  let w : ℍ := ⟨((v * c : ℕ) : ℂ) * z, by
    simpa using mul_pos (Nat.cast_pos.mpr (mul_pos (NeZero.pos v) c.pos)) z.coe_im_pos⟩
  have hw : (((v * c : ℤ) : ℂ) * z) = (w : ℂ) := by
    simp [w]
  simp_rw [hw]
  rw [qExpansion_identity_zmod (⇑φ⁻¹) hk w]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  rw [pow_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  congr 2
  simp only [w]
  push_cast
  field_simp

/-- The row $`c \ge 1`, by the Lipschitz formula along residue classes. -/
private lemma charRow_pnat (hk : 2 ≤ k) (z : ℍ) (c : ℕ+) :
    charRow ψ φ k z c =
      (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' m : ℕ+,
        ψ c * 𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) *
          cexp (2 * π * I * z) ^ (c * m : ℕ) := by
  rw [charRow_def, tsum_row_pnat φ hk z c, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by push_cast; ring

/-- The double series over $`(c, m)` with $`c, m \ge 1` of the nonconstant terms converges
absolutely. -/
private lemma summable_norm_charTerm (z : ℍ) :
    Summable fun p : ℕ+ × ℕ+ ↦ ‖ψ (p.1 : ℕ) * 𝓕 ⇑(φ⁻¹) (-((p.2 : ℕ) : ZMod v)) *
      ((p.2 : ℕ) : ℂ) ^ (k - 1) * cexp (2 * π * I * z) ^ ((p.1 : ℕ) * p.2)‖ := by
  set q := cexp (2 * π * I * z)
  have hr : ‖‖q‖‖ < 1 := by simpa using norm_exp_two_pi_I_lt_one z
  refine ((summable_prod_mul_pow (k - 1) hr).mul_left
    (∑ j, ‖𝓕 ⇑(φ⁻¹) j‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 := DirichletCharacter.norm_le_one ψ (p.1 : ℕ)
  have h2 : ‖𝓕 ⇑(φ⁻¹) (-(p.2 : ℕ))‖ ≤ ∑ j, ‖𝓕 ⇑(φ⁻¹) j‖ :=
    Finset.single_le_sum (f := fun j ↦ ‖𝓕 ⇑(φ⁻¹) j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ _)
  calc ‖ψ (p.1 : ℕ)‖ * ‖𝓕 ⇑(φ⁻¹) (-(p.2 : ℕ))‖ * ((p.2 : ℕ) : ℝ) ^ (k - 1) *
        ‖q‖ ^ ((p.1 : ℕ) * p.2)
      ≤ 1 * (∑ j, ‖𝓕 ⇑(φ⁻¹) j‖) * ((p.2 : ℕ) : ℝ) ^ (k - 1) * ‖q‖ ^ ((p.1 : ℕ) * p.2) := by
        gcongr
    _ = _ := by ring

/-- In weight $`k < 2` the inner series of a row is not summable, along the residue class
$`d \equiv 1` modulo {lean}`v` its terms decay no faster than $`1 / n`; so the row is zero. -/
@[simp]
theorem charRow_eq_zero_of_lt_two (hk : k < 2) (z : ℍ) (c : ℤ) :
    charRow ψ φ k z c = 0 := by
  rw [charRow_def, tsum_eq_zero_of_not_summable, mul_zero]
  intro h
  set w : ℂ := ((v * c : ℤ) : ℂ) * z + 1 with hw
  -- the row restricted to `d = 1 + v n` is the progression `w + v n`
  have h1 : Summable fun n : ℕ ↦ ‖(w + (v : ℂ) * n) ^ (-(k : ℤ))‖ := by
    have := (h.comp_injective (i := fun n : ℕ ↦ (1 + v * n : ℤ)) fun m n hmn ↦
      (by simpa using hmn : m = n ∨ v = 0).resolve_right (NeZero.ne v)).norm
    simpa [Function.comp_def, hw, add_assoc] using this
  -- the progression avoids `0`, since the vector `(v c, 1 + v n)` is nonzero
  have hne (n : ℕ) : w + (v : ℂ) * n ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + v * n := by positivity
    have hcd : (![(v : ℝ) * c, 1 + v * n] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at this
      linarith
    have := UpperHalfPlane.linear_ne_zero z hcd
    convert this using 1
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    ring
  exact TauCeti.not_summable_norm_zpow_neg_add_mul hk hne h1

/-- *The rows are summable.* The rows $`\psi(c) \sum_d \varphi^{-1}(d) (c v z + d)^{-k}` of the
Eisenstein series with character form a summable family in $`c \in \mathbb{Z}`. For $`k \ge 2` they
decay exponentially in $`|c|`; in weight two this holds although the double series does not converge
absolutely. For $`k < 2` the inner series are not summable, so every row is zero
({name}`charRow_eq_zero_of_lt_two`). -/
theorem summable_charRow (z : ℍ) : Summable (charRow ψ φ k z) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [funext (charRow_eq_zero_of_lt_two ψ φ hk z)]
    exact summable_zero
  have hS := summable_norm_charTerm ψ φ (k := k) z
  -- the rows `c ≥ 1`, by the Lipschitz formula
  have hpnat : Summable fun c : ℕ+ ↦ charRow ψ φ k z c := by
    refine (hS.prod.mul_left ‖(-2 * π * I) ^ k / ((k - 1).factorial * v ^ k)‖).of_norm_bounded
      fun c ↦ ?_
    rw [charRow_pnat ψ φ hk z c, norm_mul]
    gcongr
    exact norm_tsum_le_tsum_norm (hS.prod_factor c)
  have hnat : Summable fun n : ℕ ↦ charRow ψ φ k z n := summable_pnat_iff_summable_nat.mp hpnat
  -- the row `-n` is a multiple of the row `n` by a scalar of norm at most one
  refine .of_nat_of_neg hnat ((summable_norm_iff.mpr hnat).of_norm_bounded fun n ↦ ?_)
  rw [charRow_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_apply_mul_inv_apply_le_one ψ φ _ _)

/-- *Parity folding.* Under $`\psi(-1) \varphi(-1) = (-1)^k`, the rows $`c` and $`-c` of the
Eisenstein series with character contribute equally. -/
private lemma tsum_charRow_eq_add_tsum_pnat (hk : 2 ≤ k) (hpar : ψ (-1) * φ (-1) = (-1) ^ k)
    (z : ℍ) :
    ∑' c : ℤ, charRow ψ φ k z c =
      ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ)) +
        2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' c : ℕ+, ∑' m : ℕ+,
          ψ c * 𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) *
            cexp (2 * π * I * z) ^ (c * m : ℕ) := by
  -- `φ⁻¹(-1) = φ(-1)`, as `φ(-1)² = 1`
  have hφ : φ⁻¹ (-1) = φ (-1) := by
    rw [MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, neg_one_mul, neg_neg, map_one])
  have heven : Function.Even (charRow ψ φ k z) := by
    intro c
    have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [sq, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [charRow_neg, hφ]
    linear_combination (charRow ψ φ k z c * (-1) ^ k) * hpar + charRow ψ φ k z c * hsq
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_charRow ψ φ z),
    tsum_congr (charRow_pnat ψ φ hk z), tsum_mul_left]
  simp only [charRow_zero, nsmul_eq_mul, Nat.cast_ofNat, add_right_inj]
  ring

/-! ### The $`q`-expansion -/

omit [NeZero N] in
/-- *The $`q`-expansion of a sum of rows.* Let $`k \ge 2` and $`\psi(-1) \varphi(-1) = (-1)^k`. A
modular form for $`\Gamma_1(N)` whose value at every $`z` is the sum over $`c \in \mathbb{Z}` of the
rows $`\psi(c) \sum_{d \in \mathbb{Z}} \varphi^{-1}(d) (c v z + d)^{-k}` has constant coefficient
$`\psi(0) \sum_{d \in \mathbb{Z}} \varphi^{-1}(d) d^{-k}`, and for $`n \ge 1` its {lean}`n`-th
coefficient is $`2 (-2\pi i)^k / ((k-1)! v^k) \sum_{c m = n} \psi(c) \hat{\varphi}(m) m^{k-1}`,
where $`\hat{\varphi}(m) = \sum_{r \bmod v} \varphi^{-1}(r) e^{2\pi i r m / v}`. This applies to the
Eisenstein series with character in weight $`k \ge 3`, where the double series converges absolutely,
and in weight two, where the double series is not absolutely convergent and this theorem uses its
iterated sum along rows. -/
theorem qExpansion_coeff_of_apply_eq_tsum_charRow (hk : 2 ≤ k)
    (hpar : ψ (-1) * φ (-1) = (-1) ^ k) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : ∀ z : ℍ, f z = ∑' c : ℤ, charRow ψ φ k z c)
    (n : ℕ) :
    (qExpansion 1 f).coeff n =
      if n = 0 then ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ))
      else 2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) *
        ∑ x ∈ n.divisorsAntidiagonal,
          ψ x.1 * 𝓕 ⇑(φ⁻¹) (-(x.2 : ZMod v)) * (x.2 : ℂ) ^ (k - 1) := by
  refine qExpansion_coeff_of_hasSum_pnat one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) _ _
    (fun c m ↦ ψ c * 𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1)) (fun τ ↦ ?_) n
  have hq : Function.Periodic.qParam 1 τ = cexp (2 * π * I * τ) := by
    simp [Function.Periodic.qParam]
  -- the double series over `(c, m)` converges absolutely
  have hTs := (summable_norm_charTerm ψ φ (k := k) τ).of_norm
  rw [hf τ, tsum_charRow_eq_add_tsum_pnat ψ φ hk hpar τ, add_sub_cancel_left, ← hTs.tsum_prod, hq]
  exact hTs.hasSum.mul_left _ |>.congr_fun fun _ ↦ mul_assoc ..

omit [NeZero N] in
/-- *The $`q`-expansion of a sum of rows, for primitive {lean}`φ`.* Under the hypotheses of
{name}`qExpansion_coeff_of_apply_eq_tsum_charRow`, the Fourier transform of $`\varphi^{-1}` is a
multiple of {lean}`φ` by the Gauss sum $`g(\varphi^{-1})`, and for $`n \ge 1` the {lean}`n`-th
coefficient is $`2 (-2\pi i)^k / ((k-1)! v^k) g(\varphi^{-1}) \sigma_{k-1}^{\psi,\varphi}(n)`, where
$`\sigma_{k-1}^{\psi,\varphi}(n) = \sum_{d \mid n} \psi(n/d) \varphi(d) d^{k-1}` is the twisted
divisor sum. -/
theorem qExpansion_coeff_of_apply_eq_tsum_charRow_of_isPrimitive (hk : 2 ≤ k)
    (hpar : ψ (-1) * φ (-1) = (-1) ^ k) (hφ : φ.IsPrimitive)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : ∀ z : ℍ, f z = ∑' c : ℤ, charRow ψ φ k z c)
    {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 f).coeff n =
      2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * gaussSum φ⁻¹ stdAddChar *
        DirichletCharacter.twistedDivisorSum (k - 1) ψ φ n := by
  have hφ' : (φ⁻¹).IsPrimitive := hφ.inv
  rw [qExpansion_coeff_of_apply_eq_tsum_charRow ψ φ hk hpar hf]
  simp only [hn, ↓reduceIte]
  rw [DirichletCharacter.twistedDivisorSum_apply,
    ← Nat.sum_divisorsAntidiagonal' (f := fun a b : ℕ ↦ ψ a * φ b * (b : ℂ) ^ (k - 1)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hφ'.fourierTransform_eq_inv_mul_gaussSum, inv_inv, neg_neg]
  ring

/-! ### The Eisenstein series with character in weight $`k \ge 3` -/

omit [NeZero v] in
/-- *The Eisenstein series with character summed along rows.* For $`k \ge 3`,
$`G_k^{\psi,\varphi}(z)` is the sum over $`c \in \mathbb{Z}` of the rows
$`\psi(c) \sum_{d \in \mathbb{Z}} \varphi^{-1}(d) (c v z + d)^{-k}`: only the pairs $`(v c, d)`
contribute to the absolutely convergent double series. -/
theorem hasSum_charRow_charEisensteinSeriesMF (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (z : ℍ) :
    HasSum (charRow ψ φ k z) (charEisensteinSeriesMF ψ φ hk huv z) := by
  have : NeZero v := ⟨fun h ↦ NeZero.ne N (by simpa [h] using huv)⟩
  convert (summable_charRow ψ φ z).hasSum using 1
  set F : ℤ × ℤ → ℂ := fun p ↦
    (if (v : ℤ) ∣ p.1 then ψ ((p.1 / v : ℤ) : ZMod u) * φ⁻¹ (p.2 : ZMod v) else 0) *
      eisSummand k ![p.1, p.2] z with hF
  -- the weights are bounded by `1`, so the double series converges absolutely
  have hW : Summable fun x : Fin 2 → ℤ ↦
      (if (v : ℤ) ∣ x 0 then ψ ((x 0 / v : ℤ) : ZMod u) * φ⁻¹ (x 1 : ZMod v) else 0) *
        eisSummand k x z := by
    refine (summable_norm_eisSummand hk z).of_norm_bounded fun x ↦ ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    split_ifs
    · exact norm_apply_mul_inv_apply_le_one ψ φ _ _
    · simp
  have hsum : Summable F := by
    simpa [Function.comp_def, hF] using (finTwoArrowEquiv ℤ).symm.summable_iff.mpr hW
  rw [charEisensteinSeriesMF_apply]
  have hW' := (finTwoArrowEquiv ℤ).symm.tsum_eq fun x : Fin 2 → ℤ ↦
      (if (v : ℤ) ∣ x 0 then ψ ((x 0 / v : ℤ) : ZMod u) * φ⁻¹ (x 1 : ZMod v) else 0) *
        eisSummand k x z
  simp only [finTwoArrowEquiv_symm_apply] at hW'
  have hFsum : (∑' p : ℤ × ℤ,
      (if (v : ℤ) ∣ ![p.1, p.2] 0 then
        ψ ((![p.1, p.2] 0 / v : ℤ) : ZMod u) * φ⁻¹ (![p.1, p.2] 1 : ZMod v) else 0) *
          eisSummand k ![p.1, p.2] z) = ∑' p, F p :=
    tsum_congr fun p ↦ by simp [hF]
  rw [← hW', hFsum, hsum.tsum_prod]
  -- only the pairs `(v c, d)` contribute
  exact ((hasSum_charRow_iff ψ φ k z).mp (summable_charRow ψ φ z).hasSum).tsum_eq

/-- *The $`q`-expansion of the Eisenstein series with character.* For characters {lean}`ψ` modulo
{lean}`u` and {lean}`φ` modulo {lean}`v` with $`\psi(-1) \varphi(-1) = (-1)^k`, the constant
coefficient of $`G_k^{\psi,\varphi}` is $`\psi(0) \sum_{d \in \mathbb{Z}} \varphi^{-1}(d) d^{-k}`,
and for $`n \ge 1` its {lean}`n`-th coefficient is
$`2 (-2\pi i)^k / ((k-1)! v^k) \sum_{c m = n} \psi(c) \hat{\varphi}(m) m^{k-1}`, where
$`\hat{\varphi}(m) = \sum_{r \bmod v} \varphi^{-1}(r) e^{2\pi i r m / v}` is the discrete Fourier
transform of $`\varphi^{-1}` at $`-m`. (If the parity condition fails, the series is zero:
{name}`charEisensteinSeriesMF_eq_zero`.)
-/
theorem qExpansion_charEisensteinSeriesMF_coeff (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N)
    (hpar : ψ (-1) * φ (-1) = (-1) ^ k) (n : ℕ) :
    (qExpansion 1 (charEisensteinSeriesMF ψ φ hk huv)).coeff n =
      if n = 0 then ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ))
      else 2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) *
        ∑ x ∈ n.divisorsAntidiagonal,
          ψ x.1 * 𝓕 ⇑(φ⁻¹) (-(x.2 : ZMod v)) * (x.2 : ℂ) ^ (k - 1) :=
  qExpansion_coeff_of_apply_eq_tsum_charRow ψ φ (by omega) hpar
    (fun z ↦ (hasSum_charRow_charEisensteinSeriesMF ψ φ hk huv z).tsum_eq.symm) n

/-- *The $`q`-expansion of the Eisenstein series with character, for primitive {lean}`φ`.* Then the
Fourier transform of $`\varphi^{-1}` is a multiple of {lean}`φ` by the Gauss sum $`g(\varphi^{-1})`,
and for $`n \ge 1` the {lean}`n`-th coefficient of $`G_k^{\psi,\varphi}` is
$`2 (-2\pi i)^k / ((k-1)! v^k) g(\varphi^{-1}) \sigma_{k-1}^{\psi,\varphi}(n)`, where
$`\sigma_{k-1}^{\psi,\varphi}(n) = \sum_{d \mid n} \psi(n/d) \varphi(d) d^{k-1}` is the twisted
divisor sum. -/
theorem qExpansion_charEisensteinSeriesMF_coeff_of_isPrimitive (hk : 3 ≤ (k : ℤ))
    (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ k) (hφ : φ.IsPrimitive) {n : ℕ}
    (hn : n ≠ 0) :
    (qExpansion 1 (charEisensteinSeriesMF ψ φ hk huv)).coeff n =
      2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * gaussSum φ⁻¹ stdAddChar *
        DirichletCharacter.twistedDivisorSum (k - 1) ψ φ n :=
  qExpansion_coeff_of_apply_eq_tsum_charRow_of_isPrimitive ψ φ (by omega) hpar hφ
    (fun z ↦ (hasSum_charRow_charEisensteinSeriesMF ψ φ hk huv z).tsum_eq.symm) hn

end Character

/-! ### Weighted Eisenstein series at the period $`N` -/

section Weighted

variable {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) {k : ℕ}

/-- *The rows {lean}`c` and $`-c` together.* For $`c \ge 1`, the sum of the rows {lean}`c` and $`-c`
of the weighted Eisenstein series is, by the Lipschitz formula along residue classes modulo
{lean}`N`, a power series in $`e^{2\pi i z / N}` supported on the multiples of {lean}`c`. Its
coefficients are the Fourier coefficients of the folded weight
$`d \mapsto W(c, d) + (-1)^k W(-c, -d)`. -/
private lemma tsum_row_add_tsum_row_neg (hk : 2 ≤ k) (z : ℍ) (c : ℕ+)
    (h₁ : Summable fun d : ℤ ↦
      W ![((c : ℕ) : ZMod N), (d : ZMod N)] * eisSummand k ![((c : ℕ) : ℤ), d] z)
    (h₂ : Summable fun d : ℤ ↦
      W ![-((c : ℕ) : ZMod N), (d : ZMod N)] * eisSummand k ![-((c : ℕ) : ℤ), d] z) :
    ∑' d : ℤ, W ![((c : ℕ) : ZMod N), (d : ZMod N)] * eisSummand k ![((c : ℕ) : ℤ), d] z +
      ∑' d : ℤ, W ![-((c : ℕ) : ZMod N), (d : ZMod N)] * eisSummand k ![-((c : ℕ) : ℤ), d] z =
    (-2 * π * I) ^ k / ((k - 1).factorial * N ^ k) * ∑' m : ℕ+,
      𝓕 (fun d ↦ W ![((c : ℕ) : ZMod N), d] + (-1) ^ k * W ![-((c : ℕ) : ZMod N), -d])
        (-(m : ZMod N)) * (m : ℂ) ^ (k - 1) * cexp (2 * π * I * z / N) ^ ((c : ℕ) * m) := by
  let w : ℍ := ⟨((c : ℕ) : ℂ) * z, by simpa using mul_pos (Nat.cast_pos.mpr c.pos) z.coe_im_pos⟩
  have hw : (w : ℂ) = ((c : ℕ) : ℂ) * z := rfl
  have hsign : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by
    rw [← inv_pow, inv_neg, inv_one]
  -- the row `c` is a row against `(c z + d)^(-k)`
  have hpos (d : ℤ) : W ![((c : ℕ) : ZMod N), (d : ZMod N)] * eisSummand k ![((c : ℕ) : ℤ), d] z =
      W ![((c : ℕ) : ZMod N), (d : ZMod N)] * ((w : ℂ) + d) ^ (-(k : ℤ)) := by
    simp [eisSummand, hw]
  -- the row `-c`, reindexed by `d ↦ -d`, is `(-1)^k` times a row against `(c z + d)^(-k)`
  have hneg (d : ℤ) : W ![-((c : ℕ) : ZMod N), ((-d : ℤ) : ZMod N)] *
        eisSummand k ![-((c : ℕ) : ℤ), -d] z =
      (-1) ^ k * W ![-((c : ℕ) : ZMod N), -(d : ZMod N)] * ((w : ℂ) + d) ^ (-(k : ℤ)) := by
    have h : ((-((c : ℕ) : ℤ) : ℤ) : ℂ) * z + ((-d : ℤ) : ℂ) = -((w : ℂ) + d) := by
      rw [hw]
      push_cast
      ring
    simp only [eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_pow, mul_inv, hsign, Int.cast_neg]
    ring
  have hrow : ∑' d : ℤ, W ![-((c : ℕ) : ZMod N), (d : ZMod N)] *
        eisSummand k ![-((c : ℕ) : ℤ), d] z =
      ∑' d : ℤ,
        (-1) ^ k * W ![-((c : ℕ) : ZMod N), -(d : ZMod N)] * ((w : ℂ) + d) ^ (-(k : ℤ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr hneg
  have h₂' := (h₂.comp_injective neg_injective).congr fun d ↦ hneg d
  rw [tsum_congr hpos, hrow, ← Summable.tsum_add (h₁.congr hpos) h₂']
  have H := qExpansion_identity_zmod
    (fun d ↦ W ![((c : ℕ) : ZMod N), d] + (-1) ^ k * W ![-((c : ℕ) : ZMod N), -d]) hk w
  trans ∑' n : ℤ, (W ![((c : ℕ) : ZMod N), (n : ZMod N)] +
      (-1) ^ k * W ![-((c : ℕ) : ZMod N), -(n : ZMod N)]) * ((w : ℂ) + n) ^ (-(k : ℤ))
  · exact tsum_congr fun d ↦ by ring
  rw [H]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, hw]
  congr 2
  push_cast
  ring

/-- The double series over $`(c, m)` with $`c, m \ge 1` of the nonconstant terms of a weighted
Eisenstein series converges absolutely: its Fourier coefficients take finitely many values. -/
private lemma summable_norm_weightedTerm (z : ℍ) :
    Summable fun p : ℕ+ × ℕ+ ↦
      ‖𝓕 (fun d ↦ W ![((p.1 : ℕ) : ZMod N), d] + (-1) ^ k * W ![-((p.1 : ℕ) : ZMod N), -d])
          (-((p.2 : ℕ) : ZMod N)) * ((p.2 : ℕ) : ℂ) ^ (k - 1) *
        cexp (2 * π * I * z / N) ^ ((p.1 : ℕ) * p.2)‖ := by
  set q := cexp (2 * π * I * z / N)
  set g : ZMod N × ZMod N → ℝ := fun x ↦ ‖𝓕 (fun d ↦ W ![x.1, d] + (-1) ^ k * W ![-x.1, -d]) x.2‖
  have hr : ‖‖q‖‖ < 1 := by
    simpa [q, Function.Periodic.qParam] using UpperHalfPlane.norm_qParam_lt_one N z
  refine ((summable_prod_mul_pow (k - 1) hr).mul_left (∑ x, g x)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have hg : g (((p.1 : ℕ) : ZMod N), -((p.2 : ℕ) : ZMod N)) ≤ ∑ x, g x :=
    Finset.single_le_sum (f := g) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul hg le_rfl (by positivity) ((norm_nonneg _).trans hg)

/-- Fold the positive and negative rows without interchanging the two integer sums. -/
private lemma tsum_weightedEisensteinSummand_fold (hk : 2 ≤ k) (z : ℍ)
    (hrows : Summable fun c : ℤ ↦ ∑' d : ℤ,
      W ![(c : ZMod N), (d : ZMod N)] * eisSummand k ![c, d] z)
    (hterms : ∀ c : ℤ, Summable fun d : ℤ ↦
      W ![(c : ZMod N), (d : ZMod N)] * eisSummand k ![c, d] z) :
    ∑' c : ℤ, ∑' d : ℤ,
      W ![(c : ZMod N), (d : ZMod N)] * eisSummand k ![c, d] z =
      ∑' d : ℤ, W ![0, (d : ZMod N)] * eisSummand k ![0, d] z +
        (-2 * π * I) ^ k / ((k - 1).factorial * N ^ k) * ∑' p : ℕ+ × ℕ+,
          𝓕 (fun d ↦ W ![((p.1 : ℕ) : ZMod N), d] +
              (-1) ^ k * W ![-((p.1 : ℕ) : ZMod N), -d]) (-((p.2 : ℕ) : ZMod N)) *
            ((p.2 : ℕ) : ℂ) ^ (k - 1) * cexp (2 * π * I * z / N) ^ ((p.1 : ℕ) * p.2) := by
  set F : ℤ × ℤ → ℂ := fun p ↦
    W ![(p.1 : ZMod N), (p.2 : ZMod N)] * eisSummand k ![p.1, p.2] z with hFdef
  have hT := (summable_norm_weightedTerm (k := k) W z).of_norm
  have hrows' : Summable fun c : ℤ ↦ ∑' d, F (c, d) := hrows
  have hpos : Summable fun c : ℕ+ ↦ ∑' d, F (((c : ℕ) : ℤ), d) :=
    hrows'.comp_injective (Nat.cast_injective.comp PNat.coe_injective)
  have hneg : Summable fun c : ℕ+ ↦ ∑' d, F (-((c : ℕ) : ℤ), d) :=
    hrows'.comp_injective (neg_injective.comp (Nat.cast_injective.comp PNat.coe_injective))
  rw [tsum_int_eq_zero_add_tsum_pnat hrows, add_assoc, ← hpos.tsum_add hneg,
    hT.tsum_prod, ← tsum_mul_left]
  congr 1
  · simp only [Int.cast_zero]
  refine tsum_congr fun c ↦ ?_
  simp only [hFdef, Int.cast_natCast, Int.cast_neg]
  rw [tsum_row_add_tsum_row_neg W hk z c
    (by simpa only [hFdef, Int.cast_natCast] using hterms ((c : ℕ) : ℤ))
    (by simpa only [hFdef, Int.cast_natCast, Int.cast_neg] using
      hterms (-((c : ℕ) : ℤ)))]

/-- *The Fourier expansion of a sum of weighted rows*, for $`k \ge 2`. Only the rows and
individual rows need to be summable; the double series need not converge absolutely. -/
theorem qExpansion_coeff_of_apply_eq_tsum_weightedRow {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    (hN : (N : ℝ) ∈ 𝒢.strictPeriods) (hk : 2 ≤ k) {f : ModularForm 𝒢 k}
    (hrows : ∀ z : ℍ, Summable fun c : ℤ ↦ ∑' d : ℤ,
      W ![(c : ZMod N), (d : ZMod N)] * eisSummand k ![c, d] z)
    (hterms : ∀ (z : ℍ) (c : ℤ), Summable fun d : ℤ ↦
      W ![(c : ZMod N), (d : ZMod N)] * eisSummand k ![c, d] z)
    (hf : ∀ z : ℍ, f z = ∑' c : ℤ, ∑' d : ℤ,
      W ![(c : ZMod N), (d : ZMod N)] * eisSummand k ![c, d] z) (n : ℕ) :
    (qExpansion N f).coeff n =
      if n = 0 then ∑' d : ℤ, W ![0, (d : ZMod N)] * (d : ℂ) ^ (-(k : ℤ))
      else (-2 * π * I) ^ k / ((k - 1).factorial * N ^ k) *
        ∑ x ∈ n.divisorsAntidiagonal,
          𝓕 (fun d ↦ W ![(x.1 : ZMod N), d] + (-1) ^ k * W ![-(x.1 : ZMod N), -d])
            (-(x.2 : ZMod N)) * (x.2 : ℂ) ^ (k - 1) := by
  refine qExpansion_coeff_of_hasSum_pnat (Nat.cast_pos.mpr (NeZero.pos N)) hN _ _
    (fun c m ↦ 𝓕 (fun d ↦ W ![(c : ZMod N), d] + (-1) ^ k * W ![-(c : ZMod N), -d])
      (-(m : ZMod N)) * (m : ℂ) ^ (k - 1)) (fun τ ↦ ?_) n
  have hq : Function.Periodic.qParam N τ = cexp (2 * π * I * τ / N) := by
    simp [Function.Periodic.qParam]
  -- the double series over `(c, m)` of the nonconstant terms converges absolutely
  have hTs := (summable_norm_weightedTerm W (k := k) τ).of_norm
  rw [hf τ, tsum_weightedEisensteinSummand_fold W hk τ (hrows τ) (hterms τ)]
  have h0 : ∑' d : ℤ, W ![0, (d : ZMod N)] * eisSummand k ![0, d] τ =
      ∑' d : ℤ, W ![0, (d : ZMod N)] * (d : ℂ) ^ (-(k : ℤ)) :=
    tsum_congr fun d ↦ by simp [eisSummand]
  rw [h0, add_sub_cancel_left, hq]
  exact hTs.hasSum.mul_left _ |>.congr_fun fun _ ↦ mul_assoc ..

/-- *The $`q`-expansion of a weighted Eisenstein series at the period {lean}`N`.* Let $`k \ge 3` and
let {lean}`f` be a modular form, on any group having {lean}`N` as a strict period, whose values are
those of the weighted Eisenstein series
$`\sum_{x \in \mathbb{Z}^2} W(x \bmod N) (x_0 z + x_1)^{-k}`. Its expansion in $`e^{2\pi i z / N}`
has constant coefficient $`\sum_{d \in \mathbb{Z}} W(0, d) d^{-k}`, and for $`n \ge 1` its
{lean}`n`-th coefficient is $`(-2\pi i)^k / ((k-1)! N^k) \sum_{c m = n} \mathcal{F}h_c(-m) m^{k-1}`,
where $`\mathcal{F}` is the discrete Fourier transform modulo {lean}`N` and
$`h_c(d) = W(c, d) + (-1)^k W(-c, -d)` folds the rows $`c` and $`-c` of the series together. -/
theorem qExpansion_coeff_of_coe_eq_weightedEisensteinSeries {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    (hN : (N : ℝ) ∈ 𝒢.strictPeriods) (hk : 3 ≤ k) {f : ModularForm 𝒢 k}
    (hf : ⇑f = weightedEisensteinSeries W k) (n : ℕ) :
    (qExpansion N f).coeff n =
      if n = 0 then ∑' d : ℤ, W ![0, (d : ZMod N)] * (d : ℂ) ^ (-(k : ℤ))
      else (-2 * π * I) ^ k / ((k - 1).factorial * N ^ k) *
        ∑ x ∈ n.divisorsAntidiagonal,
          𝓕 (fun d ↦ W ![(x.1 : ZMod N), d] + (-1) ^ k * W ![-(x.1 : ZMod N), -d])
            (-(x.2 : ZMod N)) * (x.2 : ℂ) ^ (k - 1) := by
  have hcomp (x y : ℤ) : ((↑) : ℤ → ZMod N) ∘ ![x, y] = ![(x : ZMod N), (y : ZMod N)] := by
    ext i; fin_cases i <;> rfl
  have hFs (z : ℍ) : Summable fun p : ℤ × ℤ ↦
      W ![(p.1 : ZMod N), (p.2 : ZMod N)] * eisSummand k ![p.1, p.2] z :=
    ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr
      (summable_norm_weightedEisensteinSummand W (by exact_mod_cast hk : (3 : ℤ) ≤ k) z).of_norm
      ).congr fun p ↦ by simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, hcomp]
  refine qExpansion_coeff_of_apply_eq_tsum_weightedRow W hN (by omega)
    (fun z ↦ (hFs z).prod) (fun z c ↦ (hFs z).prod_factor c) (fun z ↦ ?_) n
  rw [hf, weightedEisensteinSeries_def, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  simpa only [finTwoArrowEquiv_symm_apply, hcomp] using (hFs z).tsum_prod

end Weighted

end TauCeti.EisensteinSeries
