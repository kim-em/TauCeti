/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta functions of order $`N` with half-integer characteristics, in Jacobi's normalization

For $`N \ge 1`, $`0 < \operatorname{Im} \tau` and $`a, b \in \mathbb{N}`, consider the entire
functions $`f` with $`f (z + \pi) = (-1)^a f z` and
$`f (z + \pi\tau) = (-1)^b q^{-N} e^{-2iNz} f z`, where $`q = e^{i\pi\tau}`. Such an $`f` is a
unique linear combination of the $`N` functions

  $`\Theta_{N,r}^{a,b}(z|\tau) = \sum_{n \in \mathbb{Z}} (-1)^{bn} q^{(nN + s)^2/N} e^{2i(nN + s)z}`,
  $`s = r + a/2`,

$`0 \le r < N`. Jacobi's four theta functions are the case $`N = 1`.

After the substitution $`z \mapsto \pi z` these are the sections of the level-$`N` theta line with
characteristics $`(a/2, -b/2)` ({name}`TauCeti.thetaSections`), and $`\Theta_{N,r}^{a,b}` is a
multiple of {name}`TauCeti.characteristicTheta`. The results here translate those on theta sections
into the normalization of Jacobi's theta functions.

## Main definitions

* {forward_lean}`TauCeti.thetaBasis N r a b z τ`: the function $`\Theta_{N,r}^{a,b}(z|\tau)`.

## Main results

* {forward}`TauCeti.hasSum_thetaBasis`: the series above.
* {forward}`TauCeti.thetaBasis_eq_characteristicTheta`: $`\Theta_{N,r}^{a,b}(z|\tau)` is
  $`q^{s^2/N}` times the characteristic theta function of level $`N` at $`z/\pi`.
* {forward}`TauCeti.comp_pi_mul_mem_thetaSections_iff`: $`z \mapsto f (\pi z)` is a theta section of
  level $`N` and characteristics $`(a/2, -b/2)` iff $`f` is entire with the two relations above.
* {forward}`TauCeti.existsUnique_eq_sum_thetaBasis`: the expansion of such an $`f`, with unique
  coefficients.
* {forward}`TauCeti.thetaBasis_one_zero_zero_zero`, {forward}`TauCeti.thetaBasis_one_zero_zero_one`,
  {forward}`TauCeti.thetaBasis_one_zero_one_zero`, {forward}`TauCeti.thetaBasis_one_zero_one_one`:
  $`\Theta_{1,0}^{0,0} = \theta_3`, $`\Theta_{1,0}^{0,1} = \theta_4`,
  $`\Theta_{1,0}^{1,0} = \theta_2` and $`\Theta_{1,0}^{1,1} = i\theta_1`.

## References

* D. Mumford, _Tata Lectures on Theta I_, Progress in Mathematics 28, Birkhäuser, 1983, Chapter I,
  §1, pp. 3–4, and Chapter II, Definition 1.2, p. 122, and Proposition 1.3, p. 124.
* J. Igusa, _Theta Functions_, Springer, 1972, Chapter II, Theorem 4, p. 72.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- The theta function
$`\Theta_{N,r}^{a,b}(z|\tau) = \sum_{n \in \mathbb{Z}} (-1)^{bn} q^{(nN + s)^2/N} e^{2i(nN + s)z}`
of order {lean}`N`, where $`s = r + a/2` and $`q = e^{i\pi\tau}`, written through Mathlib's
two-variable theta function. It has this series for $`0 < N` and $`0 < \operatorname{Im} \tau`
({forward}`TauCeti.hasSum_thetaBasis`), and is $`0` otherwise. -/
noncomputable def thetaBasis (N r a b : ℕ) (z τ : ℂ) : ℂ :=
  cexp (π * I * τ * ((r : ℂ) + a / 2) ^ 2 / N + 2 * I * ((r : ℂ) + a / 2) * z) *
    jacobiTheta₂ (N * z / π + ((r : ℂ) + a / 2) * τ + b / 2) (N * τ)

/-- The defining formula of {name}`thetaBasis`. -/
theorem thetaBasis_def (N r a b : ℕ) (z τ : ℂ) :
    thetaBasis N r a b z τ =
      cexp (π * I * τ * ((r : ℂ) + a / 2) ^ 2 / N + 2 * I * ((r : ℂ) + a / 2) * z) *
        jacobiTheta₂ (N * z / π + ((r : ℂ) + a / 2) * τ + b / 2) (N * τ) := (rfl)

/-- $`\Theta_{N,r}^{a,b}(z|\tau)` is $`q^{s^2/N}`, with $`s = r + a/2`, times the theta function of
level {lean}`N`, characteristics $`(a/2, -b/2)` and index {lean}`r` at $`z/\pi`. -/
theorem thetaBasis_eq_characteristicTheta (N r a b : ℕ) (z τ : ℂ) :
    thetaBasis N r a b z τ = cexp (π * I * τ * ((r : ℂ) + a / 2) ^ 2 / N) *
      characteristicTheta N τ (a / 2) (-(b / 2)) r (z / π) := by
  rw [thetaBasis_def, characteristicTheta_apply, ← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  · congr 1
    field_simp
  · ring

/-- For $`N = 0` or $`\operatorname{Im} \tau \le 0`, {name}`thetaBasis` vanishes, as Mathlib's
{name}`jacobiTheta₂` does off the upper half-plane. -/
theorem thetaBasis_undef {N : ℕ} {τ : ℂ} (h : N = 0 ∨ τ.im ≤ 0) (r a b : ℕ) (z : ℂ) :
    thetaBasis N r a b z τ = 0 := by
  rw [thetaBasis_eq_characteristicTheta, characteristicTheta_undef h, mul_zero]

/-- The series
$`\Theta_{N,r}^{a,b}(z|\tau) = \sum_{n \in \mathbb{Z}} (-1)^{bn} q^{(nN + s)^2/N} e^{2i(nN + s)z}`,
with $`s = r + a/2` and $`q = e^{i\pi\tau}`, for $`0 < N` and $`0 < \operatorname{Im} \tau`. -/
theorem hasSum_thetaBasis {N : ℕ} (hN : 0 < N) (r a b : ℕ) (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1) ^ (b * n) *
      cexp (π * I * τ * (n * N + ((r : ℂ) + a / 2)) ^ 2 / N) *
        cexp (2 * I * (n * N + ((r : ℂ) + a / 2)) * z)) (thetaBasis N r a b z τ) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [thetaBasis_eq_characteristicTheta]
  refine ((hasSum_characteristicTheta hN hτ (a / 2) (-(b / 2)) r (z / π)).mul_left _).congr_fun
    fun n ↦ ?_
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ### The space of theta functions of order $`N` -/

/-- $`z \mapsto f (\pi z)` is a section of the theta line of level {lean}`N` with characteristics
$`(a/2, -b/2)` iff {lean}`f` is an entire function with $`f (z + \pi) = (-1)^a f z` and
$`f (z + \pi\tau) = (-1)^b e^{-i\pi\tau N} e^{-2iNz} f z`: a theta function of order {lean}`N` with
characteristic $`(a, b)` in Jacobi's normalization. -/
theorem comp_pi_mul_mem_thetaSections_iff {N a b : ℕ} {τ : ℂ} {f : ℂ → ℂ} :
    (fun z ↦ f (π * z)) ∈ thetaSections N τ (a / 2) (-(b / 2)) ↔
      Differentiable ℂ f ∧ (∀ z, f (z + π) = (-1) ^ a * f z) ∧
        ∀ z, f (z + π * τ) =
          (-1) ^ b * cexp (-(π * I * τ * N)) * cexp (-(2 * I * N * z)) * f z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsurj : Function.Surjective fun z : ℂ ↦ π * z := mul_left_surjective₀ hπ
  have hb (z : ℂ) : cexp (2 * π * I * ((-(b / 2) : ℝ) : ℂ) - π * I * N * τ - 2 * π * I * N * z) =
      (-1) ^ b * cexp (-(π * I * τ * N)) * cexp (-(2 * I * N * (π * z))) := by
    rw [← inv_neg_one, inv_pow, ← Complex.exp_two_pi_mul_I_mul_natCast_div_two, ← Complex.exp_neg,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mem_thetaSections_iff]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.comp (by fun_prop)⟩ (and_congr ?_ ?_)
  · simpa [mul_div_cancel₀ _ hπ, Function.comp_def] using
      h.comp (differentiable_id.div_const (π : ℂ))
  · refine (forall_congr' fun z ↦ ?_).trans hsurj.forall.symm
    push_cast
    rw [Complex.exp_two_pi_mul_I_mul_natCast_div_two, mul_add, mul_one]
  · exact (forall_congr' fun z ↦ by rw [hb, mul_add]).trans hsurj.forall.symm

/-- $`\Theta_{N,r}^{a,b}(\cdot|\tau)` is a theta function of order {lean}`N` with characteristic
$`(a, b)`: it is entire, $`\Theta(z + \pi) = (-1)^a \Theta(z)` and
$`\Theta(z + \pi\tau) = (-1)^b e^{-i\pi\tau N} e^{-2iNz} \Theta(z)`
({name}`TauCeti.comp_pi_mul_mem_thetaSections_iff`). This holds for all {lean}`N` and {lean}`τ`,
trivially when $`N = 0` or $`\operatorname{Im} \tau \le 0`. -/
@[simp]
theorem thetaBasis_comp_pi_mul_mem_thetaSections (N r a b : ℕ) (τ : ℂ) :
    (fun z ↦ thetaBasis N r a b (π * z) τ) ∈ thetaSections N τ (a / 2) (-(b / 2)) := by
  have h := Submodule.smul_mem _ (cexp (π * I * τ * ((r : ℂ) + a / 2) ^ 2 / N))
    (characteristicTheta_mem_thetaSections N τ (a / 2) (-(b / 2)) r)
  convert h using 1
  funext z
  rw [thetaBasis_eq_characteristicTheta, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero),
    Pi.smul_apply, smul_eq_mul]

/-- *Expansion of theta functions of order {lean}`N`* (Mumford, Chapter II, Proposition 1.3, for
$`g = 1`). For $`1 \le N` and $`0 < \operatorname{Im} \tau`, an entire function {lean}`f` with
$`f (z + \pi) = (-1)^a f z` and $`f (z + \pi\tau) = (-1)^b e^{-i\pi\tau N} e^{-2iNz} f z` is a
linear combination of the {lean}`N` functions $`\Theta_{N,r}^{a,b}(\cdot|\tau)`, $`r < N`, with
unique coefficients. -/
theorem existsUnique_eq_sum_thetaBasis {N a b : ℕ} (hN : 1 ≤ N) {τ : ℂ}
    (hτ : 0 < τ.im) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ z, f (z + π) = (-1) ^ a * f z)
    (h₂ : ∀ z, f (z + π * τ) =
      (-1) ^ b * cexp (-(π * I * τ * N)) * cexp (-(2 * I * N * z)) * f z) :
    ∃! c : Fin N → ℂ, ∀ z, f z = ∑ r : Fin N, c r * thetaBasis N r a b z τ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hmem := comp_pi_mul_mem_thetaSections_iff.2 ⟨hf, h₁, h₂⟩
  set B := thetaSectionsBasis hN hτ (a / 2) (-(b / 2))
  set e : Fin N → ℂ := fun r ↦ cexp (π * I * τ * ((r : ℕ) + (a : ℂ) / 2) ^ 2 / N)
  have he (r : Fin N) : e r ≠ 0 := Complex.exp_ne_zero _
  -- `f = ∑ c_r Θ_r` says that the section `f (π ·)` has the coordinates `c_r e_r` in `B`.
  have key (c : Fin N → ℂ) : (∀ z, f z = ∑ r : Fin N, c r * thetaBasis N r a b z τ) ↔
      (fun r ↦ c r * e r) = B.equivFun ⟨_, hmem⟩ := by
    rw [← LinearEquiv.symm_apply_eq, Module.Basis.equivFun_symm_apply, Subtype.ext_iff,
      eq_comm, funext_iff, (mul_left_surjective₀ hπ).forall]
    refine forall_congr' fun z ↦ ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      B, thetaSectionsBasis_apply, thetaBasis_eq_characteristicTheta, mul_div_cancel_left₀ _ hπ,
      mul_assoc, e]
  refine ⟨fun r ↦ B.equivFun ⟨_, hmem⟩ r / e r, (key _).2 (funext fun r ↦ ?_), fun c hc ↦ ?_⟩
  · exact div_mul_cancel₀ _ (he r)
  · exact funext fun r ↦ eq_div_of_mul_eq (he r) (congrFun ((key c).1 hc) r)

/-! ### Jacobi's four theta functions -/

/-- $`\Theta_{1,0}^{0,0} = \theta_3`. -/
@[simp]
theorem thetaBasis_one_zero_zero_zero (z τ : ℂ) :
    thetaBasis 1 0 0 0 z τ = jacobiThetaThree z τ := by
  simp [thetaBasis_def, jacobiThetaThree_def]

/-- $`\Theta_{1,0}^{0,1} = \theta_4`. -/
@[simp]
theorem thetaBasis_one_zero_zero_one (z τ : ℂ) :
    thetaBasis 1 0 0 1 z τ = jacobiThetaFour z τ := by
  simp [thetaBasis_def, jacobiThetaFour_def]

/-- $`\Theta_{1,0}^{1,0} = \theta_2`. -/
@[simp]
theorem thetaBasis_one_zero_one_zero (z τ : ℂ) :
    thetaBasis 1 0 1 0 z τ = jacobiThetaTwo z τ := by
  rw [thetaBasis_def, jacobiThetaTwo_def, thetaMultiplier_def]
  congr 2
  · push_cast
    ring
  · push_cast
    ring
  · simp

/-- $`\Theta_{1,0}^{1,1} = i\theta_1`. -/
@[simp]
theorem thetaBasis_one_zero_one_one (z τ : ℂ) :
    thetaBasis 1 0 1 1 z τ = I * jacobiThetaOne z τ := by
  rw [thetaBasis_def, jacobiThetaOne_def, thetaMultiplier_def, ← mul_assoc, ← mul_assoc,
    mul_neg, I_mul_I, neg_neg, one_mul]
  congr 2
  · push_cast
    ring
  · push_cast
    ring
  · simp

end TauCeti
