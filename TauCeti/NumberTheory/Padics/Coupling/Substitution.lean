/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.MvPowerSeries.CopySubst
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import scripts.DocRoles

set_option doc.verso true

/-!
# The coupling substitution of copies

Fix an index set $`\iota`, a distinguished index $`c_0` and scalars $`\delta : \iota \to R`. The
coupling substitution replaces, in the factor $`c` of a product $`\prod_c F_c`, the variables $`z`
by $`\delta_{c_0} z' + z''` for $`c = c_0` and by $`\delta_c z'` otherwise, in two copies $`z'`
(copy $`0`) and $`z''` (copy $`1`) of the variables. It is the substitution of copies
$`\operatorname{copySubst}(\operatorname{couplingSubst}(\delta, c_0, c))` with the coefficients
$`\operatorname{couplingSubst}(\delta, c_0, c) = (\delta(c), \text{if } c = c_0 \text{ then } 1 \text{ else } 0)`.

Only the factor $`c_0` involves $`z''`. So the derivative of the product in $`z''_x` differentiates
that factor alone: it is $`(\partial_x F_{c_0})(\delta_{c_0} z' + z'')` times the other factors. If
$`\partial_x F_{c_0} = L F_{c_0}`, this is $`L(\delta_{c_0} z' + z'')` times the whole product. Both
hold for any set of variables, by the chain rule {name}`MvPowerSeries.pderiv_copySubst`. If the
$`\delta c` and $`1` have norm at most $`1`, so do the coefficients
$`\operatorname{couplingSubst}(\delta, c_0, c, k)`, which is the hypothesis of the coefficient
selection {name}`TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst`.

In the proof of the Riemann hypothesis this substitution separates, along a family of couplings,
the variable raised to a power of $`p` from the one that occurs linearly.

## Main definitions and results

* {forward}`TauCeti.couplingSubst`: the coefficients of the coupling substitution, with
  {forward}`TauCeti.couplingSubst_def` and the simp lemmas {forward}`TauCeti.couplingSubst_zero` and
  {forward}`TauCeti.couplingSubst_one` evaluating them.
* {forward}`TauCeti.nnNorm_couplingSubst_le_one`: the coefficients have norm at most one when
  $`\delta c` and $`1` do.
* {forward}`TauCeti.pderiv_prod_copySubst_couplingSubst`: the derivative in the copy $`z''` of the
  product differentiates the factor $`c_0` alone.
* {forward}`TauCeti.pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul`: if
  $`\partial_x F_{c_0} = L F_{c_0}`, the derivative is $`L(\delta_{c_0} z' + z'')` times the
  product.
* {forward}`MvPowerSeries.prod_copySubst_couplingSubst_factor` factors an indexed product when
  its distinguished factor has the form $`F i_0 = W \exp(c Z)`.

## References

* {forward}`TauCeti.couplingSubst`, {forward}`TauCeti.nnNorm_couplingSubst_le_one` and
  {forward}`TauCeti.pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul` adapt the source's
  New.couplingSubst, the source's norm bound on the coupling coefficients and the source's
  derivative rule for the coupled product in
  [src/New/Derivatives/Sharpness/Couplings.lean][Couplings] of
  {url}`https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709`. There the
  index type is {forward_lean}`Fin (n + 1)` with $`c_0 = 0` and $`\delta 0 = 1`, the scalars lie in
  $`\mathbb{C}_p`, the variables are finite and every factor is the same series. Here the index set,
  the distinguished index and the factors are arbitrary, any set of variables is allowed, and the
  norm bound holds in every seminormed ring. The factor-isolation rule
  {forward}`TauCeti.pderiv_prod_copySubst_couplingSubst` is new.

[Couplings]: https://github.com/leanprover-community/riemann-hypothesis/blob/3ad0b4b58709ee1275b7020c90ba97eb1eabd6e5/src/New/Derivatives/Sharpness/Couplings.lean
-/

public section

namespace TauCeti

open MvPowerSeries Finset

/-- The coefficients of the coupling substitution $`z_{c_0} = \delta_{c_0} z' + z''`,
$`z_c = \delta_c z'` for $`c \ne c_0`, in two copies $`z'` (copy $`0`) and $`z''` (copy $`1`) of the
variables: the copy $`0` has coefficient {lean}`δ c`, and the copy $`1` has coefficient $`1` for
$`c = c_0` and $`0` otherwise.

This is the source's New.couplingSubst in [src/New/Derivatives/Sharpness/Couplings.lean][Couplings]
of {url}`https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709`, there for
the index type {forward_lean}`Fin (n + 1)` with $`c_0 = 0`.

[Couplings]: https://github.com/leanprover-community/riemann-hypothesis/blob/3ad0b4b58709ee1275b7020c90ba97eb1eabd6e5/src/New/Derivatives/Sharpness/Couplings.lean
-/
def couplingSubst {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (δ : ι → R) (c₀ c : ι) :
    Fin 2 → R :=
  ![δ c, if c = c₀ then 1 else 0]

section Coefficients

variable {ι R : Type*} [DecidableEq ι]

section ZeroOne

variable [Zero R] [One R] (δ : ι → R) (c₀ c : ι)

/-- The coefficient family {lean}`couplingSubst δ c₀ c` is {lean}`![δ c, if c = c₀ then 1 else 0]`.
-/
theorem couplingSubst_def : couplingSubst δ c₀ c = ![δ c, if c = c₀ then 1 else 0] := by
  rfl

/-- The copy $`0` of {lean}`couplingSubst δ c₀ c` has coefficient {lean}`δ c`. -/
@[simp]
theorem couplingSubst_zero : couplingSubst δ c₀ c 0 = δ c := by
  simp [couplingSubst_def]

/-- The copy $`1` of {lean}`couplingSubst δ c₀ c` has coefficient $`1` for $`c = c_0` and $`0`
otherwise. -/
@[simp]
theorem couplingSubst_one : couplingSubst δ c₀ c 1 = if c = c₀ then 1 else 0 := by
  simp [couplingSubst_def]

end ZeroOne

/-- *The coupling coefficients have norm at most one.* In a seminormed ring, if {lean}`‖δ c‖₊ ≤ 1`
and {lean}`‖(1 : R)‖₊ ≤ 1`, then every coefficient of {lean}`couplingSubst δ c₀ c` has norm at most
$`1`. This is the hypothesis ha of
{name}`TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst`.

This adapts the source's norm bound on the coupling coefficients in
[src/New/Derivatives/Sharpness/Couplings.lean][Couplings] of
{url}`https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709`, there over
$`\mathbb{C}_p`.

[Couplings]: https://github.com/leanprover-community/riemann-hypothesis/blob/3ad0b4b58709ee1275b7020c90ba97eb1eabd6e5/src/New/Derivatives/Sharpness/Couplings.lean
-/
theorem nnNorm_couplingSubst_le_one [SeminormedRing R] {δ : ι → R} {c : ι} (hδ : ‖δ c‖₊ ≤ 1)
    (h_one : ‖(1 : R)‖₊ ≤ 1) (c₀ : ι) (k : Fin 2) : ‖couplingSubst δ c₀ c k‖₊ ≤ 1 := by
  match k with
  | 0 =>
    rw [couplingSubst_zero]
    exact hδ
  | 1 =>
    rw [couplingSubst_one]
    split_ifs
    · exact h_one
    · rw [nnNorm_zero]
      exact zero_le_one

end Coefficients

variable {σ R ι : Type*} [CommRing R] [DecidableEq ι]

/-- *Only the factor {lean}`c₀` involves the copy $`z''`.* With $`c_0 \in s`, the derivative of
{lean}`∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c)` in $`z''_x` is
$`(\partial_x F_{c_0})(\delta_{c_0} z' + z'')` times the product of the other factors. Any set of
variables is allowed. -/
theorem pderiv_prod_copySubst_couplingSubst (δ : ι → R) {c₀ : ι} {s : Finset ι} (hc₀ : c₀ ∈ s)
    (F : ι → MvPowerSeries σ R) (x : σ) :
    pderiv (x, 1) (∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c)) =
      copySubst (couplingSubst δ c₀ c₀) (pderiv x (F c₀)) *
        ∏ c ∈ s.erase c₀, copySubst (couplingSubst δ c₀ c) (F c) := by
  -- By the chain rule, the factors `c ≠ c₀` have derivative `0` in the copy `1`.
  have h_rest (c : ι) (_ : c ∈ s) (hc : c ≠ c₀) :
      (∏ i ∈ s.erase c, copySubst (couplingSubst δ c₀ i) (F i)) •
        pderiv (x, 1) (copySubst (couplingSubst δ c₀ c) (F c)) = 0 := by
    simp [pderiv_copySubst, hc]
  rw [Derivation.leibniz_prod, sum_eq_single_of_mem c₀ hc₀ h_rest]
  simp [pderiv_copySubst, smul_eq_mul, mul_comm]

/-- *The derivative in the copy $`z''` after a coupling substitution.* Let $`c_0 \in s` and
$`\partial_x F_{c_0} = L F_{c_0}`. Then the derivative of $`G` =
{lean}`∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c)`, that is, of
$`G(z', z'') = F_{c_0}(\delta_{c_0} z' + z'') \prod_{c \in s, c \ne c_0} F_c(\delta_c z')`, in
$`z''_x` is $`L(\delta_{c_0} z' + z'') G`. Any set of variables is allowed.

This adapts the source's derivative rule for the coupled product in
[src/New/Derivatives/Sharpness/Couplings.lean][Couplings] of
{url}`https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709`, there over
{forward_lean}`Fin (n + 1)` with $`c_0 = 0`, $`\delta 0 = 1`, finitely many variables and one series
{lean}`F` in every factor.

[Couplings]: https://github.com/leanprover-community/riemann-hypothesis/blob/3ad0b4b58709ee1275b7020c90ba97eb1eabd6e5/src/New/Derivatives/Sharpness/Couplings.lean
-/
theorem pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul (δ : ι → R) {c₀ : ι}
    {s : Finset ι} (hc₀ : c₀ ∈ s) {F : ι → MvPowerSeries σ R} {L : MvPowerSeries σ R} {x : σ}
    (hF : pderiv x (F c₀) = L * F c₀) :
    pderiv (x, 1) (∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c)) =
      copySubst (couplingSubst δ c₀ c₀) L * ∏ c ∈ s, copySubst (couplingSubst δ c₀ c) (F c) := by
  rw [pderiv_prod_copySubst_couplingSubst δ hc₀ F x, hF, map_mul, mul_assoc,
    mul_prod_erase s (fun c ↦ copySubst (couplingSubst δ c₀ c) (F c)) hc₀]

end TauCeti

namespace MvPowerSeries

open Finset TauCeti

/-- Suppose the distinguished factor has the form $`F i_0 = W \exp(c Z)`, where {lean}`W` has
inverse {lean}`Winv` and {lean}`Z` has zero constant term. The product of the coupling substitutions
factors as the exponential of {lean}`c` times the difference of the two translated copies of
{lean}`Z`, times three factors. These are the copy {lean}`![1, 0]` of the product {lean}`U` of the
rescaled series, the translated copy {lean}`![δ i₀, 1]` of {lean}`W`, and the copy
{lean}`![δ i₀, 0]` of {lean}`Winv`. -/
theorem prod_copySubst_couplingSubst_factor {X K I : Type*} [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I]
    (F : I → MvPowerSeries X K) (U W Winv Z : MvPowerSeries X K) (c : K) (δ : I → K) (i₀ : I)
    (hZ : constantCoeff Z = 0) (hWI : W * Winv = 1)
    (hF : F i₀ = W * (PowerSeries.exp K).subst (c • Z))
    (hU : ∏ i : I, rescale (fun _ : X ↦ δ i) (F i) = U) :
    ∏ i : I, copySubst (couplingSubst δ i₀ i) (F i) =
      copySubst ![1, 0] U * copySubst ![δ i₀, 1] W * copySubst ![δ i₀, 0] Winv *
        (PowerSeries.exp K).subst (c • (copySubst ![δ i₀, 1] Z - copySubst ![δ i₀, 0] Z)) := by
  classical
  let d := δ i₀
  let B := (univ.erase i₀).prod fun i ↦ copySubst ![δ i, 0] (F i)
  have hG : ∏ i : I, copySubst (couplingSubst δ i₀ i) (F i) =
      copySubst ![d, 1] (F i₀) * B := by
    -- The distinguished factor has the weights `![d, 1]`, and the others `![δ i, 0]`.
    have hc₀ : couplingSubst δ i₀ i₀ = ![d, 1] := by simp [couplingSubst_def, d]
    rw [← mul_prod_erase _ _ (mem_univ i₀), hc₀]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦ by
      rw [couplingSubst_def, ite_eq_right (ne_of_mem_erase hi)])
  have hB : copySubst ![1, 0] U = copySubst ![d, 0] (F i₀) * B := by
    rw [← hU, map_prod, ← mul_prod_erase _ _ (mem_univ i₀)]
    have hsource (r : K) : (fun k ↦ ![1, (0 : K)] k * r) = ![r, 0] := by
      simpa [Pi.smul_def, mul_comm r] using Matrix.smul_vec2 r (1 : K) 0
    have hr (r : K) (P : MvPowerSeries X K) :
        (rescale fun _ : X × Fin 2 ↦ r) (copySubst ![1, 0] P) = copySubst ![r, 0] P :=
      (rescale_copySubst_copies ![1, 0] (fun _ ↦ r) P).trans (by rw [hsource])
    simp only [← rescale_copySubst, hr, B, d]
  let Z₀ := copySubst ![d, 0] Z
  let Z₁ := copySubst ![d, 1] Z
  have hz₀ : PowerSeries.HasSubst (c • Z₀) := .of_constantCoeff_zero (by
    simp only [Z₀, constantCoeff_smul, constantCoeff_copySubst, hZ, smul_zero])
  have hz' : PowerSeries.HasSubst (c • (Z₁ - Z₀)) := .of_constantCoeff_zero (by
    simp only [Z₀, Z₁, constantCoeff_smul, map_sub, constantCoeff_copySubst, sub_self, smul_zero])
  have hE : (PowerSeries.exp K).subst (c • Z₀) *
      (PowerSeries.exp K).subst (c • (Z₁ - Z₀)) = (PowerSeries.exp K).subst (c • Z₁) := by
    rw [← PowerSeries.subst_exp_add hz₀ hz', ← smul_add, add_sub_cancel]
  have hunit := congrArg (copySubst ![d, 0]) hWI
  rw [map_mul, map_one] at hunit
  rw [hG, hB, hF]
  have hs : PowerSeries.HasSubst (c • Z) := .of_constantCoeff_zero (by simp [hZ])
  have hcs (a : Fin 2 → K) : copySubst a ((PowerSeries.exp K).subst (c • Z)) =
      (PowerSeries.exp K).subst (c • copySubst a Z) := by
    rw [copySubst_apply, subst_powerSeriesSubst (hasSubst_sum_smul_X a) hs, ← copySubst_apply,
      map_smul]
  simp only [map_mul, hcs]
  rw [← hE]
  linear_combination -B * (PowerSeries.exp K).subst (c • Z₀) *
    copySubst ![d, 1] W * (PowerSeries.exp K).subst (c • (Z₁ - Z₀)) * hunit

end MvPowerSeries
