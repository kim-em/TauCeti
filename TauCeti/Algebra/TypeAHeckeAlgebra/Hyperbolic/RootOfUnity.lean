/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.RootOfUnity
import TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.ExceptionalLine
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import Mathlib.Tactic.FieldSimp
import scripts.DocRoles

set_option doc.verso true

/-!
# Root-of-unity hyperbolic Markov trace parameters

In {module}`TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.Basic`, at the Hecke parameter
$`q = \exp(-\theta)` and rescaled braid generators $`\gamma_i = I \exp(-\alpha) \cdot T_i`, the
positive and negative stabilization constants of a Markov trace with native projection parameter
$`\eta` agree (for $`\cosh \alpha \cosh \theta \neq 0`) if and only if
$`\eta = (1 - \tanh \alpha \tanh \theta) / 2` ({name}`TauCeti.hyperbolicProjParam`), while
Wenzl's complementary projection convention assigns
$`\eta_W = 1 - \eta = (1 + \tanh \alpha \tanh \theta) / 2`
({name}`TauCeti.hyperbolicWenzlProjParam`).

This file specializes the exceptional-line hyperbolic dictionary
({module}`TauCeti.Algebra.TypeAHeckeAlgebra.Hyperbolic.ExceptionalLine`) to the root-of-unity
exceptional points $`\theta = \pi I / l` and
$`\alpha = (k / l + 1 / 2) \pi I = k \theta + \pi I / 2` ($`l \geq 3`, $`0 < k < l`,
$`Q = \exp(-2 \pi I / l)`):

* Specializing {name}`TauCeti.hyperbolicProjParam_mul_add_pi_mul_I_div_two` gives the native
  parameter $`a_{-k}(Q)` and Wenzl parameter $`a_k(Q)`.
* Replacing $`k` by $`l - k` exchanges the two projection conventions, $`k = m` at $`l = 2m`
  gives $`1 / 2`, and $`k \in \{1, l - 1\}` (all of $`l = 3`) gives scalar endpoints
  $`\{0, 1\}` whereas $`2 \leq k \leq l - 2` ($`l \geq 4`) lies strictly in $`(0, 1)`.

## Main results

* {name}`TauCeti.wenzlParam_neg_two_hyperbolicHeckeParam_rootOfUnity_sq`: the squared-cosine
  Jones parameter $`a_{-2}(q^2) = (4 \cos^2(\pi / l))^{-1}` at $`\theta = \pi I / l`.
* {forward}`TauCeti.hyperbolicProjParam_rootOfUnity`,
  {forward}`TauCeti.hyperbolicWenzlProjParam_rootOfUnity`,
  {forward}`TauCeti.hyperbolicProjParam_rootOfUnity_sub`,
  {forward}`TauCeti.hyperbolicWenzlProjParam_rootOfUnity_sub`,
  {forward}`TauCeti.hyperbolicProjParam_rootOfUnity_middle`,
  {forward}`TauCeti.exists_mem_Ioo_hyperbolicProjParam_rootOfUnity_iff`, and
  {forward}`TauCeti.hyperbolicProjParam_rootOfUnity_mem_pair_iff`: the root-of-unity exceptional
  point values, complementary states, middle value, and separation of scalar endpoints from
  $`(0, 1)` interior parameters.
* The Markov trace characterizations at the root-of-unity exceptional points:
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_hyperbolicGen_rootOfUnity_eq_iff`
  and
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_hyperbolicGen_rootOfUnity_eq_iff_wenzl`

## References

* H. Wenzl, _Hecke algebras of type $`A_n` and subfactors_, Invent. Math. 92 (1988), 349–383, §§2–3.
* V. F. R. Jones, _Hecke algebra representations of braid groups and link polynomials_,
  Ann. of Math. 126 (1987), 335–388, §§5–6, 11.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- *Squared-cosine Jones parameter at $`\theta = \pi \cdot I / l`.* For
{forward_lean}`q = hyperbolicHeckeParam (π * I / l)` (so
$`Q = q^2 = \exp (-2 \cdot \pi \cdot I / l)`), the Jones parameter $`a_{-2}(Q)` is
{lean}`(4 * cos (π / l) ^ 2)⁻¹` for every $`l : \mathbb{N}`. -/
theorem wenzlParam_neg_two_hyperbolicHeckeParam_rootOfUnity_sq (l : ℕ) :
    wenzlParam (-2) ((hyperbolicHeckeParam (π * I / l) : ℂ) ^ 2) =
      (((4 * Real.cos (π / l) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have harg : -2 * ((π : ℂ) * I / l) = -(2 * (π / (l : ℂ)) * I) := by ring
  rw [val_hyperbolicHeckeParam_sq, harg, wenzlParam_exp_neg, wenzlParam_neg_two_exp_mul_I,
    ← ofReal_natCast, ← ofReal_div, ← ofReal_cos]
  norm_cast

private theorem rootOfUnity_alpha_eq (l k : ℕ) :
    ((k : ℂ) / l + 1 / 2) * π * I = (k : ℤ) * (π * I / l) + π * I / 2 := by
  push_cast
  ring

private theorem neg_two_mul_pi_mul_I_div (l : ℕ) :
    -2 * (π * I / (l : ℂ)) = -(2 * π * I / l) := by
  ring

private theorem rootOfUnity_cosh_ne_zero {l : ℕ} (hl : 3 ≤ l) :
    cosh (π * I / l) ≠ 0 := by
  rw [← ofReal_natCast]
  exact cosh_pi_mul_I_div_ne_zero (by exact_mod_cast (by omega : 2 < l))

private theorem rootOfUnity_sinh_ne_zero {l k : ℕ} (hk₀ : 0 < k) (hkl : k < l) :
    sinh ((k : ℤ) * (π * I / l)) ≠ 0 := by
  simpa using sinh_ofReal_mul_pi_mul_I_div_ne_zero (Nat.cast_pos.2 hk₀) (Nat.cast_lt.2 hkl)

/-- *Native projection parameter at the root-of-unity exceptional points.* For $`l \ge 3` and
$`0 < k < l`, at $`\theta = \pi \cdot I / l` and
$`\alpha = (k / l + 1 / 2) \cdot \pi \cdot I = k \cdot \theta + \pi \cdot I / 2`, specializing
{name}`hyperbolicProjParam_mul_add_pi_mul_I_div_two` identifies the native parameter
{forward_lean}`hyperbolicProjParam α θ` with $`a_{-k}(\exp (-2 \cdot \pi \cdot I / l))`. -/
theorem hyperbolicProjParam_rootOfUnity {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k) (hkl : k < l) :
    hyperbolicProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) =
      wenzlParam (-(k : ℤ)) (exp (-(2 * π * I / l))) := by
  rw [rootOfUnity_alpha_eq,
    hyperbolicProjParam_mul_add_pi_mul_I_div_two (rootOfUnity_cosh_ne_zero hl)
      (rootOfUnity_sinh_ne_zero hk₀ hkl),
    neg_two_mul_pi_mul_I_div]

/-- *Wenzl projection parameter at the root-of-unity exceptional points.* For $`l \ge 3` and
$`0 < k < l`, at $`\theta = \pi \cdot I / l` and $`\alpha = (k / l + 1 / 2) \cdot \pi \cdot I`,
Wenzl's parameter {forward_lean}`hyperbolicWenzlProjParam α θ = 1 - hyperbolicProjParam α θ` equals
$`a_k(\exp (-2 \cdot \pi \cdot I / l))`. -/
theorem hyperbolicWenzlProjParam_rootOfUnity {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k) (hkl : k < l) :
    hyperbolicWenzlProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) =
      wenzlParam (k : ℤ) (exp (-(2 * π * I / l))) := by
  rw [rootOfUnity_alpha_eq,
    hyperbolicWenzlProjParam_mul_add_pi_mul_I_div_two (rootOfUnity_cosh_ne_zero hl)
      (rootOfUnity_sinh_ne_zero hk₀ hkl),
    neg_two_mul_pi_mul_I_div]

/-- *Complementary state $`l - k` at the roots of unity (Wenzl convention).* Replacing {lean}`k` by
$`l - k` in $`\{1, \ldots, l - 1\}` exchanges Wenzl's parameter with the native parameter at
{lean}`k`. -/
theorem hyperbolicWenzlProjParam_rootOfUnity_sub {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k)
    (hkl : k < l) :
    hyperbolicWenzlProjParam ((((l - k : ℕ) : ℂ) / l + 1 / 2) * π * I) (π * I / l) =
      hyperbolicProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) := by
  rw [hyperbolicWenzlProjParam_rootOfUnity hl (by omega) (by omega),
    hyperbolicProjParam_rootOfUnity hl hk₀ hkl,
    wenzlParam_sub_exp_neg_two_pi_mul_I_div (by omega) hkl.le]

/-- *Complementary state $`l - k` at the roots of unity (native convention).* Replacing {lean}`k` by
$`l - k` in $`\{1, \ldots, l - 1\}` exchanges the native parameter with Wenzl's parameter at
{lean}`k`. -/
theorem hyperbolicProjParam_rootOfUnity_sub {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k) (hkl : k < l) :
    hyperbolicProjParam ((((l - k : ℕ) : ℂ) / l + 1 / 2) * π * I) (π * I / l) =
      hyperbolicWenzlProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) := by
  have h := hyperbolicWenzlProjParam_rootOfUnity_sub (l := l) (k := l - k) hl
    (by omega) (by omega)
  rw [Nat.sub_sub_self hkl.le] at h
  exact h.symm

/-- *Middle value at even $`l = 2 \cdot m`.* For every $`m : \mathbb{N}`, the native root-of-unity
exceptional parameter at $`l = 2 \cdot m` and $`k = m` is $`1 / 2`. -/
theorem hyperbolicProjParam_rootOfUnity_middle (m : ℕ) :
    hyperbolicProjParam (((m : ℂ) / (2 * m : ℕ) + 1 / 2) * π * I) (π * I / (2 * m : ℕ)) =
      1 / 2 := by
  rw [hyperbolicProjParam_def]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have hα : ((m : ℂ) / (2 * m : ℕ) + 1 / 2) * π * I = π * I := by
      push_cast
      field_simp [hmC]
      ring
    have htanh : tanh (π * I) = 0 := by
      simpa using tanh_add_pi_mul_I 0
    rw [hα, htanh, zero_mul, sub_zero]

/-- *Middle value at even $`l = 2 \cdot m` (Wenzl convention).* For every $`m : \mathbb{N}`, Wenzl's
root-of-unity exceptional parameter at $`l = 2 \cdot m` and $`k = m` is $`1 / 2`. -/
theorem hyperbolicWenzlProjParam_rootOfUnity_middle (m : ℕ) :
    hyperbolicWenzlProjParam (((m : ℂ) / (2 * m : ℕ) + 1 / 2) * π * I) (π * I / (2 * m : ℕ)) =
      1 / 2 := by
  rw [hyperbolicWenzlProjParam_eq_one_sub, hyperbolicProjParam_rootOfUnity_middle m]
  norm_num

/-- *Nontrivial $`(0, 1)` interior characterization at the roots of unity (Wenzl convention).* For
$`l \ge 3` and $`0 < k < l`, Wenzl's root-of-unity parameter lies strictly in $`(0, 1)` if and only
if $`2 \le k` and $`k + 2 \le l`. -/
theorem exists_mem_Ioo_hyperbolicWenzlProjParam_rootOfUnity_iff {l k : ℕ} (hl : 3 ≤ l)
    (hk₀ : 0 < k) (hkl : k < l) :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1,
      hyperbolicWenzlProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) = η) ↔
        2 ≤ k ∧ k + 2 ≤ l := by
  rw [hyperbolicWenzlProjParam_rootOfUnity hl hk₀ hkl, wenzlParam_exp_neg,
    exists_mem_Ioo_wenzlParam_exp_two_pi_mul_I_div_iff hl hk₀ hkl]

/-- *Nontrivial $`(0, 1)` interior characterization at the roots of unity (native convention).* For
$`l \ge 3` and $`0 < k < l`, the native root-of-unity parameter lies strictly in $`(0, 1)` if and
only if $`2 \le k` and $`k + 2 \le l` (hence $`l \ge 4`). -/
theorem exists_mem_Ioo_hyperbolicProjParam_rootOfUnity_iff {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k)
    (hkl : k < l) :
    (∃ η ∈ Set.Ioo (0 : ℝ) 1,
      hyperbolicProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) = η) ↔
        2 ≤ k ∧ k + 2 ≤ l := by
  rw [← hyperbolicWenzlProjParam_rootOfUnity_sub hl hk₀ hkl,
    exists_mem_Ioo_hyperbolicWenzlProjParam_rootOfUnity_iff hl (by omega) (by omega)]
  omega

/-- *Scalar-endpoint {lean}`({0, 1} : Set ℂ)` characterization at the roots of unity (Wenzl
convention).* For $`l \ge 3` and $`0 < k < l`, Wenzl's root-of-unity parameter belongs to
{lean}`({0, 1} : Set ℂ)` if and only if $`k = 1` or $`k + 1 = l`. -/
theorem hyperbolicWenzlProjParam_rootOfUnity_mem_pair_iff {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k)
    (hkl : k < l) :
    hyperbolicWenzlProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) ∈ ({0, 1} : Set ℂ) ↔
      k = 1 ∨ k + 1 = l := by
  rw [hyperbolicWenzlProjParam_rootOfUnity hl hk₀ hkl, wenzlParam_exp_neg,
    wenzlParam_exp_two_pi_mul_I_div_mem_pair_iff hl hk₀ hkl]

/-- *Scalar-endpoint {lean}`({0, 1} : Set ℂ)` characterization at the roots of unity (native
convention).* For $`l \ge 3` and $`0 < k < l`, the native root-of-unity parameter belongs to
{lean}`({0, 1} : Set ℂ)` if and only if $`k = 1` or $`k + 1 = l` (which covers every $`0 < k < 3`
when $`l = 3`). -/
theorem hyperbolicProjParam_rootOfUnity_mem_pair_iff {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k)
    (hkl : k < l) :
    hyperbolicProjParam (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) ∈ ({0, 1} : Set ℂ) ↔
      k = 1 ∨ k + 1 = l := by
  rw [← hyperbolicWenzlProjParam_rootOfUnity_sub hl hk₀ hkl,
    hyperbolicWenzlProjParam_rootOfUnity_mem_pair_iff hl (by omega) (by omega)]
  omega

namespace InfiniteTypeAHeckeAlgebra

/-- *Markov trace characterization at the root-of-unity exceptional points (native convention).* For
$`l \ge 3` and $`0 < k < l`, on the Hecke algebra at $`\theta = \pi \cdot I / l`
($`Q = \exp (-2 \cdot \pi \cdot I / l)`), a Markov trace with native projection parameter {lean}`η`
has equal stabilization constants at $`\alpha = (k / l + 1 / 2) \cdot \pi \cdot I` if and only if
$`\eta = a_{-k}(Q)`. -/
theorem IsMarkovTrace.map_hyperbolicGen_rootOfUnity_eq_iff {l k : ℕ} (hl : 3 ≤ l) (hk₀ : 0 < k)
    (hkl : k < l) {z η : ℂ}
    {τ : InfiniteTypeAHeckeAlgebra ℂ (hyperbolicHeckeParam (π * I / l)) →ₗ[ℂ] ℂ}
    (hτ : IsMarkovTrace z τ)
    (hz : z = exp (-(π * I / l)) * η - exp (π * I / l) * (1 - η)) (n : ℕ) :
    τ (hyperbolicGen (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) n) =
        τ ↑(hyperbolicGen (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) n)⁻¹ ↔
      η = wenzlParam (-(k : ℤ)) (exp (-(2 * π * I / l))) := by
  rw [rootOfUnity_alpha_eq,
    hτ.map_hyperbolicGen_line_eq_iff hz (rootOfUnity_cosh_ne_zero hl)
      (rootOfUnity_sinh_ne_zero hk₀ hkl) n,
    neg_two_mul_pi_mul_I_div]

/-- *Markov trace characterization at the root-of-unity exceptional points (Wenzl convention).* For
$`l \ge 3` and $`0 < k < l`, a Markov trace with Wenzl projection parameter $`\eta_W` has equal
stabilization constants at $`\theta = \pi \cdot I / l`,
$`\alpha = (k / l + 1 / 2) \cdot \pi \cdot I` if and only if
$`\eta_W = a_k(\exp (-2 \cdot \pi \cdot I / l))`. -/
theorem IsMarkovTrace.map_hyperbolicGen_rootOfUnity_eq_iff_wenzl {l k : ℕ} (hl : 3 ≤ l)
    (hk₀ : 0 < k) (hkl : k < l) {z ηW : ℂ}
    {τ : InfiniteTypeAHeckeAlgebra ℂ (hyperbolicHeckeParam (π * I / l)) →ₗ[ℂ] ℂ}
    (hτ : IsMarkovTrace z τ)
    (hz : z = exp (-(π * I / l)) * (1 - ηW) - exp (π * I / l) * ηW) (n : ℕ) :
    τ (hyperbolicGen (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) n) =
        τ ↑(hyperbolicGen (((k : ℂ) / l + 1 / 2) * π * I) (π * I / l) n)⁻¹ ↔
      ηW = wenzlParam (k : ℤ) (exp (-(2 * π * I / l))) := by
  rw [rootOfUnity_alpha_eq,
    hτ.map_hyperbolicGen_line_eq_iff_wenzl hz (rootOfUnity_cosh_ne_zero hl)
      (rootOfUnity_sinh_ne_zero hk₀ hkl) n,
    neg_two_mul_pi_mul_I_div]

end InfiniteTypeAHeckeAlgebra

end TauCeti
