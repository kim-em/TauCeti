/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.MulAlphabet
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import scripts.DocRoles

set_option doc.verso true

/-!
# The substitutions $`f \mapsto f[X(1 - t)]` and $`f \mapsto f[X/(1 - q)]`

Let $`A` be a commutative ring and $`t \in A`. The alphabet $`1 - t` is the specialization
$`\operatorname{eval}_{(1)} * \operatorname{eval}_{(t)}^{-1}` of $`\Lambda_A`, the difference of the
alphabets with the single letters $`1` and $`t` in the convolution group. This file studies the
endomorphism $`f \mapsto f[X(1 - t)]` of the $`A`-algebra $`\Lambda_A` that multiplies the alphabet
$`X` of the symmetric functions by $`1 - t`. On the standard generators it is

$`h_n[X(1 - t)] = \sum_{i + j = n} (-t)^j h_i e_j`,
$`e_n[X(1 - t)] = \sum_{i + j = n} (-t)^j e_i h_j`, $`p_n[X(1 - t)] = (1 - t^n) p_n`.

At $`t = 0` it is the identity and at $`t = 1` it is the counit. When $`B` is an $`A`-algebra and a
special λ-ring in which the image of $`t` is a line element, the plethysm of $`f[X(1 - t)]` with
$`g \in B` is $`f[(1 - t) g]`.

Over the power series ring $`R[\![q]\!]` the alphabet $`1 - q` has the inverse
$`1/(1 - q) = 1 + q + q^2 + \cdots`: the corresponding specialization is the principal
specialization $`ps_q(f) = f(1, q, q^2, \ldots)`, extended linearly to $`\Lambda_{R[\![q]\!]}`. The
endomorphism $`f \mapsto f[X/(1 - q)]` has
$`h_n[X/(1 - q)] = \sum_{\mu \vdash n} ps_q(m_\mu) h_\mu`,
$`e_n[X/(1 - q)] = \sum_{\mu \vdash n} ps_q(e_\mu) m_\mu` and $`p_n[X/(1 - q)] = ps_q(p_n) p_n`,
where $`ps_q(p_n) (1 - q^n) = 1`. It is the coefficientwise limit of the substitutions
$`f \mapsto f[X(1 + q + \cdots + q^{k - 1})]`, and it is inverse to $`f \mapsto f[X(1 - q)]`.

The inversion is proved over every commutative ring $`A` with an element $`q` and a specialization
$`\varphi` of $`\Lambda_A` such that $`\varphi(h_r) (1 - q)(1 - q^2) \cdots (1 - q^r) = 1` for all
$`r`; this also covers fields in which no $`1 - q^r` with $`r \ge 1` vanishes. The condition gives
$`\varphi = 1 + q \varphi` as alphabets, hence $`X \varphi = X + q X \varphi`, that is
$`(X \varphi)(1 - q) = X`. For the other order, the composite and the identity are both solutions
$`Y` of $`Y = X (1 - q) + q Y`, and this equation determines $`Y` on the $`h_n` by recursion because
the $`1 - q^n` are units.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.mulOneSub`: the substitution $`f \mapsto f[X(1 - t)]` of
  $`\Lambda_A`.
* {forward}`TauCeti.SymmetricFunction.divOneSub`: the substitution $`f \mapsto f[X/(1 - q)]` of
  $`\Lambda_{R[\![q]\!]}`.
* {forward}`TauCeti.SymmetricFunction.mulOneSubEquiv`: the automorphism $`f \mapsto f[X(1 - q)]` of
  $`\Lambda_{R[\![q]\!]}`, with inverse $`f \mapsto f[X/(1 - q)]`.

## Main results

* {forward}`TauCeti.SymmetricFunction.mulOneSub_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.mulOneSub_of_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.mulOneSub_of_stablePsum`: the values of
  $`f \mapsto f[X(1 - t)]`.
* {forward}`TauCeti.SymmetricFunction.map_mulOneSub`: the substitution $`f \mapsto f[X(1 - t)]`
  commutes with the change of coefficients.
* {forward}`TauCeti.SymmetricFunction.plethysm_mulOneSub_of_isLine`: the comparison with plethysm.
* {forward}`TauCeti.SymmetricFunction.mulOneSub_comp_mulAlphabet`,
  {forward}`TauCeti.SymmetricFunction.mulAlphabet_comp_mulOneSub`: the substitution
  $`f \mapsto f[X(1 - q)]` is invertible as soon as the alphabet $`1/(1 - q)` exists.
* {forward}`TauCeti.SymmetricFunction.divOneSub_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.divOneSub_of_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.divOneSub_of_stablePsum`: the values of
  $`f \mapsto f[X/(1 - q)]`.
* {forward}`TauCeti.SymmetricFunction.coeff_specialization_mulAlphabet_eval_X_pow`: the
  coefficientwise convergence of $`f[X(1 + q + \cdots + q^{k - 1})]` to $`f[X/(1 - q)]`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8 for plethysm, and Chapter III, Section 2, where $`h_n[X(1 - t)]` is the symmetric
  function $`q_n(x; t)`.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011).
-/

public section

open Finset WithConv
open scoped PowerSeries

namespace TauCeti.SymmetricFunction

/-! ### The alphabet $`X(1 - t)` -/

section OneSub

variable {A : Type*} [CommRing A]

/-- *The substitution $`f \mapsto f[X(1 - t)]`*: the endomorphism of the {lean}`A`-algebra
$`\Lambda_A` multiplying the alphabet by the difference $`1 - t` of the single letters $`1` and
{lean}`t`. -/
noncomputable def mulOneSub (t : A) : SymmetricFunction A →ₐ[A] SymmetricFunction A :=
  (mulAlphabet (toConv (eval A ![1]) * (toConv (eval A ![t]))⁻¹)).ofConv

/-- *$`X(1 - t)` is $`X` minus $`t X`*: $`f \mapsto f[X(1 - t)]` is the convolution quotient of the
identity by the scaling $`f \mapsto f[t X]`. -/
theorem toConv_mulOneSub (t : A) : toConv (mulOneSub t) =
    toConv (AlgHom.id A _) * (mulAlphabet (toConv (eval A ![t])))⁻¹ := by
  rw [mulOneSub, toConv_ofConv, map_mul, map_inv, mulAlphabet_eval_one]

/-- *The value on $`h_n`*: $`h_n[X(1 - t)] = \sum_{i + j = n} (-t)^j h_i e_j`. -/
theorem mulOneSub_of_stableHsymm (t : A) (n : ℕ) :
    mulOneSub t (DirectSum.of _ n (stableHsymm A n)) = ∑ p ∈ antidiagonal n,
      (-t) ^ p.2 • (DirectSum.of _ p.1 (stableHsymm A p.1) *
        DirectSum.of _ p.2 (stableEsymm A p.2) : SymmetricFunction A) := by
  rw [← ofConv_toConv (mulOneSub t), toConv_mulOneSub, convMul_apply_of_stableHsymm]
  refine sum_congr rfl fun p _ => ?_
  rw [convInv_apply_of_stableHsymm, mulAlphabet_eval_single_of, ofConv_toConv,
    AlgHom.id_apply, neg_pow t, mul_smul_comm, mul_smul_comm]
  module

/-- *The value on $`e_n`*: $`e_n[X(1 - t)] = \sum_{i + j = n} (-t)^j e_i h_j`. -/
theorem mulOneSub_of_stableEsymm (t : A) (n : ℕ) :
    mulOneSub t (DirectSum.of _ n (stableEsymm A n)) = ∑ p ∈ antidiagonal n,
      (-t) ^ p.2 • (DirectSum.of _ p.1 (stableEsymm A p.1) *
        DirectSum.of _ p.2 (stableHsymm A p.2) : SymmetricFunction A) := by
  rw [← ofConv_toConv (mulOneSub t), toConv_mulOneSub, convMul_apply_of_stableEsymm]
  refine sum_congr rfl fun p _ => ?_
  rw [convInv_apply_of_stableEsymm, mulAlphabet_eval_single_of, ofConv_toConv,
    AlgHom.id_apply, neg_pow t, mul_smul_comm, mul_smul_comm]
  module

/-- *The value on $`p_n`*: $`p_n[X(1 - t)] = (1 - t^n) p_n` for $`n \ne 0`. -/
@[simp]
theorem mulOneSub_of_stablePsum (t : A) {n : ℕ} (hn : n ≠ 0) :
    mulOneSub t (DirectSum.of _ n (stablePsum A hn)) =
      (1 - t ^ n) • DirectSum.of _ n (stablePsum A hn) := by
  simp only [mulOneSub, mulAlphabet_of_stablePsum, convMul_apply_of_stablePsum,
    convInv_apply_of_stablePsum]
  simp [MvPolynomial.psum, sub_eq_add_neg]

/-- At $`t = 0` the substitution $`f \mapsto f[X(1 - t)]` is the identity. -/
@[simp]
theorem mulOneSub_zero : mulOneSub (0 : A) = AlgHom.id A _ :=
  algHom_ext_of_stableHsymm fun r => by
    rw [mulOneSub_of_stableHsymm, sum_eq_single_of_mem (r + 1, 0) (by simp) fun p hp hne => ?_]
    · simp
    · have : p.2 ≠ 0 := fun h => hne (Prod.ext (by simpa [h] using hp) h)
      simp [this]

/-- At $`t = 1` the substitution $`f \mapsto f[X(1 - t)]` is the counit: $`f[0] = \varepsilon(f)`.
-/
@[simp]
theorem mulOneSub_one_apply (x : SymmetricFunction A) :
    mulOneSub 1 x = algebraMap A _ (Coalgebra.counit x) := by
  rw [mulOneSub, mul_inv_cancel, map_one, AlgHom.convOne_apply]

/-- *The substitution $`X(1 - t)` commutes with the change of coefficients*: changing the
coefficients of $`f[X(1 - t)]` along a ring homomorphism $`g : A \to B` gives the image of $`f` with
the alphabet multiplied by $`1 - g(t)`. -/
@[simp]
theorem map_mulOneSub {B : Type*} [CommRing B] (g : A →+* B) (t : A) (x : SymmetricFunction A) :
    map g (mulOneSub t x) = mulOneSub (g t) (map g x) :=
  DFunLike.congr_fun (f := (map g).comp (mulOneSub t).toRingHom)
    (g := (mulOneSub (g t)).toRingHom.comp (map g))
    (ringHom_ext_of_stableHsymm (fun r => by simp) fun r => by
      simp [mulOneSub_of_stableHsymm]) x

/-- *The substitution $`X(1 - t)` is plethystic*: if the {lean}`A`-algebra {lean}`B` is a special
λ-ring in which the image of $`t \in A` is a line element, the plethysm of $`f[X(1 - t)]` with
$`g \in B` is $`f[(1 - t) g]`. -/
theorem plethysm_mulOneSub_of_isLine {B : Type*} [CommRing B] [Algebra A B]
    {Λ : PreLambdaStructure B} (hΛ : Λ.IsSpecial) {t : A} (ht : Λ.IsLine (algebraMap A B t))
    (g : B) (x : SymmetricFunction A) :
    plethysm A Λ g (mulOneSub t x) = plethysm A Λ ((1 - algebraMap A B t) * g) x := by
  have ht' : AlgHom.mapValue (plethysm A Λ g) (mulAlphabet (toConv (eval A ![t]))) =
      toConv (plethysm A Λ (algebraMap A B t * g)) := WithConv.ext <| AlgHom.ext fun y => by
    simpa using plethysm_mulAlphabet_eval_of_isLine hΛ (a := ![t]) (by simpa) g y
  have h : AlgHom.mapValue (plethysm A Λ g) (toConv (mulOneSub t)) =
      toConv (plethysm A Λ ((1 - algebraMap A B t) * g)) := by
    rw [toConv_mulOneSub, map_mul, map_inv, ht', sub_mul, one_mul, sub_eq_add_neg,
      toConv_plethysm_add, toConv_plethysm_neg]
    simp
  rw [AlgHom.mapValue_apply] at h
  exact DFunLike.congr_fun (WithConv.toConv_injective h) x

/-! ### Inverting the substitution $`X(1 - q)`

The hypothesis hφ below says that $`\varphi(h_r) = 1/((1 - q) \cdots (1 - q^r))`, so that
$`\varphi` is the alphabet $`1/(1 - q)`. -/

variable {q : A} {φ : SymmetricFunction A →ₐ[A] A}

/-- If the alphabet $`1/(1 - q)` exists, then $`1 - q^r` is a unit for $`r \ge 1`. -/
private theorem isUnit_one_sub_pow
    (hφ : ∀ r, φ (DirectSum.of _ r (stableHsymm A r)) * ∏ i ∈ range r, (1 - q ^ (i + 1)) = 1)
    (r : ℕ) : IsUnit (1 - q ^ (r + 1)) := by
  have h := hφ (r + 1)
  rw [prod_range_succ, ← mul_assoc] at h
  exact .of_mul_eq_one_right _ h

/-- The alphabet $`\varphi = 1/(1 - q)` satisfies $`\varphi = 1 + q \varphi`. -/
private theorem toConv_eq_eval_one_mul
    (hφ : ∀ r, φ (DirectSum.of _ r (stableHsymm A r)) * ∏ i ∈ range r, (1 - q ^ (i + 1)) = 1) :
    toConv φ = toConv (eval A ![1]) *
      toConv (φ.comp (mulAlphabet (toConv (eval A ![q]))).ofConv) := by
  have hsucc (r : ℕ) : φ (DirectSum.of _ (r + 1) (stableHsymm A (r + 1))) * (1 - q ^ (r + 1)) =
      φ (DirectSum.of _ r (stableHsymm A r)) := by
    refine (IsUnit.of_mul_eq_one_right _ (hφ r)).mul_right_cancel ?_
    rw [hφ r, mul_assoc, mul_comm (1 - q ^ (r + 1)), ← prod_range_succ, hφ (r + 1)]
  have hsum (r : ℕ) : ∑ j ∈ range (r + 1), q ^ j * φ (DirectSum.of _ j (stableHsymm A j)) =
      φ (DirectSum.of _ r (stableHsymm A r)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, ih, ← hsucc r]
      ring
  refine WithConv.ext <| algHom_ext_of_stableHsymm fun r => ?_
  rw [convMul_apply_of_stableHsymm, ← hsum (r + 1), ← Nat.sum_antidiagonal_swap,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun j _ => by
    simp only [Prod.swap, eval_single_of_stableHsymm, one_pow, one_mul,
      AlgHom.comp_apply, mulAlphabet_eval_single_of, map_smul, smul_eq_mul]

/-- The alphabet $`X \varphi` with $`\varphi = 1/(1 - q)` satisfies $`X \varphi = X + q X \varphi`.
-/
private theorem mulAlphabet_eq_id_mul
    (hφ : ∀ r, φ (DirectSum.of _ r (stableHsymm A r)) * ∏ i ∈ range r, (1 - q ^ (i + 1)) = 1) :
    mulAlphabet (toConv φ) = toConv (AlgHom.id A _) * toConv ((mulAlphabet (toConv φ)).ofConv.comp
      (mulAlphabet (toConv (eval A ![q]))).ofConv) := by
  conv_lhs => rw [toConv_eq_eval_one_mul hφ, map_mul, mulAlphabet_eval_one]
  congr 1
  refine WithConv.ext <| algHom_ext_of_stableHsymm fun r => ?_
  -- scale `hₙ` by `qⁿ` before expanding it on the right
  rw [AlgHom.comp_apply, mulAlphabet_eval_single_of, map_smul, mulAlphabet_of_stableHsymm,
    mulAlphabet_of_stableHsymm, smul_sum]
  simp only [AlgHom.comp_apply, mulAlphabet_eval_single_of, map_smul, smul_assoc]

/-- If every $`1 - q^r` with $`r \ge 1` is a unit, an endomorphism {lean}`θ` of $`\Lambda_A` that is
the convolution product of {lean}`χ` and $`f \mapsto \theta(f[q X])` is determined by {lean}`χ`. -/
private theorem eq_of_eq_mul_comp (hq : ∀ r, IsUnit (1 - q ^ (r + 1)))
    {θ θ' χ : SymmetricFunction A →ₐ[A] SymmetricFunction A}
    (hθ : toConv θ = toConv χ * toConv (θ.comp (mulAlphabet (toConv (eval A ![q]))).ofConv))
    (hθ' : toConv θ' = toConv χ * toConv (θ'.comp (mulAlphabet (toConv (eval A ![q]))).ofConv)) :
    θ = θ' := by
  have key {θ : SymmetricFunction A →ₐ[A] SymmetricFunction A}
      (hθ : toConv θ = toConv χ * toConv (θ.comp (mulAlphabet (toConv (eval A ![q]))).ofConv))
      (r : ℕ) : (1 - q ^ (r + 1)) • θ (DirectSum.of _ (r + 1) (stableHsymm A (r + 1))) =
        ∑ p ∈ antidiagonal r, q ^ p.2 •
          (χ (DirectSum.of _ (p.1 + 1) (stableHsymm A (p.1 + 1))) *
            θ (DirectSum.of _ p.2 (stableHsymm A p.2))) := by
    have h := congrArg (fun ψ => ψ.ofConv (DirectSum.of _ (r + 1) (stableHsymm A (r + 1)))) hθ
    simp only [convMul_apply_of_stableHsymm, AlgHom.comp_apply, mulAlphabet_eval_single_of,
      map_smul, mul_smul_comm, Nat.sum_antidiagonal_succ, of_stableHsymm_zero, map_one,
      one_mul] at h
    rw [sub_smul, one_smul]
    exact sub_eq_of_eq_add' h
  have h (n : ℕ) : θ (DirectSum.of _ n (stableHsymm A n)) =
      θ' (DirectSum.of _ n (stableHsymm A n)) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    cases n with
    | zero => simp
    | succ r =>
      refine (hq r).smul_left_cancel.mp ?_
      rw [key hθ, key hθ']
      exact sum_congr rfl fun p hp => by
        rw [ih p.2 (by have := mem_antidiagonal.mp hp; omega)]
  exact algHom_ext_of_stableHsymm fun r => h (r + 1)

/-- *The substitution $`X(1 - q)` after $`X/(1 - q)` is the identity*, for $`q \in A` and a
specialization {lean}`φ` of $`\Lambda_A` with $`\varphi(h_r) (1 - q)(1 - q^2) \cdots (1 - q^r) = 1`
for all $`r`, that is, with $`\varphi = 1/(1 - q)` as alphabets. -/
theorem mulOneSub_comp_mulAlphabet
    (hφ : ∀ r, φ (DirectSum.of _ r (stableHsymm A r)) * ∏ i ∈ range r, (1 - q ^ (i + 1)) = 1) :
    (mulOneSub q).comp (mulAlphabet (toConv φ)).ofConv = AlgHom.id A _ := by
  have h := congrArg (AlgHom.mapValue (mulOneSub q)) (mulAlphabet_eq_id_mul hφ)
  refine eq_of_eq_mul_comp (isUnit_one_sub_pow hφ) (χ := mulOneSub q) ?_ ?_
  · simpa only [map_mul, AlgHom.mapValue_apply, AlgHom.comp_id, ← AlgHom.comp_assoc] using h
  · rw [toConv_mulOneSub, AlgHom.id_comp, toConv_ofConv, inv_mul_cancel_right]

/-- *The substitution $`X/(1 - q)` after $`X(1 - q)` is the identity*, for $`q \in A` and a
specialization {lean}`φ` of $`\Lambda_A` with $`\varphi(h_r) (1 - q)(1 - q^2) \cdots (1 - q^r) = 1`
for all $`r`, that is, with $`\varphi = 1/(1 - q)` as alphabets. -/
theorem mulAlphabet_comp_mulOneSub
    (hφ : ∀ r, φ (DirectSum.of _ r (stableHsymm A r)) * ∏ i ∈ range r, (1 - q ^ (i + 1)) = 1) :
    (mulAlphabet (toConv φ)).ofConv.comp (mulOneSub q) = AlgHom.id A _ := by
  have h := congrArg (AlgHom.mapValue (mulAlphabet (toConv φ)).ofConv) (toConv_mulOneSub q)
  simp only [map_mul, map_inv, AlgHom.mapValue_apply, AlgHom.comp_id, toConv_ofConv] at h
  refine WithConv.toConv_injective (h.trans ?_)
  rw [mul_inv_eq_iff_eq_mul]
  exact mulAlphabet_eq_id_mul hφ

end OneSub

/-! ### The alphabet $`X/(1 - q)` over the power series in $`q` -/

section PowerSeries

variable (R : Type*) [CommRing R]

/-- *The substitution $`f \mapsto f[X/(1 - q)]`*: the endomorphism of the $`R[\![q]\!]`-algebra
$`\Lambda_{R[\![q]\!]}` multiplying the alphabet by $`1/(1 - q) = 1 + q + q^2 + \cdots`, the
principal specialization $`ps_q`. Its value at $`f \in \Lambda_R` is
{forward_lean}`divOneSub R (map (algebraMap R R⟦X⟧) f)`. -/
noncomputable def divOneSub : SymmetricFunction R⟦X⟧ →ₐ[R⟦X⟧] SymmetricFunction R⟦X⟧ :=
  (mulAlphabet (toConv (extendScalars R⟦X⟧ (stablePrincipalSpecialization R)))).ofConv

/-- $`f \mapsto f[X/(1 - q)]` is the multiplication of the alphabet by the $`R[\![q]\!]`-linear
extension of the principal specialization. -/
theorem toConv_divOneSub : toConv (divOneSub R) =
    mulAlphabet (toConv (extendScalars R⟦X⟧ (stablePrincipalSpecialization R))) := by
  rw [divOneSub, toConv_ofConv]

variable {R}

/-- *The value on $`h_n`*: $`h_n[X/(1 - q)] = \sum_{\mu \vdash n} ps_q(m_\mu) h_\mu`. -/
theorem divOneSub_of_stableHsymm (n : ℕ) :
    divOneSub R (DirectSum.of _ n (stableHsymm R⟦X⟧ n)) =
      ∑ μ : n.Partition, stablePrincipalSpecialization R (DirectSum.of _ n (stableMsymm R μ)) •
        DirectSum.of _ n (stableHsymmPart R⟦X⟧ μ) := by
  rw [divOneSub, mulAlphabet_of_stableHsymm]
  refine sum_congr rfl fun μ _ => ?_
  rw [← stableSymmetricMap_stableMsymm (algebraMap R R⟦X⟧), ← map_of, ofConv_toConv,
    extendScalars_map]

/-- *The value on $`e_n`*: $`e_n[X/(1 - q)] = \sum_{\mu \vdash n} ps_q(e_\mu) m_\mu`. -/
theorem divOneSub_of_stableEsymm (n : ℕ) :
    divOneSub R (DirectSum.of _ n (stableEsymm R⟦X⟧ n)) =
      ∑ μ : n.Partition, stablePrincipalSpecialization R (DirectSum.of _ n (stableEsymmPart R μ)) •
        DirectSum.of _ n (stableMsymm R⟦X⟧ μ) := by
  rw [divOneSub, mulAlphabet_of_stableEsymm]
  refine sum_congr rfl fun μ _ => ?_
  rw [← stableSymmetricMap_stableEsymmPart R (algebraMap R R⟦X⟧), ← map_of, ofConv_toConv,
    extendScalars_map]

/-- *The value on $`p_n`*: $`p_n[X/(1 - q)] = ps_q(p_n) p_n` for $`n \ne 0`. Here $`ps_q(p_n)` is
the inverse of $`1 - q^n`, by
{name}`TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stablePsum_mul`. -/
@[simp]
theorem divOneSub_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    divOneSub R (DirectSum.of _ n (stablePsum R⟦X⟧ hn)) =
      stablePrincipalSpecialization R (DirectSum.of _ n (stablePsum R hn)) •
        DirectSum.of _ n (stablePsum R⟦X⟧ hn) := by
  rw [divOneSub, mulAlphabet_of_stablePsum, ofConv_toConv, extendScalars_of_stablePsum]

/-- The principal specialization is the alphabet $`1/(1 - q)`. -/
private theorem extendScalars_stablePrincipalSpecialization_mul_prod (r : ℕ) :
    extendScalars R⟦X⟧ (stablePrincipalSpecialization R) (DirectSum.of _ r (stableHsymm R⟦X⟧ r)) *
      ∏ i ∈ range r, (1 - PowerSeries.X ^ (i + 1)) = 1 := by
  rw [extendScalars_of_stableHsymm, stablePrincipalSpecialization_of_stableHsymm_mul_prod]

/-- *Substituting $`X/(1 - q)` and then $`X(1 - q)` is the identity.* -/
@[simp]
theorem mulOneSub_X_divOneSub (x : SymmetricFunction R⟦X⟧) :
    mulOneSub PowerSeries.X (divOneSub R x) = x := by
  rw [divOneSub, ← AlgHom.comp_apply,
    mulOneSub_comp_mulAlphabet extendScalars_stablePrincipalSpecialization_mul_prod,
    AlgHom.id_apply]

/-- *Substituting $`X(1 - q)` and then $`X/(1 - q)` is the identity.* -/
@[simp]
theorem divOneSub_mulOneSub_X (x : SymmetricFunction R⟦X⟧) :
    divOneSub R (mulOneSub PowerSeries.X x) = x := by
  rw [divOneSub, ← AlgHom.comp_apply,
    mulAlphabet_comp_mulOneSub extendScalars_stablePrincipalSpecialization_mul_prod,
    AlgHom.id_apply]

variable (R) in
/-- *The automorphism $`f \mapsto f[X(1 - q)]` of the $`R[\![q]\!]`-algebra
$`\Lambda_{R[\![q]\!]}`*, with inverse $`f \mapsto f[X/(1 - q)]`. -/
noncomputable def mulOneSubEquiv : SymmetricFunction R⟦X⟧ ≃ₐ[R⟦X⟧] SymmetricFunction R⟦X⟧ :=
  .ofAlgHom (mulOneSub PowerSeries.X) (divOneSub R) (AlgHom.ext mulOneSub_X_divOneSub)
    (AlgHom.ext divOneSub_mulOneSub_X)

@[simp]
theorem mulOneSubEquiv_apply (x : SymmetricFunction R⟦X⟧) :
    mulOneSubEquiv R x = mulOneSub PowerSeries.X x :=
  (rfl)

@[simp]
theorem mulOneSubEquiv_symm_apply (x : SymmetricFunction R⟦X⟧) :
    (mulOneSubEquiv R).symm x = divOneSub R x :=
  (rfl)

/-- The values of $`h_n` at $`(1, q, \ldots, q^{k - 1})` and at $`(1, q, q^2, \ldots)` agree modulo
$`q^k`. -/
private theorem X_pow_dvd_eval_X_pow_sub (k n : ℕ) : (PowerSeries.X : R⟦X⟧) ^ k ∣
    eval R⟦X⟧ (fun i : Fin k => PowerSeries.X ^ (i : ℕ)) (DirectSum.of _ n (stableHsymm R⟦X⟧ n)) -
      stablePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n)) := by
  have h : eval R⟦X⟧ (fun i : Fin k => PowerSeries.X ^ (i : ℕ))
      (DirectSum.of _ n (stableHsymm R⟦X⟧ n)) =
      ((MvPolynomial.aeval (fun i : Fin k => (Polynomial.X : Polynomial R) ^ (i : ℕ))
        (specialization R k (DirectSum.of _ n (stableHsymm R n))) : Polynomial R) : R⟦X⟧) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, MvPolynomial.map_aeval]
    have hC : (Polynomial.coeToPowerSeries.ringHom (R := R)).comp (algebraMap R (Polynomial R)) =
        algebraMap R R⟦X⟧ := by ext; simp
    rw [hC, specialization_of, coe_stableSymmetricProj_stableHsymm,
      MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval_map, MvPolynomial.map_hsymm]
    simp
  refine PowerSeries.X_pow_dvd_iff.mpr fun j hj => ?_
  rw [h, map_sub, coeff_stablePrincipalSpecialization _ hj, Polynomial.coeff_coe, sub_self]

/-- *The substitutions $`X(1 + q + \cdots + q^{k - 1})` converge coefficientwise to $`X/(1 - q)`*:
in each number {lean}`d` of variables and at each monomial {lean}`e`, the coefficients of
$`f[X(1 + q + \cdots + q^{k - 1})]` and of $`f[X/(1 - q)]` are power series with the same
coefficient of $`q^j` for every $`j < k`. -/
theorem coeff_specialization_mulAlphabet_eval_X_pow (x : SymmetricFunction R⟦X⟧) {j k : ℕ}
    (hjk : j < k) {d : ℕ} (e : Fin d →₀ ℕ) :
    PowerSeries.coeff j ((specialization R⟦X⟧ d (mulAlphabet
        (toConv (eval R⟦X⟧ fun i : Fin k => PowerSeries.X ^ (i : ℕ))) x)).coeff e) =
      PowerSeries.coeff j ((specialization R⟦X⟧ d (divOneSub R x)).coeff e) := by
  -- both alphabets have the same image `ψ` over `R⟦q⟧ ⧸ (qᵏ)`
  let g := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ k})
  let ψ := toConv (liftHsymm (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ k}) fun r =>
    g (stablePrincipalSpecialization R (DirectSum.of _ (r + 1) (stableHsymm R (r + 1)))))
  have h : map g (mulAlphabet
      (toConv (eval R⟦X⟧ fun i : Fin k => PowerSeries.X ^ (i : ℕ))) x) =
        map g (divOneSub R x) := by
    rw [divOneSub, map_mulAlphabet g (ψ := ψ), map_mulAlphabet g (ψ := ψ)]
    · simp [ψ]
    · intro r
      refine (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
        (X_pow_dvd_eval_X_pow_sub k (r + 1)))).trans ?_
      simp [ψ, g]
  have hc := congrArg (fun y => (specialization _ d y).coeff e) h
  simp only [specialization_map, MvPolynomial.coeff_map] at hc
  have := PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hc)) j hjk
  rwa [map_sub, sub_eq_zero] at this

end PowerSeries

end TauCeti.SymmetricFunction
