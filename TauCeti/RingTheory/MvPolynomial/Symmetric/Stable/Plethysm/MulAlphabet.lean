/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.Data.Finsupp.Antidiagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The substitution of a product of alphabets $`f \mapsto f[X\cdot\varphi]`

Let $`A` be a commutative ring. A specialization $`\varphi`, an $`A`-algebra homomorphism from
$`\Lambda_A` to $`A`, is read as an alphabet with letters in $`A`: the evaluation at
$`a_0, \ldots, a_{d-1}` is the alphabet $`a_0 + \cdots + a_{d-1}`, and the convolution of two
specializations is the sum of their alphabets. This file constructs, for every $`\varphi`, the
endomorphism $`f \mapsto f[X\cdot\varphi]` of the $`A`-algebra $`\Lambda_A` that multiplies the
alphabet $`X` of the symmetric functions by $`\varphi`. The internal coproduct $`\delta`
({name}`TauCeti.SymmetricFunction.internalComul`) evaluates $`f` at the products of the letters of
two alphabets, and $`f[X\cdot\varphi]` is obtained from $`\delta(f)` by applying $`\varphi` to one
tensor factor. Since $`\delta(h_n)` is the Cauchy element
$`\sum_{\mu \vdash n} m_\mu \otimes h_\mu = \sum_{\mu \vdash n} h_\mu \otimes m_\mu` and
$`\delta(p_n) = p_n \otimes p_n`,

$`h_n[X\cdot\varphi] = \sum_{\mu \vdash n} \varphi(m_\mu) h_\mu = \sum_{\mu \vdash n} \varphi(h_\mu) m_\mu`
and $`p_n[X\cdot\varphi] = \varphi(p_n) p_n`.

Multiplication of alphabets distributes over their sum,
$`f[X\cdot(\varphi + \psi)] = \sum f_1[X\cdot\varphi]\, f_2[X\cdot\psi]` for
$`\Delta f = \sum f_1 \otimes f_2`: the map $`\varphi \mapsto (f \mapsto f[X\cdot\varphi])` is a
homomorphism from the convolution group of specializations to the convolution group of
endomorphisms, so it also turns the negative of an alphabet into the convolution inverse. For one
letter $`t`, $`f[t X] = t^n f` in degree $`n`.

No λ-structure on $`A` is used. When $`B` is an $`A`-algebra with the structure of a special λ-ring
in which the images of the letters $`a_0, \ldots, a_{d-1}` are line elements,
$`f[X\cdot(a_0 + \cdots + a_{d-1})]` is the plethystic substitution: its plethysm with any
$`g \in B` is $`f[(a_0 + \cdots + a_{d-1}) g]`.

The distributivity is proved on the $`h_n` by comparing coefficients in finitely many variables
$`x_i`: the coefficient of $`x^a` in $`h_n[X\cdot\varphi]` is $`\prod_i \varphi(h_{a_i})` when $`a`
has degree $`n`, and $`(\varphi * \psi)(h_k) = \sum_{i + j = k} \varphi(h_i) \psi(h_j)`.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.mulAlphabet`: the homomorphism
  $`\varphi \mapsto (f \mapsto f[X\cdot\varphi])` of convolution groups.

## Main results

* {forward}`TauCeti.SymmetricFunction.mulAlphabet_apply`: the substitution through the internal
  coproduct.
* {forward}`TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm_eq_sum_stableMsymm`,
  {forward}`TauCeti.SymmetricFunction.mulAlphabet_of_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.mulAlphabet_of_stablePsum`: the values on the $`h_n`, the
  $`e_n` and the $`p_n`.
* {forward}`TauCeti.SymmetricFunction.mulAlphabet_eval_single_of`: $`f[t X] = t^n f` for $`f` of
  degree $`n`.
* {forward}`TauCeti.SymmetricFunction.mulAlphabet_eval_eq_prod`:
  $`f \mapsto f[(a_0 + \cdots + a_{d-1}) X]` is the convolution product of the scalings
  $`f \mapsto f[a_i X]`.
* {forward}`TauCeti.SymmetricFunction.map_mulAlphabet`: the substitution commutes with the change of
  coefficients.
* {forward}`TauCeti.SymmetricFunction.plethysm_mulAlphabet_eval_of_isLine`: the comparison with
  plethysm.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 4, (4.2) for the Cauchy element $`\sum h_\mu \otimes m_\mu`, and Section 8 for plethysm.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011).
-/

public section

open Finset TensorProduct WithConv

namespace TauCeti.SymmetricFunction

variable {A : Type*} [CommRing A]

/-- The algebra homomorphism $`f \mapsto f[X\cdot\varphi]`: apply {lean}`φ` to one tensor factor of
the internal coproduct, which evaluates $`f` at the products of the letters of two alphabets. -/
private noncomputable def mulAlphabetAux (φ : SymmetricFunction A →ₐ[A] A) :
    SymmetricFunction A →ₐ[A] SymmetricFunction A :=
  ((Algebra.TensorProduct.lid A _).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id A _))).comp (internalComul A)

private theorem mulAlphabetAux_of_stableHsymm (φ : SymmetricFunction A →ₐ[A] A) (n : ℕ) :
    mulAlphabetAux φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableHsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) := by
  rw [mulAlphabetAux, AlgHom.comp_apply, internalComul_of_stableHsymm,
    stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- The coefficient of $`x^a` in the specialization of $`h_n[X\cdot\varphi]` to finitely many
variables is $`\prod_i \varphi(h_{a_i})` if {lean}`a` has degree {lean}`n`, and $`0` otherwise. -/
private theorem coeff_specialization_mulAlphabetAux (φ : SymmetricFunction A →ₐ[A] A) (n : ℕ)
    {d : ℕ} (a : Fin d →₀ ℕ) :
    (specialization A d (mulAlphabetAux φ (DirectSum.of _ n (stableHsymm A n)))).coeff a =
      if a.degree = n then ∏ i, φ (DirectSum.of _ (a i) (stableHsymm A (a i))) else 0 := by
  simp only [mulAlphabetAux_of_stableHsymm, map_sum, map_smul, specialization_of,
    coe_stableSymmetricProj_stableMsymm]
  split_ifs with h
  · rw [coeff_sum_smul_msymm A _ h, ← map_prod, prod_of_stableHsymm A a h]
  · simp [coeff_msymm_eq_zero_of_degree_ne A _ h]

private theorem mulAlphabetAux_convMul (φ ψ : WithConv (SymmetricFunction A →ₐ[A] A)) :
    toConv (mulAlphabetAux (φ * ψ).ofConv) =
      toConv (mulAlphabetAux φ.ofConv) * toConv (mulAlphabetAux ψ.ofConv) := by
  refine WithConv.ext <| algHom_ext_of_stableHsymm fun r => ext_specialization fun d =>
    MvPolynomial.ext _ _ fun a => ?_
  rw [convMul_apply_of_stableHsymm]
  simp only [map_sum, map_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
    coeff_specialization_mulAlphabetAux, convMul_apply_of_stableHsymm,
    Finsupp.prod_univ_sum_antidiagonal, ite_zero_mul_ite_zero, prod_mul_distrib]
  -- a splitting `a = b + c` occurs on the right only for the degrees `(deg b, deg c)`
  rw [sum_comm, ite_sum_zero]
  refine sum_congr rfl fun p hp => ?_
  simp only [← Prod.ext_iff (x := (p.1.degree, p.2.degree)), sum_ite_eq, mem_antidiagonal,
    ← map_add, mem_antidiagonal.mp hp]

/-- *Multiplication of the alphabet by a specialization*: {name}`mulAlphabet` sends $`\varphi` to
the endomorphism $`f \mapsto f[X\cdot\varphi]` of the {lean}`A`-algebra $`\Lambda_A` with
$`h_n[X\cdot\varphi] = \sum_{\mu \vdash n} \varphi(m_\mu) h_\mu`
({forward}`TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm`). It is a homomorphism in
$`\varphi` for the convolution products:
$`f[X\cdot(\varphi + \psi)] = \sum f_1[X\cdot\varphi]\, f_2[X\cdot\psi]` for
$`\Delta f = \sum f_1 \otimes f_2`. -/
noncomputable def mulAlphabet : WithConv (SymmetricFunction A →ₐ[A] A) →*
    WithConv (SymmetricFunction A →ₐ[A] SymmetricFunction A) :=
  MonoidHom.mk' (fun φ => toConv (mulAlphabetAux φ.ofConv)) mulAlphabetAux_convMul

/-- *Multiplication of the alphabet through the internal coproduct*: $`f[X\cdot\varphi]` is obtained
from $`\delta(f)` by applying {lean}`φ` to the first tensor factor. -/
theorem mulAlphabet_apply (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (x : SymmetricFunction A) :
    mulAlphabet φ x = Algebra.TensorProduct.lid A _
      (Algebra.TensorProduct.map φ.ofConv (AlgHom.id A _) (internalComul A x)) :=
  (rfl)

/-- *The value on $`h_n`*: $`h_n[X\cdot\varphi] = \sum_{\mu \vdash n} \varphi(m_\mu) h_\mu`. -/
theorem mulAlphabet_of_stableHsymm (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableMsymm A μ)) •
        DirectSum.of _ n (stableHsymmPart A μ) := by
  rw [mulAlphabet_apply, internalComul_of_stableHsymm, ← comm_stableCauchy,
    stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- *The value on $`h_n` in the monomial basis*:
$`h_n[X\cdot\varphi] = \sum_{\mu \vdash n} \varphi(h_\mu) m_\mu`. -/
theorem mulAlphabet_of_stableHsymm_eq_sum_stableMsymm
    (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableHsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) :=
  mulAlphabetAux_of_stableHsymm φ.ofConv n

/-- *The value on $`e_n`*: $`e_n[X\cdot\varphi] = \sum_{\mu \vdash n} \varphi(e_\mu) m_\mu`. -/
theorem mulAlphabet_of_stableEsymm (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableEsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableEsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) := by
  rw [mulAlphabet_apply, internalComul_of_stableEsymm,
    stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- *The value on $`p_n`*: $`p_n[X\cdot\varphi] = \varphi(p_n) p_n` for $`n \ne 0`. -/
@[simp]
theorem mulAlphabet_of_stablePsum (φ : WithConv (SymmetricFunction A →ₐ[A] A)) {n : ℕ}
    (hn : n ≠ 0) :
    mulAlphabet φ (DirectSum.of _ n (stablePsum A hn)) =
      φ (DirectSum.of _ n (stablePsum A hn)) • DirectSum.of _ n (stablePsum A hn) := by
  simp [mulAlphabet_apply]

/-- *Scaling the alphabet by one letter*: $`f[t X] = t^n f` for {lean}`f` of degree {lean}`n`. -/
@[simp]
theorem mulAlphabet_eval_single_of (t : A) {n : ℕ} (f : stableSymmetricSubmodule A n) :
    mulAlphabet (toConv (eval A ![t])) (DirectSum.of _ n f) = t ^ n • DirectSum.of _ n f := by
  have hh (n : ℕ) : mulAlphabet (toConv (eval A ![t])) (DirectSum.of _ n (stableHsymm A n)) =
      t ^ n • DirectSum.of _ n (stableHsymm A n) := by
    have hμ (μ : n.Partition) : eval A ![t] (DirectSum.of _ n (stableHsymmPart A μ)) = t ^ n := by
      have hpow (s : Multiset ℕ) : (s.map (t ^ ·)).prod = t ^ s.sum := by
        induction s using Multiset.induction_on <;> simp_all [pow_add]
      rw [of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_single_of_stableHsymm, hpow, μ.parts_sum]
    rw [mulAlphabet_of_stableHsymm_eq_sum_stableMsymm, stableHsymm_eq_sum_stableMsymm, map_sum,
      smul_sum]
    exact sum_congr rfl fun μ _ => by rw [ofConv_toConv, hμ]
  -- `ω` exchanges the `hₙ` and the `eₙ` and preserves the degree
  have h := apply_eq_pow_mul_apply_of_stableEsymm
    (φ := (mulAlphabet (toConv (eval A ![t]))).ofConv.comp (omega A).toAlgHom)
    (ψ := (omega A).toAlgHom) (c := algebraMap A _ t)
    (fun r => by simp [hh, Algebra.smul_def]) (stableOmega A n f)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of, stableOmega_stableOmega] at h
  rw [h, ← map_pow, Algebra.smul_def]

/-- *Multiplication of the alphabet by the letter $`1` is the identity.* -/
@[simp]
theorem mulAlphabet_eval_one : mulAlphabet (toConv (eval A ![1])) = toConv (AlgHom.id A _) :=
  WithConv.ext <| algHom_ext_of_stableHsymm fun r => by simp

/-- *Multiplication of the alphabet by finitely many letters*:
$`f \mapsto f[(a_0 + \cdots + a_{d-1}) X]` is the convolution product of the scalings
$`f \mapsto f[a_i X]`. -/
theorem mulAlphabet_eval_eq_prod {d : ℕ} (a : Fin d → A) :
    mulAlphabet (toConv (eval A a)) = ∏ i, mulAlphabet (toConv (eval A ![a i])) := by
  rw [toConv_eval_eq_prod, map_prod]

/-- *The substitution commutes with the change of coefficients*: for a ring homomorphism
$`g : A \to B` and specializations {lean}`φ` of $`\Lambda_A` and {lean}`ψ` of $`\Lambda_B` with
$`g(\varphi(h_n)) = \psi(h_n)` for $`n \ge 1`, changing the coefficients of $`f[X\cdot\varphi]`
along {lean}`g` gives the image of $`f` with the alphabet multiplied by {lean}`ψ`. -/
theorem map_mulAlphabet {B : Type*} [CommRing B] (g : A →+* B)
    {φ : WithConv (SymmetricFunction A →ₐ[A] A)} {ψ : WithConv (SymmetricFunction B →ₐ[B] B)}
    (h : ∀ r, g (φ (DirectSum.of _ (r + 1) (stableHsymm A (r + 1)))) =
      ψ (DirectSum.of _ (r + 1) (stableHsymm B (r + 1)))) (x : SymmetricFunction A) :
    map g (mulAlphabet φ x) = mulAlphabet ψ (map g x) := by
  have hφ (y : SymmetricFunction A) : g (φ y) = ψ (map g y) :=
    DFunLike.congr_fun (f := g.comp φ.ofConv.toRingHom) (g := ψ.ofConv.toRingHom.comp (map g))
      (ringHom_ext_of_stableHsymm (fun r => by simp) fun r => by simpa using h r) y
  refine DFunLike.congr_fun (f := (map g).comp (mulAlphabet φ).ofConv.toRingHom)
    (g := (mulAlphabet ψ).ofConv.toRingHom.comp (map g))
    (ringHom_ext_of_stableHsymm (fun r => by simp) fun r => ?_) x
  simp [mulAlphabet_of_stableHsymm, hφ]

/-! ### Comparison with plethysm -/

/-- *Multiplication of the alphabet by line elements is plethystic*: if the {lean}`A`-algebra
{lean}`B` is a special λ-ring in which the images of $`a_0, \ldots, a_{d-1} \in A` are line
elements, the plethysm of $`f[(a_0 + \cdots + a_{d-1}) X]` with $`g \in B` is
$`f[(a_0 + \cdots + a_{d-1}) g]`. -/
theorem plethysm_mulAlphabet_eval_of_isLine {B : Type*} [CommRing B] [Algebra A B]
    {Λ : PreLambdaStructure B} (hΛ : Λ.IsSpecial) {d : ℕ} {a : Fin d → A}
    (ha : ∀ i, Λ.IsLine (algebraMap A B (a i))) (g : B) (x : SymmetricFunction A) :
    plethysm A Λ g (mulAlphabet (toConv (eval A a)) x) =
      plethysm A Λ ((∑ i, algebraMap A B (a i)) * g) x := by
  have hline (i : Fin d) : AlgHom.mapValue (plethysm A Λ g)
      (mulAlphabet (toConv (eval A ![a i]))) = toConv (plethysm A Λ (algebraMap A B (a i) * g)) :=
    WithConv.ext <| algHom_ext_of_stableHsymm fun r => by
      simp [plethysm_mul_of_isLine hΛ (ha i), Algebra.smul_def]
  have h : AlgHom.mapValue (plethysm A Λ g) (mulAlphabet (toConv (eval A a))) =
      toConv (plethysm A Λ ((∑ i, algebraMap A B (a i)) * g)) := by
    rw [mulAlphabet_eval_eq_prod, map_prod, sum_mul, toConv_plethysm_sum]
    exact prod_congr rfl fun i _ => hline i
  rw [AlgHom.mapValue_apply] at h
  exact DFunLike.congr_fun (WithConv.toConv_injective h) x

end TauCeti.SymmetricFunction
