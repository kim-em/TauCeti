/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import TauCeti.Combinatorics.Enumerative.PPartition.GeneratingFunction
import TauCeti.RingTheory.MvPolynomial.PrincipalSpecialization
import scripts.DocRoles

set_option doc.verso true

/-!
# The stable principal specialization of quasisymmetric functions

The principal specializations $`x_i = q^i` of the members $`f_d` in the alphabets
{forward_lean}`Fin d` of a quasisymmetric function $`f` agree in the degrees below $`d`, so they
have a limit $`ps_q(f) = f(1, q, q^2, \ldots)` in $`R[\![q]\!]`. This is an algebra homomorphism
$`ps_q : \operatorname{QSym}_R \to R[\![q]\!]`, over every commutative semiring $`R`, and along the
inclusion $`\iota : \Lambda_R \to \operatorname{QSym}_R` it restricts to the stable principal
specialization of the symmetric functions.

The value on a fundamental quasisymmetric function is the generating function of weakly increasing
sequences. For a set $`D` of zero-indexed descent positions, $`F_D` is the sum of the monomials
$`x_{f 0} \cdots x_{f (n-1)}` over the weakly increasing $`f` that increase strictly after each
position in $`D`, so $`ps_q(F_D)` counts the sequences $`f : \operatorname{Fin}(n) \to \mathbb{N}`
of this kind by their size $`\sum_i f i`, and Stanley's count of these sequences gives

$`ps_q(F_D) \cdot \prod_{k=1}^n (1 - q^k) = q^{\operatorname{comaj}(D)}`,

where $`\operatorname{comaj}(D) = \sum_{i \in D} (n - 1 - i)` is the comajor index
({name}`TauCeti.comaj`). For the composition $`\alpha` with descent set $`D`, this is $`q` to the
sum of the $`n - s` over the partial sums $`s` of $`\alpha` strictly between $`0` and $`n`. Applied
to Gessel's expansion of a Schur function in the $`F_{\alpha}`, it turns the sum of the
$`q^{\operatorname{comaj}(T)}` over the standard tableaux $`T` into the stable principal
specialization of the Schur function.

## Main definitions

The declarations are in the namespace {name}`TauCeti.QuasisymmetricFunction`.

* {forward (full := TauCeti.QuasisymmetricFunction.stablePrincipalSpecialization)}`stablePrincipalSpecialization`
  applied to $`R`: the algebra homomorphism $`ps_q` from the quasisymmetric functions over $`R` to
  $`R[\![q]\!]`.

## Main results

* {forward (full := TauCeti.QuasisymmetricFunction.coeff_stablePrincipalSpecialization)}`coeff_stablePrincipalSpecialization`:
  for $`k < d`, the coefficient of $`q^k` in $`ps_q(f)` is the coefficient of $`q^k` in
  $`f(1, q, \ldots, q^{d-1})`.
* {forward (full := TauCeti.QuasisymmetricFunction.stablePrincipalSpecialization_comp_toQuasisymmetricFunction)}`stablePrincipalSpecialization_comp_toQuasisymmetricFunction`:
  $`ps_q \circ \iota` is the stable principal specialization of the symmetric functions.
* {forward (full := TauCeti.QuasisymmetricFunction.stablePrincipalSpecialization_of_stableFundamentalQuasisymmetric_mul_prod)}`stablePrincipalSpecialization_of_stableFundamentalQuasisymmetric_mul_prod`:
  $`ps_q(F_D) \cdot \prod_{k=1}^n (1 - q^k) = q^{\operatorname{comaj}(D)}`, over a commutative ring.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19: the principal specialization of
  the fundamental quasisymmetric functions.
-/

public section

namespace TauCeti

namespace QuasisymmetricFunction

open MvPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- *The stable principal specialization* $`ps_q(f) = f(1, q, q^2, \ldots)` of quasisymmetric
functions: the coefficient of $`q^k` is the coefficient of $`q^k` in $`f(1, q, \ldots, q^{d-1})` for
any $`d > k` ({forward}`TauCeti.QuasisymmetricFunction.coeff_stablePrincipalSpecialization`). -/
noncomputable def stablePrincipalSpecialization : QuasisymmetricFunction R →ₐ[R] PowerSeries R :=
  limitPrincipalSpecialization (specialization R) aeval_snoc_zero_specialization

/-- *The stable principal specialization is the limit of the principal specializations*: for
$`k < d`, the coefficient of $`q^k` in $`ps_q(f)` is the coefficient of $`q^k` in the value
$`f(1, q, \ldots, q^{d-1})` of the specialization of {lean}`f` to {lean}`d` variables. -/
theorem coeff_stablePrincipalSpecialization (f : QuasisymmetricFunction R) {k d : ℕ} (hk : k < d) :
    PowerSeries.coeff k (stablePrincipalSpecialization R f) =
      (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ))
        (specialization R d f)).coeff k :=
  coeff_limitPrincipalSpecialization _ f hk

/-- *$`ps_q` restricts to the stable principal specialization of the symmetric functions*: for a
symmetric function {lean}`x`, $`ps_q(\iota(x))` is the stable principal specialization of {lean}`x`.
-/
@[simp]
theorem stablePrincipalSpecialization_toQuasisymmetricFunction (x : SymmetricFunction R) :
    stablePrincipalSpecialization R (SymmetricFunction.toQuasisymmetricFunction R x) =
      SymmetricFunction.stablePrincipalSpecialization R x := by
  ext k
  rw [coeff_stablePrincipalSpecialization _ k.lt_succ_self,
    SymmetricFunction.specialization_toQuasisymmetricFunction,
    SymmetricFunction.coeff_stablePrincipalSpecialization _ k.lt_succ_self]

/-- *$`ps_q \circ \iota` is the stable principal specialization of the symmetric functions*. -/
theorem stablePrincipalSpecialization_comp_toQuasisymmetricFunction :
    (stablePrincipalSpecialization R).comp (SymmetricFunction.toQuasisymmetricFunction R) =
      SymmetricFunction.stablePrincipalSpecialization R :=
  AlgHom.ext stablePrincipalSpecialization_toQuasisymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

open Finset in
/-- *The stable principal specialization of $`F_{\alpha}`*: for a set {lean}`D` of zero-indexed
descent positions and the composition $`\alpha` = {lean}`Composition.ofDescentSet n D` of {lean}`n`
cut after them, $`ps_q(F_{\alpha}) \cdot \prod_{k=1}^n (1 - q^k) = q^{\operatorname{comaj}(D)}`,
where $`\operatorname{comaj}(D) = \sum_{i \in D} (n - 1 - i)`. -/
theorem stablePrincipalSpecialization_of_stableFundamentalQuasisymmetric_mul_prod (n : ℕ)
    (D : Finset ℕ) :
    stablePrincipalSpecialization R
        (DirectSum.of _ n (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n D))) *
      ∏ i ∈ range n, (1 - PowerSeries.X ^ (i + 1)) = PowerSeries.X ^ comaj D n := by
  classical
  rw [← mk_card_monotone_mul_prod_one_sub_X_pow D R]
  congr 1
  ext k
  -- In `k + 1` letters, `F_α` is the sum over the weakly increasing words strict after `D`, and
  -- those of size `k` are the natural-number sequences of this kind.
  have hQ (f : Fin n → Fin (k + 1)) :
      (Monotone (Fin.val ∘ f) ∧ ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 →
          (Fin.val ∘ f) i < (Fin.val ∘ f) j) ↔
        Monotone f ∧ ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j := by
    simp only [Monotone, Function.comp_apply, Fin.val_fin_le, Fin.val_fin_lt]
  rw [coeff_stablePrincipalSpecialization _ k.lt_succ_self, specialization_of,
    stableQuasisymmetricProj_stableFundamentalQuasisymmetric,
    fundamentalQuasisymmetric_ofDescentSet, PowerSeries.coeff_mk,
    ← coeff_aeval_pow_sum_prod_X _ k.lt_succ_self]
  simp only [hQ]

end CommRing

end QuasisymmetricFunction

end TauCeti
