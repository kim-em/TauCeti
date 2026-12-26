/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The Adams operations on the symmetric functions

For $`n \ne 0`, the substitution $`x_i \mapsto x_i^n` of {name}`MvPolynomial.expand` $`n` sends a
symmetric polynomial homogeneous of degree $`k` to a symmetric polynomial homogeneous of degree
$`n k`, and commutes with setting the last variable to zero because $`0^n = 0`. Applied to the
members of a compatible family it therefore gives a map from the symmetric functions of degree $`k`
to those of degree $`n k`, and over all degrees an algebra endomorphism $`\psi_n` of the commutative
semiring $`\Lambda_R` of symmetric functions over a commutative semiring $`R`, the *Adams
operation*. It is the operation $`f \mapsto f(x_0^n, x_1^n, \ldots)` computed in every finite
alphabet.

Both stages follow the change of coefficients in
{module}`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Map`: the degreewise map is the instance
of {name}`TauCeti.stableSymmetricLift` for $`\operatorname{expand}(n)`, as
{name}`TauCeti.stableSymmetricMap` is for {name}`MvPolynomial.map`, and the endomorphism of
$`\Lambda_R` is assembled from the degreewise maps and checked to be multiplicative in each finite
alphabet, as {name}`TauCeti.SymmetricFunction.map` is.

The Adams operations form a monoid under composition, $`\psi_1 = id` and
$`\psi_n \circ \psi_m = \psi_{nm}`, they are injective, they send the power sum $`p_m` to $`p_{nm}`
for $`m > 0`, and they commute with changing the coefficients.

The compatibility of $`\psi_n` with the Hopf structure of $`\Lambda_R` over a commutative ring is in
{module -checked}`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Bialgebra`, the congruence
$`\psi_p f \equiv f^p` modulo $`p` over $`\mathbb{Z}` in the file Adams/Frobenius, and the sign
relation between $`\psi_n` and the involution $`\omega` in the file Adams/Omega.

## Main definitions

* {forward}`TauCeti.stableSymmetricAdams` applied to $`R`, $`n` and $`k`: the Adams operation
  $`\psi_n` from the symmetric functions of degree $`k` to those of degree $`n \cdot k`.
* {forward}`TauCeti.SymmetricFunction.adams` applied to $`R` and $`n`: the Adams operation
  $`\psi_n`, an algebra endomorphism of $`\Lambda_R`.

## Main results

* {forward}`TauCeti.SymmetricFunction.specialization_adams`: in $`d` variables, $`\psi_n` is
  $`\operatorname{expand}(n)`.
* {forward}`TauCeti.SymmetricFunction.adams_of`: $`\psi_n` multiplies the degree by $`n`.
* {forward}`TauCeti.SymmetricFunction.adams_one`, {forward}`TauCeti.SymmetricFunction.adams_adams`:
  $`\psi_1 = id` and $`\psi_n \circ \psi_m = \psi_{nm}`.
* {forward}`TauCeti.stableSymmetricAdams_injective`,
  {forward}`TauCeti.SymmetricFunction.adams_injective`: $`\psi_n` is injective.
* {forward}`TauCeti.SymmetricFunction.adams_of_stablePsum`: $`\psi_n(p_m) = p_{nm}` for $`m > 0`,
  and {forward}`TauCeti.SymmetricFunction.adams_of_stablePsum_one`: $`\psi_n(p_1) = p_n`.
* {forward}`TauCeti.SymmetricFunction.map_adams`: $`\psi_n` commutes with changing the coefficients.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8: the plethysm $`p_n \circ f`, which is $`f(x_0^n, x_1^n, \ldots)`.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, arXiv:1409.8356, Exercises 2.9.9 and
  2.9.10: the Frobenius endomorphisms $`f \mapsto f(x_0^n, x_1^n, \ldots)` of $`\Lambda`, their
  composition and their values on the power sums.
-/

public section

namespace TauCeti

open _root_.MvPolynomial DirectSum

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (n : ℕ) [NeZero n] {k : ℕ}

variable (R k) in
/-- *The Adams operation $`\psi_n` on the symmetric functions of degree {lean}`k`*, for $`n \ne 0`:
the linear map to the symmetric functions of degree $`n \cdot k` applying the substitution
$`x_i \mapsto x_i^n` of {name}`MvPolynomial.expand` $`n` to the member of a compatible family in
each finite alphabet. -/
noncomputable def stableSymmetricAdams :
    stableSymmetricSubmodule R k →ₗ[R] stableSymmetricSubmodule R (n * k) :=
  stableSymmetricLift (fun _ => (expand n).toLinearMap)
    (fun _ _ => expand_mem_symmetricHomogeneousSubmodule n) fun _ => aeval_snoc_zero_expand n

/-- *The Adams operation is computed in each finite alphabet* by {name}`MvPolynomial.expand` $`n`.
-/
@[simp]
theorem coe_stableSymmetricProj_stableSymmetricAdams (d : ℕ) (x : stableSymmetricSubmodule R k) :
    (stableSymmetricProj R (n * k) d (stableSymmetricAdams R n k x) : MvPolynomial (Fin d) R) =
      expand n (stableSymmetricProj R k d x : MvPolynomial (Fin d) R) :=
  coe_stableSymmetricProj_stableSymmetricLift _ _ _ d x

variable (R k) in
/-- *The Adams operation $`\psi_n` on the symmetric functions of degree {lean}`k` is injective*,
since {name}`MvPolynomial.expand` $`n` is. -/
theorem stableSymmetricAdams_injective : Function.Injective (stableSymmetricAdams R n k) :=
  fun x y h => stableSymmetricSubmodule_ext fun d => Subtype.ext <|
    expand_injective (Nat.pos_of_neZero n) <| by
      rw [← coe_stableSymmetricProj_stableSymmetricAdams,
        ← coe_stableSymmetricProj_stableSymmetricAdams, h]

/-- *$`\psi_n(p_m) = p_{nm}`* on the symmetric functions of degree {lean}`m`, for $`m > 0`. -/
@[simp]
theorem stableSymmetricAdams_stablePsum {m : ℕ} (hm : m ≠ 0) :
    stableSymmetricAdams R n m (stablePsum R hm) = stablePsum R (mul_ne_zero (NeZero.ne n) hm) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simp [psum, map_sum, ← pow_mul]

/-- *The Adams operation commutes with changing the coefficients.* -/
@[simp]
theorem stableSymmetricMap_stableSymmetricAdams {S : Type*} [CommSemiring S] (f : R →+* S)
    (x : stableSymmetricSubmodule R k) :
    stableSymmetricMap f (n * k) (stableSymmetricAdams R n k x) =
      stableSymmetricAdams S n k (stableSymmetricMap f k x) :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by simp

namespace SymmetricFunction

variable (R) in
/-- The linear map underlying the Adams operation on $`\Lambda_R`, the direct sum of the degreewise
Adams operations. -/
private noncomputable def adamsLinearMap : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  toModule R ℕ _ fun k =>
    (lof R ℕ (fun k => stableSymmetricSubmodule R k) (n * k)).comp (stableSymmetricAdams R n k)

private theorem adamsLinearMap_of (x : stableSymmetricSubmodule R k) :
    adamsLinearMap R n (of _ k x) = of _ (n * k) (stableSymmetricAdams R n k x) := by
  simp only [adamsLinearMap, ← lof_eq_of R, toModule_lof, LinearMap.comp_apply]

private theorem specialization_adamsLinearMap (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (adamsLinearMap R n x) = expand n (specialization R d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k x => simp [adamsLinearMap_of, specialization_of]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (R) in
/-- *The Adams operation $`\psi_n`* on the symmetric functions, for $`n \ne 0`: the algebra
endomorphism of $`\Lambda_R` acting in every finite alphabet by the substitution
$`x_i \mapsto x_i^n`, so that $`\psi_n f = f(x_0^n, x_1^n, \ldots)`. It sends the symmetric
functions of degree $`k` to those of degree $`n \cdot k` by {name}`TauCeti.stableSymmetricAdams`. -/
noncomputable def adams : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  AlgHom.ofLinearMap (adamsLinearMap R n)
    (ext_specialization fun d => by simp [specialization_adamsLinearMap])
    fun x y => ext_specialization fun d => by simp [specialization_adamsLinearMap]

/-- *The Adams operation is computed in each finite alphabet*: in {lean}`d` variables, $`\psi_n` is
the substitution $`x_i \mapsto x_i^n`. -/
@[simp]
theorem specialization_adams (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (adams R n x) = expand n (specialization R d x) :=
  specialization_adamsLinearMap n d x

variable (R) in
/-- *The Adams operation $`\psi_n` is injective*, since {name}`MvPolynomial.expand` $`n` is. -/
theorem adams_injective : Function.Injective (adams R n) :=
  fun x y h => ext_specialization fun d => expand_injective (Nat.pos_of_neZero n) <| by
    rw [← specialization_adams, ← specialization_adams, h]

/-- *The Adams operation $`\psi_n` multiplies the degree by {lean}`n`*: on the symmetric functions
of degree {lean}`k` it is {name}`TauCeti.stableSymmetricAdams`, with values of degree $`n \cdot k`.
-/
@[simp]
theorem adams_of (x : stableSymmetricSubmodule R k) :
    adams R n (of _ k x) = of _ (n * k) (stableSymmetricAdams R n k x) :=
  adamsLinearMap_of n x

variable (R) in
/-- *$`\psi_1` is the identity.* -/
@[simp]
theorem adams_one : adams R 1 = AlgHom.id R (SymmetricFunction R) :=
  AlgHom.ext fun x => ext_specialization fun d => by simp

/-- *$`\psi_n \circ \psi_m = \psi_{nm}`.* -/
@[simp]
theorem adams_adams (m : ℕ) [NeZero m] (x : SymmetricFunction R) :
    adams R n (adams R m x) = adams R (n * m) x :=
  ext_specialization fun d => by simp [expand_mul]

/-- *$`\psi_n \circ \psi_m = \psi_{nm}`*, as algebra homomorphisms. -/
@[simp]
theorem adams_comp_adams (m : ℕ) [NeZero m] : (adams R n).comp (adams R m) = adams R (n * m) :=
  AlgHom.ext (adams_adams n m)

/-- *$`\psi_n(p_m) = p_{nm}`* for $`m \ne 0`. -/
theorem adams_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    adams R n (of _ m (stablePsum R hm)) =
      of _ (n * m) (stablePsum R (mul_ne_zero (NeZero.ne n) hm)) := by
  rw [adams_of, stableSymmetricAdams_stablePsum]

/-- *$`\psi_n(p_1) = p_n`*, the case $`m = 1` of
{name}`TauCeti.SymmetricFunction.adams_of_stablePsum` with the degree $`n \cdot 1` written as
{lean}`n`. -/
theorem adams_of_stablePsum_one :
    adams R n (of _ 1 (stablePsum R one_ne_zero)) = of _ n (stablePsum R (NeZero.ne n)) :=
  ext_specialization fun d => by simp [specialization_of, psum]

/-- *The Adams operation commutes with changing the coefficients.* -/
@[simp]
theorem map_adams {S : Type*} [CommSemiring S] (f : R →+* S) (x : SymmetricFunction R) :
    map f (adams R n x) = adams S n (map f x) :=
  ext_specialization fun d => by simp

end SymmetricFunction

end CommSemiring

end TauCeti
