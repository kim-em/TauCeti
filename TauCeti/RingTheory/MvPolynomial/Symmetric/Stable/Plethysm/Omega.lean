/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Omega
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum
import TauCeti.Algebra.Ring.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# Plethysm and the involution $`\omega`

Let $`f` and $`g` be symmetric functions over $`\mathbb{Z}`, with $`g` homogeneous of degree $`d`,
and let $`f[g]` be their plethysm, for the λ-operations
{name}`TauCeti.PreLambdaStructure.symmetricFunction` on $`\Lambda_{\mathbb{Z}}` over the binomial
structure of $`\mathbb{Z}`. Then $`\omega(f[g]) = (\omega^d f)[\omega g]`. As $`\omega` is an
involution, this depends on the parity of $`d`:

* $`\omega(f[g]) = f[\omega g]` when $`d` is even;
* $`\omega(f[g]) = (\omega f)[\omega g]` when $`d` is odd.

These rules move $`\omega` through plethysm in identities of Littlewood type. For instance, as
$`e_2` has even degree and $`\omega e_2 = h_2`, the even rule gives $`\omega(h_n[e_2]) = h_n[h_2]`,
so that $`\omega` exchanges the generating series $`\sum_n h_n[e_2]` and $`\sum_n h_n[h_2]`.

## Main results

* {forward}`TauCeti.SymmetricFunction.omega_plethysm`: $`\omega(f[g]) = (\omega^d f)[\omega g]` for
  $`g` of degree $`d`.
* {forward}`TauCeti.SymmetricFunction.omega_plethysm_of_even`: $`\omega(f[g]) = f[\omega g]` for
  $`g` of even degree.
* {forward}`TauCeti.SymmetricFunction.omega_plethysm_of_odd`: $`\omega(f[g]) = (\omega f)[\omega g]`
  for $`g` of odd degree.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
-/

public section

namespace TauCeti

open _root_.DirectSum PreLambdaStructure

namespace SymmetricFunction

variable {d : ℕ}

/-- $`\omega(p_n[g]) = (-1)^{(n - 1) d} p_n[\omega g]` for $`n \ge 1` and $`g` homogeneous of degree
{lean}`d`, since $`p_n[g] = \psi_n(g)`. -/
private theorem omega_plethysm_of_stablePsum (x : stableSymmetricSubmodule ℤ d) (n : ℕ)
    [NeZero n] :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x)
        (of _ n (stablePsum ℤ (NeZero.ne n)))) =
      (-1) ^ ((n - 1) * d) * plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x))
        (of _ n (stablePsum ℤ (NeZero.ne n))) := by
  rw [plethysm_symmetricFunction_of_stablePsum, plethysm_symmetricFunction_of_stablePsum,
    omega_adams_of]

/-- *$`\omega` and plethysm*: $`\omega(f[g]) = (\omega^d f)[\omega g]` for symmetric functions
{lean}`f` and $`g` over $`\mathbb{Z}` with $`g` homogeneous of degree {lean}`d`. -/
theorem omega_plethysm (x : stableSymmetricSubmodule ℤ d) (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x) f) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x)) ((omega ℤ ^ d) f) := by
  have h : (omega ℤ).toAlgHom.comp (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x)) =
      (plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x))).comp
        (omega ℤ ^ d).toAlgHom :=
    algHom_ext_of_stablePsum_of_hasUniqueDiv fun r => by
      -- the sign `(-1)^(r d)` of `ω(p_(r + 1)[g])` is the sign `((-1)^(r + 2))ᵈ` of `ωᵈ(p_(r + 1))`
      have hsign : (-1 : SymmetricFunction ℤ) ^ ((r + 1 - 1) * d) = ((-1) ^ (r + 1 + 1)) ^ d := by
        rw [show r + 1 + 1 = r + 2 * 1 by omega, neg_one_pow_add_two_mul, Nat.add_sub_cancel,
          pow_mul]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_plethysm_of_stablePsum, hsign,
        omega_pow_of_stablePsum, map_mul, map_pow, map_neg, map_one]
  exact DFunLike.congr_fun h f

/-- *$`\omega` and plethysm with an element of even degree*: $`\omega(f[g]) = f[\omega g]` for
symmetric functions {lean}`f` and $`g` over $`\mathbb{Z}` with $`g` homogeneous of even degree. -/
theorem omega_plethysm_of_even (hd : Even d) (x : stableSymmetricSubmodule ℤ d)
    (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x) f) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x)) f := by
  rw [omega_plethysm, AlgEquiv.coe_pow, Function.Involutive.iterate_even (omega_omega ℤ) hd, id]

/-- *$`\omega` and plethysm with an element of odd degree*: $`\omega(f[g]) = (\omega f)[\omega g]`
for symmetric functions {lean}`f` and $`g` over $`\mathbb{Z}` with $`g` homogeneous of odd degree.
-/
theorem omega_plethysm_of_odd (hd : Odd d) (x : stableSymmetricSubmodule ℤ d)
    (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x) f) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x)) (omega ℤ f) := by
  rw [omega_plethysm, AlgEquiv.coe_pow, Function.Involutive.iterate_odd (omega_omega ℤ) hd]

end SymmetricFunction

end TauCeti
