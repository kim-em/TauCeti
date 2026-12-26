/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.IsIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of scaled monomials

If $`x` is a root of a monic polynomial $`p = \sum a_i X^i` of degree $`d` over $`R`, then $`x t^n`
is a root of the monic polynomial $`\sum a_i t^{n(d-i)} X^i` over $`R[t]`, obtained from $`p` by
scaling its roots by $`t^n`. Hence $`x t^n` is integral over any ring $`A` over which every
coefficient $`a_i t^{n(d-i)}` is integral
({forward}`Polynomial.isIntegral_monomial_of_eval_eq_zero`). For the Rees algebra $`A = R[It]` this
is the easy half of the description of the integral closure of $`R[It]` in $`R[t]`.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra A R[X]]

/-- If {lean}`x` is a root of a monic polynomial {lean}`p` of degree $`d` and each $`a_i t^{n(d-i)}`
is integral over {lean}`A`, where $`a_i` is the coefficient of $`X^i` in {lean}`p`, then $`x t^n` is
integral over {lean}`A`: it is a root of the monic polynomial obtained from {lean}`p` by scaling its
roots by $`t^n`. -/
theorem isIntegral_monomial_of_eval_eq_zero {x : R} {n : ℕ} {p : R[X]} (hp : p.Monic)
    (hx : p.eval x = 0)
    (hcoeff : ∀ i, IsIntegral A (monomial (n * (p.natDegree - i)) (p.coeff i))) :
    IsIntegral A (monomial n x : R[X]) := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim (0 : R[X]) (monomial n x) ▸ isIntegral_zero
  have hdeg : ((p.map C).scaleRoots (X ^ n : R[X])).natDegree = p.natDegree := by
    rw [natDegree_scaleRoots, hp.natDegree_map]
  have hpos := natDegree_pos_of_eval₂_root hp.ne_zero (RingHom.id R) hx fun _ h ↦ h
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff ((monic_scaleRoots_iff _).mpr (hp.map C))
    (hdeg ▸ hpos.ne') ?_ fun i ↦ ?_
  · rw [← C_mul_X_pow_eq_monomial, mul_comm, scaleRoots_eval_mul, eval_map_apply, hx]
    simpa using isIntegral_zero
  · rw [coeff_scaleRoots, coeff_map, hp.natDegree_map, ← pow_mul, C_mul_X_pow_eq_monomial]
    exact hcoeff i

end Polynomial
