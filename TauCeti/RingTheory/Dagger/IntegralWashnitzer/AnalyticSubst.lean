/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.AnalyticSubst
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic substitution into the integral Monsky–Washnitzer algebra

Let $`R` be a complete ultrametric normed ring and $`R^\circ` its closed unit ball. For integral
overconvergent series $`g_1, \dots, g_k \in R^\circ\langle Y\rangle^\dagger`, analytic substitution
$`f \mapsto f(g)` of overconvergent series ({name}`TauCeti.Dagger.washnitzerAlgebra.analyticSubst`)
contracts the Gauss norm, so it carries $`R^\circ\langle X_1, \dots, X_k\rangle^\dagger` into
$`R^\circ\langle Y\rangle^\dagger`. This gives an $`R^\circ`-algebra homomorphism
$`R^\circ\langle X\rangle^\dagger \to R^\circ\langle Y\rangle^\dagger` extending the polynomial
evaluation $`R^\circ[X] \to R^\circ\langle Y\rangle^\dagger`, $`X_i \mapsto g_i`.

Combined with {name}`TauCeti.Dagger.intWashnitzerAlgebra.algHom_ext` (in
{module}`TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic`), which says that over a normed field
$`K` a $`K^\circ`-algebra homomorphism out of $`K^\circ\langle X\rangle^\dagger` into a target
separated for the adic topology of a nonzero $`\varpi \in K^\circ` is determined by the images of
the variables, this gives the universal property of $`K^\circ\langle X\rangle^\dagger` among
quotients of integral Monsky–Washnitzer algebras, from which the universal property of weak
completions follows (van der Put, §2).

## Main definitions

* {forward}`TauCeti.Dagger.intWashnitzerAlgebra.analyticSubst`: the substitution the
  $`R^\circ`-algebra homomorphism
  $`R^\circ\langle X_1, \dots, X_k\rangle^\dagger \to R^\circ\langle Y\rangle^\dagger`,
  $`f \mapsto f(g)`.

## Main results

* {forward}`TauCeti.Dagger.intWashnitzerAlgebra.analyticSubst_comp_ofMvPolynomial`: on polynomials
  the substitution is polynomial evaluation at $`g`.

## References

* M. van der Put, _The cohomology of Monsky and Washnitzer_, Mém. Soc. Math. France 23 (1986),
  §2.
-/

public section

namespace TauCeti.Dagger.intWashnitzerAlgebra

section AnalyticSubst

variable {k : ℕ} {τ R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [CompleteSpace R] (g : Fin k → intWashnitzerAlgebra τ R)

/-- *Analytic substitution of integral overconvergent series.* For
$`g_1, \dots, g_k \in R^\circ\langle Y\rangle^\dagger`, the $`R^\circ`-algebra homomorphism
$`R^\circ\langle X_1, \dots, X_k\rangle^\dagger \to R^\circ\langle Y\rangle^\dagger` sending
$`f = \sum_t f_t X^t` to the convergent sum $`\sum_t f_t g^t`, the restriction of
{name}`TauCeti.Dagger.washnitzerAlgebra.analyticSubst`. -/
noncomputable def analyticSubst :
    intWashnitzerAlgebra (Fin k) R →ₐ[Subring.unitClosedBall R] intWashnitzerAlgebra τ R where
  toFun f := ⟨washnitzerAlgebra.analyticSubst (fun i ↦ toWashnitzerAlgebra τ R (g i))
      (fun i ↦ norm_toWashnitzerAlgebra_le_one (g i)) (toWashnitzerAlgebra (Fin k) R f),
    mem_intWashnitzerAlgebra_iff_norm_le_one.2 <|
      (washnitzerAlgebra.norm_analyticSubst_le _ _ _).trans
        (norm_toWashnitzerAlgebra_le_one f)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' f f' := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' f f' := Subtype.ext (by simp)
  commutes' a := Subtype.ext (by simp [MvPowerSeries.algebraMap_apply])

/-- Integral analytic substitution is analytic substitution of the underlying overconvergent
series. -/
@[simp]
theorem toWashnitzerAlgebra_analyticSubst (f : intWashnitzerAlgebra (Fin k) R) :
    toWashnitzerAlgebra τ R (analyticSubst g f) =
      washnitzerAlgebra.analyticSubst (fun i ↦ toWashnitzerAlgebra τ R (g i))
        (fun i ↦ norm_toWashnitzerAlgebra_le_one (g i)) (toWashnitzerAlgebra (Fin k) R f) :=
  toWashnitzerAlgebra_mk _ _

/-- Integral analytic substitution sends the variable $`X_i` to $`g_i`. -/
theorem analyticSubst_ofMvPolynomial_X (i : Fin k) :
    analyticSubst g (ofMvPolynomial (Fin k) R (MvPolynomial.X i)) = g i := by
  apply toWashnitzerAlgebra_injective
  rw [toWashnitzerAlgebra_analyticSubst, ← washnitzerAlgebra.analyticSubst_X _
    (fun i ↦ norm_toWashnitzerAlgebra_le_one (g i)) i]
  congr 1
  exact Subtype.ext (by simp [washnitzerAlgebra.coe_X])

/-- On polynomials, integral analytic substitution is polynomial evaluation at {lean}`g`. -/
theorem analyticSubst_comp_ofMvPolynomial :
    (analyticSubst g).comp (ofMvPolynomial (Fin k) R) = MvPolynomial.aeval g :=
  MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, analyticSubst_ofMvPolynomial_X, MvPolynomial.aeval_X]

/-- Integral analytic substitution sends a polynomial {lean}`p` to its value $`p(g)`. -/
@[simp]
theorem analyticSubst_ofMvPolynomial (p : MvPolynomial (Fin k) (Subring.unitClosedBall R)) :
    analyticSubst g (ofMvPolynomial (Fin k) R p) = MvPolynomial.aeval g p :=
  DFunLike.congr_fun (analyticSubst_comp_ofMvPolynomial g) p

end AnalyticSubst

end TauCeti.Dagger.intWashnitzerAlgebra
