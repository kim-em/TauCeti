/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Dividing by the Weyl denominator: the Kostant multiplicity

The Weyl character formula is the identity $`\operatorname{ch} \cdot \Delta = N(\lambda)` in the
integral group algebra $`\mathbb{Z}[M]` of the weight space, between the formal character of a
highest weight module, the Weyl denominator $`\Delta = \prod_{\alpha>0}(1 - e^{-\alpha})`
({name}`TauCeti.weylDenominator`) and the Weyl numerator
$`N(\lambda) = \sum_{w \in W} \operatorname{sgn}(w) e^{w \cdot \lambda}`
({name}`TauCeti.weylNumerator`). Dividing by $`\Delta` recovers the individual coefficients of
$`\operatorname{ch}`, that is, the individual weight multiplicities; this file performs that
division at the level of the group algebra, where the divisor is not invertible and the quotient is
expressed through the Kostant partition function.

The inverse of $`\Delta` is the formal series $`\sum_{\nu} P(\nu) e^{-\nu}`, whose coefficients are
the Kostant partition function {name}`TauCeti.kostantPartition`. The series is not an element of
$`\mathbb{Z}[M]`, so instead of a product we pair an element of $`\mathbb{Z}[M]` against it and read
off the coefficient at $`\mu`: the pairing $`g \mapsto \sum_{\nu} g_{\nu} P(\nu - \mu)` is a finite
sum, and {forward}`RootPairing.sum_coeff_mul_weylDenominator_mul_kostantPartition` says that
applying it to $`f \cdot \Delta` returns $`f_{\mu}`. That is division by $`\Delta`, coefficient by
coefficient.

Applying the pairing to $`N(\lambda)` instead gives the *Kostant multiplicity*
{forward}`RootPairing.kostantMultiplicity`, the alternating sum
$`\sum_{w \in W} \operatorname{sgn}(w) P(w \cdot \lambda - \mu)`. So the two computations together
turn the character formula into a closed formula for a single multiplicity:
{forward}`RootPairing.coeff_eq_kostantMultiplicity_of_mul_weylDenominator_eq_weylNumerator`.

Everything here is combinatorics of the root pairing; no Lie algebra appears, and the Lie-theoretic
reading of these statements — that the multiplicity of the weight $`\mu` in a finite-dimensional
highest weight module of highest weight $`\lambda` is
$`\sum_{w \in W} \operatorname{sgn}(w) P(w(\lambda+\rho) - (\mu+\rho))` — is obtained by feeding in
the character formula.

## Main definitions

* {forward}`RootPairing.kostantMultiplicity`: the alternating sum
  $`\sum_{w \in W} \operatorname{sgn}(w) P(w \cdot \lambda - \mu)`.

## Main results

* {forward}`RootPairing.sum_coeff_mul_weylDenominator_mul_kostantPartition`: *division by
  $`\Delta`*, the pairing of $`f \cdot \Delta` against the partition series at $`\mu` is the
  coefficient $`f_{\mu}`. It rests on the inversion identity
  {name}`TauCeti.sum_powerset_neg_one_pow_mul_kostantPartition`, transcribed into the group algebra
  as the statement that pairing $`\Delta` itself against the series gives $`1` at $`0` and $`0`
  elsewhere.
* {forward}`RootPairing.sum_coeff_weylNumerator_mul_kostantPartition`: the pairing of $`N(\lambda)`
  against the partition series at $`\mu` is {forward}`RootPairing.kostantMultiplicity`.
* {forward}`RootPairing.coeff_eq_kostantMultiplicity_of_mul_weylDenominator_eq_weylNumerator`:
  *Kostant's multiplicity formula*, in the form it takes before a module is named: an element of
  $`\mathbb{Z}[M]` whose product with $`\Delta` is $`N(\lambda)` has $`\mu`-th coefficient
  $`\sum_{w \in W} \operatorname{sgn}(w) P(w \cdot \lambda - \mu)`.

## References

* B. Kostant, _A formula for the multiplicity of a weight_, Trans. Amer. Math. Soc. *93* (1959).
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §24.2.
* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapter VIII, §9.
-/

public section

open TauCeti

namespace RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [CharZero R]
  (P : RootPairing ι R M N) [Finite ι] (b : P.Base)

/-! ## Pairing against the inverse of the Weyl denominator -/

/-- The pairing of $`\mathbb{Z}[M]` against the formal series $`\sum_{\nu} P(\nu) e^{-\nu}` inverse
to the Weyl denominator, read at $`\mu`: it sends $`e^x` to $`P(x - \mu)`. Packaging it as an
additive map is what lets the expansions below be pushed through sums; the public statements spell
it out as a {name}`Finsupp.sum`. -/
private noncomputable def kostantPairing (mu : M) : AddMonoidAlgebra ℤ M →+ ℤ :=
  (Finsupp.linearCombination ℤ fun x ↦ (kostantPartition P b (x - mu) : ℤ)).toAddMonoidHom.comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma kostantPairing_single (mu x : M) (c : ℤ) :
    kostantPairing P b mu (AddMonoidAlgebra.single x c)
      = c * (kostantPartition P b (x - mu) : ℤ) := by
  simp [kostantPairing, AddMonoidAlgebra.coeff_single]

private lemma kostantPairing_apply (mu : M) (g : AddMonoidAlgebra ℤ M) :
    kostantPairing P b mu g = g.coeff.sum fun x c ↦ c * (kostantPartition P b (x - mu) : ℤ) := by
  simp [kostantPairing, Finsupp.linearCombination_apply]

open Classical in
/-- *The Kostant partition function inverts the Weyl denominator, in the group algebra.* Pairing
$`\Delta` against the series $`\sum_{\nu} P(\nu) e^{-\nu}` gives $`1` at $`\mu = 0` and $`0`
elsewhere; this is {name}`TauCeti.sum_powerset_neg_one_pow_mul_kostantPartition` read through the
expansion of $`\Delta` over the subsets of the positive roots.

It is the $`f = 1` case of
{forward}`RootPairing.sum_coeff_mul_weylDenominator_mul_kostantPartition`, and the step from which
that theorem is derived. -/
private theorem sum_coeff_weylDenominator_mul_kostantPartition (mu : M) :
    ((weylDenominator P b).coeff.sum fun x c ↦ c * (kostantPartition P b (x - mu) : ℤ))
      = if mu = 0 then 1 else 0 := by
  have key := sum_powerset_neg_one_pow_mul_kostantPartition P b (-mu)
  simp only [neg_eq_zero] at key
  rw [← key, ← kostantPairing_apply, weylDenominator_eq_sum_powerset, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hswap : -∑ i ∈ T, P.root i - mu = -mu - ∑ i ∈ T, P.root i := by abel
  rw [kostantPairing_single, hswap]

/-- *Division by the Weyl denominator.* Pairing $`f \cdot \Delta` against the series
$`\sum_{\nu} P(\nu) e^{-\nu}` at $`\mu` returns the coefficient of {lean}`f` at $`\mu`.

This is the sense in which $`\sum_{\nu} P(\nu) e^{-\nu}` is the inverse of $`\Delta`: the series is
not an element of $`\mathbb{Z}[M]`, but pairing against it undoes multiplication by $`\Delta`
coefficient by coefficient. -/
theorem sum_coeff_mul_weylDenominator_mul_kostantPartition (f : AddMonoidAlgebra ℤ M) (mu : M) :
    (((f * weylDenominator P b).coeff).sum fun x c ↦ c * (kostantPartition P b (x - mu) : ℤ))
      = f.coeff mu := by
  classical
  -- Expanding the product over the two supports, the inner sum is the pairing of `Δ` itself,
  -- read at the shifted weight `μ - m`, so it is `1` exactly when `m = μ`.
  have inner : ∀ m r, (kostantPairing P b mu ((weylDenominator P b).coeff.sum fun x d ↦
      AddMonoidAlgebra.single (m + x) (r * d))) = if m = mu then r else 0 := by
    intro m r
    have hterm : ((weylDenominator P b).coeff.sum fun x d ↦
        kostantPairing P b mu (AddMonoidAlgebra.single (m + x) (r * d)))
        = (weylDenominator P b).coeff.sum fun x d ↦
            r * d * (kostantPartition P b (x - (mu - m)) : ℤ) :=
      Finsupp.sum_congr fun x _ ↦ by
        have hshift : m + x - mu = x - (mu - m) := by abel
        rw [kostantPairing_single, hshift]
    rw [map_finsuppSum, hterm]
    simp only [mul_assoc, ← Finsupp.mul_sum]
    rw [sum_coeff_weylDenominator_mul_kostantPartition P b (mu - m)]
    rcases eq_or_ne m mu with rfl | h
    · simp
    · have h' : mu - m ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, h']
  have expand : (f.coeff.sum fun m r ↦ kostantPairing P b mu
      ((weylDenominator P b).coeff.sum fun x d ↦ AddMonoidAlgebra.single (m + x) (r * d)))
      = f.coeff.sum fun m r ↦ if m = mu then r else 0 :=
    Finsupp.sum_congr fun m _ ↦ inner m _
  rw [← kostantPairing_apply, AddMonoidAlgebra.mul_def, map_finsuppSum, expand,
    Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-! ## The Kostant multiplicity -/

section Numerator

variable [IsDomain R] [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced]
  [Fintype P.weylGroup]

/-- *The Kostant multiplicity* $`\sum_{w \in W} \operatorname{sgn}(w) P(w \cdot \lambda - \mu)` of a
pair of weights, an alternating sum of values of the Kostant partition function over the Weyl group.
The dot action $`w \cdot \lambda = w(\lambda + \rho) - \rho` makes
$`w \cdot \lambda - \mu = w(\lambda + \rho) - (\mu + \rho)`, the shifted difference of Kostant's
formula.

It is the multiplicity of the weight $`\mu` in the finite-dimensional highest weight module of
highest weight $`\lambda`, as soon as the Weyl character formula is available for that module. -/
noncomputable def kostantMultiplicity (lam mu : M) : ℤ :=
  ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
    (kostantPartition P b (dotAction P b w lam - mu) : ℤ)

/-- The Kostant multiplicity is the alternating sum over the Weyl group, by definition. -/
lemma kostantMultiplicity_def (lam mu : M) : kostantMultiplicity P b lam mu =
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
      (kostantPartition P b (dotAction P b w lam - mu) : ℤ) := by
  rw [kostantMultiplicity]

/-- *The Weyl numerator pairs to the Kostant multiplicity.* Each term
$`\operatorname{sgn}(w) e^{w \cdot \lambda}` of $`N(\lambda)` contributes
$`\operatorname{sgn}(w) P(w \cdot \lambda - \mu)`. -/
theorem sum_coeff_weylNumerator_mul_kostantPartition (lam mu : M) :
    ((weylNumerator P b lam).coeff.sum fun x c ↦ c * (kostantPartition P b (x - mu) : ℤ))
      = kostantMultiplicity P b lam mu := by
  rw [← kostantPairing_apply, weylNumerator_def, map_sum, kostantMultiplicity_def]
  exact Finset.sum_congr rfl fun w _ ↦ kostantPairing_single P b mu _ _

/-- *Kostant's multiplicity formula*, stated before any module is named: an element of
$`\mathbb{Z}[M]` whose product with the Weyl denominator is the Weyl numerator of $`\lambda` has
$`\mu`-th coefficient $`\sum_{w \in W} \operatorname{sgn}(w) P(w \cdot \lambda - \mu)`.

The hypothesis is exactly the Weyl character formula, so this turns that formula into a closed
expression for one weight multiplicity at a time. -/
theorem coeff_eq_kostantMultiplicity_of_mul_weylDenominator_eq_weylNumerator
    {f : AddMonoidAlgebra ℤ M} {lam : M} (hf : f * weylDenominator P b = weylNumerator P b lam)
    (mu : M) : f.coeff mu = kostantMultiplicity P b lam mu := by
  rw [← sum_coeff_mul_weylDenominator_mul_kostantPartition P b f mu, hf,
    sum_coeff_weylNumerator_mul_kostantPartition]

end Numerator

end RootPairing
