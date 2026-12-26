/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# The power series $`(1 + X)^{p^n} - 1`

For a prime $`p`, the power series $`\omega_n = (1 + X)^{p^n} - 1` over a commutative ring $`O` cut
out the finite levels of the Iwasawa algebra $`O[[X]]`. This file collects facts about them that do
not depend on the level maps. In characteristic $`p` the Frobenius identity gives
$`\omega_n = X^{p^n}`. For an ideal $`I` of $`O` containing $`p`, $`\omega_n` lies in the
$`(n + 1)`-st power of the ideal $`\operatorname{constantCoeff}^{-1}(I)` of series with constant
coefficient in $`I` (over a local ring in which $`p` is not a unit, the maximal ideal of $`O[[X]]`),
so when $`O` is $`I`-adically Hausdorff, for instance when $`O` is a complete local ring or, by
Krull's intersection theorem, a noetherian local ring and $`I` its maximal ideal, the principal
ideals $`(\omega_n)` meet in zero. Over a local domain with a prime $`\varpi`, every
$`(1 + X)^N - 1` with $`N \ne 0` acts injectively on $`O[[X]] / (\varpi^m)`. The membership of
$`\omega_n` in the powers of $`\operatorname{constantCoeff}^{-1}(I)` needs no commutativity: it
holds for a left ideal $`I` of any ring $`O`.

The polynomial counterparts, in particular that $`(1 + X)^{p^n} - 1` is distinguished at every ideal
containing $`p`, are in {module}`TauCeti.RingTheory.Polynomial.Distinguished`.

## Main results

* {forward}`PowerSeries.one_add_X_pow_sub_one_mem_comap_constantCoeff_pow`: $`\omega_n` lies in the
  $`(n + 1)`-st power of $`\operatorname{constantCoeff}^{-1}(I)`, the ideal of series with constant
  coefficient in $`I`, for an ideal $`I` containing $`p`; here $`O` need not be commutative.
* {forward}`PowerSeries.one_add_X_pow_sub_one_eq_X_pow`: in characteristic $`p`,
  $`\omega_n = X^{p^n}`.
* {forward}`PowerSeries.one_add_X_pow_sub_one_ne_zero`: $`(1 + X)^N - 1 \ne 0` for $`N \ne 0`.
* {forward}`PowerSeries.torsionBy_quotient_span_C_pow_one_add_X_pow_sub_one_eq_bot`: for a prime
  $`\varpi` of a local domain $`O` and $`N \ne 0`, $`(1 + X)^N - 1` has no nonzero torsion on
  $`O[[X]] / (\varpi^m)`.
* {forward}`PowerSeries.one_add_X_pow_sub_one_mem_maximalIdeal_pow`: $`\omega_n` lies in the
  $`(n + 1)`-st power of the maximal ideal of $`O[[X]]` when $`p` is not a unit of the local ring
  $`O`.
* {forward}`PowerSeries.iInf_span_one_add_X_pow_sub_one_eq_bot`: if $`O` is $`I`-adically Hausdorff
  for an ideal $`I` containing $`p`, then $`\bigcap_n (\omega_n) = 0`.
-/

public section

open IsLocalRing

namespace PowerSeries

variable {p : ℕ} {O : Type*}

section Ring

variable [Ring O]

/-- For a left ideal {lean}`I` of a ring {lean}`O` containing {lean}`p`, the series
$`\omega_n = (1 + X)^{p^n} - 1` lies in the $`(n + 1)`-st power of the ideal
{lean}`I.comap constantCoeff` of series with constant coefficient in {lean}`I`. This is
{name}`Ideal.pow_pow_sub_pow_pow_mem_pow_succ` for $`a = 1 + X` and $`b = 1`, which agree modulo
that ideal. -/
theorem one_add_X_pow_sub_one_mem_comap_constantCoeff_pow {I : Ideal O} (hI : (p : O) ∈ I)
    (n : ℕ) : (1 + X : O⟦X⟧) ^ p ^ n - 1 ∈ I.comap constantCoeff ^ (n + 1) := by
  simpa using Ideal.pow_pow_sub_pow_pow_mem_pow_succ (I := I.comap constantCoeff) (b := 1)
    (by simpa [Ideal.mem_comap] using hI) (Commute.one_right _) (by simp [Ideal.mem_comap]) n

end Ring

variable [CommRing O]

variable (p O) in
/-- *$`\omega_n = X^{p^n}` in characteristic {lean}`p`.* Over a ring of characteristic {lean}`p` the
series $`(1 + X)^{p^n} - 1` is the monomial $`X^{p^n}`, by the Frobenius identity. -/
theorem one_add_X_pow_sub_one_eq_X_pow [Fact p.Prime] [CharP O p] (n : ℕ) :
    (1 + X : O⟦X⟧) ^ p ^ n - 1 = X ^ p ^ n := by
  have : CharP O⟦X⟧ p := charP_of_injective_ringHom C_injective p
  rw [add_pow_char_pow, one_pow, add_sub_cancel_left]

/-- The series $`(1 + X)^N - 1` is nonzero for $`N \ne 0`: it is the image of a monic polynomial of
degree {lean}`N`. -/
theorem one_add_X_pow_sub_one_ne_zero [Nontrivial O] {N : ℕ} (hN : N ≠ 0) :
    (1 + X : O⟦X⟧) ^ N - 1 ≠ 0 := fun h ↦ by
  refine (TauCeti.Polynomial.monic_one_add_X_pow_sub_one (R := O) hN).ne_zero ?_
  rw [← Polynomial.coe_eq_zero_iff]
  simpa using h

/-- Over a local domain {lean}`O` with a prime {lean}`ϖ`, $`(1 + X)^N - 1` acts injectively on
$`O[[X]] / (\varpi^m)` for $`N \ne 0`; in particular $`(O[[X]] / (\varpi^m))[\omega_n] = 0` for
$`\omega_n = (1 + X)^{p^n} - 1`. -/
theorem torsionBy_quotient_span_C_pow_one_add_X_pow_sub_one_eq_bot [IsDomain O] [IsLocalRing O]
    {ϖ : O} (hϖ : Prime ϖ) {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m)}) ((1 + X) ^ N - 1) = ⊥ := by
  refine torsionBy_quotient_span_C_pow_eq_bot hϖ (fun h ↦ ?_) m
  -- Over the residue field, `(1 + X) ^ N - 1` is the image of a monic polynomial of degree `N`.
  refine (TauCeti.Polynomial.monic_one_add_X_pow_sub_one (R := ResidueField O) hN).ne_zero ?_
  rw [← Polynomial.coe_eq_zero_iff]
  simpa using h

/-- The series $`\omega_n = (1 + X)^{p^n} - 1` lies in the $`(n + 1)`-st power of the maximal ideal
of {lean}`O⟦X⟧` when {lean}`p` is not a unit of the local ring {lean}`O`, since that maximal ideal
consists of the series whose constant coefficient lies in the maximal ideal of {lean}`O`. -/
theorem one_add_X_pow_sub_one_mem_maximalIdeal_pow [IsLocalRing O]
    (hp : (p : O) ∈ maximalIdeal O) (n : ℕ) :
    (1 + X : O⟦X⟧) ^ p ^ n - 1 ∈ maximalIdeal O⟦X⟧ ^ (n + 1) := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff]
  exact one_add_X_pow_sub_one_mem_comap_constantCoeff_pow hp n

/-- *The ideals $`(\omega_n)` meet in zero.* If {lean}`O` is Hausdorff for an ideal {lean}`I`
containing {lean}`p`, no nonzero element of {lean}`O⟦X⟧` is divisible by every
$`\omega_n = (1 + X)^{p^n} - 1`: $`\omega_n` lies in the $`(n + 1)`-st power of the ideal
{lean}`I.comap constantCoeff` of series with constant coefficient in {lean}`I`, for which
{lean}`O⟦X⟧` is Hausdorff too. -/
theorem iInf_span_one_add_X_pow_sub_one_eq_bot {I : Ideal O} (hI : (p : O) ∈ I)
    [IsHausdorff I O] : ⨅ n : ℕ, Ideal.span {(1 + X : O⟦X⟧) ^ p ^ n - 1} = ⊥ := by
  refine eq_bot_iff.mpr <| (le_iInf fun n ↦ ?_).trans (by
    simpa using (IsHausdorff.iInf_pow_smul (isHausdorff_comap_constantCoeff I (R := O))).le)
  refine (iInf_le _ n).trans ?_
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.pow_le_pow_right n.le_succ (one_add_X_pow_sub_one_mem_comap_constantCoeff_pow hI n)

end PowerSeries
