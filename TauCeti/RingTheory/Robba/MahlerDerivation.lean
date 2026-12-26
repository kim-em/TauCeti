/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation
public import TauCeti.RingTheory.Robba.Derivative
public import TauCeti.RingTheory.Robba.Log
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivation $`(1 + t) d/dt` of the Robba ring

Let $`R` be a complete ultrametric normed commutative ring, and let
{name}`TauCeti.RobbaRing.derivative` $`R` be the derivation $`d/dt` of the Robba ring. Over a field
$`K` of characteristic zero, a series is a derivative exactly when its residue vanishes
({name}`TauCeti.RobbaRing.exists_derivative_eq_iff`), so every series is uniquely a multiple of
$`t^{-1}` plus a derivative: $`t^{-1}` spans the cokernel of $`d/dt`.

The element $`1 + t` is a unit of the Robba ring
({name}`TauCeti.RobbaRing.isUnit_one_add_monomial`), with inverse the geometric series
$`\sum_{n \ge 0} (-t)^n`. The derivation $`\partial = (1 + t) d/dt`
({forward}`TauCeti.RobbaRing.mahlerDerivation`), the Robba-ring form of
{name}`PowerSeries.mahlerDerivation`, is the derivation $`Y d/dY` in $`Y = 1 + t`. With the
cyclotomic variable $`\pi` in place of $`t`, it is the derivation $`\partial = (1 + \pi) d/d\pi` of
p-adic Hodge theory, and it sends the period $`\log (1 + t)` ({name}`TauCeti.RobbaRing.log`) to
$`1`. Since $`1 + t` is a unit, $`\partial` has the same kernel as $`d/dt`, and its cokernel is
spanned by the class of $`(1 + t) t^{-1}`.

## Main definitions

* {forward}`TauCeti.RobbaRing.mahlerDerivation` $`R`: the derivation $`\partial = (1 + t) d/dt`.

## Main results

* {forward}`TauCeti.RobbaRing.existsUnique_eq_smul_add_derivative`: over a field of characteristic
  zero, every series is uniquely a multiple of $`t^{-1}` plus a derivative.
* {forward}`TauCeti.RobbaRing.mahlerDerivation_ofOnOpenDisc`: on the power series on the open unit
  disc, $`\partial` is {name}`PowerSeries.mahlerDerivation`.
* {forward}`TauCeti.RobbaRing.mahlerDerivation_log`: $`\partial \log (1 + t) = 1`.
* {forward}`TauCeti.RobbaRing.mahlerDerivation_eq_zero_iff`,
  {forward}`TauCeti.RobbaRing.existsUnique_eq_smul_add_mahlerDerivation`: $`\partial` kills exactly
  the constants, and every series is uniquely a multiple of $`(1 + t) t^{-1}` plus an element of the
  image of $`\partial`.

## References

* L. Berger, _Représentations p-adiques et équations différentielles_, Invent. Math. 148 (2002),
  Lemma 4.2 and Proposition 4.4.
* K. S. Kedlaya, _Local monodromy of p-adic differential equations: an overview_, Int. J. Number
  Theory 1 (2005), Definition 5.1.1.
-/

public section

open scoped PowerSeries

namespace TauCeti

namespace RobbaRing

open IsConvolutionRing

/-! ### The cokernel of $`d/dt` -/

section Cokernel

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

/-- *The cokernel of $`d/dt` is spanned by $`t^{-1}`*: over a field of characteristic zero, every
series in the Robba ring is uniquely a multiple $`c t^{-1}` plus a derivative, and $`c` is its
residue. -/
theorem existsUnique_eq_smul_add_derivative (f : RobbaRing K) :
    ∃! c : K, ∃ g, f = c • monomial (-1) 1 + derivative K g := by
  refine ⟨(f : ℤ → K) (-1), ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (exists_derivative_eq_iff
      (f := f - (f : ℤ → K) (-1) • monomial (-1) 1)).2 (by simp)
    exact ⟨g, by rw [hg, add_sub_cancel]⟩
  · rintro c ⟨g, rfl⟩
    simp

end Cokernel

/-! ### The derivation $`\partial = (1 + t) d/dt` -/

section MahlerDerivation

variable (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- *The derivation $`\partial = (1 + t) d/dt` of the Robba ring*, the analogue of
{name}`PowerSeries.mahlerDerivation`. In the variable $`Y = 1 + t` it is $`Y d/dY`. With the
cyclotomic variable $`\pi` in place of $`t`, it is the derivation $`\partial = (1 + \pi) d/d\pi` of
p-adic Hodge theory. -/
noncomputable def mahlerDerivation : Derivation R (RobbaRing R) (RobbaRing R) :=
  (1 + monomial 1 1 : RobbaRing R) • derivative R

variable {R}

theorem mahlerDerivation_apply (f : RobbaRing R) :
    mahlerDerivation R f = (1 + monomial 1 1) * derivative R f :=
  (rfl)

/-- *On power series, $`\partial` is the Mahler derivation*: for a power series {lean}`f` on the
open unit disc, $`\partial` of its image in the Robba ring is the image of
{lean}`PowerSeries.mahlerDerivation R f`.
-/
theorem mahlerDerivation_ofOnOpenDisc (f : PowerSeries.OnOpenDisc.subring R 1) :
    mahlerDerivation R (ofOnOpenDisc R f) =
      ofOnOpenDisc R ⟨PowerSeries.mahlerDerivation R (f : R⟦X⟧), by
        rw [PowerSeries.mahlerDerivation_apply, PowerSeries.OnOpenDisc.mem_subring]
        exact (PowerSeries.onOpenDisc_one.add PowerSeries.onOpenDisc_X).mul
          (PowerSeries.OnOpenDisc.mem_subring.1 f.property).derivative⟩ := by
  rw [mahlerDerivation_apply, ← ofOnOpenDisc_derivative, one_add_monomial_eq_ofOnOpenDisc,
    ← map_mul]
  congr 1
  exact Subtype.ext <| by simp [PowerSeries.mahlerDerivation_apply]

/-- $`\partial(c t^n) = n c t^{n-1} + n c t^n`. In particular $`\partial t = 1 + t`. -/
@[simp]
theorem mahlerDerivation_monomial (n : ℤ) (c : R) :
    mahlerDerivation R (monomial n c) = monomial (n - 1) (n * c) + monomial n (n * c) := by
  rw [mahlerDerivation_apply, derivative_monomial, zsmul_eq_mul, add_mul, one_mul,
    monomial_mul_monomial, one_mul, add_sub_cancel]

/-- *The kernel of $`\partial`*: without additive torsion, the series killed by
$`\partial = (1 + t) d/dt` are the constants. -/
theorem mahlerDerivation_eq_zero_iff [IsAddTorsionFree R] {f : RobbaRing R} :
    mahlerDerivation R f = 0 ↔ f = algebraMap R (RobbaRing R) ((f : ℤ → R) 0) := by
  rw [mahlerDerivation_apply, (isUnit_one_add_monomial R).mul_right_eq_zero,
    derivative_eq_zero_iff]

end MahlerDerivation

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

/-- *$`\partial \log (1 + t) = 1`*: the period $`\log (1 + t)` has derivative $`(1 + t)^{-1}`. -/
@[simp]
theorem mahlerDerivation_log : mahlerDerivation K (log K) = 1 := by
  rw [log_def, mahlerDerivation_ofOnOpenDisc, ← map_one (ofOnOpenDisc K)]
  congr 1
  exact Subtype.ext <| by
    simpa [PowerSeries.mahlerDerivation_apply, mul_comm] using
      PowerSeries.derivative_log_mul_one_add_X (A := K)

/-- *The cokernel of $`\partial` is spanned by $`(1 + t) t^{-1}`*: over a field of characteristic
zero, every series in the Robba ring is uniquely a multiple of $`(1 + t) t^{-1}` plus an element of
the image of $`\partial = (1 + t) d/dt`. -/
theorem existsUnique_eq_smul_add_mahlerDerivation (f : RobbaRing K) :
    ∃! c : K, ∃ g, f = c • ((1 + monomial 1 1) * monomial (-1) 1) + mahlerDerivation K g := by
  obtain ⟨u, hu⟩ := isUnit_one_add_monomial K
  -- Dividing by the unit `1 + t` turns `∂` into `d/dt`.
  have key (c : K) : (∃ g, f = c • ((1 + monomial 1 1) * monomial (-1) 1) +
      mahlerDerivation K g) ↔
        ∃ g, (↑u⁻¹ : RobbaRing K) * f = c • monomial (-1) 1 + derivative K g := by
    refine exists_congr fun g ↦ ?_
    rw [mahlerDerivation_apply, ← hu, ← Algebra.mul_smul_comm, ← mul_add,
      Units.inv_mul_eq_iff_eq_mul]
  simp only [key]
  exact existsUnique_eq_smul_add_derivative _

end Field

end RobbaRing

end TauCeti
