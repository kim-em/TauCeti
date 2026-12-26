/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import TauCeti.RingTheory.PowerSeries.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely many zeros of a power series over a discrete valuation ring

Let $`O` be a discrete valuation ring complete for its maximal ideal, and let $`L` be a domain
containing $`O`, in which $`O` is torsion-free. An $`O`-algebra map $`\varphi : O[\![X]\!] \to L` is
a point at which power series are evaluated, $`X` going to $`\varphi X`; for the Iwasawa algebra
$`O[\![T]\!]` the points $`T \mapsto \zeta - 1`, with $`\zeta` a root of unity of $`p`-power order,
are the finite characters of $`\mathbb{Z}_p`.

A nonzero power series $`f` vanishes at only finitely many such points: there are at most
$`\lambda(f)` values $`\varphi X` with $`\varphi f = 0`, where $`\lambda(f)` is the λ-invariant
({name}`PowerSeries.lambdaInvariant`). Indeed Weierstrass preparation writes
$`f = C(\pi^{\mu}(f)) \cdot u \cdot P` with $`u` a unit and $`P` a distinguished polynomial of
degree $`\lambda(f)` ({name}`PowerSeries.exists_pow_mul_distinguished_mul_unit`). The map $`\varphi`
sends the uniformiser power to a nonzero element of $`L`, because $`O` is torsion-free in $`L`, and
the unit $`u` to a unit, while it evaluates the polynomial $`P` at $`\varphi X`
({name}`PowerSeries.algHom_coe_eq_aeval`). So $`\varphi f = 0` forces $`\varphi X` to be one of the
at most $`\lambda(f)` roots of $`P` in $`L`.

Consequently a power series killed by infinitely many such points is zero. This is how an element of
the Iwasawa algebra that vanishes at all finite characters of one conductor parity is shown to be
zero. No topology on $`L` is used, and the bound holds for every domain $`L`; over a complete normed
field the analytic counterpart is Strassmann's theorem
{name (scope := "TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann")}`TauCeti.PowerSeries.IsRestricted.eq_zero_of_infinite_of_evalAt_eq_zero`.

## Main results

* {forward}`PowerSeries.encard_setOf_algHom_eq_zero_le_lambdaInvariant`: a nonzero power series
  vanishes at no more than $`\lambda(f)` points $`\varphi X`.
* {forward}`PowerSeries.finite_setOf_algHom_eq_zero`: the set of these points is finite.
* {forward}`PowerSeries.eq_zero_of_infinite_setOf_algHom_eq_zero`: a power series vanishing at
  infinitely many points is zero.

## References

* L. Washington, _Introduction to Cyclotomic Fields_, second edition, GTM 83, §7.1, Theorem 7.3
  and the remark following it that a nonzero power series has only finitely many zeros in the open
  unit disc.
-/

public section

open IsLocalRing Polynomial
open scoped PowerSeries

namespace PowerSeries

variable {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CommRing L] [IsDomain L] [Algebra O L]
  [Module.IsTorsionFree O L]

/-- *A nonzero power series has at most $`\lambda(f)` zeros.* Over a discrete valuation ring
{lean}`O` complete for its maximal ideal, let $`f \ne 0` be a power series and {lean}`L` a domain in
which {lean}`O` is torsion-free. There are at most $`\lambda(f)` elements $`s \in L` such that some
{lean}`O`-algebra map $`\varphi : O[\![X]\!] \to L` with $`\varphi X = s` kills {lean}`f`. -/
theorem encard_setOf_algHom_eq_zero_le_lambdaInvariant {f : O⟦X⟧} (hf : f ≠ 0) :
    {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0}.encard ≤ f.lambdaInvariant := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, u, -, hdeg, hP, hfP⟩ := exists_pow_mul_distinguished_mul_unit hπ hf
  -- Every such `s` is a root of the distinguished polynomial `P` of the Weierstrass preparation.
  have hsub : {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0} ⊆
      ((P.map (algebraMap O L)).roots.toFinset : Set L) := by
    rintro _ ⟨φ, rfl, hφ⟩
    have hC : φ (C (π ^ m)) = algebraMap O L (π ^ m) := by
      simpa using φ.commutes (π ^ m)
    rw [hfP, map_mul, map_mul, algHom_coe_eq_aeval, hC] at hφ
    simpa [mem_roots (hP.monic.map _).ne_zero, hπ.ne_zero, (u.isUnit.map φ).ne_zero, aeval_def,
      eval_map] using hφ
  calc _ ≤ ((P.map (algebraMap O L)).roots.toFinset : Set L).encard := Set.encard_le_encard hsub
    _ = (P.map (algebraMap O L)).roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ f.lambdaInvariant := by
      rw [← hdeg, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

/-- *A nonzero power series has finitely many zeros.* Over a discrete valuation ring {lean}`O`
complete for its maximal ideal, the elements $`s` of a domain {lean}`L`, in which {lean}`O` is
torsion-free, at which some {lean}`O`-algebra map $`\varphi : O[\![X]\!] \to L` with
$`\varphi X = s` kills a nonzero {lean}`f` form a finite set. -/
theorem finite_setOf_algHom_eq_zero {f : O⟦X⟧} (hf : f ≠ 0) :
    {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0}.Finite :=
  Set.finite_of_encard_le_coe (encard_setOf_algHom_eq_zero_le_lambdaInvariant hf)

/-- *A power series with infinitely many zeros is zero.* Over a discrete valuation ring {lean}`O`
complete for its maximal ideal, if the {lean}`O`-algebra maps $`\varphi : O[\![X]\!] \to L` to a
domain {lean}`L`, in which {lean}`O` is torsion-free, that kill {lean}`f` take infinitely many
values $`\varphi X`, then $`f = 0`. -/
theorem eq_zero_of_infinite_setOf_algHom_eq_zero {f : O⟦X⟧}
    (h : {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0}.Infinite) : f = 0 := by
  by_contra hf
  exact h (finite_setOf_algHom_eq_zero hf)

end PowerSeries
