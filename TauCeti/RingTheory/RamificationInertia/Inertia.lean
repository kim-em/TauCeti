/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.IntegralDomain
import TauCeti.RingTheory.Ideal.LiesOver
import scripts.DocRoles

set_option doc.verso true

/-!
# Inertia degree and residue cardinality without ambient module finiteness

Mathlib's {name}`Ideal.cardQuot_pow_inertiaDeg` and {name}`Ideal.absNorm_pow_inertiaDeg` relate the
residue cardinality and absolute ideal norm via the inertia degree {name}`Ideal.inertiaDeg` of $`q`
over $`R`, assuming that $`S` is a finite $`R`-module ({name}`Module.Finite`) (and
$`\operatorname{Infinite}(R)`, $`\operatorname{Infinite}(S)` for {name}`Ideal.absNorm`). In settings
such as localizations, $`S`-integers, or completions, $`S` need not be finite as an $`R`-module,
while the residue ring $`S / q` is still finite.

This file provides the quotient-finite counterparts
{forward}`Ideal.cardQuot_pow_inertiaDeg_of_finite` and
{forward}`Ideal.absNorm_pow_inertiaDeg_of_finite` under {name}`Finite` of $`S / q`. It also restates
Mathlib's {name}`Ideal.cardQuot_pow_inertiaDeg` with {name}`Nat.card` of the quotient rings, the
form in which residue cardinalities appear in arithmetic Frobenius conditions.

## Main results

* {forward}`Ideal.cardQuot_pow_inertiaDeg_of_finite`:
  $`\operatorname{cardQuot}(p)^{\operatorname{inertiaDeg}(q, R)} = \operatorname{cardQuot}(q)` when
  $`S / q` is finite.
* {forward}`Ideal.natCard_quotient_eq_pow_inertiaDeg`:
  $`|S / q| = |R / p|^{\operatorname{inertiaDeg}(q, R)}` (cardinalities via {name}`Nat.card`) for
  maximal $`q` over maximal $`p` with $`S` finite over $`R`.
* {forward}`Ideal.absNorm_pow_inertiaDeg_of_finite`:
  $`\operatorname{absNorm}(p)^{\operatorname{inertiaDeg}(q, R)} = \operatorname{absNorm}(q)` for
  nonzero ideals $`p` and $`q` when $`S / q` is finite.
* {forward}`Ideal.inertiaDeg_eq_finrank_zmod`: for a maximal ideal $`P` whose residue field is a
  {forward_lean}`ZMod p`-algebra,
  $`\operatorname{inertiaDeg}(P, \mathbb{Z}) = \operatorname{finrank}_{\operatorname{ZMod}(p)}(R / P)`.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) (q : Ideal S)

/-- *Quotient-cardinality formula for the inertia degree* assuming only that $`S / q` is finite,
without assuming {lean}`[Module.Finite R S]`. -/
theorem cardQuot_pow_inertiaDeg_of_finite [q.IsPrime] [q.LiesOver p] [Finite (S ⧸ q)] :
    p.cardQuot ^ q.inertiaDeg R = q.cardQuot := by
  have _ : p.IsPrime := isPrime_of_liesOver q p
  have _ : Finite (R ⧸ p) := finite_quotient_of_liesOver p q
  have _ : q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (S ⧸ q))
  have _ : p.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (R ⧸ p))
  let _ : Field (R ⧸ p) := Quotient.field p
  have _ : Module.Finite (R ⧸ p) (S ⧸ q) := Module.Finite.of_finite
  rw [inertiaDeg_eq_of_isMaximal p q]
  exact Module.natCard_eq_pow_finrank.symm

/-- *Residue cardinality via the inertia degree.* For a maximal ideal {lean}`q` of {lean}`S` over a
maximal ideal {lean}`p` of {lean}`R`, with {lean}`S` finite over {lean}`R`, the residue ring
$`S / q` has {lean}`Nat.card (R ⧸ p)` to the power {lean}`q.inertiaDeg R` elements. This is
Mathlib's {name}`Ideal.cardQuot_pow_inertiaDeg` stated with {name}`Nat.card` of the quotients rather
than {name}`Submodule.cardQuot`. -/
theorem natCard_quotient_eq_pow_inertiaDeg [Module.Finite R S] [p.IsMaximal] [q.IsMaximal]
    [q.LiesOver p] : Nat.card (S ⧸ q) = Nat.card (R ⧸ p) ^ q.inertiaDeg R := by
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, cardQuot_pow_inertiaDeg p q]

/-- *Absolute-norm formula for the inertia degree* for nonzero ideals {lean}`p` and {lean}`q`
assuming only that $`S / q` is finite, without assuming {lean}`[Module.Finite R S]`,
{lean}`[Infinite R]`, or {lean}`[Infinite S]`.
-/
theorem absNorm_pow_inertiaDeg_of_finite [IsDedekindDomain R] [IsDedekindDomain S]
    [q.IsPrime] [q.LiesOver p] [Finite (S ⧸ q)] (hp : p ≠ ⊥) (hq : q ≠ ⊥) :
    p.absNorm ^ q.inertiaDeg R = q.absNorm := by
  rw [absNorm_of_ne_bot hp, absNorm_of_ne_bot hq, cardQuot_pow_inertiaDeg_of_finite p q]

section ZMod

variable {R : Type*} [CommRing R] {P : Ideal R} [hPmax : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]

/-- For a maximal ideal {lean}`P` whose residue field $`R / P` is a {lean}`ZMod p`-algebra for a
rational prime {lean}`p` (so $`p \in P`), {lean}`P.inertiaDeg ℤ` equals the {lean}`ZMod p`-dimension
of $`R / P`. -/
theorem inertiaDeg_eq_finrank_zmod [Algebra (ZMod p) (R ⧸ P)] :
    P.inertiaDeg ℤ = Module.finrank (ZMod p) (R ⧸ P) := by
  have hP : (p : R) ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 <| by
    rw [map_natCast, ← map_natCast (algebraMap (ZMod p) (R ⧸ P)), ZMod.natCast_self, map_zero]
  have _ : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hPmax.ne_top (Nat.prime_iff_prime_int.1 hp.out)).2 (by simpa using hP)
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp.out).irreducible
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) P]
  exact Algebra.finrank_eq_of_equiv_equiv (Int.quotientSpanNatEquivZMod p)
    (RingEquiv.refl (R ⧸ P)) (Ideal.Quotient.ringHom_ext (RingHom.ext_int _ _))

end ZMod

end Ideal
