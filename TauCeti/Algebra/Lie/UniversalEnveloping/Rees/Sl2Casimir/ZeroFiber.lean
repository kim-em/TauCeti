/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Casimir.Symbol
public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.PoissonBracket.LieModule
public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.Sl2Casimir.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero-fibre Casimir symbol and Poisson-centrality for $`sl_2`

Under {forward_lean (ns := TauCeti.UniversalEnvelopingAlgebra)}`reesSpecializationZero`, the
subleading $`2 \cdot t \cdot j(h)` term of $`\operatorname{reesSl2Casimir}(R, L, h, e, f)` vanishes
while $`j(f) \cdot j(e)` specializes to $`\iota(e) \cdot \iota(f)`, yielding the classical quadratic
Casimir symbol
$`\operatorname{sl2CasimirSymbol}(R, L, h, e, f) = \iota(h)^2 + 4 \cdot \iota(e) \cdot \iota(f)` in
the symmetric algebra {name}`SymmetricAlgebra` of $`L` over $`R`. For $`L` equal to
{name (full := LieAlgebra.SpecialLinear.sl)}`SpecialLinear.sl` of {name}`Fin` $`2` over $`R`,
centrality of {forward_lean (ns := TauCeti.UniversalEnvelopingAlgebra)}`reesSlFinTwoCasimir` implies
that $`\operatorname{slFinTwoCasimirSymbol}(R)` belongs to
{name (full := TauCeti.SymmetricAlgebra.lieInvariants)}`lieInvariants` and Poisson-commutes with
every element under {forward_lean (ns := TauCeti.UniversalEnvelopingAlgebra)}`reesZeroFiberBracket`.
By contrast, when $`(2 : R) \ne 0`, $`\{\iota(h), \iota(e)\} = (2 : R) \cdot \iota(e) \ne 0`, so
$`\iota(e)` is not Poisson-central.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesSpecializationZero_reesSl2Casimir`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesSpecializationZero_reesSlFinTwoCasimir`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.slFinTwoCasimirSymbol_mem_lieInvariants`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberBracket_slFinTwoCasimirSymbol_left`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberBracket_slFinTwoCasimirSymbol_right`:
  zero-fibre specialization and Poisson-centrality of $`h^2 + 4ef`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesZeroFiberBracket_slFinTwo_h_e_ne_zero`:
  non-centrality of $`\iota(e)` when $`(2 : R) \ne 0`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §6.2 and §23.1.
* J. Dixmier, _Enveloping Algebras_, Graduate Studies in Mathematics 11, AMS (1996), §2.4.
-/

public section

open LieAlgebra

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

section Symbol

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- At the zero fibre, {name}`reesSl2Casimir` specializes to the quadratic Casimir symbol
$`\operatorname{sl2CasimirSymbol}(R, L, h, e, f) = \iota(h)^2 + 4 \cdot \iota(e) \cdot \iota(f)`, as
the $`2 \cdot t \cdot j(h)` term vanishes. -/
@[simp]
theorem reesSpecializationZero_reesSl2Casimir [Module.Free R L] (h e f : L) :
    reesSpecializationZero R L (reesSl2Casimir R L h e f) = sl2CasimirSymbol R L h e f := by
  rw [reesSl2Casimir_def, sl2CasimirSymbol_def]
  simp only [map_add, map_pow, map_mul, map_ofNat,
    reesSpecializationZero_reesGenerator, reesSpecializationZero_reesParameter]
  ring

end Symbol

section SlFinTwo

variable (R : Type u) [CommRing R]

/-- Specializing {lean}`reesSlFinTwoCasimir R` at the zero fibre yields
{lean}`slFinTwoCasimirSymbol R`. -/
@[simp]
theorem reesSpecializationZero_reesSlFinTwoCasimir :
    reesSpecializationZero R (SpecialLinear.sl (Fin 2) R) (reesSlFinTwoCasimir R) =
      slFinTwoCasimirSymbol R := by
  rw [reesSlFinTwoCasimir_def, slFinTwoCasimirSymbol_def, reesSpecializationZero_reesSl2Casimir]

/-- *Poisson-centrality of $`h^2 + 4ef`* in {lean}`SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R)`:
its zero-fibre symbol belongs to the Lie invariants. -/
theorem slFinTwoCasimirSymbol_mem_lieInvariants :
    slFinTwoCasimirSymbol R ∈
      TauCeti.SymmetricAlgebra.lieInvariants R
        (SpecialLinear.sl (Fin 2) R) (SpecialLinear.sl (Fin 2) R) := by
  rw [← reesSpecializationZero_reesSlFinTwoCasimir]
  exact reesSpecializationZero_mem_lieInvariants_of_mem_center _ _
    (reesSlFinTwoCasimir_mem_center R)

/-- {lean}`slFinTwoCasimirSymbol R` has vanishing zero-fibre Poisson bracket with every element of
{lean}`SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R)`. -/
@[simp]
theorem reesZeroFiberBracket_slFinTwoCasimirSymbol_left
    (q : SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R)) :
    reesZeroFiberBracket R (SpecialLinear.sl (Fin 2) R) (slFinTwoCasimirSymbol R) q = 0 :=
  (forall_reesZeroFiberBracket_eq_zero_iff_mem_lieInvariants _ _).mpr
    (slFinTwoCasimirSymbol_mem_lieInvariants R) q

/-- Every element of {lean}`SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R)` has vanishing
zero-fibre Poisson bracket with {lean}`slFinTwoCasimirSymbol R`. -/
@[simp]
theorem reesZeroFiberBracket_slFinTwoCasimirSymbol_right
    (p : SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R)) :
    reesZeroFiberBracket R (SpecialLinear.sl (Fin 2) R) p (slFinTwoCasimirSymbol R) = 0 := by
  rw [reesZeroFiberBracket_swap, reesZeroFiberBracket_slFinTwoCasimirSymbol_left, neg_zero]

/-- When $`(2 : R) \ne 0`, $`\{\iota(h), \iota(e)\} = (2 : R) \cdot \iota(e) \ne 0` in
{lean}`SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R)`, so $`\iota(e)` is not Poisson-central. -/
theorem reesZeroFiberBracket_slFinTwo_h_e_ne_zero {R : Type u} [CommRing R] (h2 : (2 : R) ≠ 0) :
    reesZeroFiberBracket R (SpecialLinear.sl (Fin 2) R)
      (SymmetricAlgebra.ι R _ (TauCeti.slFinTwoBasis R 2))
      (SymmetricAlgebra.ι R _ (TauCeti.slFinTwoBasis R 0)) ≠ 0 := by
  rw [reesZeroFiberBracket_ι_ι, TauCeti.lie_slFinTwoBasis_two_zero, map_smul]
  intro hzero
  refine h2 ?_
  simpa [-TauCeti.slFinTwoBasis_zero] using
    congrArg (SymmetricAlgebra.lift ((TauCeti.slFinTwoBasis R).coord 0)) hzero

end SlFinTwo

end TauCeti.UniversalEnvelopingAlgebra
