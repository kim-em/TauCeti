/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.Algebra.Category.ModuleCat.Length
import TauCeti.CategoryTheory.Abelian.EndSemiprimary
import TauCeti.RingTheory.Jacobson.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The endomorphism ring of a module of finite length is semiprimary

A module $`M` that is both Noetherian and Artinian has finite length, and its endomorphism ring
{name}`Module.End` $`R` $`M` is semiprimary: its Jacobson radical is nilpotent and the quotient by
it is a semisimple ring \[AF, Cor. 29.3, p. 324\].

This is the module case of the categorical statement
{name}`TauCeti.isSemiprimaryRing_end_of_length_ne_top`, that the endomorphism ring of an object of
finite length in an abelian category is semiprimary. The two are linked by
{name}`ModuleCat.endRingEquiv`, which identifies {name (full := CategoryTheory.End)}`End`
({name}`ModuleCat.of` $`R` $`M`) with {name}`Module.End` $`R` $`M`, and by
{name}`ModuleCat.length_eq`, which identifies the categorical length of {name}`ModuleCat.of` $`R`
$`M` with {name}`Module.length` $`R` $`M`.

## Main results

* {forward}`TauCeti.Module.End.isSemiprimaryRing`: {name}`Module.End` $`R` $`M` is a semiprimary
  ring when $`M` is Noetherian and Artinian.

## References

* \[AF\] F. W. Anderson, K. R. Fuller, _Rings and Categories of Modules_, 2nd ed., Graduate Texts
  in Mathematics 13, Springer (1992), §29, Corollary 29.3.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

/-- *The endomorphism ring of a module of finite length is semiprimary* \[AF, Cor. 29.3\]. -/
instance Module.End.isSemiprimaryRing {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] [IsNoetherian R M] [IsArtinian R M] : IsSemiprimaryRing (Module.End R M) :=
  have : IsSemiprimaryRing (End (ModuleCat.of R M)) :=
    isSemiprimaryRing_end_of_length_ne_top (by
      rw [ModuleCat.length_eq]
      exact Module.length_ne_top)
  (ModuleCat.endRingEquiv (ModuleCat.of R M)).isSemiprimaryRing

end TauCeti
