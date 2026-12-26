/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.FractionalIdeal.Inverse
import TauCeti.Algebra.Module.Torsion.IdealQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion of $`K / R` by an ideal

For a domain $`R` with fraction field $`K` and a nonzero ideal $`I` of $`R`, the classes in $`K / R`
killed by $`I` are those of the fractional ideal $`I^{-1}`, so the $`I`-torsion of $`K / R` is
$`I^{-1} / R` and has $`[I^{-1} : R]` elements.

## Main results

* {forward}`FractionalIdeal.comap_mkQ_torsionBySet_eq_inv`: the classes in $`K / R` killed by
  $`I \ne 0` are those of $`I^{-1}`.
* {forward}`FractionalIdeal.natCard_torsionBySet_quotient_one`: the $`I`-torsion of $`K / R` has
  $`[I^{-1} : R]` elements.
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- *The {lean}`I`-torsion of $`K / R` is $`I^{-1} / R`.* For a nonzero ideal {lean}`I` of a domain
{lean}`R` with fraction field {lean}`K`, the class of $`x` in $`K / R` is killed by {lean}`I`
exactly when $`x \in I^{-1}`. -/
theorem comap_mkQ_torsionBySet_eq_inv {I : Ideal R} (hI : I ≠ ⊥) :
    (Submodule.torsionBySet R (K ⧸ (1 : Submodule R K)) I).comap (1 : Submodule R K).mkQ =
      ((I : FractionalIdeal R⁰ K)⁻¹ : FractionalIdeal R⁰ K) := by
  rw [Submodule.comap_mkQ_torsionBySet, inv_eq, coeToSubmodule_div (coeIdeal_ne_zero.mpr hI),
    coeToSubmodule_one, coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule]

/-- *The {lean}`I`-torsion of $`K / R` has $`[I^{-1} : R]` elements*, for a nonzero ideal {lean}`I`
of a domain {lean}`R` with fraction field {lean}`K`. -/
theorem natCard_torsionBySet_quotient_one {I : Ideal R} (hI : I ≠ ⊥) :
    Nat.card (Submodule.torsionBySet R (K ⧸ (1 : Submodule R K)) I) =
      (1 : Submodule R K).toAddSubgroup.relIndex
        (((I : FractionalIdeal R⁰ K)⁻¹ : FractionalIdeal R⁰ K) : Submodule R K).toAddSubgroup := by
  rw [Submodule.natCard_torsionBySet_quotient, ← comap_mkQ_torsionBySet_eq_inv hI,
    Submodule.comap_mkQ_torsionBySet]

end FractionalIdeal
