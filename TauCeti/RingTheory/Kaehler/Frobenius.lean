/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.Frobenius
import TauCeti.Algebra.Field.Subfield.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kähler differentials in prime characteristic and the Frobenius subfield

Every derivation out of a field $`k` of prime characteristic $`p` vanishes on the Frobenius subfield
$`k^p = \operatorname{fieldRange}(\operatorname{frobenius}(k, p))`, so for any base ring $`R` whose
image in $`k` lies in $`k^p`, the module of Kähler differentials $`\Omega[k/R]` is canonically
$`k`-linearly isomorphic to $`\Omega[k/\operatorname{fieldRange}(\operatorname{frobenius}(k, p))]`.

## Main definitions

* {forward}`TauCeti.kaehlerEquivFieldRangeFrobenius`: the canonical $`k`-linear equivalence
  $`\Omega[k/R] \simeq_{k} \Omega[k/\operatorname{fieldRange}(\operatorname{frobenius}(k, p))]`.
-/

public section

noncomputable section

namespace TauCeti

open KaehlerDifferential

variable (p : ℕ) [Fact p.Prime] (R k : Type*) [CommRing R] [Field k] [ExpChar k p] [Algebra R k]

/-- The canonical {lean}`k`-linear equivalence $`\Omega[k/R] \simeq_{k} \Omega[k/k^p]` when the
image of {lean}`R` in {lean}`k` lies in the Frobenius subfield $`k^p`. -/
def kaehlerEquivFieldRangeFrobenius
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Ω[k⁄R] ≃ₗ[k] Ω[k⁄(frobenius k p).fieldRange] :=
  letI := (frobenius k p).fieldRange.restrictAlgebra hR
  haveI := (frobenius k p).fieldRange.isScalarTower_restrictAlgebra hR
  let fwd : Ω[k⁄R] →ₗ[k] Ω[k⁄(frobenius k p).fieldRange] :=
    KaehlerDifferential.map R (frobenius k p).fieldRange k k
  let bwd : Ω[k⁄(frobenius k p).fieldRange] →ₗ[k] Ω[k⁄R] :=
    ((D R k).ofMapAlgebraMap fun c ↦
      (D R k).map_eq_zero_of_mem_fieldRange_frobenius c.property).liftKaehlerDifferential
  LinearEquiv.ofLinearMap fwd bwd
    (Derivation.liftKaehlerDifferential_unique _ _ (by
      ext x
      simp [fwd, bwd]))
    (Derivation.liftKaehlerDifferential_unique _ _ (by
      ext x
      simp [fwd, bwd]))

/-- {name}`kaehlerEquivFieldRangeFrobenius` sends {lean}`D R k x` to
{lean}`D (frobenius k p).fieldRange k x`. -/
@[simp]
theorem kaehlerEquivFieldRangeFrobenius_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (x : k) :
    kaehlerEquivFieldRangeFrobenius p R k hR (D R k x) = D (frobenius k p).fieldRange k x := by
  let := (frobenius k p).fieldRange.restrictAlgebra hR
  have := (frobenius k p).fieldRange.isScalarTower_restrictAlgebra hR
  rw [kaehlerEquivFieldRangeFrobenius, LinearEquiv.coe_ofLinearMap, KaehlerDifferential.map_D,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The inverse of {name}`kaehlerEquivFieldRangeFrobenius` sends
{lean}`D (frobenius k p).fieldRange k x` to {lean}`D R k x`. -/
@[simp]
theorem kaehlerEquivFieldRangeFrobenius_symm_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (x : k) :
    (kaehlerEquivFieldRangeFrobenius p R k hR).symm (D (frobenius k p).fieldRange k x) =
      D R k x := by
  let := (frobenius k p).fieldRange.restrictAlgebra hR
  have := (frobenius k p).fieldRange.isScalarTower_restrictAlgebra hR
  rw [kaehlerEquivFieldRangeFrobenius, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.coe_ofMapAlgebraMap]

end TauCeti

end
