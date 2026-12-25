/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.PrimesAboveRamifiedPrimes
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia

set_option doc.verso true

/-!
# Ramification below a fixed field

The exceptional set used in the fixed-field contraction is defined by ramification over the
original base. A prime of the fixed field may belong to it even when the extension above the
fixed field is unramified. This occurs when its inertia group in the full Galois extension is
nontrivial but meets the subgroup defining the fixed field trivially.

For example, in the splitting field $`\mathbb{Q}(\sqrt[3]{2}, \zeta_3)` of $`X^3 - 2`, inertia above
$`2` has order three and is disjoint from a transposition subgroup whose fixed field is
$`\mathbb{Q}(\sqrt[3]{2})`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §9, for inertia in a tower of number fields.
-/

public section

open scoped NumberField
open IntermediateField
open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The prime below {lean}`Q` in $`L^H` is unramified in {lean}`L` exactly when the inertia group at
{lean}`Q` over {lean}`K` is disjoint from {lean}`H`. Together with
{name}`under_mem_primesAboveRamifiedPrimes_iff_inertia_ne_bot`, nontrivial inertia disjoint from
{lean}`H` puts the prime below {lean}`Q` in $`\operatorname{primesAboveRamifiedPrimes}(K, L, L^H)`
but not in $`\operatorname{ramifiedPrimes}(L^H, L)`. -/
theorem under_notMem_ramifiedPrimes_iff_disjoint_inertia
    (H : Subgroup (L ≃ₐ[K] L)) (Q : HeightOneSpectrum (𝓞 L)) :
    Q.under (𝓞 ↥(fixedField H)) ∉ ramifiedPrimes ↥(fixedField H) L ↔
      Disjoint (Q.asIdeal.inertia (L ≃ₐ[K] L)) H := by
  let E := fixedField H
  let _ : IsScalarTower K E L := E.isScalarTower_mid'
  let _ : IsGalois E L := IsGalois.of_fixed_field L H
  rw [under_notMem_ramifiedPrimes_iff_isUnramifiedAt,
    Ideal.isUnramifiedAt_fixedField_iff_inertia_inf_eq_bot, disjoint_iff]

end NumberField.Chebotarev
