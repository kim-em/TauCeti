/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.TotallyRamified
public import TauCeti.FieldTheory.FunctionField.Place.Extension.RamificationGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Function-field and local-ring ramification groups

The lower ramification groups of a place $`P` of $`F' / k` over $`F` are, by definition
({name (full := TauCeti.Place.ramificationGroup_def)}`Place.ramificationGroup_def`), the generic
local-ring ramification filtration
{name (full := TauCeti.IsLocalRing.ramificationGroup)}`IsLocalRing.ramificationGroup`
of the decomposition group of $`P` over $`F` acting on its valuation ring $`\mathcal{O}_P`,
so the generic lower index
({name (full := TauCeti.IsLocalRing.mem_ramificationGroup_iff_le_lowerIndex)}`IsLocalRing.mem_ramificationGroup_iff_le_lowerIndex`)
and Hilbert counting identity
({name (full := TauCeti.IsLocalRing.sum_addVal_smul_sub_eq_finsum_card_ramificationGroup_sub_one)}`IsLocalRing.sum_addVal_smul_sub_eq_finsum_card_ramificationGroup_sub_one`)
apply directly to the function-field groups.

Over the inertia field $`T` of $`P`, the inertia group acts on $`\mathcal{O}_P` by
$`\mathcal{O}_{P \cap T}`-algebra automorphisms, and when the residue extension is separable $`P` is
totally ramified over $`T`, so a uniformizer generates $`\mathcal{O}_P` over
$`\mathcal{O}_{P \cap T}`. The generic monogenic criterion then reads the ramification groups off a
single uniformizer.

## Main results

* {forward}`TauCeti.Place.algebra_adjoin_restrict_inertiaField_eq_top_of_ord_eq_one`: a uniformizer
  at $`P` generates $`\mathcal{O}_P` over the valuation ring below it in the inertia field.
* {forward}`TauCeti.Place.mem_ramificationGroup_iff_sub_mem_filtration`: an element of the inertia
  group lies in $`G_i` exactly when it moves a uniformizer by something of order at least $`i + 1`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, second edition, Proposition 3.8.5 and
  Theorem 3.8.7.
* J.-P. Serre, _Local Fields_, Chapter IV, Section 1.
-/

public section

namespace TauCeti

namespace Place

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']

section InertiaField

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

variable (F) [FiniteDimensional F F'] [IsGalois F F'] (P : Place k F')

omit [IsGalois F F'] in
/-- The inertia group of {lean}`P` fixes the inertia field pointwise, so its action on
$`\mathcal{O}_P` is by algebra automorphisms over the valuation ring below {lean}`P` in the inertia
field. -/
instance instSMulCommClassInertiaSubgroupIntegers :
    SMulCommClass (P.integers.inertiaSubgroup F) (P.restrict k (inertiaField F P)).integers
      P.integers where
  smul_comm g a b := Subtype.ext <| by
    rw [Algebra.smul_def, Algebra.smul_def, Subgroup.smul_def, Subgroup.smul_def,
      ValuationSubring.coe_decompositionSubgroup_smul, Submonoid.coe_mul, Submonoid.coe_mul,
      map_mul, coe_algebraMap_integers, IntermediateField.algebraMap_apply,
      (mem_inertiaField_iff F P _).mp (a : inertiaField F P).property g g.property,
      ValuationSubring.coe_decompositionSubgroup_smul]

variable [Algebra.IsSeparable (P.restrict k F).ResidueField P.ResidueField]

/-- *A uniformizer generates the valuation ring over the inertia field*: when the residue extension
is separable, {lean}`P` is totally ramified over its inertia field $`T`, so any {lean}`t` of order
$`1` at {lean}`P` generates $`\mathcal{O}_P` as an algebra over the valuation ring of $`P \cap T`.
-/
theorem algebra_adjoin_restrict_inertiaField_eq_top_of_ord_eq_one {t : P.integers}
    (ht : P.ord (t : F') = 1) :
    Algebra.adjoin (P.restrict k (inertiaField F P)).integers {t} = ⊤ := by
  set T := inertiaField F P
  -- Over `T`, the valuation ring of `P` is the integral closure of `𝒪_{P ∩ T}` in `F'`.
  have hint {z : F'} : IsIntegral (P.restrict k T).integers z ↔ z ∈ P.integers :=
    isIntegral_iff_mem_integers_of_decompositionSubgroup_eq_top T P
      (decompositionSubgroup_inertiaField_eq_top F P)
  let f : integralClosure (P.restrict k T).integers F' →ₐ[(P.restrict k T).integers] P.integers :=
    { toFun y := ⟨y, hint.mp y.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  have hadj : Algebra.adjoin (P.restrict k T).integers
      {(⟨t, hint.mpr t.property⟩ : integralClosure (P.restrict k T).integers F')} = ⊤ :=
    algebra_adjoin_integralClosure_eq_top_of_isTotallyRamified (k := k) T
      (isTotallyRamified_inertiaField F P) ht
  have hft : f ⟨t, hint.mpr t.property⟩ = t := rfl
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [← hft, ← Set.image_singleton, ← AlgHom.map_adjoin, hadj]
  exact ⟨⟨x, hint.mpr x.property⟩, Algebra.mem_top, rfl⟩

/-- *The ramification groups are read off a uniformizer* (Stichtenoth, Proposition 3.8.5): when the
residue extension is separable, an element $`\sigma` of the inertia group of {lean}`P` lies in the
{lean}`i`-th ramification group exactly when $`\sigma t - t` has order at least $`i + 1` for one
uniformizer {lean}`t` at {lean}`P`. -/
theorem mem_ramificationGroup_iff_sub_mem_filtration {t : F'} (ht : P.ord t = 1)
    {g : P.integers.decompositionSubgroup F} (hg : g ∈ P.integers.inertiaSubgroup F) (i : ℕ) :
    g ∈ ramificationGroup F P i ↔ (g : F' ≃ₐ[F] F') t - t ∈ P.filtration (i + 1) := by
  have htP : t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hadj := algebra_adjoin_restrict_inertiaField_eq_top_of_ord_eq_one F P
    (t := ⟨t, htP⟩) ht
  have hi : ((i : ℤ) + 1).toNat = i + 1 := by omega
  rw [ramificationGroup_def,
    ← Subgroup.mem_subgroupOf (h := (⟨g, hg⟩ : P.integers.inertiaSubgroup F)),
    IsLocalRing.subgroupOf_ramificationGroup,
    IsLocalRing.mem_ramificationGroup_iff_of_adjoin_singleton_eq_top hadj, hi,
    P.mem_maximalIdeal_pow_iff_coe_mem_filtration, AddSubgroupClass.coe_sub, Subgroup.smul_def,
    ValuationSubring.coe_decompositionSubgroup_smul, Nat.cast_add, Nat.cast_one]

end InertiaField

end Place

end TauCeti
