/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Picard.SpecialFiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformizer-free vertical Cartier kernel theorems for regular models over a DVR

This file provides uniformizer-free {name}`TauCeti.Model` counterparts of the vertical Cartier and
numerical Picard kernel theorems developed for general scheme morphisms in
{module}`TauCeti.AlgebraicGeometry.Curves.StableReduction.Picard.SpecialFiber`, building on
{name}`TauCeti.Model.totalPicSpecialization` from
{module}`TauCeti.AlgebraicGeometry.Curves.StableReduction.Picard.Specialization` and
{name}`AlgebraicGeometry.Scheme.Hom.verticalLineBundleLinear` from
{module}`TauCeti.AlgebraicGeometry.SpecialFiber.Vertical`.

For a proper integral regular model $`M` with connected special fibre, all points of codimension at
most two, and finite-dimensional $`H^1(C_i, \mathcal{O}_{C_i})` on each reduced irreducible
component $`C_i` of the special fibre, write $`T` the result of {name}`TauCeti.Model.numericalType`
applied to $`M`, $`hX` and $`hC`.

## Main declarations

* {forward}`TauCeti.Model.map_specialFiberMultidegree_range_verticalLineBundleLinear`,
  {forward}`TauCeti.Model.totalPicSpecialization_comp_verticalLineBundleLinear`,
  {forward}`TauCeti.Model.ker_totalPicSpecialization`, and
  {forward}`TauCeti.Model.totalPicSpecialization_ofMul_eq_zero_iff`: kernel characterization of
  $`\operatorname{totalPicSpecialization}(M)` (the total-space counterpart of
  [Stacks, Lemma 55.13.2 (Tag 0CAC)](https://stacks.math.columbia.edu/tag/0CAC), which states the
  corresponding kernel characterization on the generic fibre), with the numerical Picard quotient
  from [Stacks, Definition 55.4.1 (Tag 0C7H)](https://stacks.math.columbia.edu/tag/0C7H).
* {forward}`TauCeti.Model.multiplicity_mem_ker_verticalLineBundleLinear`,
  {forward}`TauCeti.Model.finrank_ker_verticalLineBundleLinear`,
  {forward}`TauCeti.Model.ker_verticalLineBundleLinear_eq_span_of_gcd_eq_one`,
  {forward}`TauCeti.Model.ker_verticalLineBundleLinear_eq_span_of_multiplicity_eq_one`, and
  {forward}`TauCeti.Model.mem_ker_verticalLineBundleLinear_iff_of_isReduced`: membership, rank, and
  span of the vertical Cartier kernel.

## References

* [The Stacks Project, Definition 55.4.1 (Tag 0C7H)](https://stacks.math.columbia.edu/tag/0C7H),
  [Section 55.9 (Tag 0C5Y)](https://stacks.math.columbia.edu/tag/0C5Y)
  ([Lemma 55.9.5 (Tag 0C63)](https://stacks.math.columbia.edu/tag/0C63)), and
  [Lemma 55.13.2 (Tag 0CAC)](https://stacks.math.columbia.edu/tag/0CAC).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Order Matrix
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal
  isEffectiveCartier_vanishingIdeal_closure_singleton)
open LineBundleClass (intersectionNumber)

universe u

namespace TauCeti.Model

attribute [local instance] Model.isNoetherian_total

section ModelPicard

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  (M : Model R K C toK) [M.IsProper] [IsIntegral M.total]
  [TauCeti.AlgebraicGeometry.IsRegular M.total] [ConnectedSpace (specialFiber R M.toBase).left]
  (hX : ∀ x : M.total, coheight x ≤ 2)
  (hC : M.toBase.HasFiniteDimensionalSpecialFiberComponentTrivialCohomologyOne)

local notation "𝒯ₘ" => M.numericalType hX hC
local notation "mbase" => M.base_eq_closedPoint_of_numericalType hX hC

/-- Vertical combinations of special-fibre components of {lean}`M` map onto
{name (full := TauCeti.NumericalType.principalDivisors)}`principalDivisors`. -/
theorem map_specialFiberMultidegree_range_verticalLineBundleLinear :
    (LinearMap.range (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))).map
        (M.toBase.specialFiberMultidegree hX
          (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))
          hC.specialFiberCohomologyFiniteDimensional_one).toIntLinearMap =
      (𝒯ₘ).principalDivisors :=
  M.toBase.map_specialFiberMultidegree_range_verticalLineBundleLinear hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint

/-- Vertical combinations of special-fibre components of {lean}`M` map to $`0` under
{lean}`M.totalPicSpecialization` in the numerical quotient $`\operatorname{Pic}(\mathcal{T}_m)`. -/
@[simp] theorem totalPicSpecialization_comp_verticalLineBundleLinear :
    (M.totalPicSpecialization hX hC).toIntLinearMap ∘ₗ M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) =
      0 := by
  rw [M.totalPicSpecialization_def hX hC]
  exact M.toBase.totalSpecialFiberPicSpecialization_comp_verticalLineBundleLinear hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint

/-- Pointwise form of {lean}`M.totalPicSpecialization_comp_verticalLineBundleLinear`. -/
@[simp high] lemma totalPicSpecialization_verticalLineBundleLinear (v : (𝒯ₘ).Component → ℤ) :
    M.totalPicSpecialization hX hC (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) v) =
      0 :=
  LinearMap.congr_fun (M.totalPicSpecialization_comp_verticalLineBundleLinear hX hC) v

/-- *Kernel of {lean}`M.totalPicSpecialization`*:
{lean}`LinearMap.ker (M.totalPicSpecialization hX hC).toIntLinearMap = LinearMap.ker (M.toBase.specialFiberMultidegree hX (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) hC.specialFiberCohomologyFiniteDimensional_one).toIntLinearMap ⊔ LinearMap.range (M.toBase.verticalLineBundleLinear (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))`
(cf. {name}`AlgebraicGeometry.Scheme.Hom.ker_totalSpecialFiberPicSpecialization` and [Stacks, Lemma
55.13.2 (Tag 0CAC)](https://stacks.math.columbia.edu/tag/0CAC)). -/
theorem ker_totalPicSpecialization :
    LinearMap.ker (M.totalPicSpecialization hX hC).toIntLinearMap =
      LinearMap.ker (M.toBase.specialFiberMultidegree hX
          (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))
          hC.specialFiberCohomologyFiniteDimensional_one).toIntLinearMap ⊔
        LinearMap.range (M.toBase.verticalLineBundleLinear
          (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))) := by
  rw [M.totalPicSpecialization_def hX hC]
  exact M.toBase.ker_totalSpecialFiberPicSpecialization hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint

/-- *Pointwise kernel characterization of {lean}`M.totalPicSpecialization`*: a class {lean}`a` on
{lean}`M.total` maps to $`0` in $`\operatorname{Pic}(\mathcal{T}_m)` iff some vertical twist has
degree zero on every component $`C_j`. -/
theorem totalPicSpecialization_ofMul_eq_zero_iff (a : LineBundleClass M.total) :
    M.totalPicSpecialization hX hC (Additive.ofMul a) = 0 ↔ ∃ v : (𝒯ₘ).Component → ℤ,
        ∀ j : (𝒯ₘ).Component,
          (letI := subschemeOverResidueField
            (M.toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton (mbase j))
          intersectionNumber (ResidueField R)
            (vanishingIdeal ⟨closure {(j.val : M.total)}, isClosed_closure⟩).subschemeι
            (a * ∏ i : (𝒯ₘ).Component,
              (LineBundleClass.mk (isEffectiveCartier_vanishingIdeal_closure_singleton
                i.val.property).toInvertibleSheaf)⁻¹ ^ v i)) = 0 := by
  rw [M.totalPicSpecialization_def hX hC]
  exact M.toBase.totalSpecialFiberPicSpecialization_ofMul_eq_zero_iff hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint a

/-- The multiplicity vector $`i \mapsto m_i` of {lean}`M` lies in
{lean}`LinearMap.ker (M.toBase.verticalLineBundleLinear (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))`.
-/
theorem multiplicity_mem_ker_verticalLineBundleLinear :
    (fun i : (𝒯ₘ).Component ↦ ((𝒯ₘ).multiplicity i : ℤ)) ∈
      LinearMap.ker (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))) :=
  M.toBase.multiplicity_mem_ker_verticalLineBundleLinear _
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose

/-- Every vertical divisor linearly equivalent to zero on {lean}`M.total` lies in
$`\ker` of {name}`Matrix.vecMulLinear` applied to the intersection matrix of $`T`. -/
theorem ker_verticalLineBundleLinear_le_ker_vecMulLinear_intersection :
    LinearMap.ker (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))) ≤
      LinearMap.ker (𝒯ₘ).intersection.vecMulLinear :=
  M.toBase.ker_verticalLineBundleLinear_le_ker_vecMulLinear_intersection hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint

/-- Any
{lean}`v ∈ LinearMap.ker (M.toBase.verticalLineBundleLinear (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))`
satisfies $`m_j v_i = m_i v_j` for all $`i, j`. -/
theorem multiplicity_mul_eq_of_mem_ker_verticalLineBundleLinear {v : (𝒯ₘ).Component → ℤ}
    (hv : v ∈ LinearMap.ker (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))))
    (i j : (𝒯ₘ).Component) :
    ((𝒯ₘ).multiplicity j : ℤ) * v i = ((𝒯ₘ).multiplicity i : ℤ) * v j :=
  M.toBase.multiplicity_mul_eq_of_mem_ker_verticalLineBundleLinear hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint hv i j

include hX hC in
/-- The kernel of
{name (full := AlgebraicGeometry.Scheme.Hom.verticalLineBundleLinear)}`verticalLineBundleLinear` on
{lean}`M` has $`\mathbb{Z}`-rank $`1`. -/
theorem finrank_ker_verticalLineBundleLinear :
    Module.finrank ℤ (LinearMap.ker (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))) =
      1 :=
  M.toBase.finrank_ker_verticalLineBundleLinear hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint

/-- If the component multiplicities of {lean}`M.numericalType` are coprime ($`\gcd = 1`),
{lean}`LinearMap.ker (M.toBase.verticalLineBundleLinear (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))`
is spanned over $`\mathbb{Z}` by the multiplicity vector $`i \mapsto m_i`. -/
theorem ker_verticalLineBundleLinear_eq_span_of_gcd_eq_one
    (hgcd : Finset.univ.gcd (fun i : (𝒯ₘ).Component ↦ ((𝒯ₘ).multiplicity i : ℕ)) = 1) :
    LinearMap.ker (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))) =
      Submodule.span ℤ {fun i ↦ ((𝒯ₘ).multiplicity i : ℤ)} :=
  M.toBase.ker_verticalLineBundleLinear_eq_span_of_gcd_eq_one hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint hgcd

/-- If some component of {lean}`M.numericalType` has multiplicity $`1`,
{lean}`LinearMap.ker (M.toBase.verticalLineBundleLinear (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))`
is spanned by the multiplicity vector. -/
theorem ker_verticalLineBundleLinear_eq_span_of_multiplicity_eq_one
    {i₀ : (𝒯ₘ).Component} (hi₀ : (𝒯ₘ).multiplicity i₀ = 1) :
    LinearMap.ker (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))) =
      Submodule.span ℤ {fun i ↦ ((𝒯ₘ).multiplicity i : ℤ)} :=
  M.toBase.ker_verticalLineBundleLinear_eq_span_of_multiplicity_eq_one hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint hi₀

/-- When $`M_s` is reduced,
{lean}`LinearMap.ker (M.toBase.verticalLineBundleLinear (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)))`
consists of constant tuples. -/
theorem mem_ker_verticalLineBundleLinear_iff_of_isReduced
    [IsReduced (specialFiber R M.toBase).left] (v : (𝒯ₘ).Component → ℤ) :
    v ∈ LinearMap.ker (M.toBase.verticalLineBundleLinear
        (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R))) ↔
      ∃ c : ℤ, v = fun _ ↦ c :=
  M.toBase.mem_ker_verticalLineBundleLinear_iff_of_isReduced hX _ hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint v

end ModelPicard

end TauCeti.Model

end
