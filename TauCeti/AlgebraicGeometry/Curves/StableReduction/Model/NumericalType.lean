/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.RegularModel
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The numerical type of a proper regular model over a discrete valuation ring

For a proper regular integral {name}`TauCeti.Model` with connected special fibre, all points of
codimension at most two, and finite-dimensional $`H^1` on each component of the special fibre over a
discrete valuation ring $`R`, {forward}`TauCeti.Model.numericalType` packages
{name}`AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType` without choosing a uniformizer; by
{forward}`TauCeti.Model.numericalType_eq_specialFiberNumericalType`, it agrees with the numerical
type computed from any uniformizer of $`R`.

## References

* [The Stacks Project, Section 55.9 (Tag 0C5Y)](https://stacks.math.columbia.edu/tag/0C5Y) and
  [Definition 55.3.1 (Tag 0C6Z)](https://stacks.math.columbia.edu/tag/0C6Z); Q. Liu, *Algebraic
  Geometry and Arithmetic Curves*, Section 9.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open AlgebraicGeometry.Scheme.Modules (eulerCharBelow)

universe u

namespace TauCeti.Model

attribute [local instance] Model.isNoetherian_total

section Connected

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  (M : Model R K C toK) [ConnectedSpace (specialFiber R M.toBase).left]

/-- The preimage of the closed point in {lean}`M.total` is preconnected when the special fibre of
{lean}`M` is connected. -/
theorem isPreconnected_preimage_closedPoint :
    _root_.IsPreconnected (M.toBase ⁻¹' {closedPoint R}) :=
  (preconnectedSpace_specialFiber_iff R M.toBase).mp inferInstance

end Connected

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
  (M : Model R K C toK) [M.IsProper] [IsIntegral M.total]
  [TauCeti.AlgebraicGeometry.IsRegular M.total] [ConnectedSpace (specialFiber R M.toBase).left]
  (hX : ∀ x : M.total, coheight x ≤ 2)
  (hC : M.toBase.HasFiniteDimensionalSpecialFiberComponentTrivialCohomologyOne)

/-- *The numerical type of a proper regular model* over a discrete valuation ring ([Stacks, Section
55.9 (Tag 0C5Y)](https://stacks.math.columbia.edu/tag/0C5Y)), independent of a uniformizer
({forward}`TauCeti.Model.numericalType_eq_specialFiberNumericalType`). The body is exposed so
{name (full := TauCeti.NumericalType.Component)}`Component` is definitionally the finite subtype of
codimension-one points of {lean}`M.total` lying in the special fibre. -/
@[expose]
def numericalType : NumericalType.{u} :=
  M.toBase.specialFiberNumericalType hX
    (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint

/-- For any uniformizer {lean}`π` of {lean}`R`, {lean}`M.numericalType` equals
{name (full := AlgebraicGeometry.Scheme.Hom.specialFiberNumericalType)}`specialFiberNumericalType`.
-/
theorem numericalType_eq_specialFiberNumericalType {π : R} (hπ : maximalIdeal R = Ideal.span {π}) :
    M.numericalType hX hC = M.toBase.specialFiberNumericalType hX
      (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) hC hπ
      M.isPreconnected_preimage_closedPoint :=
  M.toBase.specialFiberNumericalType_congr hX
    (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint hπ

/-- The component type of {lean}`M.numericalType` is the finite subtype of codimension-one points of
{lean}`M.total` lying in the special fibre. -/
theorem numericalType_Component :
    (M.numericalType hX hC).Component =
      ↥(M.toBase.finite_setOf_base_eq_closedPoint (IsDiscreteValuationRing.not_a_field R)
        (M.toBase.base_genericPoint_ne_closedPoint
          (IsDiscreteValuationRing.not_a_field R))).toFinset := (rfl)

/-- Every component of {lean}`M.numericalType` lies over {lean}`closedPoint R`. -/
theorem base_eq_closedPoint_of_numericalType (i : (M.numericalType hX hC).Component) :
    M.toBase (i.val : M.total) = closedPoint R := (Set.Finite.mem_toFinset _).mp i.property

/-- For any generator {lean}`π` of {lean}`maximalIdeal R`,
{lean}`((M.numericalType hX hC).multiplicity i : ℕ)` is
{lean}`M.toBase.specialFiberMultiplicity π i.val`. -/
theorem numericalType_multiplicity {π : R} (hπ : maximalIdeal R = Ideal.span {π})
    (i : (M.numericalType hX hC).Component) :
    ((M.numericalType hX hC).multiplicity i : ℕ) = M.toBase.specialFiberMultiplicity π i.val :=
  M.toBase.specialFiberMultiplicity_congr
    (TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose.symm.trans hπ)
    i.val

/-- The weight of the {lean}`i`-th component in {lean}`M.numericalType`, in $`\mathbb{N}`. -/
@[simp]
theorem numericalType_weight (i : (M.numericalType hX hC).Component) :
    ((M.numericalType hX hC).weight i : ℕ) =
      M.toBase.specialFiberWeight (M.base_eq_closedPoint_of_numericalType hX hC i) := (rfl)

/-- The intersection matrix of {lean}`M.numericalType` is
{lean}`M.toBase.specialFiberIntersectionMatrix`. -/
@[simp]
theorem numericalType_intersection :
    (M.numericalType hX hC).intersection = M.toBase.specialFiberIntersectionMatrix
      (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) := (rfl)

/-- The $`(i, j)`-entry of the intersection matrix of {lean}`M.numericalType`. -/
theorem numericalType_intersection_apply (i j : (M.numericalType hX hC).Component) :
    (M.numericalType hX hC).intersection i j =
      letI := subschemeOverResidueField
        (M.toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
          (M.base_eq_closedPoint_of_numericalType hX hC i))
      LineBundleClass.intersectionNumber (ResidueField R)
        (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subschemeι
        (LineBundleClass.mk
          (Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton
            j.val.property).toInvertibleSheaf)⁻¹ :=
  M.toBase.specialFiberIntersectionMatrix_apply _ i j

/-- The genus of the {lean}`i`-th component in {lean}`M.numericalType` is
$`\dim_{\kappa_i} H^1(C_i, \mathcal{O}_{C_i})`. -/
@[simp]
theorem numericalType_genus (i : (M.numericalType hX hC).Component) :
    (M.numericalType hX hC).genus i = Module.finrank
      Γ((vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme, ⊤)
      (Cohomology (InvertibleSheaf.trivial
        (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme).obj 1) :=
  (rfl)

/-- On every component $`C_i` of {lean}`M`, $`w_i \cdot g_i = \dim_k H^1(C_i, \mathcal{O}_{C_i})`.
-/
theorem weight_mul_genus_numericalType (i : (M.numericalType hX hC).Component) :
    letI := subschemeOverResidueField
      (M.toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        (M.base_eq_closedPoint_of_numericalType hX hC i))
    ((M.numericalType hX hC).weight i : ℕ) * (M.numericalType hX hC).genus i =
      Module.finrank (ResidueField R) (Cohomology (InvertibleSheaf.trivial
        (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme).obj 1) :=
  M.toBase.specialFiberWeight_mul_finrank_cohomology_one
    (M.base_eq_closedPoint_of_numericalType hX hC i)

/-- The special fibre of {lean}`M` is reduced iff every component has multiplicity $`1` in
{lean}`M.numericalType`. -/
theorem isReduced_specialFiber_iff_multiplicity_eq_one :
    IsReduced (specialFiber R M.toBase).left ↔ ∀ i, (M.numericalType hX hC).multiplicity i = 1 :=
  M.toBase.isReduced_specialFiber_iff_multiplicity_eq_one hX
    (M.toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field R)) hC
    TauCeti.IsDiscreteValuationRing.maximalIdeal_eq_span_exists_irreducible_choose
    M.isPreconnected_preimage_closedPoint

/-- A codimension-one point of {lean}`M.total` arises as a component of {lean}`M.numericalType` if
and only if it maps to {lean}`closedPoint R`. -/
theorem exists_numericalType_component_iff (x : CodimensionOnePoint M.total) :
    (∃ i : (M.numericalType hX hC).Component, i.val = x) ↔ M.toBase x = closedPoint R :=
  M.toBase.exists_specialFiberNumericalType_component_iff hX _ hC _
    M.isPreconnected_preimage_closedPoint x

/-- Two components of {lean}`M.numericalType` are adjacent iff they are distinct and their closures
in {lean}`M.total` meet. -/
theorem numericalType_adj_iff (i j : (M.numericalType hX hC).Component) :
    (M.numericalType hX hC).Adj i j ↔
      i ≠ j ∧ (closure {(i.val : M.total)} ∩ closure {(j.val : M.total)}).Nonempty :=
  M.toBase.specialFiberNumericalType_adj_iff hX _ hC _
    M.isPreconnected_preimage_closedPoint i j

/-- For each component $`C_i` of {lean}`M.numericalType`,
$`w_i (g_i - 1) = -\chi_k(\mathcal{O}_{C_i})`. -/
theorem numericalType_weight_mul_genus_sub_one (i : (M.numericalType hX hC).Component) :
    letI := subschemeOverResidueField <|
      M.toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        (M.base_eq_closedPoint_of_numericalType hX hC i)
    ((M.numericalType hX hC).weight i : ℤ) *
        (((M.numericalType hX hC).genus i : ℤ) - 1) =
      -eulerCharBelow (ResidueField R)
        (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme
        (InvertibleSheaf.trivial
          (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme).obj 2 :=
  M.toBase.specialFiberNumericalType_weight_mul_genus_sub_one hX _ hC _
    M.isPreconnected_preimage_closedPoint i

/-- Weighted sum of $`m_i w_i (g_i - 1)` across {lean}`M.numericalType`, equal to
$`-\sum_i m_i \chi_k(\mathcal{O}_{C_i})`. -/
theorem sum_numericalType_multiplicity_mul_weight_mul_genus_sub_one :
    ∑ i : (M.numericalType hX hC).Component,
        ((M.numericalType hX hC).multiplicity i : ℤ) *
          ((M.numericalType hX hC).weight i : ℤ) *
          (((M.numericalType hX hC).genus i : ℤ) - 1) =
      -∑ i : (M.numericalType hX hC).Component,
        ((M.numericalType hX hC).multiplicity i : ℤ) *
          (letI := subschemeOverResidueField <|
            M.toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
              (M.base_eq_closedPoint_of_numericalType hX hC i)
          eulerCharBelow (ResidueField R)
            (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme
            (InvertibleSheaf.trivial
              (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme).obj 2) :=
  M.toBase.sum_specialFiberNumericalType_multiplicity_mul_weight_mul_genus_sub_one hX _ hC _
    M.isPreconnected_preimage_closedPoint

/-- The signed genus of {lean}`M.numericalType` in terms of $`\chi_k(\mathcal{O}_{C_i})` and
self-intersections. -/
theorem numericalType_arithmeticGenus_eulerCharBelow_selfIntersection :
    (M.numericalType hX hC).arithmeticGenus =
      1 - (∑ i : (M.numericalType hX hC).Component,
          ((M.numericalType hX hC).multiplicity i : ℤ) *
            (letI := subschemeOverResidueField <|
              M.toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
                (M.base_eq_closedPoint_of_numericalType hX hC i)
            eulerCharBelow (ResidueField R)
              (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme
              (InvertibleSheaf.trivial (vanishingIdeal
                ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme).obj 2)) -
        (∑ i : (M.numericalType hX hC).Component,
          ((M.numericalType hX hC).multiplicity i : ℤ) *
            (M.numericalType hX hC).intersection i i) / 2 :=
  M.toBase.specialFiberNumericalType_arithmeticGenus_eulerCharBelow_selfIntersection hX _ hC _
    M.isPreconnected_preimage_closedPoint

/-- Division-free form of
{name}`Model.numericalType_arithmeticGenus_eulerCharBelow_selfIntersection`:
$`2 g(T) = 2 - 2 \sum_i m_i \chi_k(\mathcal{O}_{C_i}) - \sum_i m_i (C_i \cdot C_i)`. -/
theorem two_mul_numericalType_arithmeticGenus_eulerCharBelow_selfIntersection :
    2 * (M.numericalType hX hC).arithmeticGenus =
      2 - 2 * (∑ i : (M.numericalType hX hC).Component,
          ((M.numericalType hX hC).multiplicity i : ℤ) *
            (letI := subschemeOverResidueField <|
              M.toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
                (M.base_eq_closedPoint_of_numericalType hX hC i)
            eulerCharBelow (ResidueField R)
              (vanishingIdeal ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme
              (InvertibleSheaf.trivial (vanishingIdeal
                ⟨closure {(i.val : M.total)}, isClosed_closure⟩).subscheme).obj 2)) -
        ∑ i : (M.numericalType hX hC).Component,
          ((M.numericalType hX hC).multiplicity i : ℤ) *
            (M.numericalType hX hC).intersection i i :=
  M.toBase.two_mul_specialFiberNumericalType_arithmeticGenus_eulerCharBelow_selfIntersection hX _ hC
    _ M.isPreconnected_preimage_closedPoint

end TauCeti.Model

end
