/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.RestrictedLocalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Place
public import TauCeti.Topology.Algebra.RestrictedProduct.Pairing
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# The global duality pairing for an isogeny and its dual

Let $`\varphi : E_1 \to E_2` be an isogeny of elliptic curves over a number field $`K`, of degree
$`n`, with dual $`\hat{\varphi}`. At every place $`v` of $`K`, finite or infinite, the local Tate
pairing

$`H^1(K_v, E_1[\varphi]) \times H^1(K_v, E_2[\hat{\varphi}]) \to \mathbb{Z}/n`

({name}`TauCeti.Isogeny.placeTateKerWeilPairing`, in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Place`) is perfect,
and the local Kummer condition $`H^1_{\varphi}(K_v)` is the exact annihilator of
$`H^1_{\hat{\varphi}}(K_v)`. Write

$`P^1(E_1[\varphi]) = \Pi^r_v [H^1(K_v, E_1[\varphi]), H^1_{\varphi}(K_v)]`,
$`P^1(E_2[\hat{\varphi}]) = \Pi^r_v [H^1(K_v, E_2[\hat{\varphi}]), H^1_{\hat{\varphi}}(K_v)]`

for the restricted products over all places, the targets of the localisation maps of global
cohomology ({name}`TauCeti.Isogeny.restrictedKerLocalization` and
{name}`TauCeti.Isogeny.restrictedDualKerLocalization`). Summing the local pairings over all places
gives the global pairing of Poitou–Tate duality

$`P^1(E_1[\varphi]) \times P^1(E_2[\hat{\varphi}]) \to \mathbb{Z}/n`

({forward}`TauCeti.Isogeny.restrictedTateKerWeilPairing`), and this file proves:

* it is nondegenerate on both sides: an element pairing to zero with every element of the other
  restricted product is zero;
* the everywhere-integral subgroup $`\prod_v H^1_{\varphi}(K_v)`, whose preimage under localisation
  is the $`\varphi`-Selmer group
  ({name}`TauCeti.Isogeny.selmerGroup_eq_comap_restrictedKerLocalization`), is the exact annihilator
  of $`\prod_v H^1_{\hat{\varphi}}(K_v)`;
* *global reciprocity*: the localisations of global classes of $`H^1(K, E_1[\varphi])` and
  $`H^1(K, E_2[\hat{\varphi}])` pair to zero. This is the product formula for the local invariants
  of their Weil cup product ({name}`TauCeti.Isogeny.sum_placeTateKerWeilPairing_eq_zero` for a
  finite set of places).

With the restricted-product topology of the discrete local groups, the pairing also represents
continuous characters and identifies double annihilators:

* every continuous homomorphism from one restricted product to $`\mathbb{Z}/n` is pairing with a
  unique element of the other, and pairing with a fixed element is continuous;
* consequently a closed subgroup of either restricted product is the annihilator of its
  annihilator.

Poitou–Tate duality for $`E_1[\varphi]` adds that the localisation of $`H^1(K, E_1[\varphi])` is the
exact annihilator of the localisation of $`H^1(K, E_2[\hat{\varphi}])` under this pairing.
Reciprocity is the inclusion of the former in the latter's annihilator. Since both localisation
images are closed ({name}`TauCeti.Isogeny.isClosed_range_restrictedKerLocalization`), the
double-annihilator theorem shows that this statement is equivalent to its mirror image, in which the
roles of $`E_1[\varphi]` and $`E_2[\hat{\varphi}]` are exchanged. The reverse inclusion itself, the
remaining input of Poitou–Tate duality, is not proved here.

## Main definitions

All in the namespace {name}`TauCeti.Isogeny`:

* {forward (full := TauCeti.Isogeny.restrictedTateKerWeilPairing)}`restrictedTateKerWeilPairing`:
  the sum of the local pairings over all places.

## Main results

All in the namespace {name}`TauCeti.Isogeny`:

* {forward (full := TauCeti.Isogeny.restrictedTateKerWeilPairing_injective)}`restrictedTateKerWeilPairing_injective`,
  {forward (full := TauCeti.Isogeny.restrictedTateKerWeilPairing_flip_injective)}`restrictedTateKerWeilPairing_flip_injective`:
  nondegeneracy.
* {forward (full := TauCeti.Isogeny.integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype)}`integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype`:
  the product of the local conditions of $`\varphi` is the exact annihilator of the product of those
  of $`\hat{\varphi}`.
* {forward (full := TauCeti.Isogeny.restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero)}`restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero`:
  global reciprocity.
* {forward (full := TauCeti.Isogeny.exists_restrictedTateKerWeilPairing_eq_of_continuous)}`exists_restrictedTateKerWeilPairing_eq_of_continuous`,
  {forward (full := TauCeti.Isogeny.exists_restrictedTateKerWeilPairing_flip_eq_of_continuous)}`exists_restrictedTateKerWeilPairing_flip_eq_of_continuous`:
  every continuous homomorphism from one restricted product to $`\mathbb{Z}/\deg \varphi` is pairing
  with an element of the other.
* {forward (full := TauCeti.Isogeny.mem_of_forall_restrictedTateKerWeilPairing_eq_zero)}`mem_of_forall_restrictedTateKerWeilPairing_eq_zero`,
  {forward (full := TauCeti.Isogeny.mem_of_forall_restrictedTateKerWeilPairing_flip_eq_zero)}`mem_of_forall_restrictedTateKerWeilPairing_flip_eq_zero`:
  closed subgroups are their own double annihilators.
* {forward (full := TauCeti.Isogeny.range_restrictedKerLocalization_eq_ker_compl₂_iff)}`range_restrictedKerLocalization_eq_ker_compl₂_iff`:
  the two sides of Poitou–Tate exactness for $`E_1[\varphi]` are equivalent.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, §4, Theorem 4.10 and its proof.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology Hom
open IsDedekindDomain _root_.NumberField
open scoped RestrictedProduct

variable {K : Type} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)

/-! ### The global pairing -/

/-- *The global duality pairing.* The sum over all places $`v` of {lean}`K` of the local Tate
pairings $`H^1(K_v, E_1[\varphi]) \times H^1(K_v, E_2[\hat{\varphi}]) \to \mathbb{Z}/\deg \varphi`
({name}`placeTateKerWeilPairing`), as a pairing of the restricted products of the local cohomology
groups relative to the local Kummer conditions of {lean}`φ` and of $`\hat{\varphi}`. The sum is
finite since the local conditions are orthogonal. -/
def restrictedTateKerWeilPairing :
    (Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
          ((φ.baseChange v.Completion).localKummerCondition : Set _)]) →+
      (Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion)
            (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
          ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)]) →+
        ZMod φ.degree :=
  AddMonoidHom.restrictedProductPairing φ.placeTateKerWeilPairing
    (Filter.Eventually.of_forall fun v _ ha _ hb ↦
      φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v ha hb)

/-- The global pairing is the sum over all places of the local pairings. -/
theorem restrictedTateKerWeilPairing_apply
    (x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set _)])
    (y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)]) :
    φ.restrictedTateKerWeilPairing x y = ∑ᶠ v, φ.placeTateKerWeilPairing v (x v) (y v) := by
  rw [restrictedTateKerWeilPairing, AddMonoidHom.restrictedProductPairing_apply]

/-- The global pairing is nondegenerate on the left. -/
theorem restrictedTateKerWeilPairing_injective :
    Function.Injective φ.restrictedTateKerWeilPairing := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_injective _ _ fun v ↦
    (φ.placeTateKerWeilPairing_bijective v).1

/-- The global pairing is nondegenerate on the right. -/
theorem restrictedTateKerWeilPairing_flip_injective :
    Function.Injective φ.restrictedTateKerWeilPairing.flip := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_flip_injective _ _
    φ.placeTateKerWeilPairing_flip_injective

/-- *The product of the local conditions is an exact annihilator.* Under the global pairing, the
elements of $`P^1(E_1[\varphi])` lying in the local condition of {lean}`φ` at every place form the
exact annihilator of the elements of $`P^1(E_2[\hat{\varphi}])` lying in the local condition of
$`\hat{\varphi}` at every place. -/
theorem integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype :
    integralAddSubgroup (fun v : GlobalNumberFields.Place K ↦
        (φ.baseChange v.Completion).localKummerCondition) =
      (φ.restrictedTateKerWeilPairing.compl₂ (integralAddSubgroup
        fun v : GlobalNumberFields.Place K ↦
          (φ.baseChange v.Completion).dual.localKummerCondition).subtype).ker := by
  rw [restrictedTateKerWeilPairing, ← integralAddSubgroupOf_self, ← integralAddSubgroupOf_self]
  exact AddMonoidHom.integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype _ _
    φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype

/-! ### Continuous characters and double annihilators -/

/-- The global pairing with the two restricted products exchanged is the restricted pairing of
the flipped local pairings. -/
private theorem restrictedTateKerWeilPairing_flip_eq :
    φ.restrictedTateKerWeilPairing.flip =
      AddMonoidHom.restrictedProductPairing (fun v ↦ (φ.placeTateKerWeilPairing v).flip)
        (Filter.Eventually.of_forall fun v _ hb _ ha ↦
          φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v ha hb) := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_flip _ _ _

/-- Pairing with a fixed element of $`P^1(E_1[\varphi])` is a continuous homomorphism on
$`P^1(E_2[\hat{\varphi}])`. -/
theorem continuous_restrictedTateKerWeilPairing_apply
    (x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))]) :
    Continuous (φ.restrictedTateKerWeilPairing x) := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.continuous_restrictedProductPairing_apply _ _
    (fun _ _ ↦ continuous_of_discreteTopology) x

/-- Pairing with a fixed element of $`P^1(E_2[\hat{\varphi}])` is a continuous homomorphism on
$`P^1(E_1[\varphi])`. -/
theorem continuous_restrictedTateKerWeilPairing_flip_apply
    (y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))]) :
    Continuous (φ.restrictedTateKerWeilPairing.flip y) := by
  rw [restrictedTateKerWeilPairing_flip_eq]
  exact AddMonoidHom.continuous_restrictedProductPairing_apply _ _
    (fun _ _ ↦ continuous_of_discreteTopology) y

/-- *Continuous characters of $`P^1(E_2[\hat{\varphi}])` come from $`P^1(E_1[\varphi])`.* Every
continuous homomorphism $`P^1(E_2[\hat{\varphi}]) \to \mathbb{Z}/\deg \varphi` is pairing with an
element of $`P^1(E_1[\varphi])` under the global pairing; that element is unique by
{name}`restrictedTateKerWeilPairing_injective`. -/
theorem exists_restrictedTateKerWeilPairing_eq_of_continuous
    (χ : (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))]) →+ ZMod φ.degree)
    (hχ : Continuous χ) :
    ∃ x, φ.restrictedTateKerWeilPairing x = χ := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.exists_restrictedProductPairing_eq_of_continuous _ _
    (fun v ↦ (φ.placeTateKerWeilPairing_bijective v).2)
    (.of_forall fun v ↦
      (φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype v).ge) χ hχ

/-- *Continuous characters of $`P^1(E_1[\varphi])` come from $`P^1(E_2[\hat{\varphi}])`.* Every
continuous homomorphism $`P^1(E_1[\varphi]) \to \mathbb{Z}/\deg \varphi` is pairing with an element
of $`P^1(E_2[\hat{\varphi}])` under the global pairing; that element is unique by
{name}`restrictedTateKerWeilPairing_flip_injective`. -/
theorem exists_restrictedTateKerWeilPairing_flip_eq_of_continuous
    (χ : (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))]) →+ ZMod φ.degree)
    (hχ : Continuous χ) :
    ∃ y, φ.restrictedTateKerWeilPairing.flip y = χ := by
  rw [restrictedTateKerWeilPairing_flip_eq]
  exact AddMonoidHom.exists_restrictedProductPairing_eq_of_continuous _ _
    φ.placeTateKerWeilPairing_flip_surjective
    (.of_forall fun v ↦
      (φ.dual_localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_flip_subtype v).ge) χ hχ

/-! ### Double annihilators -/

/-- *Double annihilators in $`P^1(E_1[\varphi])`.* Let {lean}`H` be a closed subgroup of
$`P^1(E_1[\varphi])`. An element of $`P^1(E_1[\varphi])` pairing to zero with every element of
$`P^1(E_2[\hat{\varphi}])` orthogonal to {lean}`H` lies in {lean}`H`: the subgroup {lean}`H` is the
annihilator of its annihilator. -/
theorem mem_of_forall_restrictedTateKerWeilPairing_eq_zero
    {H : AddSubgroup (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))])}
    (hH : IsClosed (SetLike.coe H))
    {x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff))]}
    (hx : ∀ y, (∀ a ∈ H, φ.restrictedTateKerWeilPairing a y = 0) →
      φ.restrictedTateKerWeilPairing x y = 0) :
    x ∈ H := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  rw [restrictedTateKerWeilPairing] at hx
  refine AddMonoidHom.mem_of_forall_restrictedProductPairing_eq_zero φ.placeTateKerWeilPairing _
    (fun v ↦ ?_) φ.placeTateKerWeilPairing_flip_surjective
    (.of_forall fun v ↦
      (φ.dual_localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_flip_subtype v).ge) hH hx
  exact φ.degree_nsmul_H1_kerCoeff_baseChange_eq_zero

/-- *Double annihilators in $`P^1(E_2[\hat{\varphi}])`.* Let {lean}`H` be a closed subgroup of
$`P^1(E_2[\hat{\varphi}])`. An element of $`P^1(E_2[\hat{\varphi}])` pairing to zero with every
element of $`P^1(E_1[\varphi])` orthogonal to {lean}`H` lies in {lean}`H`: the subgroup {lean}`H` is
the annihilator of its annihilator. -/
theorem mem_of_forall_restrictedTateKerWeilPairing_flip_eq_zero
    {H : AddSubgroup (Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))])}
    (hH : IsClosed (SetLike.coe H))
    {y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set (H1 (AbsoluteGaloisGroup
          v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff))]}
    (hy : ∀ x, (∀ b ∈ H, φ.restrictedTateKerWeilPairing.flip b x = 0) →
      φ.restrictedTateKerWeilPairing.flip y x = 0) :
    y ∈ H := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  rw [restrictedTateKerWeilPairing_flip_eq] at hy
  refine AddMonoidHom.mem_of_forall_restrictedProductPairing_eq_zero
    (fun v ↦ (φ.placeTateKerWeilPairing v).flip) _ (fun v ↦ ?_)
    (fun v ↦ (φ.placeTateKerWeilPairing_bijective v).2)
    (.of_forall fun v ↦
      (φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype v).ge) hH hy
  exact φ.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero

variable (τ : ∀ v : GlobalNumberFields.Place K,
  SeparableClosure K →ₐ[K] SeparableClosure v.Completion)

/-- *Global reciprocity.* For global classes $`c \in H^1(K, E_1[\varphi])` and
$`d \in H^1(K, E_2[\hat{\varphi}])`, the local pairings of their restrictions sum to zero over all
places of {lean}`K`: the localisations of $`H^1(K, E_1[\varphi])` and $`H^1(K, E_2[\hat{\varphi}])`
are orthogonal under the global pairing. -/
theorem restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    φ.restrictedTateKerWeilPairing (φ.restrictedKerLocalization τ c)
      (φ.restrictedDualKerLocalization τ d) = 0 := by
  -- the finitely many places where `c` or `d` fails its local condition
  have hfin := Filter.eventually_cofinite.mp
    ((φ.eventually_kerRes_mem_localKummerCondition τ c).and
      (φ.eventually_dualKerRes_mem_localKummerCondition τ d))
  let S := hfin.toFinset
  have hS (v : GlobalNumberFields.Place K) (hv : v ∉ S) :
      φ.kerRes (τ v) c ∈ (φ.baseChange v.Completion).localKummerCondition ∧
        φ.dualKerRes (τ v) d ∈ (φ.baseChange v.Completion).dual.localKummerCondition := by
    simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hv
  rw [restrictedTateKerWeilPairing_apply, finsum_eq_sum_of_support_subset (s := S) _ fun v hv ↦
    by_contra fun hvS ↦ hv ?_]
  · simpa only [restrictedKerLocalization_apply, restrictedDualKerLocalization_apply] using
      φ.sum_placeTateKerWeilPairing_eq_zero τ S (fun v hv ↦ (hS v hv).1) fun v hv ↦ (hS v hv).2
  · simpa only [restrictedKerLocalization_apply, restrictedDualKerLocalization_apply] using
      φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v (hS v hvS).1 (hS v hvS).2

/-! ### Poitou–Tate exactness on either side -/

/-- *The two halves of Poitou–Tate exactness for $`E_1[\varphi]` are equivalent.* The localisation
image of $`H^1(K, E_1[\varphi])` is the exact annihilator of the localisation image of
$`H^1(K, E_2[\hat{\varphi}])` under the global pairing if and only if the localisation image of
$`H^1(K, E_2[\hat{\varphi}])` is the exact annihilator of that of $`H^1(K, E_1[\varphi])`. -/
theorem range_restrictedKerLocalization_eq_ker_compl₂_iff :
    (φ.restrictedKerLocalization τ).range =
        (φ.restrictedTateKerWeilPairing.compl₂ (φ.restrictedDualKerLocalization τ)).ker ↔
      (φ.restrictedDualKerLocalization τ).range =
        (φ.restrictedTateKerWeilPairing.flip.compl₂ (φ.restrictedKerLocalization τ)).ker := by
  have hrec (c d) :=
    restrictedTateKerWeilPairing_restrictedKerLocalization_restrictedDualKerLocalization_eq_zero
      φ τ c d
  constructor
  · intro h
    refine le_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨d, rfl⟩
      ext c
      exact hrec c d
    · refine φ.mem_of_forall_restrictedTateKerWeilPairing_flip_eq_zero
        (by rw [AddMonoidHom.coe_range]; exact φ.isClosed_range_restrictedDualKerLocalization τ)
        fun x hx ↦ ?_
      have hxmem : x ∈ (φ.restrictedKerLocalization τ).range := by
        rw [h]
        ext d
        exact hx _ ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := hxmem
      exact DFunLike.congr_fun hy c
  · intro h
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨c, rfl⟩
      ext d
      exact hrec c d
    · refine φ.mem_of_forall_restrictedTateKerWeilPairing_eq_zero
        (by rw [AddMonoidHom.coe_range]; exact φ.isClosed_range_restrictedKerLocalization τ)
        fun y hy ↦ ?_
      have hymem : y ∈ (φ.restrictedDualKerLocalization τ).range := by
        rw [h]
        ext c
        exact hy _ ⟨c, rfl⟩
      obtain ⟨d, rfl⟩ := hymem
      exact DFunLike.congr_fun hx d

end TauCeti.Isogeny
