/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Basic
public import TauCeti.Topology.Algebra.Group.CompactOpens
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import Mathlib.Algebra.Group.Pointwise.Set.Card
import TauCeti.GroupTheory.Coset.Card
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar measures with values in a ring

Let $`G` be a topological group and $`A` an additive commutative monoid. An $`A`-valued (left) Haar
measure on $`G` ({forward}`TauCeti.HaarMeasureWithValues` $`A` $`G`) assigns a volume $`\mu K : A`
to each compact open subset $`K` of $`G`, vanishing on $`\emptyset`, additive on disjoint unions and
invariant under left translation. On a locally profinite group these volumes are what integrates
locally constant compactly supported functions and so defines the Hecke algebra over an arbitrary
coefficient ring, including rings such as $`\mathbb{Z}[1/p]` and $`\mathbb{F}_{\mathcal{l}}` that
carry no topology.

When $`G` has a compact open subgroup $`U_0` whose pro-order is invertible in a semiring $`A`
({name}`TauCeti.HasUnitProOrder` $`A` $`U_0`), a compact open set $`K` is a finite disjoint union of
left cosets of a small enough open subgroup $`W \le U_0`, and $`U_0` is a disjoint union of
$`[U_0 : W]` of them. This forces $`\mu K = (\#(K / W) : A) \cdot [U_0 : W]^{-1} \cdot \mu U_0`,
so a Haar measure is determined by its value on $`U_0`, and conversely the formula with
$`\mu U_0 = 1` defines a Haar measure, the normalised measure
{forward}`TauCeti.HaarMeasureWithValues.normalized` $`A` $`U_0`. Every Haar measure is the
normalised one multiplied by its volume of $`U_0`.

## Main definitions

* {forward}`TauCeti.HaarMeasureWithValues` $`A` $`G`: finitely additive, left-invariant $`A`-valued
  functions on the compact open subsets of $`G`.
* {forward}`TauCeti.HaarMeasureWithValues.toCompactOpensAddContent`: the underlying finitely
  additive function on compact open sets ({name}`TauCeti.CompactOpensAddContent` $`A` $`G`). A Haar
  measure is applied to compact open sets through it, so finite additivity and integration come from
  that API.
* {forward}`TauCeti.HaarMeasureWithValues.map`: pushing the values forward along an additive map.
* {forward}`TauCeti.HaarMeasureWithValues.instSMul`: the rescaled Haar measure
  $`c \cdot \mu : K \mapsto c \cdot \mu(K)`.
* {forward}`TauCeti.HaarMeasureWithValues.instModule`: the $`A`-module structure of the Haar
  measures, adding and rescaling volume by volume.
* {forward}`TauCeti.HaarMeasureWithValues.normalized`: the Haar measure normalised by $`\mu U_0 = 1`
  on a compact open subgroup $`U_0` of invertible pro-order.

## Main results

* {forward}`TauCeti.HaarMeasureWithValues.apply_eq_ncard_smul`: if $`K` is a union of left cosets of
  a compact open subgroup $`W`, then $`\mu K` is the number of those cosets times $`\mu W`.
* {forward}`TauCeti.HaarMeasureWithValues.apply_toCompactOpens_eq_relIndex_smul`:
  $`\mu U = [U : W] \cdot \mu W` for compact open subgroups $`W \le U`.
* {forward}`TauCeti.HaarMeasureWithValues.apply_toCompactOpens_eq_inverse_mul`:
  $`\mu W = [U_0 : W]^{-1} \cdot \mu U_0` for an open subgroup $`W \le U_0` when $`U_0` has
  invertible pro-order.
* {forward}`TauCeti.HaarMeasureWithValues.hasUnitProOrder_of_isUnit`: a compact open subgroup whose
  volume is a unit has invertible pro-order. In particular no $`\mathbb{F}_p`-valued Haar measure
  gives volume $`1` to a compact open subgroup having a finite continuous quotient of order
  divisible by $`p`.
* {forward}`TauCeti.HaarMeasureWithValues.apply_eq_normalized_mul`,
  {forward}`TauCeti.HaarMeasureWithValues.ext_of_apply_toCompactOpens_eq`: uniqueness; a Haar
  measure is determined by its value on $`U_0`.
* {forward}`TauCeti.HaarMeasureWithValues.normalized_apply_toCompactOpens`: the normalised volume of
  a compact open subgroup $`U` is $`[U : U \cap U_0] \cdot [U_0 : U \cap U_0]^{-1}`, and
  {forward}`TauCeti.HaarMeasureWithValues.isUnit_normalized_apply_toCompactOpens_iff` says that it
  is a unit exactly when $`U` has invertible pro-order. Hence if some Haar measure gives $`U_0` a
  unit volume, it gives every compact open subgroup of invertible pro-order a unit volume
  ({forward}`TauCeti.HaarMeasureWithValues.isUnit_apply_toCompactOpens_of_hasUnitProOrder`).
* {forward}`TauCeti.HaarMeasureWithValues.map_normalized`: the normalised measure is compatible with
  change of coefficients along a ring homomorphism.
* {forward}`TauCeti.HaarMeasureWithValues.apply_toCompactOpens_ne_zero`: a nonzero Haar measure
  gives every compact open subgroup of invertible pro-order nonzero volume.

## Implementation notes

The volume is a function on {name}`TopologicalSpace.CompactOpens` $`G` rather than Mathlib's
{name (scope := "Mathlib.MeasureTheory.Measure.AddContent")}`MeasureTheory.AddContent` $`A` $`C` for
the set ring $`C` of compact open sets. An
{name (scope := "Mathlib.MeasureTheory.Measure.AddContent")}`MeasureTheory.AddContent` is a function
on all of {forward_lean}`Set G` whose values off $`C` are unconstrained, so two
{name (scope := "Mathlib.MeasureTheory.Measure.AddContent")}`MeasureTheory.AddContent`s with the
same volumes on compact open sets can differ; on {name}`TopologicalSpace.CompactOpens` $`G` a
Haar measure is determined by its volumes
({forward}`TauCeti.HaarMeasureWithValues.ext`). Additivity is asked of compact open sets that are
disjoint as sets.

## References

* X. He, _Cocenters of p-adic groups I_, Forum Math. Pi 6 (2018), §1.2, pp. 6–7, for Haar
  measures with values in $`\mathbb{Z}[1/p]`.
* C. J. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, §3.1, for Haar
  measures on locally profinite groups and the coset decomposition of compact open sets.
-/

public section

open Set TopologicalSpace
open scoped Pointwise

namespace TauCeti

variable (A : Type*) (G : Type*) [Group G] [TopologicalSpace G]

/-- An *{lean}`A`-valued (left) Haar measure* on a topological group {lean}`G`: a function $`\mu`
from the compact open subsets of {lean}`G` to {lean}`A` with $`\mu \emptyset = 0`,
$`\mu (K \cup L) = \mu K + \mu L` for disjoint $`K` and $`L`, and $`\mu (g \cdot K) = \mu K` for
every $`g : G`. No normalisation is imposed; for instance the zero function is a Haar measure. -/
structure HaarMeasureWithValues [AddCommMonoid A] [ContinuousConstSMul G G] extends
    CompactOpensAddContent A G where
  map_smul' (g : G) (K : CompactOpens G) : toFun (g • K) = toFun K

namespace HaarMeasureWithValues

variable {A G}

section AddCommMonoid

variable [ContinuousConstSMul G G] [AddCommMonoid A]

/-- A Haar measure is applied to a compact open set through its underlying finitely additive
function, so the {name}`TauCeti.CompactOpensAddContent` API applies to it. -/
instance : CoeFun (HaarMeasureWithValues A G) fun _ ↦ CompactOpens G → A :=
  ⟨fun μ ↦ μ.toCompactOpensAddContent⟩

variable (μ : HaarMeasureWithValues A G)

/-- Haar measures with values in {lean}`A` are equal when they give every compact open set the same
volume. -/
@[ext]
theorem ext {μ ν : HaarMeasureWithValues A G} (h : ∀ K, μ K = ν K) : μ = ν := by
  cases μ
  cases ν
  congr
  exact CompactOpensAddContent.ext h

@[simp]
theorem apply_smul (g : G) (K : CompactOpens G) : μ (g • K) = μ K :=
  μ.map_smul' g K

instance : Zero (HaarMeasureWithValues A G) :=
  ⟨{ toCompactOpensAddContent := 0
     map_smul' := fun _ _ ↦ rfl }⟩

@[simp]
theorem toCompactOpensAddContent_zero :
    (0 : HaarMeasureWithValues A G).toCompactOpensAddContent = 0 :=
  (rfl)

/-- A Haar measure is determined by its underlying finitely additive function. -/
theorem toCompactOpensAddContent_injective :
    Function.Injective
      (toCompactOpensAddContent : HaarMeasureWithValues A G → CompactOpensAddContent A G) :=
  fun _ _ h ↦ ext fun K ↦ DFunLike.congr_fun h K

instance : Inhabited (HaarMeasureWithValues A G) :=
  ⟨0⟩

/-- The Haar measure $`f \circ \mu` obtained by pushing the volumes of {lean}`μ` forward along an
additive map {lean}`f : A →+ B`, for instance a change of coefficients. -/
def map {B : Type*} [AddCommMonoid B] (f : A →+ B) : HaarMeasureWithValues B G where
  toCompactOpensAddContent := μ.toCompactOpensAddContent.map f
  map_smul' g K := by simp

@[simp]
theorem toCompactOpensAddContent_map {B : Type*} [AddCommMonoid B] (f : A →+ B) :
    (μ.map f).toCompactOpensAddContent = μ.toCompactOpensAddContent.map f :=
  (rfl)

section SMul

variable {R : Type*}

/-- The rescaled Haar measure $`c \cdot \mu : K \mapsto c \cdot \mu(K)`, the pushforward of $`\mu`
along $`a \mapsto c \cdot a`. -/
instance instSMul [DistribSMul R A] : SMul R (HaarMeasureWithValues A G) :=
  ⟨fun c μ ↦ μ.map (DistribSMul.toAddMonoidHom A c)⟩

/-- The rescaled Haar measure has the rescaled underlying finitely additive function. -/
@[simp]
theorem toCompactOpensAddContent_smul [DistribSMul R A] (c : R) :
    (c • μ).toCompactOpensAddContent = c • μ.toCompactOpensAddContent :=
  (rfl)

instance [DistribSMul R A] : SMulZeroClass R (HaarMeasureWithValues A G) where
  smul_zero c := ext fun K ↦ by simp

instance [Monoid R] [DistribMulAction R A] : MulAction R (HaarMeasureWithValues A G) where
  one_smul μ := ext fun K ↦ by simp
  mul_smul a b μ := ext fun K ↦ by simp [mul_smul]

instance [Semiring R] [Module R A] : MulActionWithZero R (HaarMeasureWithValues A G) where
  smul_zero := smul_zero
  zero_smul μ := ext fun K ↦ by simp

end SMul

/-- Pushing {lean}`μ` forward along the identity gives {lean}`μ` back. -/
@[simp]
theorem map_id : μ.map (AddMonoidHom.id A) = μ :=
  ext fun _ ↦ by simp

/-! # The module structure -/

/-- The sum of two Haar measures, $`(\mu + \nu)(K) = \mu(K) + \nu(K)`. -/
instance : Add (HaarMeasureWithValues A G) :=
  ⟨fun μ ν ↦
    { toCompactOpensAddContent := μ.toCompactOpensAddContent + ν.toCompactOpensAddContent
      map_smul' := fun g K ↦ by simp }⟩

@[simp]
theorem toCompactOpensAddContent_add (μ ν : HaarMeasureWithValues A G) :
    (μ + ν).toCompactOpensAddContent = μ.toCompactOpensAddContent + ν.toCompactOpensAddContent :=
  (rfl)

instance : AddCommMonoid (HaarMeasureWithValues A G) :=
  toCompactOpensAddContent_injective.addCommMonoid _ toCompactOpensAddContent_zero
    toCompactOpensAddContent_add fun μ _ ↦ toCompactOpensAddContent_smul μ _

/-- The *module of {lean}`A`-valued Haar measures*: Haar measures are added and rescaled volume by
volume. -/
instance instModule {R : Type*} [Semiring R] [Module R A] :
    Module R (HaarMeasureWithValues A G) :=
  toCompactOpensAddContent_injective.module R
    (⟨⟨toCompactOpensAddContent, toCompactOpensAddContent_zero⟩, toCompactOpensAddContent_add⟩ :
      HaarMeasureWithValues A G →+ CompactOpensAddContent A G)
    fun c μ ↦ toCompactOpensAddContent_smul μ c

end AddCommMonoid

section AddCommGroup

variable [ContinuousConstSMul G G] [AddCommGroup A]

/-- The negative of a Haar measure, $`(-\mu)(K) = -\mu(K)`. -/
instance : Neg (HaarMeasureWithValues A G) :=
  ⟨fun μ ↦
    { toCompactOpensAddContent := -μ.toCompactOpensAddContent
      map_smul' := fun g K ↦ by simp }⟩

@[simp]
theorem toCompactOpensAddContent_neg (μ : HaarMeasureWithValues A G) :
    (-μ).toCompactOpensAddContent = -μ.toCompactOpensAddContent :=
  (rfl)

/-- The difference of two Haar measures, $`(\mu - \nu)(K) = \mu(K) - \nu(K)`. -/
instance : Sub (HaarMeasureWithValues A G) :=
  ⟨fun μ ν ↦
    { toCompactOpensAddContent := μ.toCompactOpensAddContent - ν.toCompactOpensAddContent
      map_smul' := fun g K ↦ by simp }⟩

@[simp]
theorem toCompactOpensAddContent_sub (μ ν : HaarMeasureWithValues A G) :
    (μ - ν).toCompactOpensAddContent = μ.toCompactOpensAddContent - ν.toCompactOpensAddContent :=
  (rfl)

instance : AddCommGroup (HaarMeasureWithValues A G) :=
  toCompactOpensAddContent_injective.addCommGroup _ toCompactOpensAddContent_zero
    toCompactOpensAddContent_add toCompactOpensAddContent_neg toCompactOpensAddContent_sub
    (fun μ _ ↦ toCompactOpensAddContent_smul μ _) fun μ _ ↦ toCompactOpensAddContent_smul μ _

end AddCommGroup

/-! # Compact open sets as unions of cosets -/

section Cosets

variable [IsTopologicalGroup G]

variable [AddCommMonoid A] (μ : HaarMeasureWithValues A G)

/-- *Coset decomposition of volumes.* If a compact open set {lean}`K` is a union of left cosets of a
compact open subgroup {lean}`W`, then its volume is the number of these cosets times the volume of
{lean}`W`. -/
theorem apply_eq_ncard_smul (K : CompactOpens G) (W : OpenSubgroup G) (hW : IsCompact (W : Set G))
    (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) :
    μ K = (((↑) : G → G ⧸ (W : Subgroup G)) '' K).ncard • μ (W.toCompactOpens hW) := by
  classical
  have hT := K.isCompact.finite_image_mk W
  have hK : K = hT.toFinset.sup fun q ↦ q.out • W.toCompactOpens hW := by
    refine CompactOpens.ext (Set.ext fun g ↦ ?_)
    simp only [CompactOpens.coe_finsetSup, Set.Finite.mem_toFinset, Set.mem_iUnion, exists_prop,
      SetLike.mem_coe, W.mem_out_smul_toCompactOpens_iff hW, exists_eq_right']
    exact (Subgroup.mk_mem_image_iff_of_forall_mul_mem
      (W := (W : Subgroup G)) (K := (K : Set G)) hKW).symm
  conv_lhs => rw [hK]
  rw [μ.apply_finsetSup (W.pairwiseDisjoint_out_smul_toCompactOpens hW _),
    Finset.sum_congr rfl fun q _ ↦ μ.apply_smul _ _, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hT]

/-- *Index formula.* For compact open subgroups $`W \le U`, the volume of {lean}`U` is $`[U : W]`
times the volume of {lean}`W`. -/
theorem apply_toCompactOpens_eq_relIndex_smul {U W : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (hW : IsCompact (W : Set G)) (h : W ≤ U) :
    μ (U.toCompactOpens hU) = (W : Subgroup G).relIndex U • μ (W.toCompactOpens hW) := by
  rw [μ.apply_eq_ncard_smul _ W hW (OpenSubgroup.forall_mul_mem_toCompactOpens hU h),
    OpenSubgroup.ncard_image_mk_toCompactOpens hU h]

end Cosets

/-! # Uniqueness and the unit criterion -/

section Semiring

variable [IsTopologicalGroup G] [Semiring A] (μ : HaarMeasureWithValues A G)

/-- A compact open subgroup whose volume is a unit of {lean}`A` has invertible pro-order in
{lean}`A`. In particular no Haar measure with values in $`\mathbb{F}_p` gives volume $`1` to a
compact open subgroup having a finite continuous quotient of order divisible by $`p`. -/
theorem hasUnitProOrder_of_isUnit (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (h : IsUnit (μ (U.toCompactOpens hU))) : HasUnitProOrder A U := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : SeparatelyContinuousMul U :=
    Topology.IsInducing.separatelyContinuousMul (U : Subgroup G).subtype .subtypeVal
  refine hasUnitProOrder_iff_forall_openSubgroup_isUnit_index.2 fun V ↦ ?_
  have hWo : IsOpen (((V : Subgroup U).map (U : Subgroup G).subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact U.isOpen.isOpenMap_subtypeVal _ V.isOpen
  let W : OpenSubgroup G := ⟨(V : Subgroup U).map (U : Subgroup G).subtype, hWo⟩
  have hWU : W ≤ U := by
    rintro _ ⟨v, -, rfl⟩
    exact v.property
  have hWc : IsCompact (W : Set G) := hU.of_isClosed_subset W.isClosed hWU
  have hidx : (W : Subgroup G).relIndex U = (V : Subgroup U).index := by
    rw [← Subgroup.relIndex_top_right, ← Subgroup.relIndex_map_map_of_injective _ _
      (U : Subgroup G).subtype_injective, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [μ.apply_toCompactOpens_eq_relIndex_smul hU hWc hWU, nsmul_eq_mul, hidx] at h
  exact ((Nat.cast_commute _ _).isUnit_mul_iff.1 h).1

variable {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))

/-- The volume of a compact open subgroup $`W \le U_0` is $`[U_0 : W]^{-1}` times the volume of
{lean}`U₀`, when {lean}`U₀` has invertible pro-order. -/
theorem apply_toCompactOpens_eq_inverse_mul (h : HasUnitProOrder A U₀)
    {W : OpenSubgroup G} (hW : W ≤ U₀) :
    μ (W.toCompactOpens (hU₀.of_isClosed_subset W.isClosed hW)) =
      Ring.inverse ((W : Subgroup G).relIndex U₀ : A) * μ (U₀.toCompactOpens hU₀) := by
  have hunit : IsUnit ((W : Subgroup G).relIndex U₀ : A) := by
    simpa [Subgroup.inf_relIndex_right, inf_eq_left.2 hW] using
      h.isUnit_relIndex_openSubgroup hU₀ W
  rw [μ.apply_toCompactOpens_eq_relIndex_smul hU₀ _ hW, nsmul_eq_mul,
    Ring.inverse_mul_cancel_left _ _ hunit]

end Semiring

/-! # The normalised measure -/

section Normalized

variable [IsTopologicalGroup G] [Semiring A] {U₀ : OpenSubgroup G}

/-- The volume of {lean}`K` computed at the level of an open subgroup $`W \le U_0`: the number of
left cosets of {lean}`W` that {lean}`K` meets, times $`[U_0 : W]^{-1}`. -/
private noncomputable def levelVolume (A : Type*) [Semiring A] (U₀ : OpenSubgroup G)
    (K : Set G) (W : Subgroup G) : A :=
  ((((↑) : G → G ⧸ W) '' K).ncard : A) * Ring.inverse (W.relIndex U₀ : A)

/-- The level volume does not depend on the level, among open subgroups $`W \le U_0` of which
{lean}`K` is a union of left cosets. -/
private theorem levelVolume_eq (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)
    {K : Set G} {W W' : OpenSubgroup G} (hW : W ≤ U₀) (hW' : W' ≤ U₀)
    (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) (hKW' : ∀ k ∈ K, ∀ w ∈ W', k * w ∈ K) :
    levelVolume A U₀ K W = levelVolume A U₀ K W' := by
  -- Both sides agree with the level volume at the common refinement `W ⊓ W'`.
  suffices key : ∀ V V' : OpenSubgroup G, V' ≤ V → V ≤ U₀ → (∀ k ∈ K, ∀ w ∈ V, k * w ∈ K) →
      levelVolume A U₀ K V' = levelVolume A U₀ K V by
    rw [← key W (W ⊓ W') inf_le_left hW hKW, key W' (W ⊓ W') inf_le_right hW' hKW']
  intro V V' hV'V hV hKV
  have hunit : IsUnit ((V' : Subgroup G).relIndex V : A) := by
    have hVc : IsCompact (V : Set G) := hU₀.of_isClosed_subset V.isClosed hV
    simpa [Subgroup.inf_relIndex_right, inf_eq_left.2 hV'V] using
      (h.mono_openSubgroup hU₀ hV).isUnit_relIndex_openSubgroup hVc V'
  simp only [levelVolume]
  -- `#(K / V') * [U₀ : V']⁻¹ = (#(K / V) * [V : V']) * ([U₀ : V] * [V : V'])⁻¹`, and the unit
  -- `[V : V']` cancels.
  rw [Subgroup.ncard_image_mk_of_le hKV (W' := V') hV'V,
    ← Subgroup.relIndex_mul_relIndex (V' : Subgroup G) V U₀ hV'V hV,
    Nat.mul_comm ((V' : Subgroup G).relIndex V), Nat.cast_mul, Nat.cast_mul,
    Ring.mul_inverse_rev' (Nat.cast_commute _ _), mul_assoc, Ring.mul_inverse_cancel_left _ _ hunit]

omit [IsTopologicalGroup G] in
/-- Level volumes are invariant under left translation. -/
private theorem levelVolume_smul (g : G) (K : Set G) (W : Subgroup G) :
    levelVolume A U₀ (g • K) W = levelVolume A U₀ K W := by
  have : ((↑) : G → G ⧸ W) '' (g • K) = g • (((↑) : G → G ⧸ W) '' K) :=
    Set.image_smul_comm _ g K fun x ↦ (MulAction.Quotient.smul_mk W g x).symm
  rw [levelVolume, levelVolume, this, Set.ncard_smul_set]

/-- Level volumes are additive on disjoint unions of left cosets of an open subgroup. -/
private theorem levelVolume_union {K L : Set G} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : Disjoint K L) {W : OpenSubgroup G} (hLW : ∀ k ∈ L, ∀ w ∈ W, k * w ∈ L) :
    levelVolume A U₀ (K ∪ L) W = levelVolume A U₀ K W + levelVolume A U₀ L W := by
  have hdisj : Disjoint (((↑) : G → G ⧸ (W : Subgroup G)) '' K)
      (((↑) : G → G ⧸ (W : Subgroup G)) '' L) :=
    Set.disjoint_left.2 fun _ ⟨k, hk, hkq⟩ hqL ↦ Set.disjoint_left.1 hKL hk
      ((Subgroup.mk_mem_image_iff_of_forall_mul_mem hLW).1 (hkq ▸ hqL))
  rw [levelVolume, Set.image_union,
    ncard_union_eq hdisj (hK.finite_image_mk W) (hL.finite_image_mk W), Nat.cast_add, add_mul,
    ← levelVolume, ← levelVolume]

/-- The normalised volume of a compact open set: its level volume at a chosen open subgroup
$`W \le U_0` of which it is a union of left cosets. -/
private noncomputable def volume (A : Type*) [Semiring A] (U₀ : OpenSubgroup G)
    (K : CompactOpens G) : A :=
  levelVolume A U₀ K (K.exists_openSubgroup_le_forall_mul_mem U₀).choose

private theorem volume_eq (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)
    (K : CompactOpens G) {W : OpenSubgroup G} (hW : W ≤ U₀) (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) :
    volume A U₀ K = levelVolume A U₀ K W :=
  have hK := (K.exists_openSubgroup_le_forall_mul_mem U₀).choose_spec
  levelVolume_eq hU₀ h hK.1 hW hK.2 hKW

/-- The *normalised {lean}`A`-valued Haar measure* with volume $`1` on a compact open subgroup
{lean}`U₀` of invertible pro-order in {lean}`A`: the volume of a compact open set $`K` is
$`\#(K / W) \cdot [U_0 : W]^{-1}` for any open subgroup $`W \le U_0` such that $`K` is a union of
left cosets of $`W` ({forward}`TauCeti.HaarMeasureWithValues.normalized_apply`). -/
noncomputable def normalized (A : Type*) [Semiring A] (U₀ : OpenSubgroup G)
    (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀) : HaarMeasureWithValues A G where
  toFun := volume A U₀
  map_bot' := by simp [volume, levelVolume]
  map_sup' K L hKL := by
    -- Compute all three volumes at a common level `W` for `K` and `L`.
    obtain ⟨WK, hWK, hKW⟩ := K.exists_openSubgroup_le_forall_mul_mem U₀
    obtain ⟨WL, -, hLW⟩ := L.exists_openSubgroup_le_forall_mul_mem U₀
    have hKW' : ∀ k ∈ K, ∀ w ∈ WK ⊓ WL, k * w ∈ K := fun k hk w hw ↦ hKW k hk w hw.1
    have hLW' : ∀ k ∈ L, ∀ w ∈ WK ⊓ WL, k * w ∈ L := fun k hk w hw ↦ hLW k hk w hw.2
    have hW : WK ⊓ WL ≤ U₀ := inf_le_left.trans hWK
    rw [volume_eq hU₀ h K hW hKW', volume_eq hU₀ h L hW hLW', volume_eq hU₀ h (K ⊔ L) hW
      fun k hk w hw ↦ hk.elim (fun hk ↦ Or.inl (hKW' k hk w hw)) fun hk ↦ Or.inr (hLW' k hk w hw)]
    exact levelVolume_union K.isCompact L.isCompact hKL hLW'
  map_smul' g K := by
    obtain ⟨W, hW, hKW⟩ := K.exists_openSubgroup_le_forall_mul_mem U₀
    rw [volume_eq hU₀ h K hW hKW, volume_eq hU₀ h (g • K) hW fun k hk w hw ↦ ?_]
    · exact levelVolume_smul g K W
    · rw [CompactOpens.mem_smul_iff_inv_smul_mem, smul_eq_mul] at hk ⊢
      simpa [mul_assoc] using hKW _ hk w hw

variable (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- The normalised volume of a compact open set {lean}`K`, computed at any level $`W \le U_0` of
which {lean}`K` is a union of left cosets: $`\#(K / W) \cdot [U_0 : W]^{-1}`. -/
theorem normalized_apply (K : CompactOpens G) {W : OpenSubgroup G} (hW : W ≤ U₀)
    (hKW : ∀ k ∈ K, ∀ w ∈ W, k * w ∈ K) :
    normalized A U₀ hU₀ h K = ((((↑) : G → G ⧸ (W : Subgroup G)) '' K).ncard : A) *
      Ring.inverse ((W : Subgroup G).relIndex U₀ : A) :=
  volume_eq hU₀ h K hW hKW

/-- The normalised measure gives {lean}`U₀` volume $`1`. -/
@[simp]
theorem normalized_apply_self : normalized A U₀ hU₀ h (U₀.toCompactOpens hU₀) = 1 := by
  rw [normalized_apply hU₀ h _ le_rfl (OpenSubgroup.forall_mul_mem_toCompactOpens hU₀ le_rfl),
    OpenSubgroup.ncard_image_mk_toCompactOpens hU₀ le_rfl, Subgroup.relIndex_self, Nat.cast_one,
    Ring.inverse_one, mul_one]

/-- *Uniqueness of {lean}`A`-valued Haar measures.* Every {lean}`A`-valued Haar measure is the
normalised measure multiplied on the right by its volume of {lean}`U₀`. -/
theorem apply_eq_normalized_mul (μ : HaarMeasureWithValues A G) (K : CompactOpens G) :
    μ K = normalized A U₀ hU₀ h K * μ (U₀.toCompactOpens hU₀) := by
  obtain ⟨W, hW, hKW⟩ := K.exists_openSubgroup_le_forall_mul_mem U₀
  rw [μ.apply_eq_ncard_smul K W (hU₀.of_isClosed_subset W.isClosed hW) hKW,
    μ.apply_toCompactOpens_eq_inverse_mul hU₀ h hW, normalized_apply hU₀ h K hW hKW, nsmul_eq_mul,
    mul_assoc]

include h in
/-- Two {lean}`A`-valued Haar measures that agree on a compact open subgroup {lean}`U₀` of
invertible pro-order in {lean}`A` are equal. -/
theorem ext_of_apply_toCompactOpens_eq {μ ν : HaarMeasureWithValues A G}
    (hμν : μ (U₀.toCompactOpens hU₀) = ν (U₀.toCompactOpens hU₀)) : μ = ν :=
  ext fun K ↦ by rw [μ.apply_eq_normalized_mul hU₀ h, ν.apply_eq_normalized_mul hU₀ h, hμν]

/-- An {lean}`A`-valued Haar measure is the normalised one exactly when it gives {lean}`U₀` volume
$`1`. -/
theorem eq_normalized_iff {μ : HaarMeasureWithValues A G} :
    μ = normalized A U₀ hU₀ h ↔ μ (U₀.toCompactOpens hU₀) = 1 :=
  ⟨fun hμ ↦ hμ ▸ normalized_apply_self hU₀ h,
    fun hμ ↦ ext_of_apply_toCompactOpens_eq hU₀ h (by rw [hμ, normalized_apply_self])⟩

/-- The normalised volume of the left coset $`g \cdot W` of an open subgroup $`W \le U_0` is
$`[U_0 : W]^{-1}`. -/
theorem normalized_apply_smul_toCompactOpens (g : G) {W : OpenSubgroup G} (hW : W ≤ U₀) :
    normalized A U₀ hU₀ h (g • W.toCompactOpens (hU₀.of_isClosed_subset W.isClosed hW)) =
      Ring.inverse ((W : Subgroup G).relIndex U₀ : A) := by
  rw [apply_smul, (normalized A U₀ hU₀ h).apply_toCompactOpens_eq_inverse_mul hU₀ h hW,
    normalized_apply_self, mul_one]

/-- *Volume of a compact open subgroup.* Under the measure normalised on {lean}`U₀`, a compact open
subgroup {lean}`U` has volume $`[U : U \cap U_0] \cdot [U_0 : U \cap U_0]^{-1}`. -/
theorem normalized_apply_toCompactOpens (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    normalized A U₀ hU₀ h (U.toCompactOpens hU) =
      ((U₀ : Subgroup G).relIndex U : A) * Ring.inverse ((U : Subgroup G).relIndex U₀ : A) := by
  rw [normalized_apply hU₀ h _ (W := U ⊓ U₀) inf_le_right
      (OpenSubgroup.forall_mul_mem_toCompactOpens hU inf_le_left),
    OpenSubgroup.ncard_image_mk_toCompactOpens hU inf_le_left]
  simp [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right]

/-- *Unit criterion.* Under the measure normalised on {lean}`U₀`, a compact open subgroup {lean}`U`
has unit volume exactly when it has invertible pro-order in {lean}`A`. -/
theorem isUnit_normalized_apply_toCompactOpens_iff (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    IsUnit (normalized A U₀ hU₀ h (U.toCompactOpens hU)) ↔ HasUnitProOrder A U := by
  refine ⟨(normalized A U₀ hU₀ h).hasUnitProOrder_of_isUnit U hU, fun hUA ↦ ?_⟩
  have hunit₀ : IsUnit ((U : Subgroup G).relIndex U₀ : A) := h.isUnit_relIndex_openSubgroup hU₀ U
  rw [normalized_apply_toCompactOpens]
  exact (hUA.isUnit_relIndex_openSubgroup hU U₀).mul hunit₀.ringInverse

/-- If an {lean}`A`-valued Haar measure gives the compact open subgroup {lean}`U₀` a unit volume,
then every compact open subgroup of invertible pro-order in {lean}`A` has unit volume. -/
theorem isUnit_apply_toCompactOpens_of_hasUnitProOrder (μ : HaarMeasureWithValues A G)
    (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀))) {U : OpenSubgroup G} (hU : IsCompact (U : Set G))
    (hUA : HasUnitProOrder A U) : IsUnit (μ (U.toCompactOpens hU)) := by
  have hU₀A := μ.hasUnitProOrder_of_isUnit U₀ hU₀ h₀
  rw [μ.apply_eq_normalized_mul hU₀ hU₀A]
  exact ((isUnit_normalized_apply_toCompactOpens_iff hU₀ hU₀A U hU).2 hUA).mul h₀

include h in
/-- *Nonzero Haar measures give compact open subgroups nonzero volume.* A Haar measure vanishing
on a compact open subgroup {lean}`U₀` of invertible pro-order in {lean}`A` is zero by uniqueness. -/
theorem apply_toCompactOpens_ne_zero {μ : HaarMeasureWithValues A G} (hμ : μ ≠ 0) :
    μ (U₀.toCompactOpens hU₀) ≠ 0 := fun h0 ↦
  hμ <| ext_of_apply_toCompactOpens_eq hU₀ h (by simp [h0])

/-- *Change of coefficients.* The image of the normalised {lean}`A`-valued Haar measure under a ring
homomorphism {lean}`f : A →+* B` is the normalised {lean}`B`-valued Haar measure. -/
theorem map_normalized {B : Type*} [Semiring B] (f : A →+* B) :
    (normalized A U₀ hU₀ h).map (f : A →+ B) = normalized B U₀ hU₀ (h.map f) :=
  (eq_normalized_iff hU₀ (h.map f)).2 (by simp)

end Normalized

end HaarMeasureWithValues

end TauCeti
