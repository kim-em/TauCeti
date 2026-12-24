/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The absolute Galois group of an embedded extension as a fixing subgroup

Let $`L/K` be a field extension and $`\sigma` a $`K`-embedding of $`L` into a separable
closure $`K^s` of $`K`. Through $`\sigma`, the field $`K^s` is a separable closure of $`L` as well,
so a chosen identification $`L^s \simeq K^s` over $`L` carries the automorphisms of $`L^s` over $`L`
onto the automorphisms of $`K^s` fixing $`\sigma(L)` pointwise. This file constructs that
identification and proves that it is an isomorphism of *topological* groups

```
G_L ≃ₜ* σ.fieldRange.fixingSubgroup ≤ G_K = AbsoluteGaloisGroup K
```

for the Krull topologies, for any extension $`L/K` embedded in $`K^s`; no finiteness is assumed.
Separability of $`L/K` is a consequence of the existence of $`\sigma` and is not assumed either.

The embedding is genuine data. Without one there is no homomorphism $`G_L \to G_K` induced by the
extension $`L/K`, hence no realization of $`G_L` as a subgroup of $`G_K`, and two embeddings cut out
conjugate subgroups. When $`L/K` is finite the fixing subgroup is open, and
{module -checked}`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension` packages it as the
open subgroup $`\operatorname{galoisSubgroup}(K, L, \sigma)` with the isomorphism read there, since
the open subgroup is the object the cohomological operations along $`L/K` are indexed by.

## Main definitions

* {forward}`TauCeti.separableClosureRingEquiv` applied to $`K`, $`L` and $`\sigma`: a chosen ring
  isomorphism $`L^s \simeq_{+*} K^s` extending $`\sigma`.
* {forward}`TauCeti.absoluteGaloisGroupEquivFixingSubgroup` applied to $`K`, $`L` and $`\sigma`: the
  isomorphism of topological groups from $`G_L` onto the subgroup fixing $`\sigma(L)`
  ({name}`IntermediateField.fixingSubgroup` of {name}`AlgHom.fieldRange`) obtained by
  transport along that identification.
* {forward}`IntermediateField.absoluteGaloisGroupEquivFixingSubgroup`: for a separable
  intermediate field of {name}`AlgebraicClosure` applied to $`K`, the fixing-subgroup model in
  {name}`Field.absoluteGaloisGroup` of $`K`, using the comparison with the separable-closure model.
* {forward}`TauCeti.separableClosureAlgEquiv` applied to $`K`, $`L` and $`\sigma`: the inverse
  identification, as a $`K`-algebra isomorphism $`K^s \simeq_{K} L^s`.
* {forward}`IntermediateField.separableClosureAlgEquiv` applied to $`F` and
  {forward}`IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup` applied to $`F`: for an
  intermediate field $`F` of $`K^s / K`, the identification $`F^s \simeq_{F} K^s` and the
  isomorphism of topological groups from the fixing subgroup
  ({name}`IntermediateField.fixingSubgroup`) of $`F` onto $`G_F` along the inclusion of $`F`.

## Main results

* {forward}`TauCeti.absoluteGaloisGroupEquivFixingSubgroup_apply`: the isomorphism conjugates by
  {forward}`TauCeti.separableClosureRingEquiv` applied to $`K`, $`L` and $`\sigma`, so it
  intertwines the actions of $`G_L` on $`L^s` and of $`G_K` on $`K^s`.
* {forward}`TauCeti.absoluteGaloisGroupMap_separableClosureAlgEquiv`: along the embedding
  {forward}`TauCeti.separableClosureAlgEquiv` applied to $`K`, $`L` and $`\sigma`, the map
  $`G_L \to G_K` of {name}`TauCeti.absoluteGaloisGroupMap` is the isomorphism onto the
  fixing subgroup ({name}`IntermediateField.fixingSubgroup`) of $`\sigma(L)` followed by the
  inclusion.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. VI §1 for the
  absolute Galois group at the separable closure.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-! ### The identification of separable closures -/

/-- *A chosen identification $`L^s \simeq_{+*} K^s` extending {lean}`σ`.* Any two separable closures
of {lean}`L` are {lean}`L`-isomorphic, and $`K^s` is one of them through {lean}`σ`; the
{lean}`L`-linearity of the chosen isomorphism is recorded by
{forward}`separableClosureRingEquiv_algebraMap`. It is a ring isomorphism rather than an
{lean}`L`-algebra isomorphism because the {lean}`L`-algebra structure of $`K^s` is not an instance.
-/
def separableClosureRingEquiv : SeparableClosure L ≃+* SeparableClosure K :=
  letI : Algebra L (SeparableClosure K) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K L (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  haveI : IsSepClosure L (SeparableClosure K) := isSepClosure_tower_top K L _
  (IsSepClosure.equiv L (SeparableClosure L) (SeparableClosure K)).toRingEquiv

/-- The identification of separable closures restricts to {lean}`σ` on {lean}`L`. -/
@[simp]
theorem separableClosureRingEquiv_algebraMap (x : L) :
    separableClosureRingEquiv K L σ (algebraMap L (SeparableClosure L) x) = σ x :=
  letI : Algebra L (SeparableClosure K) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K L (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  haveI : IsSepClosure L (SeparableClosure K) := isSepClosure_tower_top K L _
  (IsSepClosure.equiv L (SeparableClosure L) (SeparableClosure K)).commutes x

/-- The inverse identification sends {lean}`σ x` back to {lean}`x`. -/
@[simp]
theorem separableClosureRingEquiv_symm_apply_eq_algebraMap (x : L) :
    (separableClosureRingEquiv K L σ).symm (σ x) = algebraMap L (SeparableClosure L) x := by
  rw [← separableClosureRingEquiv_algebraMap K L σ x, RingEquiv.symm_apply_apply]

/-- The identification of separable closures fixes the image of {lean}`K`. -/
@[simp]
theorem separableClosureRingEquiv_algebraMap_base (c : K) :
    separableClosureRingEquiv K L σ (algebraMap K (SeparableClosure L) c) =
      algebraMap K (SeparableClosure K) c := by
  rw [IsScalarTower.algebraMap_apply K L (SeparableClosure L), separableClosureRingEquiv_algebraMap,
    σ.commutes]

/-- The inverse identification fixes the image of {lean}`K`. -/
@[simp]
theorem separableClosureRingEquiv_symm_algebraMap_base (c : K) :
    (separableClosureRingEquiv K L σ).symm (algebraMap K (SeparableClosure K) c) =
      algebraMap K (SeparableClosure L) c := by
  rw [← separableClosureRingEquiv_algebraMap_base K L σ c, RingEquiv.symm_apply_apply]

/-! ### The isomorphism with the fixing subgroup of the image of $`L` -/

/-- The underlying group isomorphism of {forward}`absoluteGaloisGroupEquivFixingSubgroup`: conjugate
an automorphism of $`L^s` by the identification {lean}`separableClosureRingEquiv K L σ`.

It is named so that the structure field and the continuity proofs below refer to one and the same
term rather than to separately built copies identified by definitional unfolding. -/
private def fixingSubgroupMulEquiv : AbsoluteGaloisGroup L ≃* ↥σ.fieldRange.fixingSubgroup where
  toFun g :=
    ⟨AlgEquiv.ofCommutes (R := K)
      (e := (separableClosureRingEquiv K L σ).symm.trans
        (g.toRingEquiv.trans (separableClosureRingEquiv K L σ)))
      fun c ↦ by
        simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
          separableClosureRingEquiv_symm_algebraMap_base]
        rw [IsScalarTower.algebraMap_apply K L (SeparableClosure L), AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply, separableClosureRingEquiv_algebraMap_base], by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        rintro _ ⟨x, rfl⟩
        simp⟩
  invFun h :=
    AlgEquiv.ofCommutes (R := L)
      (e := (separableClosureRingEquiv K L σ).trans
        ((h : AbsoluteGaloisGroup K).toRingEquiv.trans (separableClosureRingEquiv K L σ).symm))
      fun x ↦ by
        have hx : (h : AbsoluteGaloisGroup K) (σ x) = σ x :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.property (σ x) ⟨x, rfl⟩
        simp [hx]
  left_inv g := by ext x; simp
  right_inv h := by ext x; simp
  map_mul' g g' := by ext x; simp

private theorem fixingSubgroupMulEquiv_apply (g : AbsoluteGaloisGroup L) (y : SeparableClosure K) :
    (fixingSubgroupMulEquiv K L σ g : AbsoluteGaloisGroup K) y =
      separableClosureRingEquiv K L σ (g ((separableClosureRingEquiv K L σ).symm y)) :=
  (rfl)

/-- The forward map of {name}`fixingSubgroupMulEquiv` is continuous for the Krull topologies: an
automorphism of $`K^s` fixing a finite subextension $`M = K(t)` of $`K^s` is the image of every
automorphism of $`L^s` fixing the finite subextension $`L(e^{-1} t)`, where $`e` is the
identification of separable closures. -/
private theorem continuous_fixingSubgroupMulEquiv : Continuous (fixingSubgroupMulEquiv K L σ) := by
  refine Continuous.subtype_mk (continuous_of_continuousAt_one
    (σ.fieldRange.fixingSubgroup.subtype.comp (fixingSubgroupMulEquiv K L σ).toMonoidHom)
    (continuousAt_def.mpr fun N hN ↦ ?_)) _
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨M, hM, hMN⟩ := hN
  -- `M` is generated over `K` by a finite set `t`.
  have hfg : Algebra.EssFiniteType K M := inferInstance
  rw [essFiniteType_iff, fg_def] at hfg
  obtain ⟨t, ht, rfl⟩ := hfg
  rw [krullTopology_mem_nhds_one_iff]
  have := (ht.image (separableClosureRingEquiv K L σ).symm).to_subtype
  refine ⟨adjoin L ((separableClosureRingEquiv K L σ).symm '' t),
    finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y, fun g hg ↦ hMN ?_⟩
  -- The image of `g` fixes `t`, hence all of `K(t)`.
  have hfix : ∀ y ∈ t, (fixingSubgroupMulEquiv K L σ g : AbsoluteGaloisGroup K) y = y := by
    intro y hy
    have hgy : g ((separableClosureRingEquiv K L σ).symm y) =
        (separableClosureRingEquiv K L σ).symm y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ (subset_adjoin L _ ⟨y, hy, rfl⟩)
    rw [fixingSubgroupMulEquiv_apply, hgy, RingEquiv.apply_symm_apply]
  refine (le_fixedField_iff_le_fixingSubgroup (K := adjoin K t)
    (H := fixingSubgroup (AbsoluteGaloisGroup K) t)).mp ?_ fun y ↦ ?_
  · exact adjoin_le_iff.mpr fun y hy ↦ (mem_fixedField_iff
      (H := fixingSubgroup (AbsoluteGaloisGroup K) t) y).mpr fun f hf ↦ hf ⟨y, hy⟩
  · exact hfix y y.property

/-- *The absolute Galois group of {lean}`L` is the subgroup of $`G_K` fixing $`\sigma(L)`
pointwise*, as topological groups: conjugation by the identification
{lean}`separableClosureRingEquiv K L σ` of separable closures is an isomorphism from $`G_L` onto the
subgroup fixing $`\sigma(L)` ({name}`IntermediateField.fixingSubgroup` of {name}`AlgHom.fieldRange`)
for the Krull topologies, for any extension $`L/K` embedded in $`K^s`. For a finite $`L/K` this
subgroup is open, and the isomorphism is $`\operatorname{galoisSubgroupEquiv}(K, L, \sigma)`. -/
def absoluteGaloisGroupEquivFixingSubgroup :
    AbsoluteGaloisGroup L ≃ₜ* ↥σ.fieldRange.fixingSubgroup where
  __ := fixingSubgroupMulEquiv K L σ
  continuous_toFun := continuous_fixingSubgroupMulEquiv K L σ
  -- Continuity of the inverse comes for free: `G_L` is compact and the subgroup is Hausdorff.
  continuous_invFun :=
    (Continuous.homeoOfEquivCompactToT2 (f := (fixingSubgroupMulEquiv K L σ).toEquiv)
      (continuous_fixingSubgroupMulEquiv K L σ)).symm.continuous

/-- {lean}`absoluteGaloisGroupEquivFixingSubgroup K L σ` conjugates by the identification of
separable closures. -/
@[simp]
theorem absoluteGaloisGroupEquivFixingSubgroup_apply (g : AbsoluteGaloisGroup L)
    (y : SeparableClosure K) :
    (absoluteGaloisGroupEquivFixingSubgroup K L σ g : AbsoluteGaloisGroup K) y =
      separableClosureRingEquiv K L σ (g ((separableClosureRingEquiv K L σ).symm y)) :=
  fixingSubgroupMulEquiv_apply K L σ g y

/-- The inverse of {lean}`absoluteGaloisGroupEquivFixingSubgroup K L σ` conjugates back by the
identification of separable closures. -/
@[simp]
theorem absoluteGaloisGroupEquivFixingSubgroup_symm_apply (h : ↥σ.fieldRange.fixingSubgroup)
    (x : SeparableClosure L) :
    (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm h x =
      (separableClosureRingEquiv K L σ).symm
        ((h : AbsoluteGaloisGroup K) (separableClosureRingEquiv K L σ x)) := by
  conv_rhs => rw [← (absoluteGaloisGroupEquivFixingSubgroup K L σ).apply_symm_apply h]
  rw [absoluteGaloisGroupEquivFixingSubgroup_apply, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply]

/-! ### The induced map of absolute Galois groups -/

/-- *The inverse identification $`K^s \simeq_{K} L^s`*: the inverse of
{lean}`separableClosureRingEquiv K L σ`, which is {lean}`K`-linear. Along it, the map $`G_L \to G_K`
of {name}`absoluteGaloisGroupMap` realizes $`G_L` as the subgroup of $`G_K` fixing $`\sigma(L)`
({forward}`absoluteGaloisGroupMap_separableClosureAlgEquiv`). -/
def separableClosureAlgEquiv : SeparableClosure K ≃ₐ[K] SeparableClosure L :=
  AlgEquiv.ofCommutes (e := (separableClosureRingEquiv K L σ).symm)
    (separableClosureRingEquiv_symm_algebraMap_base K L σ)

/-- {lean}`separableClosureAlgEquiv K L σ` is the inverse of
{lean}`separableClosureRingEquiv K L σ`. -/
@[simp]
theorem separableClosureAlgEquiv_apply (y : SeparableClosure K) :
    separableClosureAlgEquiv K L σ y = (separableClosureRingEquiv K L σ).symm y :=
  (rfl)

/-- *Along {lean}`separableClosureAlgEquiv K L σ`, the map $`G_L \to G_K` is the identification of
$`G_L` with the subgroup fixing $`\sigma(L)`*, followed by the inclusion of that subgroup. -/
theorem absoluteGaloisGroupMap_separableClosureAlgEquiv :
    absoluteGaloisGroupMap
        (separableClosureAlgEquiv K L σ : SeparableClosure K →ₐ[K] SeparableClosure L) =
      (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
        (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom :=
  ContinuousMonoidHom.ext fun g ↦ (absoluteGaloisGroupMap_eq_iff _).2 fun y ↦ by simp

variable {K}

/-- The absolute Galois group of a separable intermediate field {lean}`M` of
{lean}`AlgebraicClosure K` is topologically isomorphic to {lean}`M.fixingSubgroup` in
{lean}`Field.absoluteGaloisGroup K`. The isomorphism uses
{name}`TauCeti.absoluteGaloisGroupEquivFixingSubgroup` for the inclusion of {lean}`M` in
{lean}`SeparableClosure K`. -/
def _root_.IntermediateField.absoluteGaloisGroupEquivFixingSubgroup
    (M : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K M] :
    Field.absoluteGaloisGroup M ≃ₜ* ↥M.fixingSubgroup :=
  let hM := le_separableClosure K (AlgebraicClosure K) M
  ((absoluteGaloisGroupRestrictEquiv M).trans
    (TauCeti.absoluteGaloisGroupEquivFixingSubgroup K M (inclusion hM))).trans
      (M.fixingSubgroupSeparableClosureRestrictEquiv hM).symm

/-- On {lean}`SeparableClosure K`, the fixing-subgroup comparison acts by conjugating the
restriction of the automorphism to {lean}`SeparableClosure M`. -/
@[simp]
theorem _root_.IntermediateField.absoluteGaloisGroupEquivFixingSubgroup_apply
    (M : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K M]
    (g : Field.absoluteGaloisGroup M) (y : SeparableClosure K) :
    (M.absoluteGaloisGroupEquivFixingSubgroup g : Gal(AlgebraicClosure K/K)) y =
      ↑(separableClosureRingEquiv K M (inclusion (le_separableClosure K (AlgebraicClosure K) M))
        (absoluteGaloisGroupRestrictEquiv M g
          ((separableClosureRingEquiv K M
            (inclusion (le_separableClosure K (AlgebraicClosure K) M))).symm y))) := by
  let hM := le_separableClosure K (AlgebraicClosure K) M
  let a : ↥(restrict hM).fixingSubgroup :=
    TauCeti.absoluteGaloisGroupEquivFixingSubgroup K M (inclusion hM)
      (absoluteGaloisGroupRestrictEquiv M g)
  have h : M.absoluteGaloisGroupEquivFixingSubgroup g =
      (M.fixingSubgroupSeparableClosureRestrictEquiv hM).symm a := rfl
  rw [h, M.fixingSubgroupSeparableClosureRestrictEquiv_symm_apply_coe hM a,
    separableClosureRestrictEquiv_symm_apply_coe]
  exact congrArg Subtype.val
    (TauCeti.absoluteGaloisGroupEquivFixingSubgroup_apply K M (inclusion hM) _ y)

/-- After restriction to {lean}`SeparableClosure M`, the inverse fixing-subgroup comparison acts
by conjugating the restriction of the given automorphism of {lean}`AlgebraicClosure K`. -/
@[simp]
theorem _root_.IntermediateField.absoluteGaloisGroupEquivFixingSubgroup_symm_apply
    (M : IntermediateField K (AlgebraicClosure K)) [Algebra.IsSeparable K M]
    (g : ↥M.fixingSubgroup) (x : SeparableClosure M) :
    absoluteGaloisGroupRestrictEquiv M (M.absoluteGaloisGroupEquivFixingSubgroup.symm g) x =
      (separableClosureRingEquiv K M
        (inclusion (le_separableClosure K (AlgebraicClosure K) M))).symm
        (separableClosureRestrictEquiv K (AlgebraicClosure K) g
          (separableClosureRingEquiv K M (inclusion (le_separableClosure K (AlgebraicClosure K) M))
            x)) := by
  let hM := le_separableClosure K (AlgebraicClosure K) M
  let a : ↥(inclusion hM).fieldRange.fixingSubgroup :=
    M.fixingSubgroupSeparableClosureRestrictEquiv hM g
  have ha : (a : AbsoluteGaloisGroup K) = separableClosureRestrictEquiv K (AlgebraicClosure K) g :=
    M.fixingSubgroupSeparableClosureRestrictEquiv_apply_coe hM g
  have h : M.absoluteGaloisGroupEquivFixingSubgroup.symm g =
      (absoluteGaloisGroupRestrictEquiv M).symm
        ((TauCeti.absoluteGaloisGroupEquivFixingSubgroup K M (inclusion hM)).symm a) := rfl
  rw [h, ContinuousMulEquiv.apply_symm_apply,
    TauCeti.absoluteGaloisGroupEquivFixingSubgroup_symm_apply, ha]

/-! ### Intermediate fields of the separable closure -/

section IntermediateField

variable (F : IntermediateField K (SeparableClosure K))

/-- The {lean}`F`-algebra structure of $`F^s` for an intermediate field {lean}`F` of $`K^s / K`.
This shortcut is the instance found by the default search, which first explores the algebra
structures that {lean}`F` inherits from $`K^s` and its algebraic closure and runs out of its time
budget before reaching it. -/
instance _root_.IntermediateField.instAlgebraSeparableClosure :
    Algebra F (SeparableClosure F) :=
  IntermediateField.algebra' _

/-- *The separable closure of an intermediate field {lean}`F` of $`K^s / K` is $`K^s`*, as an
{lean}`F`-algebra isomorphism $`F^s \simeq_{F} K^s`: the identification
{name}`TauCeti.separableClosureRingEquiv` along the inclusion of {lean}`F`, which is
{lean}`F`-linear for the {lean}`F`-algebra structure of $`K^s` as an intermediate field. -/
def _root_.IntermediateField.separableClosureAlgEquiv :
    SeparableClosure F ≃ₐ[F] SeparableClosure K :=
  AlgEquiv.ofCommutes (e := separableClosureRingEquiv K F F.val)
    (separableClosureRingEquiv_algebraMap K F F.val)

/-- {lean}`IntermediateField.separableClosureAlgEquiv F` is
{name}`TauCeti.separableClosureRingEquiv` along the inclusion of {lean}`F`. -/
@[simp]
theorem _root_.IntermediateField.separableClosureAlgEquiv_apply (x : SeparableClosure F) :
    F.separableClosureAlgEquiv x = separableClosureRingEquiv K F F.val x :=
  (rfl)

/-- The inverse of {lean}`IntermediateField.separableClosureAlgEquiv F` is the inverse of
{name}`TauCeti.separableClosureRingEquiv` along the inclusion of {lean}`F`. -/
@[simp]
theorem _root_.IntermediateField.separableClosureAlgEquiv_symm_apply (y : SeparableClosure K) :
    F.separableClosureAlgEquiv.symm y = (separableClosureRingEquiv K F F.val).symm y :=
  (rfl)

/-- *The fixing subgroup of an intermediate field {lean}`F` of $`K^s / K` is the absolute Galois
group of {lean}`F`*, as topological groups: {name}`TauCeti.absoluteGaloisGroupEquivFixingSubgroup`
along the inclusion of {lean}`F`, whose image {lean}`F.val.fieldRange` is {lean}`F`, inverted. It
conjugates by {lean}`IntermediateField.separableClosureAlgEquiv F`. -/
def _root_.IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup :
    F.fixingSubgroup ≃ₜ* AbsoluteGaloisGroup F :=
  let e := absoluteGaloisGroupEquivFixingSubgroup K F F.val
  have h : F.val.fieldRange.fixingSubgroup = F.fixingSubgroup := by rw [fieldRange_val]
  { toMulEquiv := (e.toMulEquiv.trans (MulEquiv.subgroupCongr h)).symm
    continuous_toFun := e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)
    continuous_invFun := e.continuous.subtypeVal.subtype_mk _ }

/-- {lean}`IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup F` conjugates by the
identification {lean}`IntermediateField.separableClosureAlgEquiv F` of separable closures. -/
@[simp]
theorem _root_.IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup_apply
    (h : F.fixingSubgroup) (x : SeparableClosure F) :
    F.fixingSubgroupEquivAbsoluteGaloisGroup h x =
      F.separableClosureAlgEquiv.symm
        ((h : AbsoluteGaloisGroup K) (F.separableClosureAlgEquiv x)) :=
  absoluteGaloisGroupEquivFixingSubgroup_symm_apply K F F.val ⟨h.val, by simp⟩ x

/-- The inverse of {lean}`IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup F` conjugates
back by the identification {lean}`IntermediateField.separableClosureAlgEquiv F` of separable
closures. -/
@[simp]
theorem _root_.IntermediateField.fixingSubgroupEquivAbsoluteGaloisGroup_symm_apply
    (g : AbsoluteGaloisGroup F) (y : SeparableClosure K) :
    (F.fixingSubgroupEquivAbsoluteGaloisGroup.symm g : AbsoluteGaloisGroup K) y =
      F.separableClosureAlgEquiv (g (F.separableClosureAlgEquiv.symm y)) :=
  absoluteGaloisGroupEquivFixingSubgroup_apply K F F.val g y

end IntermediateField

end TauCeti
