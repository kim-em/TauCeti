/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The Baer sum of extensions of topological groups with discrete kernel

For a nonarchimedean group $`G` acting continuously on a discrete module $`M`, the class map
{name}`TauCeti.TopologicalGroupExtension.contCohomologyClass` identifies extensions of topological
groups of $`G` by $`M`, up to continuous equivalence, with the explicit continuous cohomology
$`H^2(G, M)`. This file proves that the identification carries the Baer sum of extensions to the
sum of classes.

The *Baer sum* of two extensions $`X` and $`Y` of $`G` by $`M` is classically the quotient of the
fibre product $`X.E \times_G Y.E` by the antidiagonal copy
$`\{(\operatorname{inl}(a), \operatorname{inl}(a^{-1}))\}` of $`M`. Here it is built, like the
pushout and the pullback of
{module -checked}`TauCeti.Topology.Algebra.GroupExtension.DiscreteKernel.Functoriality`, as a
twisted product: the one of the product of the factor sets of the chosen continuous normalized
sections of $`X` and $`Y` ({forward}`TauCeti.TopologicalGroupExtension.baerSum`). It is identified
with the classical Baer sum by the canonical homomorphism
{forward}`TauCeti.TopologicalGroupExtension.baerSumHom` from the fibre product, read as the
subgroup {name}`GroupExtension.pullbackSubgroup` of the underlying extension of $`Y` along the
right homomorphism of $`X`, a subgroup of $`X.E \times Y.E` with its subspace topology, and the
copy {name}`GroupExtension.pullbackSubgroupProdInl` of $`M \times M`. It multiplies the
$`M`-coordinates of the two factors. This homomorphism is an open quotient map whose kernel is
exactly the antidiagonal, so the Baer sum carries the quotient topology of the fibre product. It
restricts to multiplication $`M \times M \to M` on the kernels and covers the identity of $`G`,
and an extension $`Z` of $`G` by $`M` receives such a continuous homomorphism from the fibre
product exactly when it has the class of the Baer sum.

## Main definitions

* {forward}`TauCeti.TopologicalGroupExtension.baerSum`: the Baer sum of two extensions of
  topological groups of a nonarchimedean group by a discrete module.
* {forward}`TauCeti.TopologicalGroupExtension.baerSumHom`: the canonical continuous homomorphism
  from the fibre product onto the Baer sum.

## Main results

* {forward}`TauCeti.TopologicalGroupExtension.contCohomologyClass_baerSum`: *the class of the Baer
  sum is the sum of the classes.*
* {forward}`TauCeti.TopologicalGroupExtension.isOpenQuotientMap_baerSumHom` and
  {forward}`TauCeti.TopologicalGroupExtension.ker_baerSumHom`: the Baer sum is the quotient of the
  fibre product by the antidiagonal copy of $`M`, as a topological group.
* {forward}`TopologicalGroupExtension.exists_continuous_monoidHom_iff_contCohomologyClass_baerSum_eq`:
  an extension $`Z` receives a continuous homomorphism from the fibre product that multiplies the
  kernels and covers the identity of $`G` exactly when its class is that of the Baer sum.
* {forward}`TauCeti.TopologicalGroupExtension.contCohomologyClassEquiv_baerSum`: *the
  classification bijection {name}`TauCeti.TopologicalGroupExtension.contCohomologyClassEquiv`
  carries the Baer sum of classes of extensions to the sum in $`H^2(G, M)`.*

## References

* C. C. Moore, _Group extensions of p-adic and adelic linear groups_, Publ. Math. IHÉS 35 (1968),
  §10, for the comparison of topological extensions with discrete kernel and continuous
  cohomology.
* S. Mac Lane, _Homology_, Grundlehren 114, Springer (1963), Ch. IV, for the Baer sum of group
  extensions and its correspondence with the sum of factor sets.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. I, §2, for the
  correspondence between extensions and continuous 2-cocycles.
-/

public section

namespace TauCeti

open ContCohomology Topology

universe u v

namespace TopologicalGroupExtension

variable {G : Type u} {M : Type v} [Group G] [TopologicalSpace G] [CommGroup M]
  [TopologicalSpace M] [MulDistribMulAction G M] (X Y : TopologicalGroupExtension G M)

/-! # Coordinates relative to the chosen section -/

section Coordinates

variable [NonarchimedeanGroup G] [DiscreteTopology M]

/-- The {lean}`M`-coordinate of {lean}`x : X.E` relative to the chosen continuous normalized section
$`\sigma` of {lean}`X`: the unique $`a` with
$`x = \operatorname{inl}(a) \cdot \sigma(\operatorname{rightHom}(x))`, read off the identification
of {lean}`X.E` with the twisted product of the factor set of $`\sigma`. -/
private noncomputable def leftCoord (x : X.E) : M :=
  ((GroupExtension.factorSetToGroupExtensionEquiv X.continuousSection X.continuousSection_one
    X.inducesAction).symm x).left

private theorem leftCoord_inl_mul (a : M) (g : G) :
    leftCoord X (X.toGroupExtension.inl a * X.continuousSection g) = a := by
  simp [leftCoord]

private theorem leftCoord_inl (a : M) : leftCoord X (X.toGroupExtension.inl a) = a := by
  simpa using leftCoord_inl_mul X a 1

private theorem leftCoord_continuousSection (g : G) : leftCoord X (X.continuousSection g) = 1 := by
  simpa using leftCoord_inl_mul X 1 g

private theorem inl_leftCoord_mul (x : X.E) :
    X.toGroupExtension.inl (leftCoord X x) * X.continuousSection (X.toGroupExtension.rightHom x) =
      x :=
  GroupExtension.inl_factorSetToGroupExtensionEquiv_symm_left_mul _ _ _ x

private theorem leftCoord_mul (x x' : X.E) :
    leftCoord X (x * x') = leftCoord X x * X.toGroupExtension.rightHom x • leftCoord X x' *
      GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction
        (X.toGroupExtension.rightHom x, X.toGroupExtension.rightHom x') := by
  simp only [leftCoord, map_mul, FactorSet.Extension.mul_left,
    GroupExtension.factorSetToGroupExtensionEquiv_symm_apply_right]

private theorem continuous_leftCoord : Continuous (leftCoord X) :=
  FactorSet.Extension.continuous_left.comp
    (GroupExtension.continuous_factorSetToGroupExtensionEquiv_symm X.isEmbedding_inl
      X.continuous_rightHom X.continuous_continuousSection X.continuousSection_one X.inducesAction)

/-- The homomorphism from the fibre product to the twisted product underlying the Baer sum:
$`(x, y) \mapsto \langle a \cdot b, g\rangle` where $`x = \operatorname{inl}(a) \cdot \sigma(g)` and
$`y = \operatorname{inl}(b) \cdot \tau(g)` for the chosen sections $`\sigma` and $`\tau` of
{lean}`X` and {lean}`Y`. -/
private noncomputable def fiberProductToExtension :
    Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom →*
      (GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction *
        GroupExtension.factorSet Y.continuousSection Y.continuousSection_one
          Y.inducesAction).Extension :=
  MonoidHom.mk' (fun p => ⟨leftCoord X (p : X.E × Y.E).1 * leftCoord Y (p : X.E × Y.E).2,
      X.toGroupExtension.rightHom (p : X.E × Y.E).1⟩) fun p q => by
    have hp := (GroupExtension.mem_pullbackSubgroup _ _).1 p.property
    ext
    · simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, leftCoord_mul,
        FactorSet.Extension.mul_left, FactorSet.mul_apply, smul_mul', ← hp,
        ← (GroupExtension.mem_pullbackSubgroup _ _).1 q.property]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · simp

private theorem left_fiberProductToExtension
    (p : Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom) :
    (fiberProductToExtension X Y p).left =
      leftCoord X (p : X.E × Y.E).1 * leftCoord Y (p : X.E × Y.E).2 :=
  (rfl)

private theorem right_fiberProductToExtension
    (p : Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom) :
    (fiberProductToExtension X Y p).right = X.toGroupExtension.rightHom (p : X.E × Y.E).1 :=
  (rfl)

private theorem fiberProductToExtension_pullbackSubgroupProdInl (p : M × M) :
    fiberProductToExtension X Y (Y.toGroupExtension.pullbackSubgroupProdInl X.toGroupExtension p) =
      FactorSet.inl _ (p.1 * p.2) := by
  refine FactorSet.Extension.ext ?_ ?_
  · rw [left_fiberProductToExtension, FactorSet.inl_left]
    simp [leftCoord_inl]
  · rw [right_fiberProductToExtension, FactorSet.inl_right]
    simp

private theorem continuous_fiberProductToExtension :
    Continuous (fiberProductToExtension X Y) := by
  refine FactorSet.Extension.isInducing_leftRight.continuous_iff.2 ?_
  have hX : Continuous fun p : Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom =>
      (p : X.E × Y.E).1 :=
    continuous_fst.comp continuous_subtypeVal
  have hY : Continuous fun p : Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom =>
      (p : X.E × Y.E).2 :=
    continuous_snd.comp continuous_subtypeVal
  exact ((((continuous_leftCoord X).comp hX).mul ((continuous_leftCoord Y).comp hY)).prodMk
    (X.continuous_rightHom.comp hX)).congr fun p =>
      (Prod.ext (left_fiberProductToExtension X Y p) (right_fiberProductToExtension X Y p)).symm

/-- The pair $`(\sigma g, \tau g)` of the chosen sections of {lean}`X` and {lean}`Y` at {lean}`g`, a
point of the fibre product, and the image of {lean}`g` under the canonical section of the Baer sum.
-/
private noncomputable def sectionPair (g : G) :
    Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom :=
  ⟨(X.continuousSection g, Y.continuousSection g), by simp⟩

private theorem continuous_sectionPair : Continuous (sectionPair X Y) :=
  (X.continuous_continuousSection.prodMk Y.continuous_continuousSection).subtype_mk _

private theorem sectionPair_one : sectionPair X Y 1 = 1 :=
  Subtype.ext (Prod.ext X.continuousSection_one Y.continuousSection_one)

private theorem fiberProductToExtension_sectionPair (g : G) :
    fiberProductToExtension X Y (sectionPair X Y g) = ⟨1, g⟩ := by
  refine FactorSet.Extension.ext ?_ ?_
  · rw [left_fiberProductToExtension]
    simp [sectionPair, leftCoord_continuousSection]
  · rw [right_fiberProductToExtension]
    simp [sectionPair]

private theorem fiberProductToExtension_surjective :
    Function.Surjective (fiberProductToExtension X Y) := by
  intro z
  refine ⟨⟨(X.toGroupExtension.inl z.left * X.continuousSection z.right,
    Y.continuousSection z.right), by simp⟩, FactorSet.Extension.ext ?_ ?_⟩
  · rw [left_fiberProductToExtension]
    simp [leftCoord_inl_mul, leftCoord_continuousSection]
  · rw [right_fiberProductToExtension]
    simp

end Coordinates

/-! # The Baer sum -/

section BaerSum

variable [NonarchimedeanGroup G] [DiscreteTopology M] [ContinuousSMul G M]

/-- *The Baer sum of two extensions of topological groups* {lean}`X` and {lean}`Y` of a
nonarchimedean group {lean}`G` by a discrete module {lean}`M`: the twisted product of the product of
the factor sets of the chosen continuous normalized sections
{name}`TauCeti.TopologicalGroupExtension.continuousSection` of {lean}`X` and {lean}`Y`. It is the
quotient of the fibre product $`X.E \times_G Y.E` by the antidiagonal copy of {lean}`M`, through the
open quotient map {forward}`TauCeti.TopologicalGroupExtension.baerSumHom`
({forward}`TauCeti.TopologicalGroupExtension.isOpenQuotientMap_baerSumHom`,
{forward}`TauCeti.TopologicalGroupExtension.ker_baerSumHom`), and its class is the sum of the
classes of {lean}`X` and {lean}`Y`
({forward}`TauCeti.TopologicalGroupExtension.contCohomologyClass_baerSum`). -/
noncomputable def baerSum : TopologicalGroupExtension G M :=
  ofFactorSet
    (GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction *
      GroupExtension.factorSet Y.continuousSection Y.continuousSection_one Y.inducesAction)
    (FactorSet.continuous_mul X.continuous_factorSet_continuousSection
      Y.continuous_factorSet_continuousSection)

-- The body of `baerSum` is visible only inside this module, so the unfolding lemma that the
-- properties of `baerSumHom` rewrite with is private to it.

private theorem baerSum_toGroupExtension :
    (X.baerSum Y).toGroupExtension =
      (GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction *
        GroupExtension.factorSet Y.continuousSection Y.continuousSection_one
          Y.inducesAction).groupExtension :=
  (rfl)

/-- *The class of the Baer sum is the sum of the classes.* -/
@[simp]
theorem contCohomologyClass_baerSum :
    (X.baerSum Y).contCohomologyClass = X.contCohomologyClass + Y.contCohomologyClass := by
  rw [baerSum, contCohomologyClass_ofFactorSet, FactorSet.contCohomologyClass_mul,
    contCohomologyClass_eq X X.continuous_continuousSection X.continuousSection_one,
    contCohomologyClass_eq Y Y.continuous_continuousSection Y.continuousSection_one]

/-- *The canonical homomorphism from the fibre product onto the Baer sum*: it sends $`(x, y)`, with
$`x = \operatorname{inl}(a) \cdot \sigma(g)` and $`y = \operatorname{inl}(b) \cdot \tau(g)` for the
chosen continuous normalized sections $`\sigma` and $`\tau` of {lean}`X` and {lean}`Y`, to the
element $`\operatorname{inl}(a \cdot b) \cdot \sigma'(g)` of the Baer sum, $`\sigma'` the canonical
section of the twisted product. It is continuous
({forward}`TauCeti.TopologicalGroupExtension.continuous_baerSumHom`), multiplies the kernels
({forward}`TauCeti.TopologicalGroupExtension.baerSumHom_comp_pullbackSubgroupProdInl`), covers the
identity of {lean}`G` ({forward}`TauCeti.TopologicalGroupExtension.rightHom_comp_baerSumHom`), and
is an open quotient map whose kernel is the antidiagonal copy of {lean}`M`
({forward}`TauCeti.TopologicalGroupExtension.isOpenQuotientMap_baerSumHom`,
{forward}`TauCeti.TopologicalGroupExtension.ker_baerSumHom`). -/
noncomputable def baerSumHom :
    Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom →* (X.baerSum Y).E :=
  fiberProductToExtension X Y

-- `baerSumHom` is `fiberProductToExtension` with its codomain read as the total group of the Baer
-- sum, the twisted product it is defined as; the public lemmas below are the private ones at that
-- type.

theorem continuous_baerSumHom : Continuous (X.baerSumHom Y) :=
  continuous_fiberProductToExtension X Y

/-- The canonical homomorphism onto the Baer sum multiplies the kernels: it sends
$`(\operatorname{inl}(a), \operatorname{inl}(b))` to $`\operatorname{inl}(a \cdot b)`. -/
@[simp]
theorem baerSumHom_pullbackSubgroupProdInl (p : M × M) :
    X.baerSumHom Y (Y.toGroupExtension.pullbackSubgroupProdInl X.toGroupExtension p) =
      (X.baerSum Y).toGroupExtension.inl (p.1 * p.2) := by
  rw [baerSum_toGroupExtension, FactorSet.groupExtension_inl]
  exact fiberProductToExtension_pullbackSubgroupProdInl X Y p

/-- The canonical homomorphism onto the Baer sum covers the identity of {lean}`G`. -/
@[simp]
theorem rightHom_baerSumHom (p : Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom) :
    (X.baerSum Y).toGroupExtension.rightHom (X.baerSumHom Y p) =
      X.toGroupExtension.rightHom (p : X.E × Y.E).1 := by
  rw [baerSum_toGroupExtension, FactorSet.groupExtension_rightHom]
  exact (FactorSet.rightHom_apply _ _).trans (right_fiberProductToExtension X Y p)

theorem baerSumHom_comp_pullbackSubgroupProdInl :
    (X.baerSumHom Y).comp (Y.toGroupExtension.pullbackSubgroupProdInl X.toGroupExtension) =
      (X.baerSum Y).toGroupExtension.inl.comp mulMonoidHom :=
  MonoidHom.ext fun p => X.baerSumHom_pullbackSubgroupProdInl Y p

theorem rightHom_comp_baerSumHom :
    (X.baerSum Y).toGroupExtension.rightHom.comp (X.baerSumHom Y) =
      X.toGroupExtension.rightHom.comp
        (Y.toGroupExtension.pullback X.toGroupExtension.rightHom).rightHom :=
  MonoidHom.ext fun p => by simp

/-- *The canonical homomorphism from the fibre product onto the Baer sum is surjective.* -/
theorem baerSumHom_surjective : Function.Surjective (X.baerSumHom Y) :=
  fiberProductToExtension_surjective X Y

/-- *The canonical homomorphism from the fibre product onto the Baer sum is open.* -/
theorem isOpenMap_baerSumHom : IsOpenMap (X.baerSumHom Y) := by
  -- Work with the twisted product underlying the Baer sum, whose topology is induced from `M × G`:
  -- `baerSumHom` is `fiberProductToExtension` with its codomain read as the Baer sum. A
  -- neighbourhood of `1` contains the pairs `(σ g, τ g)` for `g` near `1`, whose images `⟨1, g⟩`
  -- form a neighbourhood of `1` because `M` is discrete.
  change IsOpenMap (fiberProductToExtension X Y)
  have := FactorSet.Extension.isTopologicalGroup (FactorSet.continuous_mul
    X.continuous_factorSet_continuousSection Y.continuous_factorSet_continuousSection)
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun s hs => ?_
  have hV : sectionPair X Y ⁻¹' (fiberProductToExtension X Y ⁻¹' s) ∈ 𝓝 (1 : G) :=
    (continuous_sectionPair X Y).continuousAt.preimage_mem_nhds
      (by rwa [sectionPair_one])
  have hU : {1} ×ˢ (sectionPair X Y ⁻¹' (fiberProductToExtension X Y ⁻¹' s)) ∈
      𝓝 ((1 : M), (1 : G)) :=
    prod_mem_nhds (by simp [nhds_discrete]) hV
  rw [FactorSet.Extension.isInducing_leftRight.nhds_eq_comap]
  refine Filter.mem_comap.2 ⟨_, hU, fun z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := hz
  have : z = fiberProductToExtension X Y (sectionPair X Y z.right) := by
    rw [fiberProductToExtension_sectionPair]
    exact FactorSet.Extension.ext hz1 rfl
  rw [this]
  exact hz2

/-- *The Baer sum carries the quotient topology of the fibre product*: the canonical homomorphism
onto it is a continuous open surjection. -/
theorem isOpenQuotientMap_baerSumHom : IsOpenQuotientMap (X.baerSumHom Y) :=
  ⟨X.baerSumHom_surjective Y, X.continuous_baerSumHom Y, X.isOpenMap_baerSumHom Y⟩

/-- *The kernel of the canonical homomorphism onto the Baer sum is the antidiagonal* copy
$`\{(\operatorname{inl}(a), \operatorname{inl}(a^{-1}))\}` of {lean}`M` in the fibre product. -/
theorem ker_baerSumHom :
    (X.baerSumHom Y).ker =
      ((Y.toGroupExtension.pullbackSubgroupProdInl X.toGroupExtension).comp
        ((MonoidHom.id M).prod invMonoidHom)).range := by
  ext p
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hp
    have hright : X.toGroupExtension.rightHom (p : X.E × Y.E).1 = 1 := by
      simpa using congrArg (X.baerSum Y).toGroupExtension.rightHom hp
    have hright' : Y.toGroupExtension.rightHom (p : X.E × Y.E).2 = 1 :=
      ((GroupExtension.mem_pullbackSubgroup _ _).1 p.property).symm.trans hright
    have hleft : leftCoord X (p : X.E × Y.E).1 * leftCoord Y (p : X.E × Y.E).2 = 1 := by
      rw [← left_fiberProductToExtension]
      exact congrArg FactorSet.Extension.left hp
    refine ⟨leftCoord X (p : X.E × Y.E).1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simpa [hright] using inl_leftCoord_mul X (p : X.E × Y.E).1
    · simpa [hright', eq_inv_of_mul_eq_one_right hleft] using
        inl_leftCoord_mul Y (p : X.E × Y.E).2
  · rintro ⟨a, rfl⟩
    simp

/-- *Lifting multiplication of the kernels along the class.* Let {lean}`X` and {lean}`Y` be
extensions of topological groups of {lean}`G` by {lean}`M`, and {lean}`Z` a third one. There is a
continuous homomorphism from the fibre product $`X.E \times_G Y.E` to {lean}`Z.E` that sends
$`(\operatorname{inl}(a), \operatorname{inl}(b))` to $`\operatorname{inl}(a \cdot b)` and covers the
identity of {lean}`G` exactly when {lean}`Z` has the class of the Baer sum of {lean}`X` and
{lean}`Y`. -/
theorem exists_continuous_monoidHom_iff_contCohomologyClass_baerSum_eq
    (Z : TopologicalGroupExtension G M) :
    (∃ ψ : Y.toGroupExtension.pullbackSubgroup X.toGroupExtension.rightHom →* Z.E, Continuous ψ ∧
      ψ.comp (Y.toGroupExtension.pullbackSubgroupProdInl X.toGroupExtension) =
        Z.toGroupExtension.inl.comp mulMonoidHom ∧
      Z.toGroupExtension.rightHom.comp ψ = X.toGroupExtension.rightHom.comp
        (Y.toGroupExtension.pullback X.toGroupExtension.rightHom).rightHom) ↔
      (X.baerSum Y).contCohomologyClass = Z.contCohomologyClass := by
  constructor
  · -- `ψ` carries the pairs `(σ g, τ g)` of the chosen sections to a continuous normalized
    -- section of `Z` whose factor set is the product of the factor sets of `σ` and `τ`.
    rintro ⟨ψ, hψ, hinl, hright⟩
    have hsec (g : G) : Z.toGroupExtension.rightHom (ψ (sectionPair X Y g)) = g := by
      rw [← MonoidHom.comp_apply, hright]
      simp [sectionPair]
    let τ : Z.toGroupExtension.Section := ⟨fun g => ψ (sectionPair X Y g), hsec⟩
    have hτ1 : τ 1 = 1 := (congrArg ψ (sectionPair_one X Y)).trans (map_one ψ)
    have hτc : Continuous ⇑τ := hψ.comp (continuous_sectionPair X Y)
    rw [contCohomologyClass_eq Z hτc hτ1, baerSum, contCohomologyClass_ofFactorSet]
    refine FactorSet.contCohomologyClass_congr (FactorSet.ext fun ⟨g, h⟩ => ?_) _
    refine Z.toGroupExtension.inl_injective ?_
    have hpair : sectionPair X Y g * sectionPair X Y h * (sectionPair X Y (g * h))⁻¹ =
        Y.toGroupExtension.pullbackSubgroupProdInl X.toGroupExtension
          (GroupExtension.factorSet X.continuousSection X.continuousSection_one
            X.inducesAction (g, h),
          GroupExtension.factorSet Y.continuousSection Y.continuousSection_one
            Y.inducesAction (g, h)) :=
      Subtype.ext (by simp [sectionPair])
    have hψinl : ψ (Y.toGroupExtension.pullbackSubgroupProdInl X.toGroupExtension
        (GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction
          (g, h),
        GroupExtension.factorSet Y.continuousSection Y.continuousSection_one Y.inducesAction
          (g, h))) =
        Z.toGroupExtension.inl
          (GroupExtension.factorSet X.continuousSection X.continuousSection_one X.inducesAction
            (g, h) *
          GroupExtension.factorSet Y.continuousSection Y.continuousSection_one Y.inducesAction
            (g, h)) :=
      DFunLike.congr_fun hinl _
    rw [FactorSet.mul_apply, ← hψinl, ← hpair, map_mul, map_mul, map_inv,
      GroupExtension.inl_factorSet]
    -- `τ g` is `ψ (sectionPair X Y g)` by the definition of `τ`.
    rfl
  · -- The Baer sum has the class of `Z`, so the classification gives a continuous equivalence `e`
    -- of it with `Z`; the homomorphism is `e` composed with the canonical `X.baerSumHom Y`.
    intro h
    obtain ⟨e, he⟩ := (exists_equiv_continuous_iff_contCohomologyClass_eq (X.baerSum Y) Z).2 h
    refine ⟨e.toMulEquiv.toMonoidHom.comp (X.baerSumHom Y), he.comp (X.continuous_baerSumHom Y),
      ?_, ?_⟩
    · ext p
      simp
    · ext p
      simp

/-- The Baer sum respects continuous equivalence in both arguments, so it descends to the quotient
by {name}`TauCeti.TopologicalGroupExtension.continuousEquivSetoid`. -/
theorem continuousEquivSetoid_baerSum {X X' Y Y' : TopologicalGroupExtension G M}
    (hX : continuousEquivSetoid G M X X') (hY : continuousEquivSetoid G M Y Y') :
    continuousEquivSetoid G M (X.baerSum Y) (X'.baerSum Y') := by
  rw [continuousEquivSetoid_apply, exists_equiv_continuous_iff_contCohomologyClass_eq,
    contCohomologyClass_baerSum, contCohomologyClass_baerSum,
    (exists_equiv_continuous_iff_contCohomologyClass_eq X X').1
      ((continuousEquivSetoid_apply X X').1 hX),
    (exists_equiv_continuous_iff_contCohomologyClass_eq Y Y').1
      ((continuousEquivSetoid_apply Y Y').1 hY)]

/-- *The classification carries the Baer sum to the sum*: the bijection
{name}`TauCeti.TopologicalGroupExtension.contCohomologyClassEquiv` sends the Baer sum of two classes
of extensions to the sum of their images in $`H^2(G, M)`. -/
theorem contCohomologyClassEquiv_baerSum (q q' : Quotient (continuousEquivSetoid G M)) :
    contCohomologyClassEquiv G M
        (Quotient.map₂' (fun X Y => X.baerSum Y)
          (fun _ _ hX _ _ hY => continuousEquivSetoid_baerSum hX hY) q q') =
      contCohomologyClassEquiv G M q + contCohomologyClassEquiv G M q' :=
  Quotient.inductionOn₂ q q' fun X Y => by
    simpa only [Quotient.map₂'_mk'', Quotient.map'_mk'', contCohomologyClassEquiv_apply_mk] using
      X.contCohomologyClass_baerSum Y

end BaerSum

end TopologicalGroupExtension

end TauCeti
