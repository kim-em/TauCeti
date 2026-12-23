/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Sha
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# The Selmer group of an isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`K`, and fix a family
$`(L i)` of field extensions of $`K`, each with a $`K`-embedding $`\tau i`, a $`K`-algebra map from
$`K^s` to $`(L i)^s` of separable closures, as for {name}`WeierstrassCurve.selmerGroup`. Applying
$`\tau i` to coordinates carries the kernel $`E_1(K^s)[\varphi]` into the kernel
$`E_1((L i)^s)[\varphi]` of the base change of $`\varphi` to $`L i`
({name}`TauCeti.Isogeny.kerCoeffBaseChange`), which gives restriction maps
$`H^1(G_K, E_1[\varphi]) \to H^1(G_{L i}, E_1[\varphi])` ({name}`TauCeti.Isogeny.kerRes`, in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction`). Silverman's
definitions read (X.4):

```
Sel_φ = ker (H¹(G_K, E₁[φ]) → ∏ᵢ H¹(G_{L i}, E₁((L i)ˢ))),
Sha(E₁)[φ] = ker (Sha(E₁) → H¹(G_K, E₂(Kˢ))).
```

For a number field $`K` and the family of its completions at all places, these are the
$`\varphi`-Selmer group $`\operatorname{Sel}_\varphi(E_1/K)` and the kernel of $`\varphi` on the
Shafarevich–Tate group of $`E_1`. Here $`\operatorname{Sel}_\varphi` is the Selmer group
({name}`TauCeti.ContCohomology.SelmerStructure.selmerGroup`) of the Selmer structure on
$`E_1(K^s)[\varphi]` whose local condition at $`L i` is the kernel of
$`H^1(G_{L i}, E_1[\varphi]) \to H^1(G_{L i}, E_1)`. When $`\varphi` is separable this kernel is the
image of the local Kummer map $`E_2(L i) \to H^1(G_{L i}, E_1[\varphi])`
({forward}`TauCeti.Isogeny.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap`).

For a separable isogeny the main result is the *$`\varphi`-descent sequence* of Selmer groups
(Silverman X.4.2)

```
0 ⟶ E₂(K) ⧸ φ(E₁(K)) ⟶ Sel_φ ⟶ Sha(E₁)[φ] ⟶ 0,
```

obtained by restricting the global $`\varphi`-descent sequence
$`0 \to E_2(K) / \varphi(E_1(K)) \to H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)[\varphi] \to 0` of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent` to the Selmer
group. Applied to the dual isogeny $`\hat{\varphi}` ({name}`TauCeti.Isogeny.dual` of φ), the same
definitions give $`\operatorname{Sel}_{\hat{\varphi}} \subseteq H^1(G_K, E_2[\hat{\varphi}])`, and
its descent sequence holds when $`\hat{\varphi}` is separable, for instance when $`\deg \varphi` is
nonzero in $`K`
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability")}`TauCeti.Isogeny.isSeparable_dual_of_degree_ne_zero`).

The three Selmer groups $`\operatorname{Sel}_\varphi`, $`\operatorname{Sel}_m` and
$`\operatorname{Sel}_{\hat{\varphi}}`, for $`m = \deg \varphi`, are related through the short exact
sequence $`0 \to E_1[\varphi] \to E_1[m] \to E_2[\hat{\varphi}] \to 0`
({name}`TauCeti.Isogeny.torsionShortExact`): for a separable isogeny $`\varphi` the sequence

```
0 ⟶ E₂(K)[φ̂] ⧸ φ(E₁(K)[m]) ⟶ Sel_φ ⟶ Sel_m ⟶ Sel_φ̂
```

is exact (see Schaefer–Stoll). Here the first map is the Kummer map of $`\varphi`: the kernel of
$`\operatorname{Sel}_\varphi \to \operatorname{Sel}_m` is the Kummer image of
$`E_2(K)[\hat{\varphi}]` ({forward}`TauCeti.Isogeny.selmerGroupToTorsion_eq_zero_iff`), and a point
of $`E_2(K)[\hat{\varphi}]` has trivial Kummer class exactly when it lies in $`\varphi(E_1(K))`
({name}`TauCeti.Isogeny.kummerMap_eq_zero_iff`), hence in $`\varphi(E_1(K)[m])`. This is the form in
which the $`\varphi`- and $`\hat{\varphi}`-Selmer groups bound the $`m`-Selmer group.

## Main definitions

* {forward}`TauCeti.Isogeny.selmerStructure`: the Selmer structure on $`E_1(K^s)[\varphi]` whose
  local condition at $`L i` is the kernel of $`H^1(G_{L i}, E_1[\varphi]) \to H^1(G_{L i}, E_1)`.
* {forward}`TauCeti.Isogeny.selmerGroup`: the $`\varphi`-Selmer group.
* {forward}`TauCeti.Isogeny.shafarevichTateGroupKer`: the kernel $`\operatorname{Sha}(E_1)[\varphi]`
  of $`\varphi` on the Shafarevich–Tate group of $`E_1`.
* {forward}`TauCeti.Isogeny.kummerSelmerMap`: the Kummer map
  $`E_2(K) / \varphi(E_1(K)) \to \operatorname{Sel}_\varphi`.
* {forward}`TauCeti.Isogeny.selmerShaMap`: the map
  $`\operatorname{Sel}_\varphi \to \operatorname{Sha}(E_1)[\varphi]`.
* {forward}`TauCeti.Isogeny.selmerGroupToTorsion` and
  {forward}`TauCeti.Isogeny.selmerGroupTorsionToDual`: the maps
  $`\operatorname{Sel}_\varphi \to \operatorname{Sel}_{\deg \varphi} \to \operatorname{Sel}_{\hat{\varphi}}`.

## Main results

* {forward}`TauCeti.Isogeny.mem_selmerGroup_iff`: a class is $`\varphi`-Selmer exactly when its
  image in $`H^1(G_K, E_1)` lies in the Shafarevich–Tate group.
* {forward}`TauCeti.Isogeny.selmerGroup_le_selmerGroup_relaxedAt`: the $`\varphi`-Selmer group lies
  in any relaxed $`\varphi`-Selmer group.
* {forward}`TauCeti.Isogeny.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap`: the
  $`\varphi`-Selmer group is cut out by the images of the local Kummer maps.
* {forward}`TauCeti.Isogeny.card_shafarevichTateGroupKer_eq_card_ker_shaMap` and
  {forward}`TauCeti.Isogeny.card_sha_eq_card_shafarevichTateGroupKer_mul`: comparing
  {forward}`TauCeti.Isogeny.shafarevichTateGroupKer` (for φ and τ) with the kernel ker of the map
  {name}`TauCeti.Isogeny.Hom.shaMap` of {name}`TauCeti.Isogeny.Hom.ofIsogeny` φ and factoring
  $`\#\operatorname{Sha}(W_1/K)` into kernel and image orders of $`\varphi` over a number field.
* {forward}`TauCeti.Isogeny.kummerSelmerMap_injective`,
  {forward}`TauCeti.Isogeny.exact_kummerSelmerMap_selmerShaMap` and
  {forward}`TauCeti.Isogeny.selmerShaMap_surjective`: the $`\varphi`-descent sequence
  $`0 \to E_2(K) / \varphi(E_1(K)) \to \operatorname{Sel}_\varphi \to \operatorname{Sha}(E_1)[\varphi] \to 0`
  is exact.
* {forward}`TauCeti.Isogeny.selmerGroupToTorsion_eq_zero_iff`: the kernel of
  $`\operatorname{Sel}_\varphi \to \operatorname{Sel}_{\deg \varphi}` is the Kummer image of
  $`E_2(K)[\hat{\varphi}]`.
* {forward}`TauCeti.Isogeny.exact_selmerGroupToTorsion_selmerGroupTorsionToDual`: the sequence
  $`\operatorname{Sel}_\varphi \to \operatorname{Sel}_{\deg \varphi} \to \operatorname{Sel}_{\hat{\varphi}}`
  is exact.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
* E. F. Schaefer and M. Stoll, _How to do a $`p`-descent on an elliptic curve_, Trans. Amer. Math.
  Soc. 356 (2004), 1209–1231.
-/

public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.ContCohomology

namespace TauCeti.Isogeny

open Hom (ofIsogeny)

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-! ### The Selmer group -/

variable {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (φ : Isogeny W₁.toAffine W₂.toAffine) (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))

/-- *The Selmer structure of the {lean}`φ`-Selmer group*: on $`E_1(K^s)[\varphi]`, localised along
the restriction maps $`\tau i`, with local condition at $`L i` the kernel of
$`H^1(G_{L i}, E_1[\varphi]) \to H^1(G_{L i}, E_1)`. When {lean}`φ` is separable, this kernel is the
image of the local Kummer map $`E_2(L i) \to H^1(G_{L i}, E_1[\varphi])`
({forward}`TauCeti.Isogeny.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap`). -/
def selmerStructure :
    SelmerStructure (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff
      (fun i ↦ AbsoluteGaloisGroup (L i)) (fun i ↦ (ofIsogeny (φ.baseChange (L i))).KerCoeff) where
  groupHom i := absoluteGaloisGroupMap (τ i)
  coeffHom i := φ.kerCoeffBaseChange (τ i)
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul i := φ.kerCoeffBaseChange_smul (τ i)
  localCondition i := (φ.baseChange (L i)).localKummerCondition

/-- The localisation maps of {lean}`selmerStructure φ τ` are the restriction maps
$`\operatorname{kerRes}(\tau(i))`. -/
@[simp]
theorem selmerStructure_localization (i : ι) :
    (φ.selmerStructure τ).localization i = φ.kerRes (τ i) := by
  rw [SelmerStructure.localization_eq_explicitMap1, kerRes_eq_explicitMap1]
  rfl

/-- The local condition of the Selmer structure at {lean}`i` is the Kummer condition over
{lean}`L i`. -/
@[simp]
theorem selmerStructure_localCondition (i : ι) :
    (φ.selmerStructure τ).localCondition i = (φ.baseChange (L i)).localKummerCondition :=
  (rfl)

/-- *The {lean}`φ`-Selmer group* of the isogeny $`\varphi : W_1 \to W_2` relative to the family of
extensions $`L i` with embeddings $`\tau i`: the Selmer group of {lean}`selmerStructure φ τ`, that
is, the classes in $`H^1(G_K, E_1(K^s)[\varphi])` whose image in $`H^1(G_K, E_1(K^s))` lies in the
Shafarevich–Tate group of {lean}`W₁` ({forward}`TauCeti.Isogeny.mem_selmerGroup_iff`). For a number
field and the family of its completions at all places this is $`\operatorname{Sel}_\varphi(E_1/K)`
(Silverman X.4). -/
def selmerGroup : AddSubgroup (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :=
  (φ.selmerStructure τ).selmerGroup

/-- The isogeny Selmer group is the Selmer group of its Selmer structure. -/
theorem selmerGroup_def : φ.selmerGroup τ = (φ.selmerStructure τ).selmerGroup := by
  simp only [selmerGroup]

/-- *Silverman's description of $`\operatorname{Sel}_\varphi`*: a class in
$`H^1(G_K, E_1(K^s)[\varphi])` is {lean}`φ`-Selmer exactly when its image in $`H^1(G_K, E_1(K^s))`
lies in the Shafarevich–Tate group of {lean}`W₁`. -/
@[simp]
theorem mem_selmerGroup_iff {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.selmerGroup τ ↔
      explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c ∈
        W₁.shafarevichTateGroup τ := by
  simp only [selmerGroup, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition, mem_localKummerCondition_iff,
    mem_shafarevichTateGroup_iff, pointRes_kerCoeffIncl]

/-- A class in $`H^1(G_K, E_1(K^s)[\varphi])` is {lean}`φ`-Selmer exactly when its restriction to
every $`L i` satisfies the local Kummer condition of the base change of {lean}`φ` to $`L i`. -/
theorem mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.selmerGroup τ ↔ ∀ i, φ.kerRes (τ i) c ∈ (φ.baseChange (L i)).localKummerCondition := by
  simp only [selmerGroup, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition]

/-- A class of $`H^1(G_K, E_2[\hat{\varphi}])` restricted to {lean}`L i` satisfies the local Kummer
condition of the dual of the base change of {lean}`φ` (through {name}`TauCeti.Isogeny.dualKerRes`)
exactly when it satisfies the local condition of the $`\hat{\varphi}`-Selmer structure at
{lean}`L i`. -/
theorem dualKerRes_mem_localKummerCondition_iff (i : ι)
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    φ.dualKerRes (τ i) d ∈ (φ.baseChange (L i)).dual.localKummerCondition ↔
      φ.dual.kerRes (τ i) d ∈ (φ.dual.baseChange (L i)).localKummerCondition := by
  rw [mem_localKummerCondition_iff, mem_localKummerCondition_iff,
    explicitCoeff1_kerCoeffIncl_dualKerRes]

/-- A $`\hat{\varphi}`-Selmer class, restricted to {lean}`L i` into the kernel of the dual of the
base change of {lean}`φ` ({name}`TauCeti.Isogeny.dualKerRes`), satisfies the local Kummer condition
of that dual. This is the form in which the local Tate pairings of the base changes of {lean}`φ` see
the $`\hat{\varphi}`-Selmer group. -/
theorem dualKerRes_mem_localKummerCondition_of_mem_selmerGroup
    {d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff} (hd : d ∈ φ.dual.selmerGroup τ)
    (i : ι) : φ.dualKerRes (τ i) d ∈ (φ.baseChange (L i)).dual.localKummerCondition :=
  (φ.dualKerRes_mem_localKummerCondition_iff τ i d).mpr
    ((φ.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hd i)

/-- Imposing the local conditions along a subfamily $`\tau \circ f` of the localisations gives a
larger {lean}`φ`-Selmer group. -/
theorem selmerGroup_le_comp {κ : Type*} (f : κ → ι) :
    φ.selmerGroup τ ≤ φ.selmerGroup fun j ↦ τ (f j) := fun _ hc ↦ by
  rw [mem_selmerGroup_iff] at hc ⊢
  exact W₁.shafarevichTateGroup_le_comp τ f hc

/-- Every class in {lean}`φ.selmerGroup τ` lies in the {lean}`T`-relaxed Selmer group for any set
{lean}`T` of indices. -/
theorem selmerGroup_le_selmerGroup_relaxedAt (T : Set ι) :
    φ.selmerGroup τ ≤ ((φ.selmerStructure τ).relaxedAt T).selmerGroup :=
  (φ.selmerGroup_def τ).symm ▸ (φ.selmerStructure τ).selmerGroup_le_selmerGroup_relaxedAt T

/-- *The {lean}`φ`-Selmer group is cut out by the local Kummer images*: for a separable isogeny
{lean}`φ`, a class in $`H^1(G_K, E_1(K^s)[\varphi])` is {lean}`φ`-Selmer exactly when its
restriction to every $`L i` comes from a point of $`E_2(L i)` under the local Kummer map of
{lean}`φ`. -/
theorem mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    [∀ i, DecidableEq (L i)] {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.selmerGroup τ ↔ ∀ i, φ.kerRes (τ i) c ∈ (φ.baseChange (L i)).kummerMap.range := by
  simp only [selmerGroup, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition, ← range_kummerMap]

/-! ### The kernel of $`\varphi` on the Shafarevich–Tate group -/

/-- *The kernel $`\operatorname{Sha}(E_1)[\varphi]`* of the map
$`\operatorname{Sha}(E_1) \to H^1(G_K, E_2)` induced by {lean}`φ`, as a subgroup of the
Shafarevich–Tate group of {lean}`W₁` relative to the family {lean}`τ`. -/
def shafarevichTateGroupKer : AddSubgroup (W₁.shafarevichTateGroup τ) :=
  ((explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap continuous_of_discreteTopology).comp
    (W₁.shafarevichTateGroup τ).subtype).ker

@[simp]
theorem mem_shafarevichTateGroupKer_iff {c : W₁.shafarevichTateGroup τ} :
    c ∈ φ.shafarevichTateGroupKer τ ↔
      explicitCoeff1 _ _ (ofIsogeny φ).pointCoeffMap continuous_of_discreteTopology
        (c : H1 (AbsoluteGaloisGroup K) W₁.PointCoeff) = 0 :=
  (AddMonoidHom.mem_ker ..).trans (by rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype])

/-- The kernel used in the isogeny descent sequence is the kernel of the induced map on Sha. -/
theorem shafarevichTateGroupKer_eq_ker_shafarevichTateMap :
    φ.shafarevichTateGroupKer τ = ((ofIsogeny φ).shafarevichTateMap τ).ker := by
  ext c
  rw [mem_shafarevichTateGroupKer_iff, AddMonoidHom.mem_ker, ← Subtype.val_inj,
    Hom.coe_shafarevichTateMap, ZeroMemClass.coe_zero, Hom.pointH1Map_def]

section NumberField

variable [NumberField K]

/-- Over a number field {lean}`K`, the kernel {lean}`φ.shafarevichTateGroupKer τ` has the same
cardinality as {lean}`(ofIsogeny φ).shaMap.ker` for any family {lean}`τ` of embeddings over the
places of {lean}`K`. -/
theorem card_shafarevichTateGroupKer_eq_card_ker_shaMap
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    Nat.card (φ.shafarevichTateGroupKer τ) = Nat.card (ofIsogeny φ).shaMap.ker := by
  rw [φ.shafarevichTateGroupKer_eq_ker_shafarevichTateMap τ, (ofIsogeny φ).card_ker_shaMap τ]

/-- *Factoring $`\#\operatorname{Sha}(W_1/K)` into kernel and image orders of an isogeny*: along any
family {lean}`τ` of embeddings of separable closures over the places of a number field {lean}`K`,
$`\#\operatorname{Sha}(W_1/K) = \#\operatorname{Sha}(W_1/K)[\varphi] \cdot \#\varphi(\operatorname{Sha}(W_1/K))`.
-/
theorem card_sha_eq_card_shafarevichTateGroupKer_mul
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    Nat.card W₁.sha =
      Nat.card (φ.shafarevichTateGroupKer τ) * Nat.card (ofIsogeny φ).shaMap.range := by
  rw [φ.card_shafarevichTateGroupKer_eq_card_ker_shaMap τ]
  exact (AddSubgroup.card_ker_mul_card_range (ofIsogeny φ).shaMap).symm

end NumberField

/-! ### The $`\varphi`-descent sequence of Selmer groups -/

section Descent

variable [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]

section Kummer

variable [DecidableEq K]

/-- *Kummer classes are {lean}`φ`-Selmer*: the Kummer class of a point of $`E_2(K)` lies in the
{lean}`φ`-Selmer group, since it already vanishes in $`H^1(G_K, E_1(K^s))`. -/
theorem kummerMap_mem_selmerGroup (P : W₂.toAffine.Point) : φ.kummerMap P ∈ φ.selmerGroup τ := by
  have h : φ.kummerMap P ∈ φ.kummerMap.range := ⟨P, rfl⟩
  rw [range_kummerMap, mem_localKummerCondition_iff] at h
  rw [mem_selmerGroup_iff, h]
  exact zero_mem _

/-- *The Kummer map $`E_2(K) / \varphi(E_1(K)) \to \operatorname{Sel}_\varphi`*, the first map of
the {lean}`φ`-descent sequence. -/
def kummerSelmerMap :
    W₂.toAffine.Point ⧸ (ofIsogeny φ).pointMapHom.range →+ φ.selmerGroup τ :=
  φ.kummerClassMap.codRestrict _ fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | _ P => rw [kummerClassMap_mk]; exact φ.kummerMap_mem_selmerGroup τ P

@[simp]
theorem coe_kummerSelmerMap (x : W₂.toAffine.Point ⧸ (ofIsogeny φ).pointMapHom.range) :
    (φ.kummerSelmerMap τ x : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) =
      φ.kummerClassMap x :=
  (rfl)

/-- *$`E_2(K) / \varphi(E_1(K))` injects into the {lean}`φ`-Selmer group.* -/
theorem kummerSelmerMap_injective : Function.Injective (φ.kummerSelmerMap τ) :=
  fun _ _ h ↦ φ.kummerClassMap_injective (congrArg Subtype.val h)

end Kummer

omit [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField] in
/-- *The map $`\operatorname{Sel}_\varphi \to \operatorname{Sha}(E_1)[\varphi]`*, the second map of
the {lean}`φ`-descent sequence: the map induced by the inclusion $`E_1(K^s)[\varphi] \to E_1(K^s)`,
restricted to the {lean}`φ`-Selmer group. -/
def selmerShaMap : φ.selmerGroup τ →+ φ.shafarevichTateGroupKer τ where
  toFun c := ⟨⟨explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c,
    (φ.mem_selmerGroup_iff τ).1 c.property⟩,
    (φ.mem_shafarevichTateGroupKer_iff τ).2 <|
      explicitCoeff1_explicitCoeff1_eq_zero _ _ (ofIsogeny φ).kerCoeffIncl
        (ofIsogeny φ).pointCoeffMap _ _ (fun P ↦ by rw [Hom.kerCoeffIncl_apply]; exact P.property)
            c⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField] in
@[simp]
theorem coe_selmerShaMap (c : φ.selmerGroup τ) :
    ((φ.selmerShaMap τ c : W₁.shafarevichTateGroup τ) :
        H1 (AbsoluteGaloisGroup K) W₁.PointCoeff) =
      explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c :=
  (rfl)

/-- *The {lean}`φ`-descent sequence is exact at $`\operatorname{Sel}_\varphi`*: the kernel of
$`\operatorname{Sel}_\varphi \to \operatorname{Sha}(E_1)[\varphi]` is the image of
$`E_2(K) / \varphi(E_1(K))` under the Kummer map. -/
theorem exact_kummerSelmerMap_selmerShaMap [DecidableEq K] :
    Function.Exact (φ.kummerSelmerMap τ) (φ.selmerShaMap τ) := by
  intro c
  have hker : φ.selmerShaMap τ c = 0 ↔
      explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c = 0 := by
    simp only [← Subtype.val_inj, coe_selmerShaMap, ZeroMemClass.coe_zero]
  rw [hker, ← mem_localKummerCondition_iff, ← range_kummerMap φ]
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨QuotientAddGroup.mk P, Subtype.ext ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · rw [coe_kummerSelmerMap, kummerClassMap_mk, hP]
  · induction x using QuotientAddGroup.induction_on with
    | _ P => exact ⟨P, by rw [← kummerClassMap_mk, ← φ.coe_kummerSelmerMap τ, hx]⟩

/-- *$`\operatorname{Sel}_\varphi \to \operatorname{Sha}(E_1)[\varphi]` is surjective*, the right
end of the {lean}`φ`-descent sequence: a class of $`\operatorname{Sha}(E_1)` killed by {lean}`φ`
lifts to $`H^1(G_K, E_1(K^s)[\varphi])` by the global {lean}`φ`-descent sequence, and every lift is
{lean}`φ`-Selmer. -/
theorem selmerShaMap_surjective : Function.Surjective (φ.selmerShaMap τ) := by
  rintro ⟨⟨c, hc⟩, hcφ⟩
  rw [mem_shafarevichTateGroupKer_iff] at hcφ
  obtain ⟨d, hd⟩ := (range_explicitCoeff1_kerCoeffIncl φ).ge (AddMonoidHom.mem_ker.2 hcφ)
  refine ⟨⟨d, (φ.mem_selmerGroup_iff τ).2 (hd ▸ hc)⟩, ?_⟩
  ext
  rw [coe_selmerShaMap]
  exact hd

end Descent

/-! ### The Selmer groups of $`\varphi`, of $`[\deg \varphi]` and of $`\hat{\varphi}` -/

/-- *The map $`\operatorname{Sel}_\varphi \to \operatorname{Sel}_{\deg \varphi}`* induced by the
inclusion $`E_1(K^s)[\varphi] \to E_1(K^s)[\deg \varphi]`. -/
def selmerGroupToTorsion : φ.selmerGroup τ →+ W₁.selmerGroup τ φ.degree :=
  ((explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology).comp
    (φ.selmerGroup τ).subtype).codRestrict _ fun c ↦ by
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, WeierstrassCurve.mem_selmerGroup_iff,
      explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff]
    exact (φ.mem_selmerGroup_iff τ).1 c.property

@[simp]
theorem coe_selmerGroupToTorsion (c : φ.selmerGroup τ) :
    (φ.selmerGroupToTorsion τ c : H1 (AbsoluteGaloisGroup K) (W₁.TorsionCoeff φ.degree)) =
      explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology c :=
  (rfl)

/-- *The map $`\operatorname{Sel}_{\deg \varphi} \to \operatorname{Sel}_{\hat{\varphi}}`* induced by
$`\varphi : E_1(K^s)[\deg \varphi] \to E_2(K^s)[\hat{\varphi}]`: the image in $`H^1(G_K, E_2)` of
the image of a $`\deg \varphi`-Selmer class is the image under {lean}`φ` of a class of
$`\operatorname{Sha}(E_1)`, hence lies in $`\operatorname{Sha}(E_2)`. -/
def selmerGroupTorsionToDual : W₁.selmerGroup τ φ.degree →+ φ.dual.selmerGroup τ :=
  ((explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology).comp
    (W₁.selmerGroup τ φ.degree).subtype).codRestrict _ fun c ↦ by
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, mem_selmerGroup_iff,
      explicitCoeff1_kerCoeffIncl_torsionCoeffToDualKerCoeff]
    exact (ofIsogeny φ).pointH1Map_mem_shafarevichTateGroup τ
      ((W₁.mem_selmerGroup_iff τ φ.degree).1 c.property)

@[simp]
theorem coe_selmerGroupTorsionToDual (c : W₁.selmerGroup τ φ.degree) :
    (φ.selmerGroupTorsionToDual τ c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) =
      explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology c :=
  (rfl)

section Separable

variable [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]

/-- *$`\mathrm{Sel}_\varphi \to \mathrm{Sel}_{\deg \varphi} \to \mathrm{Sel}_{\hat{\varphi}}`
is exact* for a separable isogeny {lean}`φ` (see Schaefer–Stoll): a $`\deg \varphi`-Selmer class
dying in $`H^1(G_K, E_2[\hat{\varphi}])` comes from $`H^1(G_K, E_1[\varphi])`, and every such
preimage is {lean}`φ`-Selmer, since it has the same image in $`H^1(G_K, E_1)`. -/
theorem exact_selmerGroupToTorsion_selmerGroupTorsionToDual :
    Function.Exact (φ.selmerGroupToTorsion τ) (φ.selmerGroupTorsionToDual τ) := by
  intro c
  rw [← Subtype.val_inj, coe_selmerGroupTorsionToDual, ZeroMemClass.coe_zero,
    ← AddMonoidHom.mem_ker, ← range_explicitCoeff1_kerCoeffToTorsionCoeff]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨⟨d, (φ.mem_selmerGroup_iff τ).2 ?_⟩, Subtype.ext hd⟩, ?_⟩
  · rw [← explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff, hd]
    exact (W₁.mem_selmerGroup_iff τ φ.degree).1 c.property
  · rintro ⟨d, rfl⟩
    exact ⟨d, rfl⟩

/-- *The kernel of $`\operatorname{Sel}_\varphi \to \operatorname{Sel}_{\deg \varphi}` consists of
the Kummer classes of the points of $`E_2(K)` killed by $`\hat{\varphi}`*, for a separable isogeny
{lean}`φ` (see Schaefer–Stoll). -/
theorem selmerGroupToTorsion_eq_zero_iff [DecidableEq K] {c : φ.selmerGroup τ} :
    φ.selmerGroupToTorsion τ c = 0 ↔
      ∃ Q : W₂.toAffine.Point, (ofIsogeny φ.dual).pointMap Q = 0 ∧
        φ.kummerMap Q = (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) := by
  rw [← Subtype.val_inj, coe_selmerGroupToTorsion, ZeroMemClass.coe_zero,
    explicitCoeff1_kerCoeffToTorsionCoeff_eq_zero_iff]

end Separable

end TauCeti.Isogeny
