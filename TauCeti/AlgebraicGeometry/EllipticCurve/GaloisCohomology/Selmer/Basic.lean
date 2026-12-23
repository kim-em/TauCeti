/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`m`-Selmer group and the Shafarevich–Tate group of an elliptic curve

Let $`W` be an elliptic curve over a field $`K`, with Galois cohomology taken in the discrete
$`G_K`-modules $`E(K^s)` and $`E(K^s)[m]`. Fix a family $`(L i)` of field extensions of $`K`, each
with a $`K`-embedding $`\tau i` from $`K^s` to $`(L i)^s` of separable closures. Restriction along
$`\tau i` ({name}`WeierstrassCurve.pointRes`) is the localisation map to $`L i`, and Silverman's
definitions read (X.4):

```
Sha = ker (H¹(G_K, E(Kˢ)) → ∏ᵢ H¹(G_{L i}, E((L i)ˢ))),
Sel_m = ker (H¹(G_K, E(Kˢ)[m]) → ∏ᵢ H¹(G_{L i}, E((L i)ˢ))).
```

For a number field $`K` and the family of its completions at all places, these are the
Shafarevich–Tate group $`\operatorname{Sha}(E/K)` and the $`m`-Selmer group
$`\operatorname{Sel}_m(E/K)`. Here they are defined for an arbitrary family, as
{forward}`WeierstrassCurve.shafarevichTateGroup` and {forward}`WeierstrassCurve.selmerGroup`, the
Selmer groups ({name}`TauCeti.ContCohomology.SelmerStructure.selmerGroup`) of two Selmer structures
localising along the restriction maps $`\tau i`: on $`E(K^s)` with the zero local conditions, and on
$`E(K^s)[m]` with the local conditions $`\ker (H^1(G_{L i}, E[m]) \to H^1(G_{L i}, E))`. The
homomorphism $`G_{L i} \to G_K` used for pullback requires a choice of embedding. The induced
cohomology maps and the resulting subgroups are independent of this choice, as proved in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence`.

These kernel-based definitions need no hypothesis on $`m` or on $`W`. When $`W` is elliptic and $`m`
is invertible in $`K`, the Selmer group is cut out by local Kummer conditions: a class lies in
$`\operatorname{Sel}_m` exactly when its restriction to each $`L i` lies in the image of the local
Kummer map $`E(L i) \to H^1(G_{L i}, E[m])`
({forward}`WeierstrassCurve.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap`). This is the
form in which local conditions are checked in practice, and it follows from the compatibility of
restriction with the Kummer maps and from the local $`m`-descent sequence.

Under the same hypotheses, the main result is the *$`m`-descent sequence* (Silverman X.4.2)

```
0 ⟶ E(K) ⧸ m E(K) ⟶ Sel_m ⟶ Sha[m] ⟶ 0,
```

obtained by restricting the global sequence
$`0 \to E(K) / m E(K) \to H^1(G_K, E[m]) \to H^1(G_K, E)[m] \to 0` of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent` to the Selmer group.

## Main definitions

* {forward}`WeierstrassCurve.shaSelmerStructure`: the Selmer structure on $`E(K^s)` with zero local
  conditions.
* {forward}`WeierstrassCurve.selmerStructure`: the Selmer structure on $`E(K^s)[m]` whose local
  condition at $`L i` is the kernel of $`H^1(G_{L i}, E[m]) \to H^1(G_{L i}, E)`; for $`W` elliptic
  and $`m` invertible in $`K`, this is the image of the local Kummer map.
* {forward}`WeierstrassCurve.shafarevichTateGroup`: the classes in $`H^1(G_K, E(K^s))` that restrict
  to zero over every $`L i`.
* {forward}`WeierstrassCurve.selmerGroup`: the classes in $`H^1(G_K, E(K^s)[m])` whose image in
  $`H^1(G_K, E(K^s))` lies in the Shafarevich–Tate group.
* {forward}`WeierstrassCurve.kummerSelmerMap`: the Kummer map
  $`E(K) / m E(K) \to \operatorname{Sel}_m`.
* {forward}`WeierstrassCurve.selmerShaMap`: the map
  $`\operatorname{Sel}_m \to \operatorname{Sha}[m]`.

## Main results

* {forward}`WeierstrassCurve.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap`: the Selmer
  group is cut out by the images of the local Kummer maps.
* {forward}`WeierstrassCurve.kummerMap_mem_selmerGroup`: Kummer classes of points of $`E(K)` are
  Selmer.
* {forward}`WeierstrassCurve.kummerSelmerMap_injective`,
  {forward}`WeierstrassCurve.exact_kummerSelmerMap_selmerShaMap` and
  {forward}`WeierstrassCurve.selmerShaMap_surjective`: the $`m`-descent sequence
  $`0 \to E(K) / m E(K) \to \operatorname{Sel}_m \to \operatorname{Sha}[m] \to 0` is exact.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology

variable {K : Type*} [Field K] (W : WeierstrassCurve K) {ι : Type*} {L : ι → Type*}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))

/-! ### The Shafarevich–Tate group -/

/-- *The Selmer structure of the Shafarevich–Tate group*: on $`E(K^s)`, localised along the
restriction maps $`\tau i`, with the zero local condition at every $`L i`. -/
def shaSelmerStructure :
    SelmerStructure (AbsoluteGaloisGroup K) W.PointCoeff (fun i => AbsoluteGaloisGroup (L i))
      (fun i => (W⁄(L i)).PointCoeff) where
  groupHom i := absoluteGaloisGroupMap (τ i)
  coeffHom i := W.pointCoeffBaseChange (τ i)
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul i := W.pointCoeffBaseChange_smul (τ i)
  localCondition _ := ⊥

/-- The localisation maps of {lean}`W.shaSelmerStructure τ` are the restriction maps
$`\operatorname{pointRes}(\tau(i))`. -/
@[simp]
theorem shaSelmerStructure_localization (i : ι) :
    (W.shaSelmerStructure τ).localization i = W.pointRes (τ i) := by
  rw [SelmerStructure.localization_eq_explicitMap1, pointRes_eq_explicitMap1]
  rfl

@[simp]
theorem shaSelmerStructure_localCondition (i : ι) :
    (W.shaSelmerStructure τ).localCondition i = ⊥ :=
  (rfl)

/-- *The Shafarevich–Tate group* of {lean}`W` relative to the family of extensions $`L i` with
embeddings $`\tau i`: the Selmer group of {lean}`W.shaSelmerStructure τ`, that is, the classes in
$`H^1(G_K, E(K^s))` whose restriction to every $`L i` vanishes. For a number field and the family of
its completions at all places this is $`\operatorname{Sha}(E/K)` (Silverman X.4). -/
def shafarevichTateGroup : AddSubgroup (H1 (AbsoluteGaloisGroup K) W.PointCoeff) :=
  (W.shaSelmerStructure τ).selmerGroup

@[simp]
theorem mem_shafarevichTateGroup_iff {c : H1 (AbsoluteGaloisGroup K) W.PointCoeff} :
    c ∈ W.shafarevichTateGroup τ ↔ ∀ i, W.pointRes (τ i) c = 0 := by
  simp only [shafarevichTateGroup, SelmerStructure.mem_selmerGroup_iff,
    shaSelmerStructure_localization, shaSelmerStructure_localCondition, AddSubgroup.mem_bot]

/-- Imposing local triviality along a subfamily $`\tau \circ f` of the localisations gives a larger
Shafarevich–Tate group. -/
theorem shafarevichTateGroup_le_comp {κ : Type*} (f : κ → ι) :
    W.shafarevichTateGroup τ ≤ W.shafarevichTateGroup fun j => τ (f j) := fun _ hc => by
  simp only [mem_shafarevichTateGroup_iff] at hc ⊢
  exact fun j => hc (f j)

/-! ### The Selmer group -/

variable (m : ℕ)

/-- *The Selmer structure of the {lean}`m`-Selmer group*: on $`E(K^s)[m]`, localised along the
restriction maps $`\tau i`, with local condition at $`L i` the kernel of
$`H^1(G_{L i}, E[m]) \to H^1(G_{L i}, E)`. When {lean}`W` is elliptic and {lean}`m` is invertible in
{lean}`K`, this kernel is the image of the local Kummer map $`E(L i) \to H^1(G_{L i}, E[m])`
({forward}`WeierstrassCurve.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap`). -/
def selmerStructure :
    SelmerStructure (AbsoluteGaloisGroup K) (W.TorsionCoeff m)
      (fun i => AbsoluteGaloisGroup (L i)) (fun i => (W⁄(L i)).TorsionCoeff m) where
  groupHom i := absoluteGaloisGroupMap (τ i)
  coeffHom i := W.torsionCoeffBaseChange (τ i) m
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul i := W.torsionCoeffBaseChange_smul (τ i) m
  localCondition i :=
    (explicitCoeff1 _ _ ((W⁄(L i)).torsionCoeffIncl m) continuous_of_discreteTopology).ker

/-- The localisation maps of {lean}`W.selmerStructure τ m` are the restriction maps
$`\operatorname{torsionRes}(\tau(i), m)`. -/
@[simp]
theorem selmerStructure_localization (i : ι) :
    (W.selmerStructure τ m).localization i = W.torsionRes (τ i) m := by
  rw [SelmerStructure.localization_eq_explicitMap1, torsionRes_eq_explicitMap1]
  rfl

@[simp]
theorem selmerStructure_localCondition (i : ι) :
    (W.selmerStructure τ m).localCondition i =
      (explicitCoeff1 _ _ ((W⁄(L i)).torsionCoeffIncl m) continuous_of_discreteTopology).ker :=
  (rfl)

/-- *The {lean}`m`-Selmer group* of {lean}`W` relative to the family of extensions $`L i` with
embeddings $`\tau i`: the Selmer group of {lean}`W.selmerStructure τ m`, that is, the classes in
$`H^1(G_K, E(K^s)[m])` whose image in $`H^1(G_K, E(K^s))` lies in the Shafarevich–Tate group
({forward}`mem_selmerGroup_iff`). For a number field and the family of its completions at all places
this is $`\operatorname{Sel}_m(E/K)` (Silverman X.4). -/
def selmerGroup : AddSubgroup (H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :=
  (W.selmerStructure τ m).selmerGroup

@[simp]
theorem mem_selmerGroup_iff {c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)} :
    c ∈ W.selmerGroup τ m ↔
      explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology c ∈
        W.shafarevichTateGroup τ := by
  simp only [selmerGroup, SelmerStructure.mem_selmerGroup_iff, selmerStructure_localization,
    selmerStructure_localCondition, AddMonoidHom.mem_ker, mem_shafarevichTateGroup_iff,
    pointRes_torsionCoeffIncl]

/-- Imposing the local conditions along a subfamily $`\tau \circ f` of the localisations gives a
larger {lean}`m`-Selmer group. -/
theorem selmerGroup_le_comp {κ : Type*} (f : κ → ι) :
    W.selmerGroup τ m ≤ W.selmerGroup (fun j => τ (f j)) m := fun _ hc => by
  rw [mem_selmerGroup_iff] at hc ⊢
  exact W.shafarevichTateGroup_le_comp τ f hc

variable {m} in
/-- *The Selmer group is cut out by the local Kummer images*: a class in $`H^1(G_K, E(K^s)[m])` is
Selmer exactly when its restriction to every $`L i` comes from a point of $`E(L i)` under the local
Kummer map. -/
theorem mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap [W.IsElliptic]
    [∀ i, DecidableEq (L i)] (hm : IsUnit (m : K))
    {c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)} :
    c ∈ W.selmerGroup τ m ↔ ∀ i, W.torsionRes (τ i) m c ∈
      ((W⁄(L i)).kummerMap m (by simpa using hm.map (algebraMap K (L i)))).range := by
  simp only [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff, pointRes_torsionCoeffIncl,
    range_kummerMap, AddMonoidHom.mem_ker]

/-! ### The $`m`-descent sequence -/

section Descent

variable [DecidableEq K] [W.IsElliptic] {m} (hm : IsUnit (m : K))

/-- *Kummer classes are Selmer*: the Kummer class of a point of $`E(K)` lies in the Selmer
group, since it already vanishes in $`H^1(G_K, E(K^s))`. -/
theorem kummerMap_mem_selmerGroup (P : W.toAffine.Point) :
    W.kummerMap m hm P ∈ W.selmerGroup τ m := by
  have h : W.kummerMap m hm P ∈ (W.kummerMap m hm).range := ⟨P, rfl⟩
  rw [range_kummerMap, AddMonoidHom.mem_ker] at h
  rw [mem_selmerGroup_iff, h]
  exact zero_mem _

/-- *The Kummer map $`E(K) / m E(K) \to \operatorname{Sel}_m`*, the first map of the
{lean}`m`-descent sequence. -/
def kummerSelmerMap :
    W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range →+
      W.selmerGroup τ m :=
  (W.kummerClassMap m hm).codRestrict _ fun x => by
    induction x using QuotientAddGroup.induction_on with
    | _ P => rw [kummerClassMap_mk]; exact W.kummerMap_mem_selmerGroup τ hm P

@[simp]
theorem coe_kummerSelmerMap
    (x : W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range) :
    (W.kummerSelmerMap τ hm x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) =
      W.kummerClassMap m hm x :=
  (rfl)

/-- *$`E(K) / m E(K)` injects into the Selmer group.* -/
theorem kummerSelmerMap_injective : Function.Injective (W.kummerSelmerMap τ hm) :=
  fun _ _ h => W.kummerClassMap_injective m hm (congrArg Subtype.val h)

omit [DecidableEq K] [W.IsElliptic] in
variable (m) in
/-- *The map $`\operatorname{Sel}_m \to \operatorname{Sha}[m]`*, the second map of the
{lean}`m`-descent sequence: the map induced by the inclusion $`E(K^s)[m] \to E(K^s)`, restricted to
the Selmer group. -/
def selmerShaMap :
    W.selmerGroup τ m →+ AddSubgroup.torsionBy (W.shafarevichTateGroup τ) m where
  toFun c := ⟨⟨explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology c,
    (W.mem_selmerGroup_iff τ m).1 c.property⟩, AddSubgroup.torsionBy.nsmul_iff.2 <| Subtype.ext <|
        by
      -- `m` kills the image of `H¹(G_K, E[m])`, as recorded by `torsionCoeffInclH1`.
      have h := (W.torsionCoeffInclH1 m c).property
      rw [coe_torsionCoeffInclH1, AddSubgroup.torsionBy.nsmul_iff] at h
      rw [AddSubgroup.coe_nsmul, h, ZeroMemClass.coe_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [DecidableEq K] [W.IsElliptic] in
variable (m) in
@[simp]
theorem coe_selmerShaMap (c : W.selmerGroup τ m) :
    ((W.selmerShaMap τ m c : W.shafarevichTateGroup τ) :
        H1 (AbsoluteGaloisGroup K) W.PointCoeff) =
      explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology c :=
  (rfl)

/-- *The {lean}`m`-descent sequence is exact at $`\operatorname{Sel}_m`*: the kernel of
$`\operatorname{Sel}_m \to \operatorname{Sha}[m]` is the image of $`E(K) / m E(K)` under the Kummer
map. -/
theorem exact_kummerSelmerMap_selmerShaMap :
    Function.Exact (W.kummerSelmerMap τ hm) (W.selmerShaMap τ m) := by
  intro c
  have hker : W.selmerShaMap τ m c = 0 ↔
      explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology c = 0 := by
    simp only [← Subtype.val_inj, coe_selmerShaMap, ZeroMemClass.coe_zero]
  rw [hker, ← AddMonoidHom.mem_ker, ← range_kummerMap W m hm]
  refine ⟨fun ⟨P, hP⟩ => ⟨QuotientAddGroup.mk P, Subtype.ext ?_⟩, fun ⟨x, hx⟩ => ?_⟩
  · rw [coe_kummerSelmerMap, kummerClassMap_mk, hP]
  · induction x using QuotientAddGroup.induction_on with
    | _ P => exact ⟨P, by rw [← kummerClassMap_mk, ← W.coe_kummerSelmerMap τ hm, hx]⟩

omit [DecidableEq K] in
include hm in
/-- *$`\operatorname{Sel}_m \to \operatorname{Sha}[m]` is surjective*, the right end of the
{lean}`m`-descent sequence: a class of $`\operatorname{Sha}` killed by {lean}`m` lifts to
$`H^1(G_K, E(K^s)[m])` by the global descent sequence, and every lift is Selmer. -/
theorem selmerShaMap_surjective : Function.Surjective (W.selmerShaMap τ m) := by
  rintro ⟨⟨c, hc⟩, hct⟩
  have hcm : c ∈ AddSubgroup.torsionBy (H1 (AbsoluteGaloisGroup K) W.PointCoeff) m :=
    AddSubgroup.torsionBy.nsmul_iff.2 <| congrArg Subtype.val
      (AddSubgroup.torsionBy.nsmul_iff.1 hct)
  obtain ⟨d, hd⟩ := W.torsionCoeffInclH1_surjective m hm ⟨c, hcm⟩
  have hdc : explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology d = c :=
    (W.coe_torsionCoeffInclH1 m d).symm.trans (congrArg Subtype.val hd)
  refine ⟨⟨d, (W.mem_selmerGroup_iff τ m).2 (hdc ▸ hc)⟩, ?_⟩
  ext
  rw [coe_selmerShaMap]
  exact hdc

end Descent

end WeierstrassCurve
