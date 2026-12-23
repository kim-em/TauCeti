/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Excision
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of compactly supported classes along open embeddings

Singular cohomology with compact supports is covariant along open embeddings. Let
$`f : U \longrightarrow X` be an open embedding into a Hausdorff space and $`K \subseteq U` compact.
Then $`f(K)` is compact, hence closed, so $`X` is covered by the open sets $`X \setminus f(K)` and
$`f(U)`, and excision ({name}`TopPair.isIso_singularCohomologyMap_of_open_cover`) shows that the map
of pairs $`(U, U \setminus K) \longrightarrow (X, X \setminus f(K))` induces an isomorphism
$`H^n(X, X \setminus f(K)) \cong H^n(U, U \setminus K)`
({forward}`TopCat.singularCohomologyComplCompactsMapIso`). Its inverse extends a class supported in
$`K` by zero, and these inverses are compatible with enlarging $`K`, so they pass to the colimits
over the compact subsets, giving the extension $`f_! : H^n_c(U) \longrightarrow H^n_c(X)`
({forward}`TopCat.compactSupportCohomologyExtend`). Extension is functorial:
$`\operatorname{id}_! = \operatorname{id}` and $`(g \circ f)_! = g_! \circ f_!`.

These maps are the ones in the Mayer–Vietoris sequence of cohomology with compact supports, and the
ones along which the duality maps $`H^n_c(U) \longrightarrow H_{m-n}(U)` of the open subsets of a
manifold are compared in the proof of Poincaré duality.

## Main definitions and results

* {forward}`TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map` and
  {forward}`TopCat.singularCohomologyComplCompactsMapIso`: excision
  $`H^n(X, X \setminus f(K)) \cong H^n(U, U \setminus K)`, with
  {forward}`TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_singleton` its case $`K = \{x\}`.
* {forward}`TopCat.compactSupportCohomologyExtend`: the extension
  $`f_! : H^n_c(U) \longrightarrow H^n_c(X)`, characterized by
  {forward}`TopCat.compactSupportCohomologyι_comp_extend` and
  {forward}`TopCat.singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend`.
* {forward}`TopCat.compactSupportCohomologyExtend_id` and
  {forward}`TopCat.compactSupportCohomologyExtend_comp`: functoriality, with
  {forward}`TopCat.singularCohomologyComplCompactsMapIso_hom_comp` and
  {forward}`TopCat.singularCohomologyComplCompactsMapIso_inv_comp` for the excision isomorphisms.
* {forward}`TopCat.compactSupportCohomologyIsoOfHomeomorph`: a homeomorphism $`U \simeq_{t} X`
  induces an isomorphism $`H^n_c(U) \cong H^n_c(X)`.
* {forward}`TopCat.exists_compactSupportCohomologyExtend_eq` and
  {forward}`TopCat.compactSupportCohomologyι_eq_zero_of_restrict_eq_zero`: a class of
  $`H^n(X, X \setminus K)` with $`K` inside the image of $`f` is extended from $`H^n_c(U)`, and a
  class of $`H^n(U, U \setminus K)` vanishes in $`H^n_c(U)` once its extension dies in
  $`H^n(X, X \setminus L)` for a compact $`L` inside the image of $`f`.
* {forward}`TopCat.compactSupportCohomologyRestrict`: for a compact $`S` inside the image of $`f`,
  the class in $`H^n_c(U)` of a class of $`H^n(X, X \setminus S)`, restricted along $`f`. Extending
  it back along $`f` gives the class in $`H^n_c(X)`
  ({forward}`TopCat.compactSupportCohomologyRestrict_comp_extend`), every class of $`H^n_c(U)`
  arises this way ({forward}`TopCat.exists_compactSupportCohomologyRestrict_eq`), and it vanishes
  only if the class vanishes on a larger compact set inside the image of $`f`
  ({forward (full := TopCat.exists_singularCohomologyComplRestrict_eq_zero_of_compactSupportCohomologyRestrict_eq_zero)}`exists_singularCohomologyComplRestrict_eq_zero_of_compactSupportCohomologyRestrict_eq_zero`).
* {forward}`TopCat.singularCohomologyComplCompactsMap`: the restriction
  $`H^n(X, X \setminus f(K)) \longrightarrow H^n(U, U \setminus K)` along an injective $`f`. It is
  compatible with enlarging $`K`
  ({forward (full := TopCat.compactSupportCohomologyι_singularCohomologyComplCompactsMap_singularCohomologyComplRestrict)}`compactSupportCohomologyι_singularCohomologyComplCompactsMap_singularCohomologyComplRestrict`)
  and with extension
  ({forward (full := TopCat.compactSupportCohomologyExtend_compactSupportCohomologyι_singularCohomologyComplCompactsMap)}`compactSupportCohomologyExtend_compactSupportCohomologyι_singularCohomologyComplCompactsMap`).

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3,
  the maps $`H^n_c(U) \longrightarrow H^n_c(V)` induced by inclusions of open sets $`U \subseteq V`,
  used in Lemma 3.36 and the proof of Theorem 3.35.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology

universe v u

namespace TopCat

/-- An injective map $`f : U \longrightarrow X` carries the complement of a compact set
$`K \subseteq U` into the complement of its image $`f(K)`. -/
lemma mapsTo_compl_compacts_map {U X : TopCat.{v}} {f : U ⟶ X} (hf : Function.Injective f)
    (K : Compacts U) :
    Set.MapsTo f (K : Set U)ᶜ (K.map f f.hom.continuous : Set X)ᶜ :=
  fun _ hx hK ↦ hx (by simpa [hf.mem_set_image] using hK)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C] {R : C}
  {k : Type v} [Ring k] [Linear k C] {M : C} {U X Y : TopCat.{v}}

/-- *Excision for compact sets along an open embedding.* For an open embedding
$`f : U \longrightarrow X` into a Hausdorff space and a compact $`K \subseteq U`, the map of pairs
$`(U, U \setminus K) \longrightarrow (X, X \setminus f(K))` induced by {lean}`f` is an isomorphism
$`H^n(X, X \setminus f(K)) \cong H^n(U, U \setminus K)` on relative singular cohomology. -/
theorem isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map [T2Space X] {f : U ⟶ X}
    (hf : IsOpenEmbedding f) (K : Compacts U) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap f (mapsTo_compl_compacts_map hf.injective K)) n) :=
  TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding hf
    (S := (K : Set U)ᶜ) (T := (K.map f f.hom.continuous : Set X)ᶜ) _
    (fun x hx hK ↦ hx ⟨x, hK, rfl⟩)
    (K.map f f.hom.continuous).isCompact.isClosed.isOpen_compl
    (fun _ hy ↦ by obtain ⟨x, -, rfl⟩ := not_not.1 hy; exact Set.mem_range_self x) n

/-- *Excision at a point along an open embedding.* For an open embedding $`f : U \longrightarrow X`
into a Hausdorff space and $`x : U`, the map of pairs
$`(U, U \setminus \{x\}) \longrightarrow (X, X \setminus \{f(x)\})` induced by {lean}`f` is an
isomorphism $`H^n(X, X \setminus \{f(x)\}) \cong H^n(U, U \setminus \{x\})` on relative singular
cohomology: the case $`K = \{x\}` of
{name}`TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map`. -/
theorem isIso_singularCohomologyMap_ofSubsetMap_compl_singleton [T2Space X] {f : U ⟶ X}
    (hf : IsOpenEmbedding f) (x : U) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (B := {x}ᶜ) (B' := {f x}ᶜ) f fun _ hy h ↦ hy (hf.injective h)) n) := by
  -- The image `f '' {x}` of the compact set is `{f x}` only propositionally, so the excision
  -- theorem is stated for a set `T` equal to `{f x}`, which is then substituted.
  obtain ⟨T, hT, hTiso⟩ : ∃ T : Set X, T = {f x} ∧ ∀ hm,
      IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopPair.ofSubsetMap (B := {x}ᶜ) (B' := Tᶜ) f hm) n) :=
    ⟨_, Set.image_singleton, fun _ ↦ isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map
      hf {x} n⟩
  subst hT
  exact hTiso _

/-- For compact sets $`K \subseteq L` of {lean}`U`, restricting along the identity commutes with the
excision maps of an injective $`f : U \longrightarrow X`. -/
private lemma ofSubsetMap_id_comp_ofSubsetMap_compl_compacts_map {f : U ⟶ X}
    (hf : Function.Injective f) {K L : Compacts U} (h : K ≤ L) :
    TopPair.ofSubsetMap (𝟙 U) (mapsTo_id_compl_compacts h) ≫
        TopPair.ofSubsetMap f (mapsTo_compl_compacts_map hf K) =
      TopPair.ofSubsetMap f (mapsTo_compl_compacts_map hf L) ≫
        TopPair.ofSubsetMap (𝟙 X)
          (mapsTo_id_compl_compacts (Compacts.map_mono f f.hom.continuous h)) :=
  TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)

/-- The restriction $`H^n(X, X \setminus f(K)) \longrightarrow H^n(U, U \setminus K)` along an
injective map $`f : U \longrightarrow X`. For an open embedding into a Hausdorff space it is the
excision isomorphism {forward}`TopCat.singularCohomologyComplCompactsMapIso`. -/
abbrev singularCohomologyComplCompactsMap {f : U ⟶ X} (hf : Function.Injective f)
    (K : Compacts U) (n : ℕ) :
    (TopPair.ofSubset (K.map f f.hom.continuous : Set X)ᶜ).singularCohomology R k M n ⟶
      (TopPair.ofSubset (K : Set U)ᶜ).singularCohomology R k M n :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetMap f (mapsTo_compl_compacts_map hf K)) n

/-- Restricting along an injective {lean}`f` commutes with enlarging the compact set. -/
lemma compactSupportCohomologyι_singularCohomologyComplCompactsMap_singularCohomologyComplRestrict
    {f : U ⟶ X} (hf : Function.Injective f) {K L : Compacts U} (hKL : K ≤ L) {n : ℕ}
    (a : (TopPair.ofSubset (K.map f f.hom.continuous : Set X)ᶜ).singularCohomology R k M n) :
    compactSupportCohomologyι n L (singularCohomologyComplCompactsMap hf L n
        (singularCohomologyComplRestrict R k M (Compacts.map_mono f f.hom.continuous hKL) n a)) =
      compactSupportCohomologyι n K (singularCohomologyComplCompactsMap hf K n a) := by
  rw [← singularCohomologyMap_comp_compactSupportCohomologyι_apply n hKL]
  simp only [← TopPair.singularCohomologyMap_comp_apply,
    ofSubsetMap_id_comp_ofSubsetMap_compl_compacts_map hf hKL]

/-! ### Classes supported in the image of an open embedding -/

/-- Restricting a class of $`H^n(X, X \setminus S)` along {lean}`f` to $`H^n(U, U \setminus K)` and
passing to $`H^n_c(U)` does not depend on the compact $`K \subseteq U` with $`S \subseteq f(K)`. -/
private lemma compactSupportCohomologyι_singularCohomologyComplCompactsMap_restrict_eq
    {f : U ⟶ X} (hf : Function.Injective f) {S : Set X} {K L : Compacts U}
    (hK : S ⊆ (K.map f f.hom.continuous : Set X)) (hL : S ⊆ (L.map f f.hom.continuous : Set X))
    {n : ℕ} (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    compactSupportCohomologyι n K (singularCohomologyComplCompactsMap hf K n
        (singularCohomologyComplRestrict R k M hK n a)) =
      compactSupportCohomologyι n L (singularCohomologyComplCompactsMap hf L n
        (singularCohomologyComplRestrict R k M hL n a)) := by
  have key {K L : Compacts U} (hKL : K ≤ L) (hK : S ⊆ (K.map f f.hom.continuous : Set X))
      (hL : S ⊆ (L.map f f.hom.continuous : Set X)) :
      compactSupportCohomologyι n K (singularCohomologyComplCompactsMap hf K n
          (singularCohomologyComplRestrict R k M hK n a)) =
        compactSupportCohomologyι n L (singularCohomologyComplCompactsMap hf L n
          (singularCohomologyComplRestrict R k M hL n a)) := by
    rw [←
      compactSupportCohomologyι_singularCohomologyComplCompactsMap_singularCohomologyComplRestrict
        hf hKL, singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict]
    exact Compacts.map_mono f f.hom.continuous hKL
  rw [key le_sup_left hK (hK.trans (Compacts.map_mono f f.hom.continuous le_sup_left)),
    key le_sup_right hL (hL.trans (Compacts.map_mono f f.hom.continuous le_sup_right))]

variable (R k M) in
/-- The class in $`H^n_c(U)` of a class of $`H^n(X, X \setminus S)`, for a compact set {lean}`S` in
the image of an open embedding $`f : U \longrightarrow X`: the restriction along {lean}`f` to
$`H^n(U, U \setminus f^{-1}(S))`, followed by the map into $`H^n_c(U)`. Extending it back along
{lean}`f` gives the class in $`H^n_c(X)`
({forward}`TopCat.compactSupportCohomologyRestrict_comp_extend`). -/
def compactSupportCohomologyRestrict {f : U ⟶ X} (hf : IsOpenEmbedding f) {S : Set X}
    (hS : IsCompact S) (hSf : S ⊆ Set.range f) (n : ℕ) :
    (TopPair.ofSubset Sᶜ).singularCohomology R k M n ⟶ U.compactSupportCohomology R k M n :=
  singularCohomologyComplRestrict R k M (hf.subset_map_preimageCompacts hS hSf) n ≫
    singularCohomologyComplCompactsMap hf.injective _ n ≫ compactSupportCohomologyι n _

/-- {name}`TopCat.compactSupportCohomologyRestrict` may be computed through any compact
$`K \subseteq U` with $`S \subseteq f(K)`. -/
lemma compactSupportCohomologyRestrict_apply {f : U ⟶ X} (hf : IsOpenEmbedding f) {S : Set X}
    (hS : IsCompact S) (hSf : S ⊆ Set.range f) {K : Compacts U}
    (hK : S ⊆ (K.map f f.hom.continuous : Set X)) {n : ℕ}
    (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    compactSupportCohomologyRestrict R k M hf hS hSf n a =
      compactSupportCohomologyι n K (singularCohomologyComplCompactsMap hf.injective K n
        (singularCohomologyComplRestrict R k M hK n a)) := by
  rw [compactSupportCohomologyRestrict, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact compactSupportCohomologyι_singularCohomologyComplCompactsMap_restrict_eq hf.injective _ _ a

variable (R k M) in
/-- {name}`TopCat.compactSupportCohomologyRestrict` is compatible with enlarging the compact set. -/
@[reassoc, elementwise]
lemma singularCohomologyComplRestrict_compactSupportCohomologyRestrict {f : U ⟶ X}
    (hf : IsOpenEmbedding f) {S T : Set X} (hS : IsCompact S) (hSf : S ⊆ Set.range f)
    (hT : IsCompact T) (hTf : T ⊆ Set.range f) (hST : S ⊆ T) (n : ℕ) :
    singularCohomologyComplRestrict R k M hST n ≫
        compactSupportCohomologyRestrict R k M hf hT hTf n =
      compactSupportCohomologyRestrict R k M hf hS hSf n :=
  ConcreteCategory.ext_apply fun a ↦ by
    rw [ConcreteCategory.comp_apply,
      compactSupportCohomologyRestrict_apply hf hT hTf
        (hf.subset_map_preimageCompacts hT hTf),
      compactSupportCohomologyRestrict_apply hf hS hSf
        (hST.trans (hf.subset_map_preimageCompacts hT hTf))]
    simp only [singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict]

variable [T2Space X]

variable (R k M) in
/-- The excision isomorphism $`H^n(X, X \setminus f(K)) \cong H^n(U, U \setminus K)` for an open
embedding $`f : U \longrightarrow X` into a Hausdorff space and a compact $`K \subseteq U`, the map
induced by {lean}`f`. -/
def singularCohomologyComplCompactsMapIso {f : U ⟶ X} (hf : IsOpenEmbedding f)
    (K : Compacts U) (n : ℕ) :
    (TopPair.ofSubset (K.map f f.hom.continuous : Set X)ᶜ).singularCohomology R k M n ≅
      (TopPair.ofSubset (K : Set U)ᶜ).singularCohomology R k M n :=
  @asIso _ _ _ _ _ (isIso_singularCohomologyMap_ofSubsetMap_compl_compacts_map hf K n)

@[simp]
lemma singularCohomologyComplCompactsMapIso_hom {f : U ⟶ X} (hf : IsOpenEmbedding f)
    (K : Compacts U) (n : ℕ) :
    (singularCohomologyComplCompactsMapIso R k M hf K n).hom =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap f (mapsTo_compl_compacts_map hf.injective K)) n :=
  (rfl)

/-- The excision isomorphisms are natural in the compact set: for $`K \subseteq L` they commute with
the restrictions $`H^n(X, X \setminus f(K)) \longrightarrow H^n(X, X \setminus f(L))` and
$`H^n(U, U \setminus K) \longrightarrow H^n(U, U \setminus L)`. -/
@[reassoc]
lemma singularCohomologyComplCompactsMapIso_hom_naturality {f : U ⟶ X} (hf : IsOpenEmbedding f)
    {K L : Compacts U} (h : K ≤ L) (n : ℕ) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_compl_compacts (Compacts.map_mono f f.hom.continuous h))) n ≫
      (singularCohomologyComplCompactsMapIso R k M hf L n).hom =
    (singularCohomologyComplCompactsMapIso R k M hf K n).hom ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 U) (mapsTo_id_compl_compacts h)) n := by
  simp only [singularCohomologyComplCompactsMapIso_hom, ← TopPair.singularCohomologyMap_comp]
  rw [ofSubsetMap_id_comp_ofSubsetMap_compl_compacts_map hf.injective h]

/-- The inverse excision isomorphisms are natural in the compact set. -/
@[reassoc]
lemma singularCohomologyComplCompactsMapIso_inv_naturality {f : U ⟶ X} (hf : IsOpenEmbedding f)
    {K L : Compacts U} (h : K ≤ L) (n : ℕ) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 U) (mapsTo_id_compl_compacts h)) n ≫
      (singularCohomologyComplCompactsMapIso R k M hf L n).inv =
    (singularCohomologyComplCompactsMapIso R k M hf K n).inv ≫
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (mapsTo_id_compl_compacts (Compacts.map_mono f f.hom.continuous h))) n := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    singularCohomologyComplCompactsMapIso_hom_naturality hf h n]

/-- The excision isomorphism of a composite of open embeddings $`f : U \longrightarrow Y` and
$`g : Y \longrightarrow X` is the composite of the excision isomorphisms of {lean}`g` along $`f(K)`
and of {lean}`f` along {lean}`K`, after the restriction from $`g(f(K))` to the equal compact set
$`(g \circ f)(K)`. -/
@[reassoc]
lemma singularCohomologyComplCompactsMapIso_hom_comp [T2Space Y] {f : U ⟶ Y} {g : Y ⟶ X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hfg : IsOpenEmbedding (f ≫ g))
    (K : Compacts U) (hle : K.map (f ≫ g) (f ≫ g).hom.continuous ≤
      (K.map f f.hom.continuous).map g g.hom.continuous) (n : ℕ) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl_compacts hle)) n ≫
        (singularCohomologyComplCompactsMapIso R k M hg (K.map f f.hom.continuous) n).hom ≫
          (singularCohomologyComplCompactsMapIso R k M hf K n).hom =
      (singularCohomologyComplCompactsMapIso R k M hfg K n).hom := by
  simp only [singularCohomologyComplCompactsMapIso_hom, ← TopPair.singularCohomologyMap_comp]
  rw [← TopPair.ofSubsetMap_comp, TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
    (mapsTo_compl_compacts_map hfg.injective K) (Category.comp_id _)]
  exact fun x hx ↦
    mapsTo_compl_compacts_map hg.injective _ (mapsTo_compl_compacts_map hf.injective K hx)

/-- The inverse excision isomorphisms of open embeddings $`f : U \longrightarrow Y` and
$`g : Y \longrightarrow X` compose to the inverse excision isomorphism of $`f \gg g`, followed by
the restriction from $`(g \circ f)(K)` to the equal compact set $`g(f(K))`. -/
@[reassoc]
lemma singularCohomologyComplCompactsMapIso_inv_comp [T2Space Y] {f : U ⟶ Y} {g : Y ⟶ X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hfg : IsOpenEmbedding (f ≫ g))
    (K : Compacts U) (hle : K.map (f ≫ g) (f ≫ g).hom.continuous ≤
      (K.map f f.hom.continuous).map g g.hom.continuous) (n : ℕ) :
    (singularCohomologyComplCompactsMapIso R k M hf K n).inv ≫
        (singularCohomologyComplCompactsMapIso R k M hg (K.map f f.hom.continuous) n).inv =
      (singularCohomologyComplCompactsMapIso R k M hfg K n).inv ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl_compacts hle)) n := by
  rw [Iso.eq_inv_comp, ← singularCohomologyComplCompactsMapIso_hom_comp hf hg hfg K hle n]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The *extension* $`f_! : H^n_c(U) \longrightarrow H^n_c(X)` of compactly supported classes along
an open embedding $`f : U \longrightarrow X` into a Hausdorff space. A class of
$`H^n(U, U \setminus K)` is carried to $`H^n(X, X \setminus f(K))` by the inverse of the excision
isomorphism {name}`TopCat.singularCohomologyComplCompactsMapIso`: on cohomology classes, this is the
extension by zero of a class supported in $`K`. -/
def compactSupportCohomologyExtend {f : U ⟶ X} (hf : IsOpenEmbedding f) (n : ℕ) :
    U.compactSupportCohomology R k M n ⟶ X.compactSupportCohomology R k M n :=
  compactSupportCohomologyDesc
    (fun K ↦ (singularCohomologyComplCompactsMapIso R k M hf K n).inv ≫
      compactSupportCohomologyι n (K.map f f.hom.continuous))
    (fun K L h ↦ by
      rw [singularCohomologyComplCompactsMapIso_inv_naturality_assoc hf h n,
        singularCohomologyMap_comp_compactSupportCohomologyι n
          (Compacts.map_mono f f.hom.continuous h)])

/-- On $`H^n(U, U \setminus K)`, the extension along an open embedding {lean}`f` is the inverse of
excision followed by the map into $`H^n_c(X)` from $`H^n(X, X \setminus f(K))`. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyι_comp_extend {f : U ⟶ X} (hf : IsOpenEmbedding f) (n : ℕ)
    (K : Compacts U) :
    compactSupportCohomologyι n K ≫
        compactSupportCohomologyExtend (R := R) (k := k) (M := M) hf n =
      (singularCohomologyComplCompactsMapIso R k M hf K n).inv ≫
        compactSupportCohomologyι n (K.map f f.hom.continuous) :=
  compactSupportCohomologyι_desc _ _ K

/-- The characteristic property of the extension along an open embedding $`f : U \longrightarrow X`:
a class of $`H^n(X, X \setminus f(K))`, restricted to $`H^n(U, U \setminus K)` and extended back, is
the original class with compact support. -/
@[reassoc]
lemma singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend {f : U ⟶ X}
    (hf : IsOpenEmbedding f) (n : ℕ) (K : Compacts U) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap f (mapsTo_compl_compacts_map hf.injective K)) n ≫
      compactSupportCohomologyι n K ≫
        compactSupportCohomologyExtend (R := R) (k := k) (M := M) hf n =
      compactSupportCohomologyι n (K.map f f.hom.continuous) := by
  rw [compactSupportCohomologyι_comp_extend,
    ← singularCohomologyComplCompactsMapIso_hom (R := R) (k := k) (M := M) hf K n,
    Iso.hom_inv_id_assoc]

/-- Extension along the identity is the identity. -/
@[simp]
lemma compactSupportCohomologyExtend_id (n : ℕ)
    (h : IsOpenEmbedding (𝟙 X) := by simpa using IsOpenEmbedding.id) :
    compactSupportCohomologyExtend (R := R) (k := k) (M := M) h n = 𝟙 _ := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [compactSupportCohomologyι_comp_extend, Category.comp_id, Iso.inv_comp_eq,
    singularCohomologyComplCompactsMapIso_hom]
  exact (singularCohomologyMap_comp_compactSupportCohomologyι n
    fun x hx ↦ SetLike.mem_coe.1 (by simpa using hx)).symm

/-- Extension along open embeddings is functorial: $`(g \circ f)_! = g_! \circ f_!`. -/
@[reassoc]
lemma compactSupportCohomologyExtend_comp [T2Space Y] {f : U ⟶ Y} {g : Y ⟶ X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (n : ℕ)
    (hfg : IsOpenEmbedding (f ≫ g) := by simpa using hg.comp hf) :
    compactSupportCohomologyExtend (R := R) (k := k) (M := M) hfg n =
      compactSupportCohomologyExtend hf n ≫ compactSupportCohomologyExtend hg n := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  have hle : K.map (f ≫ g) (f ≫ g).hom.continuous ≤
      (K.map f f.hom.continuous).map g g.hom.continuous := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨f y, ⟨y, hy, rfl⟩, rfl⟩
  have hcomp := singularCohomologyComplCompactsMapIso_hom_comp (R := R) (k := k) (M := M)
    hf hg hfg K hle n
  simp only [compactSupportCohomologyι_comp_extend, compactSupportCohomologyι_comp_extend_assoc,
    ← singularCohomologyMap_comp_compactSupportCohomologyι n hle, ← hcomp, Iso.inv_comp_eq,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Extensions along equal open embeddings are equal. -/
lemma compactSupportCohomologyExtend_congr {f g : U ⟶ X} (h : f = g)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (n : ℕ) :
    compactSupportCohomologyExtend (R := R) (k := k) (M := M) hf n =
      compactSupportCohomologyExtend hg n := by
  subst h
  rfl

/-- Extension along a homeomorphism is an isomorphism; its inverse is the extension along the
inverse homeomorphism. -/
lemma isIso_compactSupportCohomologyExtend [T2Space U] {f : U ⟶ X} [IsIso f]
    (hf : IsOpenEmbedding f) (n : ℕ) :
    IsIso (compactSupportCohomologyExtend (R := R) (k := k) (M := M) hf n) := by
  have hg : IsOpenEmbedding (inv f) := (homeoOfIso (asIso f)).symm.isOpenEmbedding
  refine ⟨compactSupportCohomologyExtend hg n, ?_, ?_⟩
  · rw [← compactSupportCohomologyExtend_comp hf hg n (by simpa using IsOpenEmbedding.id),
      compactSupportCohomologyExtend_congr (IsIso.hom_inv_id f) _
        (by simpa using IsOpenEmbedding.id),
      compactSupportCohomologyExtend_id]
  · rw [← compactSupportCohomologyExtend_comp hg hf n (by simpa using IsOpenEmbedding.id),
      compactSupportCohomologyExtend_congr (IsIso.inv_hom_id f) _
        (by simpa using IsOpenEmbedding.id),
      compactSupportCohomologyExtend_id]

variable (R k M) in
/-- *Cohomology with compact supports is invariant under homeomorphisms*: a homeomorphism
{lean}`e : U ≃ₜ X` induces an isomorphism $`H^n_c(U) \cong H^n_c(X)`, the extension along {lean}`e`.
-/
def compactSupportCohomologyIsoOfHomeomorph [T2Space U] (e : U ≃ₜ X) (n : ℕ) :
    U.compactSupportCohomology R k M n ≅ X.compactSupportCohomology R k M n :=
  have := isIso_compactSupportCohomologyExtend (R := R) (k := k) (M := M)
    (f := (isoOfHomeo e).hom) e.isOpenEmbedding n
  asIso (compactSupportCohomologyExtend (f := (isoOfHomeo e).hom) e.isOpenEmbedding n)

/-- The isomorphism induced by a homeomorphism is the extension along it. -/
@[simp]
lemma compactSupportCohomologyIsoOfHomeomorph_hom [T2Space U] (e : U ≃ₜ X) (n : ℕ) :
    (compactSupportCohomologyIsoOfHomeomorph R k M e n).hom =
      compactSupportCohomologyExtend (f := (isoOfHomeo e).hom) e.isOpenEmbedding n :=
  (rfl)

variable (R k M) in
/-- The class in $`H^n_c(U)` of a class of $`H^n(X, X \setminus S)` restricted along {lean}`f`,
extended back along {lean}`f`, is the class in $`H^n_c(X)`. -/
@[reassoc, elementwise]
lemma compactSupportCohomologyRestrict_comp_extend {f : U ⟶ X} (hf : IsOpenEmbedding f)
    {S : Set X} (hS : IsCompact S) (hSf : S ⊆ Set.range f) (n : ℕ) :
    compactSupportCohomologyRestrict R k M hf hS hSf n ≫ compactSupportCohomologyExtend hf n =
      compactSupportCohomologyι n ⟨S, hS⟩ := by
  simp only [compactSupportCohomologyRestrict, Category.assoc,
    singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend]
  exact singularCohomologyMap_comp_compactSupportCohomologyι n (K := ⟨S, hS⟩)
    (hf.subset_map_preimageCompacts hS hSf)

/-- A class of $`H^n(X, X \setminus K)` with {lean}`K` inside the image of an open embedding
$`f : U \longrightarrow X` is, with compact support, the extension of a compactly supported class of
{lean}`U`. -/
theorem exists_compactSupportCohomologyExtend_eq {f : U ⟶ X} (hf : IsOpenEmbedding f) {n : ℕ}
    {K : Compacts X} (hK : (K : Set X) ⊆ Set.range f)
    (y : (TopPair.ofSubset (K : Set X)ᶜ).singularCohomology R k M n) :
    ∃ z, compactSupportCohomologyExtend hf n z = compactSupportCohomologyι n K y :=
  ⟨_, compactSupportCohomologyRestrict_comp_extend_apply R k M hf K.isCompact hK n y⟩

/-- A class of $`H^n(U, U \setminus K)` vanishes with compact support in {lean}`U` once its excision
to $`H^n(X, X \setminus f(K))` along an open embedding $`f : U \longrightarrow X` restricts to zero
in $`H^n(X, X \setminus L)` for a compact {lean}`L` inside the image of {lean}`f`. -/
theorem compactSupportCohomologyι_eq_zero_of_restrict_eq_zero {f : U ⟶ X}
    (hf : IsOpenEmbedding f) {n : ℕ} {K : Compacts U}
    (y : (TopPair.ofSubset (K : Set U)ᶜ).singularCohomology R k M n) {L : Compacts X}
    (hKL : K.map f f.hom.continuous ≤ L) (hL : (L : Set X) ⊆ Set.range f)
    (hy : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl_compacts hKL))
      n ((singularCohomologyComplCompactsMapIso R k M hf K n).inv y) = 0) :
    compactSupportCohomologyι n K y = 0 := by
  let L' := hf.preimageCompacts L.isCompact hL
  have hKL' : K ≤ L' := by
    intro x hx
    rw [← SetLike.mem_coe, IsInducing.coe_preimageCompacts]
    exact hKL ⟨x, hx, rfl⟩
  have hLL' : L ≤ L'.map f f.hom.continuous := hf.subset_map_preimageCompacts L.isCompact hL
  rw [compactSupportCohomologyι_eq_zero_iff]
  refine ⟨L', hKL', ?_⟩
  have h := ConcreteCategory.congr_hom (singularCohomologyComplCompactsMapIso_inv_naturality
    (R := R) (k := k) (M := M) hf hKL' n) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← singularCohomologyMap_ofSubsetMap_id_trans hKL hLL', ConcreteCategory.comp_apply, hy,
    map_zero] at h
  have h' := congr((singularCohomologyComplCompactsMapIso R k M hf L' n).hom $h)
  rwa [Iso.inv_hom_id_apply, map_zero] at h'

/-- A class of $`H^n(Z, Z \setminus i(K'))`, restricted to $`H^n(U, U \setminus K')` along an open
embedding $`i = g \gg f` and extended to {lean}`X` along {lean}`g`, is the class restricted along
{lean}`f` from the larger compact set $`f(K) \supseteq i(K')`. -/
lemma compactSupportCohomologyExtend_compactSupportCohomologyι_singularCohomologyComplCompactsMap
    {Z : TopCat.{v}} {f : X ⟶ Z} {g : U ⟶ X} {i : U ⟶ Z} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hi : IsOpenEmbedding i) (hgf : g ≫ f = i) {K' : Compacts U}
    {K : Compacts X} (hK'K : (K'.map i i.hom.continuous : Set Z) ⊆ K.map f f.hom.continuous)
    {n : ℕ}
    (z : (TopPair.ofSubset (K'.map i i.hom.continuous : Set Z)ᶜ).singularCohomology R k M n) :
    compactSupportCohomologyExtend hg n
        (compactSupportCohomologyι n K' (singularCohomologyComplCompactsMap hi.injective K' n z)) =
      compactSupportCohomologyι n K (singularCohomologyComplCompactsMap hf.injective K n
        (singularCohomologyComplRestrict R k M hK'K n z)) := by
  have hset : ((K'.map g g.hom.continuous).map f f.hom.continuous : Set Z) =
      K'.map i i.hom.continuous := by
    simp only [Compacts.coe_map, ← hgf, TopCat.hom_comp, ContinuousMap.coe_comp, Set.image_comp]
  have hle : K'.map g g.hom.continuous ≤ K := fun x hx ↦ by
    have hx' : f x ∈ ((K'.map g g.hom.continuous).map f f.hom.continuous : Set Z) :=
      Set.mem_image_of_mem f hx
    rw [hset] at hx'
    simpa [hf.injective.mem_set_image] using hK'K hx'
  have hz : singularCohomologyComplCompactsMap hi.injective K' n z =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap g
        (mapsTo_compl_compacts_map hg.injective K')) n
        (singularCohomologyComplCompactsMap hf.injective _ n
          (singularCohomologyComplRestrict R k M hset.ge n z)) := by
    have hpair : (TopPair.ofSubsetMap g (mapsTo_compl_compacts_map hg.injective K') ≫
          TopPair.ofSubsetMap f (mapsTo_compl_compacts_map hf.injective _)) ≫
          TopPair.ofSubsetMap (𝟙 Z) (mapsTo_id_compl hset.ge) =
        TopPair.ofSubsetMap i (mapsTo_compl_compacts_map hi.injective K') := by
      rw [TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := g ≫ f) _ _
          (fun _ hx ↦ mapsTo_compl_compacts_map hf.injective _
            (mapsTo_compl_compacts_map hg.injective K' hx)) rfl]
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by rw [Category.comp_id, hgf])
    rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
      hpair]
  rw [hz, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    singularCohomologyMap_comp_compactSupportCohomologyι_comp_extend,
    ← compactSupportCohomologyι_singularCohomologyComplCompactsMap_singularCohomologyComplRestrict
      hf.injective hle,
    singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict hset.ge
      (Compacts.map_mono f f.hom.continuous hle)]

variable (R k M) in
/-- Every class with compact support on {lean}`U` is {name}`TopCat.compactSupportCohomologyRestrict`
of a class supported in a compact set inside the image of {lean}`f`. -/
lemma exists_compactSupportCohomologyRestrict_eq {f : U ⟶ X} (hf : IsOpenEmbedding f) {n : ℕ}
    (y : U.compactSupportCohomology R k M n) :
    ∃ (S : Set X) (hS : IsCompact S) (hSf : S ⊆ Set.range f)
      (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n),
        compactSupportCohomologyRestrict R k M hf hS hSf n a = y := by
  obtain ⟨K, -, y, rfl⟩ := exists_compactSupportCohomologyι_eq y ⊥
  have hy : singularCohomologyComplCompactsMap hf.injective K n
      ((singularCohomologyComplCompactsMapIso R k M hf K n).inv y) = y :=
    (singularCohomologyComplCompactsMapIso R k M hf K n).inv_hom_id_apply y
  have hKf : (K.map f f.hom.continuous : Set X) ⊆ Set.range f := Set.image_subset_range _ _
  refine ⟨K.map f f.hom.continuous, (K.map f f.hom.continuous).isCompact, hKf,
    (singularCohomologyComplCompactsMapIso R k M hf K n).inv y, ?_⟩
  rw [compactSupportCohomologyRestrict_apply hf _ _ (K := K) subset_rfl,
    singularCohomologyComplRestrict, TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id,
    ModuleCat.id_apply, hy]

/-- {name}`TopCat.compactSupportCohomologyRestrict` vanishes on a class only if the class vanishes
on a larger compact set inside the image of {lean}`f`. -/
lemma exists_singularCohomologyComplRestrict_eq_zero_of_compactSupportCohomologyRestrict_eq_zero
    {f : U ⟶ X} (hf : IsOpenEmbedding f) {S : Set X} (hS : IsCompact S) (hSf : S ⊆ Set.range f)
    {n : ℕ} (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n)
    (ha : compactSupportCohomologyRestrict R k M hf hS hSf n a = 0) :
    ∃ (T : Set X) (_ : IsCompact T) (_ : T ⊆ Set.range f) (hST : S ⊆ T),
      singularCohomologyComplRestrict R k M hST n a = 0 := by
  rw [compactSupportCohomologyRestrict_apply hf hS hSf
    (hf.subset_map_preimageCompacts hS hSf), compactSupportCohomologyι_eq_zero_iff] at ha
  obtain ⟨L, hKL, hL⟩ := ha
  have hLf : (L.map f f.hom.continuous : Set X) ⊆ Set.range f := Set.image_subset_range _ _
  refine ⟨L.map f f.hom.continuous, (L.map f f.hom.continuous).isCompact, hLf,
    (hf.subset_map_preimageCompacts hS hSf).trans (Compacts.map_mono f f.hom.continuous hKL), ?_⟩
  have hinj : Function.Injective
      (singularCohomologyComplCompactsMap (R := R) (k := k) (M := M) hf.injective L n) :=
    (singularCohomologyComplCompactsMapIso R k M hf L n).toLinearEquiv.injective
  have hnat := ConcreteCategory.congr_hom (singularCohomologyComplCompactsMapIso_hom_naturality
    (R := R) (k := k) (M := M) hf hKL n)
    (singularCohomologyComplRestrict R k M (hf.subset_map_preimageCompacts hS hSf) n a)
  simp only [ConcreteCategory.comp_apply, singularCohomologyComplCompactsMapIso_hom] at hnat
  apply hinj
  rw [map_zero, ← singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict
    (hf.subset_map_preimageCompacts hS hSf) (Compacts.map_mono f f.hom.continuous hKL)]
  exact hnat.trans hL

omit [T2Space X] in
variable (R k M) in
/-- {name}`TopCat.compactSupportCohomologyRestrict` along a composite open embedding $`i = g \gg f`,
followed by extension along {lean}`g`, is {name}`TopCat.compactSupportCohomologyRestrict` along
{lean}`f` of the restriction to a larger compact set. -/
lemma compactSupportCohomologyExtend_compactSupportCohomologyRestrict_of_comp_eq
    {W : TopCat.{v}} [T2Space U] {f : U ⟶ X} {g : W ⟶ U} {i : W ⟶ X} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hi : IsOpenEmbedding i) (hgf : g ≫ f = i) {S T : Set X}
    (hS : IsCompact S) (hSi : S ⊆ Set.range i) (hT : IsCompact T) (hTf : T ⊆ Set.range f)
    (hST : S ⊆ T) {n : ℕ} (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    compactSupportCohomologyExtend hg n (compactSupportCohomologyRestrict R k M hi hS hSi n a) =
      compactSupportCohomologyRestrict R k M hf hT hTf n
        (singularCohomologyComplRestrict R k M hST n a) := by
  have hsub : ((hi.preimageCompacts hS hSi).map i i.hom.continuous : Set X) ⊆
      (hf.preimageCompacts hT hTf).map f f.hom.continuous := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Compacts.carrier_eq_coe, IsInducing.coe_preimageCompacts] at hy
    exact hf.subset_map_preimageCompacts hT hTf (hST hy)
  rw [compactSupportCohomologyRestrict_apply hi hS hSi
      (hi.subset_map_preimageCompacts hS hSi),
    compactSupportCohomologyExtend_compactSupportCohomologyι_singularCohomologyComplCompactsMap
      hf hg hi hgf hsub,
    compactSupportCohomologyRestrict_apply hf hT hTf
      (hf.subset_map_preimageCompacts hT hTf),
    singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict,
    singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict]

end TopCat
