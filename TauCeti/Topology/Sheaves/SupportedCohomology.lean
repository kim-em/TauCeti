/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Closeds
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
public import TauCeti.Topology.Sheaves.Flasque.Basic
public import TauCeti.Topology.Sheaves.Stalks.Support
import Mathlib.Algebra.Category.Grp.FilteredColimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Sheaf cohomology with closed supports

Let $`F` be a sheaf of abelian groups on a topological space $`X`, let $`W` be an open subset and
let $`S` be a closed subset. The sections of $`F` over $`W` _supported in $`S`_ are those whose
restriction to $`W \setminus S` vanishes; they form the subgroup $`\Gamma_S(W, F)` of $`F(W)`, and a
morphism of sheaves maps supported sections to supported sections.

The cohomology of $`F` on $`W` with supports in $`S` is the relative cohomology
$`H_S^n(W, F) = H^n(W, W \setminus S; F) = \operatorname{Ext}^n(\mathbb{Z}_{W, W \setminus S}, F)`
of the inclusion $`W \setminus S \longrightarrow W` ({name}`CategoryTheory.Sheaf.relativeH'`), where
$`\mathbb{Z}_{W, W \setminus S}` is the cokernel of the map of free abelian sheaves
$`\mathbb{Z}_{W \setminus S} \longrightarrow \mathbb{Z}_W`. In degree zero it is $`\Gamma_S(W, F)`,
and the long exact sequence of the pair is the support sequence

$`\cdots \longrightarrow H_S^n(W, F) \longrightarrow H^n(W, F) \longrightarrow H^n(W \setminus S, F) \longrightarrow H_S^{n+1}(W, F) \longrightarrow \cdots`

({name}`CategoryTheory.Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map`,
{name (full := CategoryTheory.Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ)}`relativeH'.exact_cohomologyPresheaf_map_δ`
and {name (full := CategoryTheory.Sheaf.relativeH'.exact_δ_toH')}`relativeH'.exact_δ_toH'`). Flasque
sheaves have no cohomology with supports in positive degrees; this is the acyclicity input for
computing cohomology with supports by flasque resolutions.

For closed subsets $`Z \le S`, the triple
$`W \setminus S \longrightarrow W \setminus Z \longrightarrow W` gives the long exact sequence of
supports

$`\cdots \longrightarrow H_Z^n(W, F) \longrightarrow H_S^n(W, F) \longrightarrow H_S^n(W \setminus Z, F) \longrightarrow H_Z^{n+1}(W, F) \longrightarrow \cdots`,

whose first map enlarges the support and whose second map is restriction to $`W \setminus Z`.

For opens $`W' \le W`, the inclusion of pairs
$`(W', W' \setminus S) \longrightarrow (W, W \setminus S)` induces restriction maps
$`H_S^n(W, F) \longrightarrow H_S^n(W', F)`, which make $`W \mapsto H_S^n(W, F)` a presheaf;
sheafifying it gives the local cohomology sheaves of $`F` with supports in $`S`
({module -checked}`TauCeti.Topology.Sheaves.LocalCohomology.Basic`). On an open $`W` disjoint from
$`S` the inclusion $`W \setminus S \longrightarrow W` is an isomorphism, so $`H_S^n(W, F) = 0`.
_Excision_ says that cohomology with supports in $`S` only depends on a neighbourhood of $`S`: if
$`S \cap W \subseteq W'`, restriction is an isomorphism $`H_S^n(W, F) \simeq_{+} H_S^n(W', F)`. The
proof shows that the map of relative free sheaves
$`\mathbb{Z}_{W', W' \setminus S} \longrightarrow \mathbb{Z}_{W, W \setminus S}` is already an
isomorphism, by the Yoneda criterion
{name}`TauCeti.CategoryTheory.isIso_relativeFreeYonedaSheafMap_iff`: a section over $`W'` supported
in $`S` glues with zero on $`W \setminus S` to a unique section over $`W` supported in $`S`.

## Main declarations

* {forward_lean}`CategoryTheory.Sheaf.supportedSections F S W`: the sections $`\Gamma_S(W, F)` of
  $`F` over $`W` supported in $`S`;
* {forward_lean}`CategoryTheory.Sheaf.supportedH F S W n`: the cohomology $`H_S^n(W, F)` of $`F` on
  $`W` with supports in $`S`;
* {forward}`CategoryTheory.Sheaf.supportedHZeroEquiv`: $`H_S^0(W, F) \simeq_{+} \Gamma_S(W, F)`;
* {forward}`CategoryTheory.Sheaf.subsingleton_supportedH_of_le_compl`: $`H_S^n(W, F) = 0` when $`W`
  is disjoint from $`S`;
* {forward}`CategoryTheory.Sheaf.relativeH'.subsingleton_succ_of_isFlasque`: a flasque sheaf has no
  relative cohomology in positive degrees for an inclusion of opens; in particular it has no
  cohomology with supports in positive degrees.
* {forward}`CategoryTheory.Sheaf.relativeH'.extClass_postcomp_bijective_of_isFlasque`: dimension
  shifting, the connecting maps $`H^{n+1}(V, U; F_3) \longrightarrow H^{n+2}(V, U; F_1)` of a short
  exact sequence $`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0`
  with $`F_2` flasque are bijective;
* {forward}`CategoryTheory.Sheaf.supportedHRestrict`: the restriction map
  $`H_S^n(W, F) \longrightarrow H_S^n(W', F)` for $`W' \le W`, and
  {forward_lean}`CategoryTheory.Sheaf.supportedHPresheaf F S n`, the presheaf
  $`W \mapsto H_S^n(W, F)`;
* {forward}`CategoryTheory.Sheaf.relativeH'.mk₀_g_postcomp_bijective_of_isFlasque`: for such a
  sequence with $`F_1` flasque, the maps $`H^{n+1}(V, U; F_2) \longrightarrow H^{n+1}(V, U; F_3)`
  are bijective;
* {forward}`CategoryTheory.Sheaf.supportedHPresheafPostcomp`: the morphism of presheaves
  $`H_S^m(-, F) \longrightarrow H_S^k(-, G)` given by the Yoneda product with a class in
  $`\operatorname{Ext}^n(F, G)`, an isomorphism when the Yoneda products are bijective on every open
  ({forward}`CategoryTheory.Sheaf.isIso_supportedHPresheafPostcomp`);
* {forward}`CategoryTheory.Sheaf.supportedHPresheafδ`: the connecting morphism
  $`H_S^n(-, F_3) \longrightarrow H_S^{n+1}(-, F_1)` of presheaves attached to a short exact
  sequence $`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0`, an
  isomorphism in positive degrees when $`F_2` is flasque
  ({forward}`CategoryTheory.Sheaf.isIso_supportedHPresheafδ_succ`);
* {forward}`CategoryTheory.Sheaf.supportedHEquivOfSubset`: cohomology with supports in $`S` on an
  open $`W \subseteq S` is cohomology, $`H_S^n(W, F) \simeq_{+} H^n(W, F)`, for instance for
  $`S = X`;
* {forward}`CategoryTheory.Sheaf.existsUnique_mem_supportedSections_map_eq`: excision for sections
  supported in $`S`;
* {forward}`TopologicalSpace.Closeds.isIso_relativeFreeYonedaSheafMap_complInclusion`: excision for
  the relative free sheaves $`\mathbb{Z}_{W, W \setminus S}`;
* {forward}`CategoryTheory.Sheaf.supportedHExcisionEquiv`: excision
  $`H_S^n(W, F) \simeq_{+} H_S^n(W', F)` when $`S \cap W \subseteq W'`;
* {forward}`CategoryTheory.Sheaf.supportedHMap` and {forward}`CategoryTheory.Sheaf.supportedHδ`: for
  $`Z \le S`, the map $`H_Z^n(W, F) \longrightarrow H_S^n(W, F)` and the connecting map
  $`H_S^n(W \setminus Z, F) \longrightarrow H_Z^{n+1}(W, F)` of the long exact sequence of supports,
  whose exactness is {forward}`CategoryTheory.Sheaf.exact_supportedHMap_supportedHRestrict`,
  {forward}`CategoryTheory.Sheaf.exact_supportedHRestrict_supportedHδ` and
  {forward}`CategoryTheory.Sheaf.exact_supportedHδ_supportedHMap`.

## References

* A. Grothendieck, _Local cohomology_, Lecture Notes in Mathematics 41, §1.
* R. Hartshorne, _Algebraic Geometry_, Exercises III.2.3–2.4.
* M. Kashiwara and P. Schapira, _Sheaves on Manifolds_, §2.3 and §2.6.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

/-- The inclusion $`W \setminus S \longrightarrow W` of the complement of a closed subset {lean}`S`
in an open {lean}`W`. -/
abbrev TopologicalSpace.Closeds.complInclusion {X : TopCat.{u}} (S : Closeds X) (W : Opens X) :
    W ⊓ S.compl ⟶ W :=
  homOfLE inf_le_left

/-- The preimage of the complement $`W \setminus S` of a closed subset {lean}`S` in an open
{lean}`W` is the complement of the preimage of {lean}`S` in the preimage of {lean}`W`. -/
lemma TopologicalSpace.Closeds.map_inf_compl {X Y : TopCat.{u}} (f : X ⟶ Y) (S : Closeds Y)
    (W : Opens Y) :
    (Opens.map f).obj (W ⊓ S.compl) = (Opens.map f).obj W ⊓ (S.preimage f.hom.continuous).compl :=
  (rfl)

namespace CategoryTheory

namespace Sheaf

open Abelian

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

noncomputable section

/-- The sections of {lean}`F` over {lean}`W` supported in the closed subset {lean}`S`, that is,
whose restriction to $`W \setminus S` vanishes. -/
def supportedSections (S : Closeds X) (W : Opens X) : AddSubgroup (F.obj.obj (op W)) :=
  (F.obj.map (S.complInclusion W).op).hom.ker

@[simp]
lemma mem_supportedSections_iff {S : Closeds X} {W : Opens X} {s : F.obj.obj (op W)} :
    s ∈ F.supportedSections S W ↔ F.obj.map (S.complInclusion W).op s = 0 :=
  Iff.rfl

/-- A section is supported in {lean}`S` exactly when its support, the set of points at which its
germ is nonzero, lies in {lean}`S`. -/
lemma mem_supportedSections_iff_sectionSupport_subset {S : Closeds X} {W : Opens X}
    {s : F.obj.obj (op W)} : s ∈ F.supportedSections S W ↔
      TopCat.Presheaf.sectionSupport F.obj s ⊆ S :=
  TopCat.Presheaf.map_eq_zero_iff_sectionSupport_subset F S s

/-- A morphism of sheaves maps sections supported in {lean}`S` to sections supported in {lean}`S`.
-/
lemma map_mem_supportedSections {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : F ⟶ G) {S : Closeds X} {W : Opens X} {s : F.obj.obj (op W)}
    (hs : s ∈ F.supportedSections S W) : f.hom.app (op W) s ∈ G.supportedSections S W := by
  rw [mem_supportedSections_iff] at hs ⊢
  simp [← NatTrans.naturality_apply, hs]

/-- The restriction of a section supported in {lean}`S` to a smaller open is supported in {lean}`S`.
-/
lemma map_mem_supportedSections_of_le {S : Closeds X} {W' W : Opens X} (h : W' ≤ W)
    {s : F.obj.obj (op W)} (hs : s ∈ F.supportedSections S W) :
    F.obj.map (homOfLE h).op s ∈ F.supportedSections S W' := by
  rw [mem_supportedSections_iff] at hs ⊢
  -- both composites are the inclusion `W' ∖ S ⟶ W`
  simpa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] using
    congr(F.obj.map (homOfLE (inf_le_inf_right S.compl h)).op $hs)

/-- The cohomology $`H_S^n(W, F)` of {lean}`F` on {lean}`W` with supports in the closed subset
{lean}`S`: the relative cohomology of the inclusion $`W \setminus S \longrightarrow W`. -/
abbrev supportedH (S : Closeds X) (W : Opens X) (n : ℕ) : Type u :=
  F.relativeH' (S.complInclusion W) n

/-- Degree-zero cohomology with supports in {lean}`S` is the group of sections supported in
{lean}`S`. -/
def supportedHZeroEquiv (S : Closeds X) (W : Opens X) :
    F.supportedH S W 0 ≃+ F.supportedSections S W :=
  relativeH'.zeroEquiv F (S.complInclusion W)

@[simp]
lemma coe_supportedHZeroEquiv_apply (S : Closeds X) (W : Opens X) (x : F.supportedH S W 0) :
    (F.supportedHZeroEquiv S W x : F.obj.obj (op W)) =
      relativeH'.zeroEquiv F (S.complInclusion W) x :=
  (rfl)

/-- The restriction map $`H_S^n(W, F) \longrightarrow H_S^n(W', F)` of cohomology with supports in
{lean}`S` to a smaller open $`W' \le W`, induced by the inclusion of pairs
$`(W', W' \setminus S) \longrightarrow (W, W \setminus S)`. -/
def supportedHRestrict (S : Closeds X) {W' W : Opens X} (h : W' ≤ W) (n : ℕ) :
    F.supportedH S W n →+ F.supportedH S W' n :=
  relativeH'.map F (S.complInclusion W) (S.complInclusion W')
    (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl n

/-- Restriction of cohomology with supports is the map of relative cohomology induced by the
inclusion of pairs $`(W', W' \setminus S) \longrightarrow (W, W \setminus S)`. -/
lemma supportedHRestrict_apply (S : Closeds X) {W' W : Opens X} (h : W' ≤ W) {n : ℕ}
    (x : F.supportedH S W n) :
    F.supportedHRestrict S h n x =
      relativeH'.map F (S.complInclusion W) (S.complInclusion W')
        (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl n x :=
  (rfl)

@[simp]
lemma supportedHRestrict_self (S : Closeds X) (W : Opens X) {n : ℕ} (x : F.supportedH S W n) :
    F.supportedHRestrict S (le_refl W) n x = x :=
  -- `homOfLE` of a reflexivity proof is the identity of the thin category `Opens X`
  relativeH'.map_id F (S.complInclusion W) x

@[simp]
lemma supportedHRestrict_supportedHRestrict (S : Closeds X) {W'' W' W : Opens X} (h' : W'' ≤ W')
    (h : W' ≤ W) {n : ℕ} (x : F.supportedH S W n) :
    F.supportedHRestrict S h' n (F.supportedHRestrict S h n x) =
      F.supportedHRestrict S (h'.trans h) n x :=
  relativeH'.map_map F _ _ _ _ _ _ _ _ _ x

/-- Restriction of cohomology with supports commutes with the Yoneda product by an {name}`Ext` class
between coefficient sheaves, such as the map induced by a morphism of sheaves or the connecting
class of a short exact sequence of sheaves. -/
lemma supportedHRestrict_comp {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (S : Closeds X) {W' W : Opens X} (h : W' ≤ W) {m n k : ℕ} (x : F.supportedH S W m)
    (α : Ext F G n) (hk : m + n = k) :
    G.supportedHRestrict S h k (x.comp α hk) = (F.supportedHRestrict S h m x).comp α hk := by
  simp only [supportedHRestrict, relativeH'.map_apply]
  exact (Ext.comp_assoc _ _ _ (zero_add m) hk (by omega)).symm

/-- Under {name}`supportedHZeroEquiv`, restriction of degree-zero cohomology with supports is the
restriction of sections. -/
lemma coe_supportedHZeroEquiv_supportedHRestrict (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (x : F.supportedH S W 0) :
    (F.supportedHZeroEquiv S W' (F.supportedHRestrict S h 0 x) : F.obj.obj (op W')) =
      F.obj.map (homOfLE h).op (F.supportedHZeroEquiv S W x) :=
  relativeH'.coe_zeroEquiv_map F _ _ _ _ _ x

/-- The presheaf $`W \mapsto H_S^n(W, F)` of cohomology with supports in {lean}`S`, with the
restriction maps {name}`CategoryTheory.Sheaf.supportedHRestrict`. -/
@[expose, simps map]
def supportedHPresheaf (S : Closeds X) (n : ℕ) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj W := AddCommGrpCat.of (F.supportedH S W.unop n)
  map f := AddCommGrpCat.ofHom (F.supportedHRestrict S (leOfHom f.unop) n)
  map_id W := by
    ext x
    exact F.supportedHRestrict_self S W.unop x
  map_comp f g := by
    ext x
    exact (F.supportedHRestrict_supportedHRestrict S _ _ x).symm

@[simp]
lemma supportedHPresheaf_obj (S : Closeds X) (n : ℕ) (W : (Opens X)ᵒᵖ) :
    (F.supportedHPresheaf S n).obj W = AddCommGrpCat.of (F.supportedH S W.unop n) :=
  (rfl)

/-- Cohomology with supports in {lean}`S` vanishes on an open {lean}`W` disjoint from {lean}`S`,
where the inclusion $`W \setminus S \longrightarrow W` is an isomorphism. -/
theorem subsingleton_supportedH_of_le_compl (S : Closeds X) {W : Opens X} (hW : W ≤ S.compl)
    (n : ℕ) : Subsingleton (F.supportedH S W n) :=
  haveI : IsIso (S.complInclusion W) :=
    ⟨homOfLE (le_inf le_rfl hW), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  relativeH'.subsingleton_of_isIso F _ n

/-- Cohomology with supports in {lean}`S` on an open {lean}`W` contained in {lean}`S` is cohomology:
the map $`H_S^n(W, F) \longrightarrow H^n(W, F)` of the support sequence is bijective, since its
third term is the cohomology of the empty open $`W \setminus S`. For $`S = \top` this says
$`H_X^n(W, F) \simeq_{+} H^n(W, F)`. -/
noncomputable def supportedHEquivOfSubset (S : Closeds X) {W : Opens X} (hW : (W : Set X) ⊆ S)
    (n : ℕ) : F.supportedH S W n ≃+ F.H' n W :=
  relativeH'.toH'AddEquiv F _
    -- `W ∖ S` is empty, so the empty sieve covers it: a point of `W ⊓ S.compl` lies in `W`,
    -- hence in `S`, and not in `S`.
    (TauCeti.CategoryTheory.isZero_freeYonedaSheaf_of_bot_mem _
      fun _ hx ↦ (hx.2 (hW hx.1)).elim) n

@[simp]
lemma supportedHEquivOfSubset_apply (S : Closeds X) {W : Opens X} (hW : (W : Set X) ⊆ S) {n : ℕ}
    (x : F.supportedH S W n) :
    F.supportedHEquivOfSubset S hW n x = relativeH'.toH' F (S.complInclusion W) n x :=
  relativeH'.toH'AddEquiv_apply _ _ _ x

/-- Excision for sections with supports: if $`W' \le W` and $`S \cap W \subseteq W'` (that is,
$`W \le W' \sqcup (X \setminus S)`), then every section over {lean}`W'` supported in {lean}`S` is
the restriction of a unique section over {lean}`W` supported in {lean}`S`, namely the one gluing it
with zero on $`W \setminus S`. -/
theorem existsUnique_mem_supportedSections_map_eq {S : Closeds X} {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) {s : F.obj.obj (op W')} (hs : s ∈ F.supportedSections S W') :
    ∃! t : F.obj.obj (op W), t ∈ F.supportedSections S W ∧ F.obj.map (homOfLE h).op t = s := by
  -- restrictions of `s` to opens disjoint from `S` vanish
  have hzero (V : Opens X) (k : V ⟶ W') (hV : V ≤ S.compl) : F.obj.map k.op s = 0 := by
    rw [show k = homOfLE (le_inf k.le hV) ≫ S.complInclusion W' from Subsingleton.elim _ _, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, (F.mem_supportedSections_iff).1 hs, map_zero]
  let U : Bool → Opens X := fun b ↦ cond b W' (W ⊓ S.compl)
  let sf : ∀ b, F.obj.obj (op (U b)) := fun b ↦ match b with
    | true => s
    | false => 0
  have hsf : TopCat.Presheaf.IsCompatible F.obj U sf := by
    rintro (_ | _) (_ | _)
    · simp [sf]
    · exact (map_zero _).trans (hzero _ _ (inf_le_left.trans inf_le_right)).symm
    · exact (hzero _ _ (inf_le_right.trans inf_le_right)).trans (map_zero _).symm
    · -- the two inclusions `W' ⊓ W' ⟶ W'` coincide in the thin category `Opens X`
      rfl
  have hcover : W ≤ iSup U := fun x hx ↦ by
    rcases Opens.mem_sup.1 (hW hx) with hx' | hx'
    exacts [Opens.mem_iSup.2 ⟨true, hx'⟩, Opens.mem_iSup.2 ⟨false, hx, hx'⟩]
  obtain ⟨t, ht, ht'⟩ := TopCat.Sheaf.existsUnique_gluing' F U W
    (fun b ↦ homOfLE (by cases b; exacts [inf_le_left, h])) hcover sf hsf
  refine ⟨t, ⟨ht false, ht true⟩, fun t' ⟨h₁, h₂⟩ ↦ ht' t' ?_⟩
  rintro (_ | _)
  exacts [h₁, h₂]

end

end Sheaf

end CategoryTheory

namespace TopologicalSpace.Closeds

open TauCeti.CategoryTheory

/-- Excision for the relative free sheaves of closed supports: if $`W' \le W` and
$`S \cap W \subseteq W'` (that is, $`W \le W' \sqcup (X \setminus S)`), the map
$`\mathbb{Z}_{W', W' \setminus S} \longrightarrow \mathbb{Z}_{W, W \setminus S}` is an isomorphism.
-/
theorem isIso_relativeFreeYonedaSheafMap_complInclusion {X : TopCat.{u}} (S : Closeds X)
    {W' W : Opens X} (h : W' ≤ W) (hW : W ≤ W' ⊔ S.compl) :
    IsIso (relativeFreeYonedaSheafMap (Opens.grothendieckTopology X) (S.complInclusion W')
      (S.complInclusion W) (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl) :=
  (isIso_relativeFreeYonedaSheafMap_iff _ _ _ _ _ _).2 fun F _ hs ↦
    F.existsUnique_mem_supportedSections_map_eq h hW hs

end TopologicalSpace.Closeds

namespace CategoryTheory

namespace Sheaf

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- Excision for cohomology with supports: if $`W' \le W` and $`S \cap W \subseteq W'` (that is,
$`W \le W' \sqcup (X \setminus S)`), restriction is an isomorphism
$`H_S^n(W, F) \simeq_{+} H_S^n(W', F)`. -/
noncomputable def supportedHExcisionEquiv (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) (n : ℕ) : F.supportedH S W n ≃+ F.supportedH S W' n :=
  haveI := S.isIso_relativeFreeYonedaSheafMap_complInclusion h hW
  relativeH'.mapAddEquiv F (S.complInclusion W) (S.complInclusion W')
    (homOfLE (inf_le_inf_right S.compl h)) (homOfLE h) rfl n

@[simp]
lemma supportedHExcisionEquiv_apply (S : Closeds X) {W' W : Opens X} (h : W' ≤ W)
    (hW : W ≤ W' ⊔ S.compl) {n : ℕ} (x : F.supportedH S W n) :
    F.supportedHExcisionEquiv S h hW n x = F.supportedHRestrict S h n x :=
  haveI := S.isIso_relativeFreeYonedaSheafMap_complInclusion h hW
  relativeH'.mapAddEquiv_apply F _ _ _ _ _ x

section supportSequence

variable {Z S : Closeds X}

/-- For closed subsets $`Z \le S`, the map $`H_Z^n(W, F) \longrightarrow H_S^n(W, F)` enlarging the
support, induced by the inclusion of pairs $`(W, W \setminus S) \longrightarrow (W, W \setminus Z)`.
-/
noncomputable def supportedHMap (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    F.supportedH Z W n →+ F.supportedH S W n :=
  relativeH'.map F (Z.complInclusion W) (S.complInclusion W)
    (homOfLE (inf_le_inf_left W ((Closeds.complOrderIso X).monotone hZS))) (𝟙 W) rfl n

@[simp]
lemma supportedHMap_self (Z : Closeds X) (W : Opens X) {n : ℕ} (x : F.supportedH Z W n) :
    F.supportedHMap (le_refl Z) W n x = x :=
  -- `homOfLE` of a reflexivity proof is the identity of the thin category `Opens X`
  relativeH'.map_id F (Z.complInclusion W) x

@[simp]
lemma supportedHMap_supportedHMap {T : Closeds X} (hZS : Z ≤ S) (hST : S ≤ T) (W : Opens X)
    {n : ℕ} (x : F.supportedH Z W n) :
    F.supportedHMap hST W n (F.supportedHMap hZS W n x) = F.supportedHMap (hZS.trans hST) W n x :=
  relativeH'.map_map F _ _ _ _ _ _ _ _ _ x

/-- Enlarging the support commutes with restriction to a smaller open $`W' \le W`. -/
@[simp]
lemma supportedHRestrict_supportedHMap (hZS : Z ≤ S) {W' W : Opens X} (h : W' ≤ W) {n : ℕ}
    (x : F.supportedH Z W n) :
    F.supportedHRestrict S h n (F.supportedHMap hZS W n x) =
      F.supportedHMap hZS W' n (F.supportedHRestrict Z h n x) := by
  simp only [supportedHRestrict, supportedHMap, relativeH'.map_map]
  -- both sides are induced by morphisms of pairs from `(W', W' ∖ S)` to `(W, W ∖ Z)`, which
  -- agree because `Opens X` is a thin category
  rfl

/-- Under {name}`supportedHZeroEquiv`, enlarging the support in degree zero is the inclusion of
$`\Gamma_Z(W, F)` in $`\Gamma_S(W, F)`. -/
lemma coe_supportedHZeroEquiv_supportedHMap (hZS : Z ≤ S) (W : Opens X)
    (x : F.supportedH Z W 0) :
    (F.supportedHZeroEquiv S W (F.supportedHMap hZS W 0 x) : F.obj.obj (op W)) =
      F.supportedHZeroEquiv Z W x := by
  rw [coe_supportedHZeroEquiv_apply, supportedHMap, relativeH'.coe_zeroEquiv_map]
  simp

/-- The connecting map $`H_S^n(W \setminus Z, F) \longrightarrow H_Z^{n+1}(W, F)` of the long exact
sequence of supports: the connecting map of the triple
$`(W \setminus Z) \setminus S \longrightarrow W \setminus Z \longrightarrow W`. -/
noncomputable def supportedHδ (Z S : Closeds X) (W : Opens X) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    F.supportedH S (W ⊓ Z.compl) n₀ →+ F.supportedH Z W n₁ :=
  relativeH'.tripleδ F (S.complInclusion (W ⊓ Z.compl)) (Z.complInclusion W) h

/-- The connecting map of the long exact sequence of supports is the connecting map
$`H^n(W \setminus Z, (W \setminus Z) \setminus S; F) \longrightarrow H^{n+1}(W, W \setminus Z; F)`
of the triple $`(W \setminus Z) \setminus S \longrightarrow W \setminus Z \longrightarrow W`. -/
lemma supportedHδ_apply (Z S : Closeds X) (W : Opens X) {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : F.supportedH S (W ⊓ Z.compl) n₀) :
    F.supportedHδ Z S W h x =
      relativeH'.tripleδ F (S.complInclusion (W ⊓ Z.compl)) (Z.complInclusion W) h x :=
  -- `supportedHδ` is defined as this connecting map
  (rfl)

/-- If $`Z \le S`, the cohomology with supports $`H_S^n(W, F)` is the relative cohomology of the
triple's composite inclusion $`(W \setminus Z) \setminus S \longrightarrow W`. -/
private noncomputable def supportedHTripleEquiv (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    F.supportedH S W n ≃+ F.relativeH' (S.complInclusion (W ⊓ Z.compl) ≫ Z.complInclusion W) n :=
  -- since `S.compl ≤ Z.compl`, the opens `(W ∖ Z) ∖ S` and `W ∖ S` are equal
  haveI : IsIso (homOfLE (inf_le_inf_right S.compl inf_le_left) :
      W ⊓ Z.compl ⊓ S.compl ⟶ W ⊓ S.compl) :=
    homOfLE_isIso_of_eq _ (by rw [inf_assoc,
      inf_eq_right.2 (show S.compl ≤ Z.compl from (Closeds.complOrderIso X).monotone hZS)])
  relativeH'.mapAddEquiv F (S.complInclusion W) _
    (homOfLE (inf_le_inf_right S.compl inf_le_left)) (𝟙 W) rfl n

/-- Enlarging the support is the first map of the long exact sequence of the triple. -/
private lemma map_triple_eq_supportedHMap (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    (relativeH'.map F (Z.complInclusion W) (S.complInclusion (W ⊓ Z.compl) ≫ Z.complInclusion W)
        (S.complInclusion (W ⊓ Z.compl)) (𝟙 W) (by simp) n).comp (AddEquiv.refl _).toAddMonoidHom =
      (supportedHTripleEquiv F hZS W n).toAddMonoidHom.comp (F.supportedHMap hZS W n) := by
  ext x
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    AddEquiv.refl_apply, supportedHTripleEquiv, relativeH'.mapAddEquiv_apply, supportedHMap,
    relativeH'.map_map]
  -- the two morphisms of pairs agree, because `Opens X` is a thin category
  rfl

/-- Restricting to $`W \setminus Z` is the second map of the long exact sequence of the triple. -/
private lemma map_triple_comp_eq_supportedHRestrict (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    (relativeH'.map F (S.complInclusion (W ⊓ Z.compl) ≫ Z.complInclusion W)
        (S.complInclusion (W ⊓ Z.compl)) (𝟙 _) (Z.complInclusion W) (by simp) n).comp
        (supportedHTripleEquiv F hZS W n).toAddMonoidHom =
      (AddEquiv.refl _).toAddMonoidHom.comp (F.supportedHRestrict S inf_le_left n) := by
  ext x
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    AddEquiv.refl_apply, supportedHTripleEquiv, relativeH'.mapAddEquiv_apply, supportedHRestrict,
    relativeH'.map_map]
  -- the two morphisms of pairs agree, because `Opens X` is a thin category
  rfl

/-- The long exact sequence of supports
$`\cdots \longrightarrow H_Z^n(W, F) \longrightarrow H_S^n(W, F) \longrightarrow H_S^n(W \setminus Z, F) \longrightarrow \cdots`
for closed subsets $`Z \le S` is exact at $`H_S^n(W, F)`: a class with supports in {lean}`S` comes
from a class with supports in {lean}`Z` exactly when it restricts to zero on $`W \setminus Z`. -/
theorem exact_supportedHMap_supportedHRestrict (hZS : Z ≤ S) (W : Opens X) (n : ℕ) :
    Function.Exact (F.supportedHMap hZS W n)
      (F.supportedHRestrict S (inf_le_left : W ⊓ Z.compl ≤ W) n) :=
  Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _) (supportedHTripleEquiv F hZS W n)
    (AddEquiv.refl _) (map_triple_eq_supportedHMap F hZS W n)
    (map_triple_comp_eq_supportedHRestrict F hZS W n)
    (relativeH'.exact_map_map F (S.complInclusion (W ⊓ Z.compl)) (Z.complInclusion W) n)

/-- The long exact sequence of supports for closed subsets $`Z \le S` is exact at
$`H_S^n(W \setminus Z, F)`: the kernel of the connecting map consists of the restrictions of classes
on {lean}`W` with supports in {lean}`S`. -/
theorem exact_supportedHRestrict_supportedHδ (hZS : Z ≤ S) (W : Opens X) {n₀ n₁ : ℕ}
    (h : 1 + n₀ = n₁) :
    Function.Exact (F.supportedHRestrict S (inf_le_left : W ⊓ Z.compl ≤ W) n₀)
      (F.supportedHδ Z S W h) :=
  Function.Exact.of_ladder_addEquiv_of_exact' (supportedHTripleEquiv F hZS W n₀) (AddEquiv.refl _)
    (AddEquiv.refl _) (map_triple_comp_eq_supportedHRestrict F hZS W n₀) rfl
    (relativeH'.exact_map_tripleδ F (S.complInclusion (W ⊓ Z.compl)) (Z.complInclusion W) h)

/-- The long exact sequence of supports for closed subsets $`Z \le S` is exact at
$`H_Z^{n+1}(W, F)`: a class with supports in {lean}`Z` becomes zero with supports in {lean}`S`
exactly when it comes from $`H_S^n(W \setminus Z, F)` under the connecting map. -/
theorem exact_supportedHδ_supportedHMap (hZS : Z ≤ S) (W : Opens X) {n₀ n₁ : ℕ}
    (h : 1 + n₀ = n₁) :
    Function.Exact (F.supportedHδ Z S W h) (F.supportedHMap hZS W n₁) :=
  Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _) (AddEquiv.refl _)
    (supportedHTripleEquiv F hZS W n₁) rfl (map_triple_eq_supportedHMap F hZS W n₁)
    (relativeH'.exact_tripleδ_map F (S.complInclusion (W ⊓ Z.compl)) (Z.complInclusion W) h)

end supportSequence

end Sheaf

end CategoryTheory

namespace CategoryTheory

namespace Sheaf

namespace relativeH'

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- A flasque sheaf has no relative cohomology in positive degrees for an inclusion of opens. In
particular, $`H_S^{n+1}(W, F)` vanishes for a flasque sheaf {lean}`F`. -/
instance subsingleton_succ_of_isFlasque [TopCat.Presheaf.IsFlasque F.obj]
    {U V : Opens X} (i : U ⟶ V) (n : ℕ) : Subsingleton (F.relativeH' i (n + 1)) := by
  cases n with
  | zero =>
    refine subsingleton_one F i ?_ inferInstance
    rw [← AddCommGrpCat.epi_iff_surjective]
    infer_instance
  | succ n => exact subsingleton_add_two F i inferInstance inferInstance

/-- *Dimension shifting* for relative cohomology: if
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` is a short exact
sequence of sheaves with $`F_2` flasque, the connecting map
$`H^{n+1}(V, U; F_3) \longrightarrow H^{n+2}(V, U; F_1)` is bijective. In particular this applies to
cohomology with supports $`H_S^{n+1}(W, F_3) \longrightarrow H_S^{n+2}(W, F_1)`. -/
theorem extClass_postcomp_bijective_of_isFlasque
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₂.obj] {U V : Opens X} (i : U ⟶ V)
    (n : ℕ) :
    Function.Bijective (hT.extClass.postcomp _ (rfl : n + 1 + 1 = n + 2) :
      T.X₃.relativeH' i (n + 1) →+ T.X₁.relativeH' i (n + 2)) :=
  hT.extClass_postcomp_bijective _ rfl (subsingleton_succ_of_isFlasque T.X₂ i n)
    (subsingleton_succ_of_isFlasque T.X₂ i (n + 1))

/-- If $`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` is a short
exact sequence of sheaves with $`F_1` flasque, the map
$`H^{n+1}(V, U; F_2) \longrightarrow H^{n+1}(V, U; F_3)` induced by $`F_2 \longrightarrow F_3` is
bijective. -/
theorem mk₀_g_postcomp_bijective_of_isFlasque
    {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₁.obj] {U V : Opens X} (i : U ⟶ V)
    (n : ℕ) :
    Function.Bijective ((Abelian.Ext.mk₀ T.g).postcomp _ (add_zero (n + 1)) :
      T.X₂.relativeH' i (n + 1) →+ T.X₃.relativeH' i (n + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hT x hx
    rw [Subsingleton.elim z 0, Abelian.Ext.zero_comp]
  · exact Abelian.Ext.covariant_sequence_exact₃ _ hT x rfl (Subsingleton.elim _ _)

end relativeH'

section connecting

open Abelian

variable {X : TopCat.{u}} (S : Closeds X)
  {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}

/-- The morphism of presheaves $`H_S^m(-, F) \longrightarrow H_S^k(-, G)` given by the Yoneda
product with an {name}`Ext` class $`\alpha : \operatorname{Ext}^n(F, G)`, where $`m + n = k`. For
$`\alpha` equal to {name}`CategoryTheory.Abelian.Ext.mk₀` applied to $`f` this is the map induced by
a morphism of sheaves $`f : F \longrightarrow G`, and for the class of a short exact sequence it is
the connecting morphism {forward}`CategoryTheory.Sheaf.supportedHPresheafδ`. -/
noncomputable def supportedHPresheafPostcomp {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n k : ℕ} (α : Ext F G n) (hk : m + n = k) :
    F.supportedHPresheaf S m ⟶ G.supportedHPresheaf S k where
  app W := AddCommGrpCat.ofHom (α.postcomp _ hk)
  naturality W W' f := by
    ext x
    exact (F.supportedHRestrict_comp S (leOfHom f.unop) x α hk).symm

@[simp]
lemma supportedHPresheafPostcomp_app_apply {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n k : ℕ} (α : Ext F G n) (hk : m + n = k) (W : (Opens X)ᵒᵖ)
    (x : F.supportedH S W.unop m) :
    (supportedHPresheafPostcomp S α hk).app W x = x.comp α hk :=
  (rfl)

/-- The Yoneda product with the identity class {lean}`Ext.mk₀ (𝟙 F)` is the identity of
$`H_S^n(-, F)`. -/
@[simp]
lemma supportedHPresheafPostcomp_mk₀_id (F : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}) (n : ℕ) :
    supportedHPresheafPostcomp S (Ext.mk₀ (𝟙 F)) (add_zero n) = 𝟙 _ := by
  ext W x
  exact Ext.comp_mk₀_id x

/-- Successive Yoneda products with $`\alpha : \operatorname{Ext}^n(F, G)` and
$`\beta : \operatorname{Ext}^{n'}(G, H)` agree with the Yoneda product with the composite
{name}`CategoryTheory.Abelian.Ext.comp` of $`\alpha` and $`\beta` in $`\operatorname{Ext}^p(F, H)`,
where $`n + n' = p`. -/
@[reassoc]
lemma supportedHPresheafPostcomp_comp {F G H : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n n' k l p : ℕ} (α : Ext F G n) (β : Ext G H n') (hk : m + n = k)
    (hl : k + n' = l) (hp : n + n' = p) :
    supportedHPresheafPostcomp S α hk ≫ supportedHPresheafPostcomp S β hl =
      supportedHPresheafPostcomp S (α.comp β hp) (by lia) := by
  ext W x
  exact Ext.comp_assoc x α β hk hp (by lia)

/-- The connecting morphism $`H_S^n(-, F_3) \longrightarrow H_S^{n+1}(-, F_1)` of presheaves of
cohomology with supports attached to a short exact sequence
$`0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0` of sheaves. -/
noncomputable def supportedHPresheafδ (hT : T.ShortExact) (n : ℕ) :
    T.X₃.supportedHPresheaf S n ⟶ T.X₁.supportedHPresheaf S (n + 1) :=
  supportedHPresheafPostcomp S hT.extClass rfl

/-- The connecting morphism of presheaves is the Yoneda product with the class of the short exact
sequence. -/
@[simp]
lemma supportedHPresheafδ_app_apply (hT : T.ShortExact) (n : ℕ) (W : (Opens X)ᵒᵖ)
    (x : T.X₃.supportedH S W.unop n) :
    (supportedHPresheafδ S hT n).app W x = x.comp hT.extClass rfl :=
  (rfl)

/-- If the Yoneda products $`H_S^m(W, F) \longrightarrow H_S^k(W, G)` with {lean}`α` are bijective
for every open $`W`, then {name}`CategoryTheory.Sheaf.supportedHPresheafPostcomp` is an isomorphism
of presheaves. -/
theorem isIso_supportedHPresheafPostcomp {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} {m n k : ℕ} (α : Ext F G n) (hk : m + n = k)
    (h : ∀ W : Opens X, Function.Bijective
      (α.postcomp _ hk : F.supportedH S W m →+ G.supportedH S W k)) :
    IsIso (supportedHPresheafPostcomp S α hk) := by
  have (W : (Opens X)ᵒᵖ) : IsIso ((supportedHPresheafPostcomp S α hk).app W) := by
    rw [ConcreteCategory.isIso_iff_bijective,
      funext (supportedHPresheafPostcomp_app_apply S α hk W)]
    exact h W.unop
  exact NatIso.isIso_of_isIso_app _

/-- An isomorphism of sheaves $`f : F \longrightarrow G` induces an isomorphism of presheaves
$`H_S^n(-, F) \cong H_S^n(-, G)`. -/
instance isIso_supportedHPresheafPostcomp_mk₀ {F G : Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}} (f : F ⟶ G) [IsIso f] (n : ℕ) :
    IsIso (supportedHPresheafPostcomp S (Ext.mk₀ f) (add_zero n)) :=
  isIso_supportedHPresheafPostcomp S _ _ fun _ ↦
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ (inv f)).postcomp _ (add_zero n),
      fun x ↦ by simp, fun x ↦ by simp⟩

/-- If $`F_2` is flasque, the connecting morphism
$`H_S^{a+1}(-, F_3) \longrightarrow H_S^k(-, F_1)`, for $`k = a + 2`, is an isomorphism of
presheaves. -/
theorem isIso_supportedHPresheafPostcomp_extClass (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj] {a k : ℕ} (hk : a + 1 + 1 = k) :
    IsIso (supportedHPresheafPostcomp S hT.extClass hk) :=
  isIso_supportedHPresheafPostcomp S _ _ fun W ↦ by
    subst hk
    exact relativeH'.extClass_postcomp_bijective_of_isFlasque hT _ a

/-- If $`F_1` is flasque, the morphism $`H_S^{a+1}(-, F_2) \longrightarrow H_S^{a+1}(-, F_3)`
induced by $`F_2 \longrightarrow F_3` is an isomorphism of presheaves. -/
theorem isIso_supportedHPresheafPostcomp_mk₀_g (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₁.obj] (a : ℕ) :
    IsIso (supportedHPresheafPostcomp S (Ext.mk₀ T.g) (add_zero (a + 1))) :=
  isIso_supportedHPresheafPostcomp S _ _ fun _ ↦
    relativeH'.mk₀_g_postcomp_bijective_of_isFlasque hT _ a

/-- If $`F_2` is flasque, the connecting morphism
$`H_S^{n+1}(-, F_3) \longrightarrow H_S^{n+2}(-, F_1)` is an isomorphism of presheaves. -/
instance isIso_supportedHPresheafδ_succ (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₂.obj]
    (n : ℕ) : IsIso (supportedHPresheafδ S hT (n + 1)) :=
  isIso_supportedHPresheafPostcomp_extClass S hT rfl

end connecting

end Sheaf

end CategoryTheory
