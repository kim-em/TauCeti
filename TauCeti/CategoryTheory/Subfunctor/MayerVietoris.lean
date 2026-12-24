/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Lattice
import TauCeti.CategoryTheory.Subfunctor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Mayer–Vietoris short exact sequence for subfunctors

For a functor $`F \colon C \to \mathrm{Type}_w`, write $`\mathbb{Z}[F]` for $`F` composed with
{name}`AddCommGrpCat.free`, and for a subfunctor $`U` a {name}`CategoryTheory.Subfunctor` of $`Y`,
write $`\mathbb{Z}[U]` for $`\mathbb{Z}[\,\cdot\,]` of the functor
{name}`CategoryTheory.Subfunctor.toFunctor` of $`U`. For subfunctors
$`U, V \colon \operatorname{Subfunctor}(Y)`, the pointwise pushout square
$`U \sqcap V \to U, V \to U \sqcup V` is preserved by {name}`AddCommGrpCat.free`, giving the
Mayer–Vietoris short exact sequence
$`0 \longrightarrow \mathbb{Z}[U \sqcap V] \longrightarrow \mathbb{Z}[U] \boxplus \mathbb{Z}[V] \longrightarrow \mathbb{Z}[U \sqcup V] \longrightarrow 0`.
Consequently, any closed class $`P`, a {name}`CategoryTheory.ObjectProperty` of the category of
functors from $`C` to {name}`AddCommGrpCat` (in universe $`w`) containing $`\mathbb{Z}[U]` for every
$`U` in a family closed under binary intersections also contains $`\mathbb{Z}[\bigsqcup_{i} U(i)]`
for every finite family $`U` of members.

## Main results

* {forward}`CategoryTheory.Subfunctor.isPushout_free`: the free abelian group functor sends the
  intersection-union square of $`U, V \colon \operatorname{Subfunctor}(Y)` to a pushout square.
* {forward}`CategoryTheory.Subfunctor.mayerVietorisShortComplex`: the Mayer–Vietoris short complex
  $`\mathbb{Z}[U \sqcap V] \longrightarrow \mathbb{Z}[U] \boxplus \mathbb{Z}[V] \longrightarrow \mathbb{Z}[U \sqcup V]`
  with maps $`x \mapsto (x, -x)` and $`(a, b) \mapsto a + b`.
* {forward}`CategoryTheory.Subfunctor.shortExact_mayerVietorisShortComplex`: the Mayer–Vietoris
  short complex is short exact.
* {forward}`CategoryTheory.Subfunctor.isZero_free_bot`: $`\mathbb{Z}[\bot]` is a zero object.
* {forward}`CategoryTheory.ObjectProperty.IsClosedClass.prop_free_sup`: a closed class containing
  $`\mathbb{Z}[U \sqcap V]`, $`\mathbb{Z}[U]`, and $`\mathbb{Z}[V]` contains
  $`\mathbb{Z}[U \sqcup V]`.
* {forward}`CategoryTheory.ObjectProperty.IsClosedClass.prop_free_finset_sup`: a closed class
  containing $`\mathbb{Z}[U]` for all $`U` in an intersection-closed family $`S` contains
  $`\mathbb{Z}[\bigsqcup_{U \in s} U]` for every finite $`s \subseteq S`.
* {forward}`CategoryTheory.ObjectProperty.IsClosedClass.prop_free_iSup`: indexed finite-family
  version for {forward_lean}`[Finite ι]`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean)
(the source's Mayer–Vietoris short exactness theorem and the source's indexed-supremum lemma for
closed classes). Built on Mathlib's
{name (full := CategoryTheory.CommSq.shortComplex)}`CommSq.shortComplex` for the Mayer–Vietoris
complex and
{name (full := CategoryTheory.IsPushout.exact_shortComplex)}`IsPushout.exact_shortComplex` for
exactness.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {Y : C ⥤ Type w}

/-- The free abelian group functor sends the intersection-union square of two subfunctors
$`U, V \colon \operatorname{Subfunctor}(Y)` to a pushout square in {lean}`C ⥤ AddCommGrpCat.{w}`. -/
theorem Subfunctor.isPushout_free (U V : Subfunctor Y) :
    IsPushout
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V)) AddCommGrpCat.free)
      (Functor.whiskerRight (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V)) AddCommGrpCat.free) :=
  IsPushout.of_forall_isPushout_app fun c ↦ by
    have hsq : Lattice.BicartSq ((U ⊓ V).obj c) (U.obj c) (V.obj c) ((U ⊔ V).obj c) :=
      ⟨Subfunctor.max_obj U V c, Subfunctor.min_obj U V c⟩
    exact (Types.isPushout_of_bicartSq hsq).map AddCommGrpCat.free

/-- The Mayer–Vietoris short complex
$`\mathbb{Z}[U \sqcap V] \longrightarrow \mathbb{Z}[U] \boxplus \mathbb{Z}[V] \longrightarrow \mathbb{Z}[U \sqcup V]`
for two subfunctors $`U, V` of {lean}`Y`, with maps $`x \mapsto (x, -x)` and
$`(a, b) \mapsto a + b`. -/
@[expose, simps! X₁ X₂ X₃ f g]
noncomputable def Subfunctor.mayerVietorisShortComplex (U V : Subfunctor Y) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  (U.isPushout_free V).shortComplex

instance (U V : Subfunctor Y) : Mono (U.mayerVietorisShortComplex V).f := by
  dsimp only [Subfunctor.mayerVietorisShortComplex, CommSq.shortComplex_f]
  infer_instance

/-- *Mayer–Vietoris*: for two subfunctors $`U, V` of {lean}`Y`, the sequence
$`0 \longrightarrow \mathbb{Z}[U \sqcap V] \longrightarrow \mathbb{Z}[U] \boxplus \mathbb{Z}[V] \longrightarrow \mathbb{Z}[U \sqcup V] \longrightarrow 0`
is short exact. -/
theorem Subfunctor.shortExact_mayerVietorisShortComplex (U V : Subfunctor Y) :
    (U.mayerVietorisShortComplex V).ShortExact :=
  ShortComplex.ShortExact.mk' (U.isPushout_free V).exact_shortComplex
    inferInstance (U.isPushout_free V).epi_shortComplex_g

/-- The free abelian functor $`\mathbb{Z}[\bot]` on the bottom subfunctor of {lean}`Y` is a zero
object. -/
theorem Subfunctor.isZero_free_bot :
    IsZero ((⊥ : Subfunctor Y).toFunctor ⋙ AddCommGrpCat.free) :=
  Functor.isZero _ fun c ↦ by
    have hEmpty : IsEmpty ((⊥ : Subfunctor Y).toFunctor.obj c) := by
      rw [Subfunctor.toFunctor_obj, Subfunctor.bot_obj]
      infer_instance
    exact (IsInitial.isInitialObj AddCommGrpCat.free _
      ((Types.initial_iff_empty _).mpr hEmpty).some).isZero

/-- A closed class of functors {lean}`C ⥤ AddCommGrpCat.{w}` containing $`\mathbb{Z}[U \sqcap V]`,
$`\mathbb{Z}[U]`, and $`\mathbb{Z}[V]` also contains $`\mathbb{Z}[U \sqcup V]`. -/
theorem ObjectProperty.IsClosedClass.prop_free_sup
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass] {U V : Subfunctor Y}
    (hinf : P ((U ⊓ V).toFunctor ⋙ AddCommGrpCat.free))
    (hU : P (U.toFunctor ⋙ AddCommGrpCat.free))
    (hV : P (V.toFunctor ⋙ AddCommGrpCat.free)) :
    P ((U ⊔ V).toFunctor ⋙ AddCommGrpCat.free) :=
  (ObjectProperty.IsClosedClass.prop_X₂_iff_prop_X₃
    (U.shortExact_mayerVietorisShortComplex V) hinf).mp (P.prop_biprod hU hV)

/-- If {lean}`P` is a closed class of functors {lean}`C ⥤ AddCommGrpCat.{w}` and {lean}`S` is a
family of subfunctors of {lean}`Y` closed under binary intersections with $`\mathbb{Z}[U] \in P` for
every $`U \in S`, then $`\mathbb{Z}[\bigsqcup_{U \in s} U] \in P` for every finite subfamily
$`s \subseteq S`. -/
theorem ObjectProperty.IsClosedClass.prop_free_finset_sup
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass]
    {S : Set (Subfunctor Y)} (hS_inf : ∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S)
    (hS : ∀ U ∈ S, P (U.toFunctor ⋙ AddCommGrpCat.free)) :
    ∀ s : Finset (Subfunctor Y), (↑s : Set (Subfunctor Y)) ⊆ S →
      P ((s.sup id).toFunctor ⋙ AddCommGrpCat.free) := by
  classical
  suffices ∀ n : ℕ, ∀ s : Finset (Subfunctor Y), s.card = n → (↑s : Set (Subfunctor Y)) ⊆ S →
      P ((s.sup id).toFunctor ⋙ AddCommGrpCat.free) from fun s hs ↦ this s.card s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
    · rw [Finset.sup_empty]
      exact ObjectProperty.IsClosedClass.prop_of_isZero Subfunctor.isZero_free_bot
    · set t : Finset (Subfunctor Y) := s.erase U
      have ht_lt : t.card < n := hcard ▸ Finset.card_erase_lt_of_mem hU
      have ht_sub : (↑t : Set (Subfunctor Y)) ⊆ S :=
        (Finset.coe_subset.mpr (Finset.erase_subset U s)).trans hs
      rw [← Finset.insert_erase hU, Finset.sup_insert, id_eq]
      refine ObjectProperty.IsClosedClass.prop_free_sup ?_ (hS U (hs hU))
        (ih t.card ht_lt t rfl ht_sub)
      have hinf_eq : U ⊓ t.sup id = (t.image (U ⊓ ·)).sup id := by
        simp [Finset.sup_image, Finset.sup_inf_distrib_left]
      rw [hinf_eq]
      refine ih (t.image (U ⊓ ·)).card (Finset.card_image_le.trans_lt ht_lt) _ rfl ?_
      rw [Finset.coe_image, Set.image_subset_iff]
      intro V hV
      exact hS_inf U (hs hU) V (ht_sub hV)

/-- If {lean}`P` is a closed class of functors {lean}`C ⥤ AddCommGrpCat.{w}` and {lean}`S` is a
family of subfunctors of {lean}`Y` closed under binary intersections with $`\mathbb{Z}[U] \in P` for
every $`U \in S`, then $`\mathbb{Z}[\bigsqcup_{i} U(i)] \in P` for every finite family
{lean}`U : ι → Subfunctor Y` in {lean}`S`. -/
theorem ObjectProperty.IsClosedClass.prop_free_iSup
    {P : ObjectProperty (C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass]
    {S : Set (Subfunctor Y)} (hS_inf : ∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S)
    (hS : ∀ U ∈ S, P (U.toFunctor ⋙ AddCommGrpCat.free))
    {ι : Type*} [Finite ι] {U : ι → Subfunctor Y} (hU : ∀ i, U i ∈ S) :
    P ((⨆ i, U i).toFunctor ⋙ AddCommGrpCat.free) := by
  classical
  cases nonempty_fintype ι
  have hsup : ⨆ i, U i = (Finset.univ.image U).sup id := by
    simp only [Finset.sup_image, Function.id_comp, Finset.sup_univ_eq_iSup]
  rw [hsup]
  refine ObjectProperty.IsClosedClass.prop_free_finset_sup hS_inf hS (Finset.univ.image U) ?_
  rw [Finset.coe_image, Set.image_subset_iff]
  intro i _
  exact hU i

end CategoryTheory
