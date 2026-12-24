/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
import TauCeti.CategoryTheory.Preadditive.Radical.Minimal
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective covers of functors

Let $`C` be a preadditive category and
$`F : C^{\mathrm{op}} \longrightarrow \operatorname{AddCommGrpCat}` a functor. A _projective cover_
of $`F` is an epimorphism $`p : (-, P) \longrightarrow F` from a representable functor which is
_right minimal_: every endomorphism $`\varphi` of $`P` with $`(-, \varphi) \gg p = p` is an
isomorphism. A functor with a projective cover is finitely generated. In the functorial approach to
Auslander-Reiten theory, minimal projective presentations of finitely generated functors are built
from such covers.

The notion is phrased through representable functors rather than through projective objects of the
functor category: a representable functor $`(-, P)` is projective among the additive functors, but
it need not be projective in the whole category
$`C^{\mathrm{op}} \longrightarrow \operatorname{AddCommGrpCat}`, so the general
{name (scope := "TauCeti.CategoryTheory.Projective.Cover")}`TauCeti.IsEssentialEpi` is not the right
notion there. The lifting property that is always available, along epimorphisms out of representable
functors ({name}`CategoryTheory.exists_preadditiveYoneda_map_comp_eq`), is all that the arguments
below use.

* *The radical criterion.* An epimorphism $`p : (-, P) \longrightarrow F` is right minimal exactly
  when every $`\psi : P \longrightarrow P` with $`(-, \psi) \gg p = 0` lies in the radical of
  $`\operatorname{End} P` ({forward}`TauCeti.isRepresentableProjectiveCover_iff`).
* *Rigidity and uniqueness.* A morphism between the sources of two projective covers of $`F`
  commuting with them is an isomorphism, so projective covers are unique up to isomorphism. A
  projective cover $`(-, P) \longrightarrow F` is a retract of every epimorphism
  $`(-, Y) \longrightarrow F`: there is a split epimorphism $`Y \longrightarrow P` compatible with
  the two.
* *Tops of representable functors.* For an ideal $`I` of $`C`, the quotient
  $`(-, X) \longrightarrow (-, X) / I(-, X)`, read as the functor
  $`Z \mapsto \operatorname{Hom}_{C/I}(Z, X)` of the quotient category, is a projective cover
  exactly when $`I(X, X)` lies in the radical of $`\operatorname{End} X`. In particular the quotient
  $`(-, X) \longrightarrow S_X = (-, X) / \operatorname{rad}(-, X)` by the radical is a projective
  cover for every $`X`, and when $`\operatorname{End} X` is local the functor $`S_X` is simple.
* *Existence.* A quotient of $`(-, P_1 \boxplus \cdots \boxplus P_n)` with every
  $`\operatorname{End} P_i` local has a projective cover; so in a Krull-Schmidt category every
  finitely generated functor has one. If an epimorphism
  $`p : (-, P_1 \boxplus \cdots \boxplus P_n) \longrightarrow F` with local
  $`\operatorname{End} P_i` is not right minimal, the radical criterion gives $`\psi` outside the
  radical with $`(-, \psi) \gg p = 0`. One component $`P_i \longrightarrow P_j` of $`\psi` is then
  an isomorphism, which lets the summand $`P_j` be dropped while keeping an epimorphism onto $`F`;
  the number of summands decreases.

## Main definitions

* {forward}`TauCeti.IsRepresentableProjectiveCover`: $`p : (-, P) \longrightarrow F` is a projective
  cover of $`F`.

## Main results

* {forward}`TauCeti.isRepresentableProjectiveCover_iff`: the radical criterion for right minimality.
* {forward}`TauCeti.IsRepresentableProjectiveCover.isIso_of_comp_eq`: rigidity, and
  {forward}`TauCeti.IsRepresentableProjectiveCover.exists_iso` the uniqueness of projective covers.
* {forward}`TauCeti.IsRepresentableProjectiveCover.comp_isIso` and
  {forward}`TauCeti.IsRepresentableProjectiveCover.preadditiveYoneda_map_comp`: transport of
  projective covers along isomorphisms of targets and of sources.
* {forward}`TauCeti.IsRepresentableProjectiveCover.exists_comp_eq_and_isSplitEpi`: a projective
  cover is a retract of every epimorphism from a representable functor.
* {forward}`TauCeti.MorphismIdeal.isRepresentableProjectiveCover_preadditiveYonedaMap_quotientFunctor_iff`:
  the cover of $`(-, X) / I(-, X)`, and
  {forward}`TauCeti.isRepresentableProjectiveCover_preadditiveYonedaMap_jacobsonRadicalIdeal` its
  radical case.
* {forward}`TauCeti.simple_comp_preadditiveYoneda_obj_quotientFunctor_jacobsonRadicalIdeal`: $`S_X`
  is simple when $`\operatorname{End} X` is local.
* {forward}`TauCeti.exists_isRepresentableProjectiveCover_of_epi_biproduct`: a quotient of the
  representable functor of a finite biproduct of objects with local endomorphism rings has a
  projective cover, and {forward}`TauCeti.IsKrullSchmidt.exists_isRepresentableProjectiveCover` the
  resulting existence of projective covers of finitely generated functors in a Krull-Schmidt
  category.

## References

* Henning Krause, _Krull-Schmidt categories and projective covers_, Expo. Math. 33 (2015),
  535–549, Sections 3 and 4.
* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  University Press (1995), I.2 and I.4.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}

/-- A *projective cover* of a functor {lean}`F : Cᵒᵖ ⥤ AddCommGrpCat` by a representable functor: an
epimorphism $`p : (-, P) \longrightarrow F` that is right minimal, in that every endomorphism
$`\varphi` of {lean}`P` with $`(-, \varphi) \gg p = p` is an isomorphism. -/
structure IsRepresentableProjectiveCover {P : C} (p : preadditiveYoneda.obj P ⟶ F) : Prop where
  /-- A projective cover is an epimorphism. -/
  epi : Epi p
  /-- A projective cover is right minimal. -/
  isIso_of_preadditiveYoneda_map_comp_eq (φ : P ⟶ P) : preadditiveYoneda.map φ ≫ p = p → IsIso φ

/-- *The radical criterion.* An epimorphism $`p : (-, P) \longrightarrow F` is a projective cover
exactly when every endomorphism $`\psi` of {lean}`P` with $`(-, \psi) \gg p = 0` lies in the radical
of {lean}`End P`. -/
theorem isRepresentableProjectiveCover_iff {P : C} (p : preadditiveYoneda.obj P ⟶ F) :
    IsRepresentableProjectiveCover p ↔
      Epi p ∧ ∀ ψ : P ⟶ P, preadditiveYoneda.map ψ ≫ p = 0 → ψ ∈ jacobsonRadical P P := by
  have h := preadditiveYoneda.isIso_of_map_comp_eq_self_iff_forall_mem_jacobsonRadical p
  exact ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, h.mp hmin⟩, fun ⟨hp, hrad⟩ ↦ ⟨hp, h.mpr hrad⟩⟩

namespace IsRepresentableProjectiveCover

variable {P Q : C} {p : preadditiveYoneda.obj P ⟶ F} {q : preadditiveYoneda.obj Q ⟶ F}

/-- A functor with a projective cover is finitely generated. -/
theorem isFinitelyGeneratedFunctor (hp : IsRepresentableProjectiveCover p) :
    IsFinitelyGeneratedFunctor F :=
  have := hp.epi
  (isFinitelyGeneratedFunctor_preadditiveYoneda_obj P).of_epi p

/-- *Rigidity of projective covers.* A morphism $`u : P \longrightarrow Q` between the sources of
two projective covers of {lean}`F` that commutes with them is an isomorphism. -/
theorem isIso_of_comp_eq (hp : IsRepresentableProjectiveCover p)
    (hq : IsRepresentableProjectiveCover q) {u : P ⟶ Q} (hu : preadditiveYoneda.map u ≫ q = p) :
    IsIso u := by
  have := hp.epi
  obtain ⟨v, hv⟩ := exists_preadditiveYoneda_map_comp_eq p q
  have huv : IsIso (u ≫ v) :=
    hp.isIso_of_preadditiveYoneda_map_comp_eq _ (by rw [Functor.map_comp, Category.assoc, hv, hu])
  have hvu : IsIso (v ≫ u) :=
    hq.isIso_of_preadditiveYoneda_map_comp_eq _ (by rw [Functor.map_comp, Category.assoc, hu, hv])
  have : Mono u := mono_of_mono u v
  have : IsSplitEpi u := .mk' ⟨inv (v ≫ u) ≫ v, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  exact isIso_of_mono_of_isSplitEpi u

/-- *Uniqueness of projective covers.* Two projective covers of {lean}`F` are isomorphic by an
isomorphism commuting with them. -/
theorem exists_iso (hp : IsRepresentableProjectiveCover p) (hq : IsRepresentableProjectiveCover q) :
    ∃ e : P ≅ Q, preadditiveYoneda.map e.hom ≫ q = p := by
  have := hq.epi
  obtain ⟨u, hu⟩ := exists_preadditiveYoneda_map_comp_eq q p
  have := hp.isIso_of_comp_eq hq hu
  exact ⟨asIso u, hu⟩

/-- *A projective cover is a retract of every epimorphism from a representable functor.* If
$`p : (-, P) \longrightarrow F` is a projective cover and $`q : (-, Y) \longrightarrow F` is an
epimorphism, then {lean}`q` factors through {lean}`p` by a split epimorphism $`Y \longrightarrow P`.
-/
theorem exists_comp_eq_and_isSplitEpi (hp : IsRepresentableProjectiveCover p) {Y : C}
    (q : preadditiveYoneda.obj Y ⟶ F) [Epi q] :
    ∃ u : Y ⟶ P, preadditiveYoneda.map u ≫ p = q ∧ IsSplitEpi u := by
  have := hp.epi
  obtain ⟨u, hu⟩ := exists_preadditiveYoneda_map_comp_eq p q
  obtain ⟨v, hv⟩ := exists_preadditiveYoneda_map_comp_eq q p
  have hvu : IsIso (v ≫ u) :=
    hp.isIso_of_preadditiveYoneda_map_comp_eq _ (by rw [Functor.map_comp, Category.assoc, hu, hv])
  exact ⟨u, hu, .mk' ⟨inv (v ≫ u) ≫ v, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩

/-- Composing a projective cover with an isomorphism of functors gives a projective cover. -/
theorem comp_isIso (hp : IsRepresentableProjectiveCover p) (e : F ⟶ G) [IsIso e] :
    IsRepresentableProjectiveCover (p ≫ e) where
  epi := by have := hp.epi; infer_instance
  isIso_of_preadditiveYoneda_map_comp_eq φ hφ :=
    hp.isIso_of_preadditiveYoneda_map_comp_eq φ (by simpa using hφ =≫ inv e)

/-- Precomposing a projective cover with $`(-, e)` for an isomorphism {lean}`e` of sources gives a
projective cover. -/
theorem preadditiveYoneda_map_comp (hp : IsRepresentableProjectiveCover p) {P' : C}
    (e : P' ≅ P) : IsRepresentableProjectiveCover (preadditiveYoneda.map e.hom ≫ p) where
  epi := by have := hp.epi; infer_instance
  isIso_of_preadditiveYoneda_map_comp_eq φ hφ := by
    have : IsIso (e.inv ≫ φ ≫ e.hom) :=
      hp.isIso_of_preadditiveYoneda_map_comp_eq _ (by simp [hφ])
    have hφe : φ = e.hom ≫ (e.inv ≫ φ ≫ e.hom) ≫ e.inv := by simp
    rw [hφe]
    infer_instance

end IsRepresentableProjectiveCover

/-- An epimorphism out of the representable functor of a zero object is a projective cover. In
particular $`(-, 0) \longrightarrow 0` is a projective cover of the zero functor. -/
theorem isRepresentableProjectiveCover_of_isZero {P : C} (hP : IsZero P)
    (p : preadditiveYoneda.obj P ⟶ F) [Epi p] : IsRepresentableProjectiveCover p where
  epi := inferInstance
  isIso_of_preadditiveYoneda_map_comp_eq φ _ := by
    rw [hP.eq_of_src φ (𝟙 P)]
    infer_instance

/-! ### Tops of representable functors -/

section Top

/-- For a full additive functor {lean}`Φ : C ⥤ D`, the epimorphism
$`(-, X) \longrightarrow (\Phi -, \Phi X)` applying {lean}`Φ` is a projective cover exactly when
every endomorphism of {lean}`X` killed by {lean}`Φ` is radical. -/
theorem isRepresentableProjectiveCover_preadditiveYonedaMap_iff {D : Type*} [Category.{v} D]
    [Preadditive D] (Φ : C ⥤ D) [Φ.Additive] [Φ.Full] (X : C) :
    IsRepresentableProjectiveCover (preadditiveYonedaMap Φ X) ↔
      ∀ ψ : X ⟶ X, Φ.map ψ = 0 → ψ ∈ jacobsonRadical X X := by
  simp only [isRepresentableProjectiveCover_iff,
    preadditiveYoneda_map_comp_preadditiveYonedaMap_eq_zero_iff]
  exact and_iff_right inferInstance

/-- *Projective covers of the tops of representable functors.* For an ideal {lean}`I` of {lean}`C`,
the quotient $`(-, X) \longrightarrow (-, X) / I(-, X)`, the functor
$`Z \mapsto \operatorname{Hom}_{C/I}(Z, X)` of the quotient category, is a projective cover exactly
when $`I(X, X)` lies in the radical of {lean}`End X`. -/
theorem MorphismIdeal.isRepresentableProjectiveCover_preadditiveYonedaMap_quotientFunctor_iff
    (I : MorphismIdeal C) (X : C) :
    IsRepresentableProjectiveCover (preadditiveYonedaMap I.quotientFunctor X) ↔
      I.hom X X ≤ jacobsonRadical X X := by
  rw [isRepresentableProjectiveCover_preadditiveYonedaMap_iff, IsMemLE.le_iff_mem_imp_mem]
  simp only [MorphismIdeal.quotientFunctor_map_eq_zero_iff]

/-- *The radical top of a representable functor.* For every object {lean}`X`, the quotient
$`(-, X) \longrightarrow S_X = (-, X) / \operatorname{rad}(-, X)` is a projective cover. -/
theorem isRepresentableProjectiveCover_preadditiveYonedaMap_jacobsonRadicalIdeal (X : C) :
    IsRepresentableProjectiveCover
      (preadditiveYonedaMap (jacobsonRadicalIdeal C).quotientFunctor X) :=
  ((jacobsonRadicalIdeal C).isRepresentableProjectiveCover_preadditiveYonedaMap_quotientFunctor_iff
    X).2 (jacobsonRadicalIdeal_hom X X).le

/-- *The top $`S_X = (-, X) / \operatorname{rad}(-, X)` is a simple functor* when {lean}`End X` is
local. -/
theorem simple_comp_preadditiveYoneda_obj_quotientFunctor_jacobsonRadicalIdeal (X : C)
    [IsLocalRing (End X)] :
    Simple ((jacobsonRadicalIdeal C).quotientFunctor.op ⋙
      preadditiveYoneda.obj ((jacobsonRadicalIdeal C).quotientFunctor.obj X)) := by
  set Q := (jacobsonRadicalIdeal C).quotientFunctor
  have hrad {Z : C} (h : Z ⟶ X) : Q.map h = 0 ↔ h ∈ jacobsonRadical Z X := by
    simp [Q]
  refine ⟨fun {H} f _ ↦ ⟨fun _ h0 ↦ ?_, fun hf ↦ ?_⟩⟩
  · -- `S_X` is nonzero: the class of `𝟙 X` survives, as `𝟙 X` is not radical.
    have h1 : 𝟙 (Q.op ⋙ preadditiveYoneda.obj (Q.obj X)) = 0 :=
      (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans comp_zero)
    have h2 : Q.map (𝟙 X) = 0 := by
      rw [← preadditiveYoneda_map_comp_preadditiveYonedaMap_eq_zero_iff, preadditiveYoneda.map_id,
        Category.id_comp, ← Category.comp_id (preadditiveYonedaMap Q X), h1, comp_zero]
    exact mem_jacobsonRadical_iff_not_isIso.1 ((hrad _).1 h2) inferInstance
  · -- A nonzero subfunctor contains the class of a nonradical, hence split, epimorphism
    -- `h : Z ⟶ X`, hence the class of `𝟙 X`, which generates `S_X`.
    obtain ⟨Z, y, hy⟩ : ∃ (Z : Cᵒᵖ) (y : H.obj Z), f.app Z y ≠ 0 := by
      by_contra! h
      exact hf (by ext Z y; simp [h])
    obtain ⟨h, hh⟩ := Q.map_surjective (f.app Z y)
    have : IsSplitEpi h := by
      by_contra hse
      exact hy (hh ▸ (hrad h).2 (mem_jacobsonRadical_iff_not_isSplitEpi.2 hse))
    -- `S_X` acts on the class of `g` by precomposition.
    have hmap {W Z : C} (k : W ⟶ Z) (g : Z ⟶ X) :
        (Q.op ⋙ preadditiveYoneda.obj (Q.obj X)).map k.op (Q.map g) = Q.map (k ≫ g) := by
      rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, Q.map_comp]
      exact preadditiveYoneda_obj_map_apply _ _
    have hX : f.app (op X) (H.map (section_ h).op y) = Q.map (𝟙 X) := by
      rw [NatTrans.naturality_apply, ← hh, hmap, IsSplitEpi.id]
    have (W : Cᵒᵖ) : Epi (f.app W) := by
      refine (AddCommGrpCat.epi_iff_surjective _).2 fun x ↦ ?_
      obtain ⟨k, rfl⟩ := Q.map_surjective x
      refine ⟨H.map k.op (H.map (section_ h).op y), ?_⟩
      rw [NatTrans.naturality_apply, hX, hmap, Category.comp_id]
    have : Epi f := NatTrans.epi_of_epi_app f
    exact isIso_of_mono_of_epi f

end Top

/-! ### Existence in Krull-Schmidt categories -/

section KrullSchmidt

variable [HasFiniteBiproducts C]

/-- An epimorphism onto {lean}`F` out of the representable functor of a biproduct of objects with
local endomorphism rings that is not a projective cover can be replaced by one out of a
biproduct with one summand fewer. -/
private theorem exists_epi_of_not_isRepresentableProjectiveCover {J : Type*} [Finite J]
    (P : J → C) (hP : ∀ j, IsLocalRing (End (P j))) (p : preadditiveYoneda.obj (⨁ P) ⟶ F) [Epi p]
    (hp : ¬ IsRepresentableProjectiveCover p) :
    ∃ j : J, Epi (preadditiveYoneda.map (biproduct.fromSubtype P (· ≠ j)) ≫ p) := by
  classical
  -- By the radical criterion some `ψ` outside the radical satisfies `(-, ψ) ≫ p = 0`; one of its
  -- components `P i ⟶ P j` is then outside the radical, hence an isomorphism.
  obtain ⟨ψ, hψ, hψrad⟩ : ∃ ψ : ⨁ P ⟶ ⨁ P, preadditiveYoneda.map ψ ≫ p = 0 ∧
      ψ ∉ jacobsonRadical (⨁ P) (⨁ P) := by
    by_contra! h
    exact hp ((isRepresentableProjectiveCover_iff p).2 ⟨inferInstance, h⟩)
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι P i ≫ ψ ∉ jacobsonRadical (P i) (⨁ P) := by
    by_contra! h
    exact hψrad ((mem_jacobsonRadical_biproduct_left_iff P).2 h)
  obtain ⟨j, hj⟩ : ∃ j, (biproduct.ι P i ≫ ψ) ≫ biproduct.π P j ∉ jacobsonRadical (P i) (P j) := by
    by_contra! h
    exact hi ((mem_jacobsonRadical_biproduct_right_iff P).2 h)
  have := hP i
  have := hP j
  obtain ⟨u, hu, hc⟩ : ∃ u : P i ⟶ ⨁ P, preadditiveYoneda.map u ≫ p = 0 ∧
      IsIso (u ≫ biproduct.π P j) :=
    ⟨biproduct.ι P i ≫ ψ, by rw [Functor.map_comp, Category.assoc, hψ, comp_zero],
      not_not.1 fun h ↦ hj (mem_jacobsonRadical_iff_not_isIso.2 h)⟩
  refine ⟨j, ?_⟩
  -- Since `u ≫ π j` is invertible, the identity of `⨁ P` is the sum of a map through `u` and a
  -- map through the summands other than `P j`.
  set e := biproduct.fromSubtype P (· ≠ j)
  set r := biproduct.toSubtype P (· ≠ j) -
    biproduct.π P j ≫ inv (u ≫ biproduct.π P j) ≫ u ≫ biproduct.toSubtype P (· ≠ j)
  have key : 𝟙 (⨁ P) = biproduct.π P j ≫ inv (u ≫ biproduct.π P j) ≫ u + r ≫ e := by
    refine biproduct.hom_ext _ _ fun k ↦ ?_
    by_cases hk : k = j
    · subst hk
      simp [e, r]
    · simp [e, r, hk]
  have hfac : preadditiveYoneda.map r ≫ preadditiveYoneda.map e ≫ p = p := by
    conv_rhs => rw [← Category.id_comp p, ← preadditiveYoneda.map_id, key]
    simp only [Functor.map_add, Preadditive.add_comp, Functor.map_comp, Category.assoc, hu,
      comp_zero, zero_add]
  exact epi_of_epi_fac hfac

/-- An epimorphism onto {lean}`F` out of the representable functor of a finite biproduct of objects
with local endomorphism rings can be shrunk to a projective cover of {lean}`F`. -/
private theorem exists_isRepresentableProjectiveCover_of_biproduct (n : ℕ) :
    ∀ {J : Type*} [Fintype J] (P : J → C), Fintype.card J = n → (∀ j, IsLocalRing (End (P j))) →
      ∀ (p : preadditiveYoneda.obj (⨁ P) ⟶ F), Epi p →
        ∃ (Q : C) (q : preadditiveYoneda.obj Q ⟶ F), IsRepresentableProjectiveCover q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J _ P hn hP p hp
    by_cases hmin : IsRepresentableProjectiveCover p
    · exact ⟨_, p, hmin⟩
    classical
    obtain ⟨j, hj⟩ := exists_epi_of_not_isRepresentableProjectiveCover P hP p hmin
    exact ih _ (hn ▸ Fintype.card_subtype_lt (x := j) (by simp))
      (Subtype.restrict (· ≠ j) P) rfl (fun k ↦ hP k.val) _ hj

/-- A quotient of the representable functor $`(-, P_1 \boxplus \cdots \boxplus P_n)` of a finite
biproduct of objects with local endomorphism rings has a projective cover. -/
theorem exists_isRepresentableProjectiveCover_of_epi_biproduct {J : Type*} [Finite J] (P : J → C)
    (hP : ∀ j, IsLocalRing (End (P j))) (p : preadditiveYoneda.obj (⨁ P) ⟶ F) [Epi p] :
    ∃ (Q : C) (q : preadditiveYoneda.obj Q ⟶ F), IsRepresentableProjectiveCover q := by
  have := Fintype.ofFinite J
  exact exists_isRepresentableProjectiveCover_of_biproduct _ P rfl hP p inferInstance

/-- *Projective covers exist in Krull-Schmidt categories.* In a Krull-Schmidt category every
finitely generated functor {lean}`F : Cᵒᵖ ⥤ AddCommGrpCat` has a projective cover. -/
theorem IsKrullSchmidt.exists_isRepresentableProjectiveCover [IsKrullSchmidt C]
    (hF : IsFinitelyGeneratedFunctor F) :
    ∃ (P : C) (p : preadditiveYoneda.obj P ⟶ F), IsRepresentableProjectiveCover p := by
  obtain ⟨Y, p, hp⟩ := (isFinitelyGeneratedFunctor_iff_exists_single _).1 hF
  obtain ⟨n, P, hP, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct Y
  exact exists_isRepresentableProjectiveCover_of_epi_biproduct P hP
    (preadditiveYoneda.map e.inv ≫ p)

end KrullSchmidt

end TauCeti
