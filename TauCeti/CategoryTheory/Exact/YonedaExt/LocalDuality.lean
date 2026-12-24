/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Cogenerator.Basic
public import TauCeti.CategoryTheory.Exact.YonedaExt.AlmostSplit
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
public import TauCeti.CategoryTheory.Exact.YonedaExt.TrivialIdeal
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
import TauCeti.CategoryTheory.Preadditive.Radical.TopDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The local Auslander–Reiten duality of an exact category

Let $`E` be an exact structure on an $`R`-linear category, $`\mathcal{P}` and $`\mathcal{I}` its
ideals of projectively and injectively trivial morphisms, and $`D = \operatorname{Hom}_R(-, Q)` the
dual into an injective $`R`-module $`Q` for which each $`\operatorname{Hom}_R(R / \mathfrak{m}, Q)`
has length one, so that $`D` preserves length and is a duality on modules of finite length. Over a
commutative Artinian ring, or whenever $`R / J(R)` is semisimple, an injective hull of $`R / J(R)`
is such a module ({module -checked}`TauCeti.RingTheory.MatlisDuality.Semilocal`). Fix objects $`A`
and $`T` and a linear form $`\varphi : \operatorname{Ext}^1_E(A, T) \to Q`. It induces two pairings,
both written as a map to a dual:

* $`\operatorname{stablePairing}(\varphi, B) : (E/\mathcal{P})(A, B) \to D \operatorname{Ext}^1_E(B, T)`,
  $`c \mapsto (\eta \mapsto \varphi(c^* \eta))`;
* $`\operatorname{costablePairing}(\varphi, X) : (E/\mathcal{I})(X, T) \to D \operatorname{Ext}^1_E(A, X)`,
  $`a \mapsto (\xi \mapsto \varphi(a_* \xi))`.

By the Yoneda lemma, a natural isomorphism
$`(E/\mathcal{P})(A, -) \cong D \operatorname{Ext}^1_E(-, T)` is the same as a linear form
$`\varphi` for which every $`\operatorname{stablePairing}(\varphi, B)` is bijective, $`\varphi`
being the image of the identity of $`A`; dually, every $`\operatorname{costablePairing}(\varphi, X)`
is bijective exactly when $`(E/\mathcal{I})(-, T) \cong D \operatorname{Ext}^1_E(A, -)`, that is,
when $`T` represents $`D \operatorname{Ext}^1_E(A, -)` on $`E/\mathcal{I}`.

*The local theorem* says that, for $`A` and $`T` with local endomorphism rings, $`A` not projective
and $`T` not injective, and the relevant $`\operatorname{Ext}^1` of finite length, an almost-split
conflation $`T \longrightarrow Y \longrightarrow A` exists exactly when one of these pairings is
perfect, for some $`\varphi`:

* If $`\delta \in \operatorname{Ext}^1_E(A, T)` is the class of an almost-split conflation and
  $`\varphi(\delta) \ne 0`, both pairings are non-degenerate, because every nonzero class and every
  nontrivial morphism reaches $`\delta`: a nonzero $`\xi \in \operatorname{Ext}^1_E(A, X)` satisfies
  $`a_* \xi = \delta` for some $`a : X \longrightarrow T`, and a morphism $`a : X \longrightarrow T`
  outside $`\mathcal{I}` satisfies $`a_* \xi = \delta` for some $`\xi`; dually on the other side. As
  $`D` preserves length, a non-degenerate pairing with one side of finite length is perfect.
* Conversely, if one pairing is perfect, the dual of the top of the local ring
  $`\operatorname{End}(A)`, resp. $`\operatorname{End}(T)`, gives a nonzero class $`\delta` killed
  by base change along every morphism into $`A` that is not a split epimorphism, resp. by cobase
  change along every morphism out of $`T` that is not a split monomorphism. Its deflation is then
  right almost split, resp. its inflation left almost split, which uses only the locality of
  $`\operatorname{End}(A)`, resp. $`\operatorname{End}(T)`. With both endomorphism rings local, such
  a class is almost split by the extension-class criterion.

No enough projectives or injectives are assumed, and $`R` need not be Artinian.

## Main definitions

* $`\operatorname{stablePairing}(\varphi, B)` and $`\operatorname{costablePairing}(\varphi, X)`: the
  two pairings induced by a linear form $`\varphi : \operatorname{Ext}^1_E(A, T) \to Q`.
* {forward}`TauCeti.ExactStructure.stableIsoOfBijective` and
  {forward}`TauCeti.ExactStructure.costableIsoOfBijective`: objects representing
  $`D \operatorname{Ext}^1_E(-, T)` on $`E/\mathcal{P}`, resp. $`D \operatorname{Ext}^1_E(A, -)` on
  $`E/\mathcal{I}`, are isomorphic there.

## Main results

* {forward}`TauCeti.ExactStructure.Extension.exists_pullback_eq_mk_of_notMem_projectivelyTrivialIdeal`
  and
  {forward}`TauCeti.ExactStructure.Extension.exists_pushout_eq_mk_of_notMem_injectivelyTrivialIdeal`:
  every morphism outside the corresponding trivial ideal carries some class to the almost-split
  class.
* {forward}`TauCeti.ExactStructure.bijective_stablePairing_of_isAlmostSplit` and
  {forward}`TauCeti.ExactStructure.bijective_costablePairing_of_isAlmostSplit`: an almost-split
  conflation gives the dualities $`(E/\mathcal{P})(A, B) \cong D \operatorname{Ext}^1_E(B, T)` and
  $`\operatorname{Ext}^1_E(A, X) \cong D ((E/\mathcal{I})(X, T))`.
* {forward}`TauCeti.ExactStructure.exists_isRightAlmostSplit_of_bijective_stablePairing` and
  {forward}`TauCeti.ExactStructure.exists_isLeftAlmostSplit_of_bijective_costablePairing`: the
  one-sided converses, a right, resp. left, almost-split map from a perfect pairing.
* {forward}`TauCeti.ExactStructure.exists_isAlmostSplit_of_bijective_stablePairing` and
  {forward}`TauCeti.ExactStructure.exists_isAlmostSplit_of_bijective_costablePairing`: the
  converses.
* {forward}`TauCeti.ExactStructure.tfae_exists_isAlmostSplit`: *the local theorem*.

## References

* O. Iyama, H. Nakaoka, Y. Palu, _Auslander–Reiten theory in extriangulated categories_,
  arXiv:1805.03776 (v3), Lemma 2.13 and Proposition 3.3, over a field.
* H. Enomoto, _Classifications of exact structures and Cohen–Macaulay-finite algebras_, Adv. Math.
  *335* (2018), 838–877, arXiv:1705.02163, Proposition A.5, for the one-sided form over a complete
  local ring.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable {E : ExactStructure C} {A T : C}

/-! ### Morphisms detecting the almost-split class -/

namespace Extension

/-- If the deflation of $`e : T \longrightarrow Y \longrightarrow A` is right almost split, every
morphism $`c : A \longrightarrow B` that is not projectively trivial carries some class
$`\eta \in \operatorname{Ext}^1_E(B, T)` onto $`[e]` by base change. -/
theorem exists_pullback_eq_mk_of_notMem_projectivelyTrivialIdeal (e : E.Extension A T)
    (he : IsRightAlmostSplit e.g) {B : C} {c : A ⟶ B}
    (hc : c ∉ E.projectivelyTrivialIdeal.hom A B) :
    ∃ η : E.Ext1 B T, η.pullback c = Ext1.mk e := by
  rw [mem_projectivelyTrivialIdeal_iff_forall_ext1] at hc
  push Not at hc
  obtain ⟨W, ζ, hζ⟩ := hc
  obtain ⟨a, ha⟩ := e.exists_pushout_eq_mk_of_isRightAlmostSplit he hζ
  exact ⟨ζ.pushout a, by rw [Ext1.pushout_pullback, ha]⟩

/-- If the inflation of $`e : T \longrightarrow Y \longrightarrow A` is left almost split, every
morphism $`a : X \longrightarrow T` that is not injectively trivial carries some class
$`\xi \in \operatorname{Ext}^1_E(A, X)` onto $`[e]` by cobase change. -/
theorem exists_pushout_eq_mk_of_notMem_injectivelyTrivialIdeal (e : E.Extension A T)
    (he : IsLeftAlmostSplit e.f) {X : C} {a : X ⟶ T}
    (ha : a ∉ E.injectivelyTrivialIdeal.hom X T) :
    ∃ ξ : E.Ext1 A X, ξ.pushout a = Ext1.mk e := by
  rw [mem_injectivelyTrivialIdeal_iff_forall_ext1] at ha
  push Not at ha
  obtain ⟨W, ζ, hζ⟩ := ha
  obtain ⟨u, hu⟩ := e.exists_pullback_eq_mk_of_isLeftAlmostSplit he hζ
  exact ⟨ζ.pullback u, by rw [← Ext1.pushout_pullback, hu]⟩

end Extension

/-! ### The two pairings -/

section Pairing

variable {R : Type*} [CommRing R] [Linear R C] {Q : Type w} [AddCommGroup Q] [Module R Q]

/-- The pairing $`(A \longrightarrow B) \times \operatorname{Ext}^1_E(B, T) \to Q`,
$`(c, \eta) \mapsto \varphi(c^* \eta)`, on morphisms of {lean}`C`. -/
noncomputable def pullbackPairing (φ : E.Ext1 A T →ₗ[R] Q) (B : C) :
    (A ⟶ B) →ₗ[R] E.Ext1 B T →ₗ[R] Q where
  toFun c := φ ∘ₗ Ext1.pullbackLinearMap R c
  map_add' c d := by ext η; simp [Ext1.pullback_add]
  map_smul' r c := by ext η; simp [Ext1.pullback_smul]

/-- The pairing $`(X \longrightarrow T) \times \operatorname{Ext}^1_E(A, X) \to Q`,
$`(a, \xi) \mapsto \varphi(a_* \xi)`, on morphisms of {lean}`C`. -/
noncomputable def pushoutPairing (φ : E.Ext1 A T →ₗ[R] Q) (X : C) :
    (X ⟶ T) →ₗ[R] E.Ext1 A X →ₗ[R] Q where
  toFun a := φ ∘ₗ Ext1.pushoutLinearMap R a
  map_add' a b := by ext ξ; simp [Ext1.pushout_add]
  map_smul' r a := by ext ξ; simp [Ext1.pushout_smul]

@[simp]
theorem pullbackPairing_apply (φ : E.Ext1 A T →ₗ[R] Q) {B : C} (c : A ⟶ B) (η : E.Ext1 B T) :
    pullbackPairing φ B c η = φ (η.pullback c) := by
  simp [pullbackPairing]

@[simp]
theorem pushoutPairing_apply (φ : E.Ext1 A T →ₗ[R] Q) {X : C} (a : X ⟶ T) (ξ : E.Ext1 A X) :
    pushoutPairing φ X a ξ = φ (ξ.pushout a) := by
  simp [pushoutPairing]

/-- *The pairing on the projectively stable category*: a linear form
$`\varphi : \operatorname{Ext}^1_E(A, T) \to Q` induces
$`(E/\mathcal{P})(A, B) \to D \operatorname{Ext}^1_E(B, T)`,
$`c \mapsto (\eta \mapsto \varphi(c^* \eta))`. It is well defined because a projectively trivial
morphism kills $`\operatorname{Ext}^1` by base change. -/
noncomputable def stablePairing (φ : E.Ext1 A T →ₗ[R] Q) (B : C) :
    (E.projectivelyTrivialIdeal.quotientFunctor.obj A ⟶
        E.projectivelyTrivialIdeal.quotientFunctor.obj B) →ₗ[R] E.Ext1 B T →ₗ[R] Q :=
  (E.projectivelyTrivialIdeal.homSubmodule R A B).liftQ (pullbackPairing φ B)
      (fun c hc ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun η ↦ by
        simp [(mem_projectivelyTrivialIdeal_iff_forall_ext1.mp
          ((MorphismIdeal.mem_homSubmodule R _ c).mp hc)) T η]) ∘ₗ
    (E.projectivelyTrivialIdeal.homLinearEquiv R A B).symm.toLinearMap

/-- *The pairing on the injectively stable category*: a linear form
$`\varphi : \operatorname{Ext}^1_E(A, T) \to Q` induces
$`(E/\mathcal{I})(X, T) \to D \operatorname{Ext}^1_E(A, X)`,
$`a \mapsto (\xi \mapsto \varphi(a_* \xi))`. It is well defined because an injectively trivial
morphism kills $`\operatorname{Ext}^1` by cobase change. -/
noncomputable def costablePairing (φ : E.Ext1 A T →ₗ[R] Q) (X : C) :
    (E.injectivelyTrivialIdeal.quotientFunctor.obj X ⟶
        E.injectivelyTrivialIdeal.quotientFunctor.obj T) →ₗ[R] E.Ext1 A X →ₗ[R] Q :=
  (E.injectivelyTrivialIdeal.homSubmodule R X T).liftQ (pushoutPairing φ X)
      (fun a ha ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun ξ ↦ by
        simp [(mem_injectivelyTrivialIdeal_iff_forall_ext1.mp
          ((MorphismIdeal.mem_homSubmodule R _ a).mp ha)) A ξ]) ∘ₗ
    (E.injectivelyTrivialIdeal.homLinearEquiv R X T).symm.toLinearMap

@[simp]
theorem stablePairing_map (φ : E.Ext1 A T →ₗ[R] Q) {B : C} (c : A ⟶ B) (η : E.Ext1 B T) :
    stablePairing φ B (E.projectivelyTrivialIdeal.quotientFunctor.map c) η = φ (η.pullback c) := by
  simp [stablePairing]

@[simp]
theorem costablePairing_map (φ : E.Ext1 A T →ₗ[R] Q) {X : C} (a : X ⟶ T) (ξ : E.Ext1 A X) :
    costablePairing φ X (E.injectivelyTrivialIdeal.quotientFunctor.map a) ξ = φ (ξ.pushout a) := by
  simp [costablePairing]

@[simp]
theorem stablePairing_id (φ : E.Ext1 A T →ₗ[R] Q) :
    stablePairing φ A (𝟙 (E.projectivelyTrivialIdeal.quotientFunctor.obj A)) = φ := by
  ext η
  rw [← E.projectivelyTrivialIdeal.quotientFunctor.map_id, stablePairing_map, Ext1.pullback_id]

/-- The stable pairing of a composite $`x \gg y` is that of {lean}`y` with the form {lean}`x`
induces. -/
theorem stablePairing_comp (φ : E.Ext1 A T →ₗ[R] Q) {B B' : C}
    (x : E.projectivelyTrivialIdeal.quotientFunctor.obj A ⟶
      E.projectivelyTrivialIdeal.quotientFunctor.obj B)
    (y : E.projectivelyTrivialIdeal.quotientFunctor.obj B ⟶
      E.projectivelyTrivialIdeal.quotientFunctor.obj B') :
    stablePairing φ B' (x ≫ y) = stablePairing (stablePairing φ B x) B' y := by
  obtain ⟨c, rfl⟩ := E.projectivelyTrivialIdeal.quotientFunctor.map_surjective x
  obtain ⟨d, rfl⟩ := E.projectivelyTrivialIdeal.quotientFunctor.map_surjective y
  ext η
  rw [← Functor.map_comp, stablePairing_map, stablePairing_map, stablePairing_map,
    Ext1.pullback_pullback]

@[simp]
theorem costablePairing_id (φ : E.Ext1 A T →ₗ[R] Q) :
    costablePairing φ T (𝟙 (E.injectivelyTrivialIdeal.quotientFunctor.obj T)) = φ := by
  ext ξ
  rw [← E.injectivelyTrivialIdeal.quotientFunctor.map_id, costablePairing_map, Ext1.pushout_id]

/-- The costable pairing of a composite $`x \gg y` is that of {lean}`x` with the form {lean}`y`
induces. -/
theorem costablePairing_comp (φ : E.Ext1 A T →ₗ[R] Q) {X Y : C}
    (x : E.injectivelyTrivialIdeal.quotientFunctor.obj X ⟶
      E.injectivelyTrivialIdeal.quotientFunctor.obj Y)
    (y : E.injectivelyTrivialIdeal.quotientFunctor.obj Y ⟶
      E.injectivelyTrivialIdeal.quotientFunctor.obj T) :
    costablePairing φ X (x ≫ y) = costablePairing (costablePairing φ Y y) X x := by
  obtain ⟨a, rfl⟩ := E.injectivelyTrivialIdeal.quotientFunctor.map_surjective x
  obtain ⟨b, rfl⟩ := E.injectivelyTrivialIdeal.quotientFunctor.map_surjective y
  ext ξ
  rw [← Functor.map_comp, costablePairing_map, costablePairing_map, costablePairing_map,
    Ext1.pushout_pushout]

/-- *Representing objects are unique in $`E/\mathcal{P}`.* If {lean}`A` and {lean}`A'` both
represent $`D \operatorname{Ext}^1_E(-, T)` on $`E/\mathcal{P}`, with universal elements {lean}`φ`
and {lean}`φ'`, they are isomorphic in $`E/\mathcal{P}`, by the isomorphism whose stable pairing
with {lean}`φ` is {lean}`φ'`. -/
noncomputable def stableIsoOfBijective {A' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A' T →ₗ[R] Q} (h : ∀ B, Function.Bijective (stablePairing φ B))
    (h' : ∀ B, Function.Bijective (stablePairing φ' B)) :
    E.projectivelyTrivialIdeal.quotientFunctor.obj A ≅
      E.projectivelyTrivialIdeal.quotientFunctor.obj A' where
  hom := Function.surjInv (h A').2 φ'
  inv := Function.surjInv (h' A).2 φ
  hom_inv_id := (h A).1 <| by
    rw [stablePairing_comp, Function.surjInv_eq (f := stablePairing φ A') (h A').2,
      Function.surjInv_eq (f := stablePairing φ' A) (h' A).2, stablePairing_id]
  inv_hom_id := (h' A').1 <| by
    rw [stablePairing_comp, Function.surjInv_eq (f := stablePairing φ' A) (h' A).2,
      Function.surjInv_eq (f := stablePairing φ A') (h A').2, stablePairing_id]

@[simp]
theorem stablePairing_stableIsoOfBijective_hom {A' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A' T →ₗ[R] Q} (h : ∀ B, Function.Bijective (stablePairing φ B))
    (h' : ∀ B, Function.Bijective (stablePairing φ' B)) :
    stablePairing φ A' (stableIsoOfBijective h h').hom = φ' :=
  Function.surjInv_eq (f := stablePairing φ A') (h A').2 φ'

@[simp]
theorem stablePairing_stableIsoOfBijective_inv {A' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A' T →ₗ[R] Q} (h : ∀ B, Function.Bijective (stablePairing φ B))
    (h' : ∀ B, Function.Bijective (stablePairing φ' B)) :
    stablePairing φ' A (stableIsoOfBijective h h').inv = φ :=
  Function.surjInv_eq (f := stablePairing φ' A) (h' A).2 φ

@[simp]
theorem stableIsoOfBijective_symm {A' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A' T →ₗ[R] Q} (h : ∀ B, Function.Bijective (stablePairing φ B))
    (h' : ∀ B, Function.Bijective (stablePairing φ' B)) :
    (stableIsoOfBijective h h').symm = stableIsoOfBijective h' h :=
  Iso.ext <| (h' A).1 <| by
    rw [Iso.symm_hom, stablePairing_stableIsoOfBijective_inv,
      stablePairing_stableIsoOfBijective_hom]

/-- *Representing objects are unique in $`E/\mathcal{I}`.* If {lean}`T` and {lean}`T'` both
represent $`D \operatorname{Ext}^1_E(A, -)` on $`E/\mathcal{I}`, with universal elements {lean}`φ`
and {lean}`φ'`, they are isomorphic in $`E/\mathcal{I}`, by the isomorphism whose costable pairing
with {lean}`φ'` is {lean}`φ`. -/
noncomputable def costableIsoOfBijective {T' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A T' →ₗ[R] Q} (h : ∀ X, Function.Bijective (costablePairing φ X))
    (h' : ∀ X, Function.Bijective (costablePairing φ' X)) :
    E.injectivelyTrivialIdeal.quotientFunctor.obj T ≅
      E.injectivelyTrivialIdeal.quotientFunctor.obj T' where
  hom := Function.surjInv (h' T).2 φ
  inv := Function.surjInv (h T').2 φ'
  hom_inv_id := (h T).1 <| by
    rw [costablePairing_comp, Function.surjInv_eq (f := costablePairing φ T') (h T').2,
      Function.surjInv_eq (f := costablePairing φ' T) (h' T).2, costablePairing_id]
  inv_hom_id := (h' T').1 <| by
    rw [costablePairing_comp, Function.surjInv_eq (f := costablePairing φ' T) (h' T).2,
      Function.surjInv_eq (f := costablePairing φ T') (h T').2, costablePairing_id]

@[simp]
theorem costablePairing_costableIsoOfBijective_hom {T' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A T' →ₗ[R] Q} (h : ∀ X, Function.Bijective (costablePairing φ X))
    (h' : ∀ X, Function.Bijective (costablePairing φ' X)) :
    costablePairing φ' T (costableIsoOfBijective h h').hom = φ :=
  Function.surjInv_eq (f := costablePairing φ' T) (h' T).2 φ

@[simp]
theorem costablePairing_costableIsoOfBijective_inv {T' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A T' →ₗ[R] Q} (h : ∀ X, Function.Bijective (costablePairing φ X))
    (h' : ∀ X, Function.Bijective (costablePairing φ' X)) :
    costablePairing φ T' (costableIsoOfBijective h h').inv = φ' :=
  Function.surjInv_eq (f := costablePairing φ T') (h T').2 φ'

@[simp]
theorem costableIsoOfBijective_symm {T' : C} {φ : E.Ext1 A T →ₗ[R] Q}
    {φ' : E.Ext1 A T' →ₗ[R] Q} (h : ∀ X, Function.Bijective (costablePairing φ X))
    (h' : ∀ X, Function.Bijective (costablePairing φ' X)) :
    (costableIsoOfBijective h h').symm = costableIsoOfBijective h' h :=
  Iso.ext <| (h T').1 <| by
    rw [Iso.symm_hom, costablePairing_costableIsoOfBijective_inv,
      costablePairing_costableIsoOfBijective_hom]

/-- *Transport of a representing object along an isomorphism of $`E/\mathcal{I}`.* If
{lean}`costablePairing φ X` is bijective and $`b : T' \longrightarrow T` becomes invertible in
$`E/\mathcal{I}`, then the costable pairing of $`\xi \mapsto \varphi(b_* \xi)` at {lean}`X` is
bijective. -/
theorem bijective_costablePairing_comp_pushout {T' X : C} {φ : E.Ext1 A T →ₗ[R] Q}
    (h : Function.Bijective (costablePairing φ X)) {b : T' ⟶ T}
    (hb : IsIso (E.injectivelyTrivialIdeal.quotientFunctor.map b)) :
    Function.Bijective (costablePairing (φ ∘ₗ Ext1.pushoutLinearMap R b) X) := by
  have : ⇑(costablePairing (φ ∘ₗ Ext1.pushoutLinearMap R b) X) = ⇑(costablePairing φ X) ∘
      ⇑((Iso.refl _).homCongr (asIso (E.injectivelyTrivialIdeal.quotientFunctor.map b))) := by
    funext x
    obtain ⟨a, rfl⟩ := E.injectivelyTrivialIdeal.quotientFunctor.map_surjective x
    ext ξ
    simp [Iso.homCongr_apply, ← Functor.map_comp]
  rw [this]
  exact h.comp (Equiv.bijective _)

/-- *Transport of a representing object along an isomorphism of $`E/\mathcal{P}`.* If
{lean}`stablePairing φ B` is bijective and $`c : A \longrightarrow A'` becomes invertible in
$`E/\mathcal{P}`, then the stable pairing of $`\eta \mapsto \varphi(c^* \eta)` at {lean}`B` is
bijective. -/
theorem bijective_stablePairing_comp_pullback {A' B : C} {φ : E.Ext1 A T →ₗ[R] Q}
    (h : Function.Bijective (stablePairing φ B)) {c : A ⟶ A'}
    (hc : IsIso (E.projectivelyTrivialIdeal.quotientFunctor.map c)) :
    Function.Bijective (stablePairing (φ ∘ₗ Ext1.pullbackLinearMap R c) B) := by
  have : ⇑(stablePairing (φ ∘ₗ Ext1.pullbackLinearMap R c) B) = ⇑(stablePairing φ B) ∘
      ⇑((asIso (E.projectivelyTrivialIdeal.quotientFunctor.map c)).symm.homCongr (Iso.refl _)) := by
    funext x
    obtain ⟨d, rfl⟩ := E.projectivelyTrivialIdeal.quotientFunctor.map_surjective x
    ext η
    simp [Iso.homCongr_apply, ← Functor.map_comp]
  rw [this]
  exact h.comp (Equiv.bijective _)

end Pairing

/-! ### The local theorem -/

section Duality

variable {R : Type*} [CommRing R] [Linear R C] {Q : Type w} [AddCommGroup Q] [Module R Q]
  [Module.Injective R Q] [Small.{w} R]
  (hQ : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] Q) = 1)

/-- Some linear form does not vanish on the class of an almost-split conflation. -/
theorem exists_apply_mk_ne_zero_of_isAlmostSplit
    (hQ : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] Q)) (e : E.Extension A T)
    (he : e.shortComplex.IsAlmostSplit) : ∃ φ : E.Ext1 A T →ₗ[R] Q, φ (Ext1.mk e) ≠ 0 :=
  exists_apply_ne_zero_of_forall_isMaximal hQ fun h0 ↦ e.not_isAlmostSplit_of_mk_eq_zero h0 he

include hQ

/-- *An almost-split class makes the stable pairing perfect.* If
$`e : T \longrightarrow Y \longrightarrow A` is almost split and $`\varphi([e]) \ne 0`, then
$`\operatorname{stablePairing}(\varphi, B) : (E/\mathcal{P})(A, B) \to D \operatorname{Ext}^1_E(B, T)`
and its flip are bijective whenever $`\operatorname{Ext}^1_E(B, T)` has finite length. -/
theorem bijective_stablePairing_of_isAlmostSplit (e : E.Extension A T)
    (he : e.shortComplex.IsAlmostSplit) {φ : E.Ext1 A T →ₗ[R] Q} (hφ : φ (Ext1.mk e) ≠ 0)
    {B : C} (hB : IsFiniteLength R (E.Ext1 B T)) :
    Function.Bijective (stablePairing φ B) ∧ Function.Bijective (stablePairing φ B).flip := by
  refine (bijective_of_injective_of_injective_flip hQ ?_ ?_ hB).2
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨c, rfl⟩ := E.projectivelyTrivialIdeal.quotientFunctor.map_surjective x
    rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff]
    by_contra hc
    obtain ⟨η, hη⟩ := e.exists_pullback_eq_mk_of_notMem_projectivelyTrivialIdeal
      he.isRightAlmostSplit_g hc
    exact hφ (by rw [← hη, ← stablePairing_map, hx, LinearMap.zero_apply])
  · refine (injective_iff_map_eq_zero _).mpr fun η hη ↦ ?_
    by_contra hne
    obtain ⟨c, hc⟩ := e.exists_pullback_eq_mk_of_isLeftAlmostSplit he.isLeftAlmostSplit_f hne
    exact hφ (by
      rw [← hc, ← stablePairing_map, ← LinearMap.flip_apply, hη, LinearMap.zero_apply])

/-- *An almost-split class makes the costable pairing perfect.* If
$`e : T \longrightarrow Y \longrightarrow A` is almost split and $`\varphi([e]) \ne 0`, then
$`\operatorname{costablePairing}(\varphi, X) : (E/\mathcal{I})(X, T) \to D \operatorname{Ext}^1_E(A, X)`
and its flip are bijective whenever $`\operatorname{Ext}^1_E(A, X)` has finite length. -/
theorem bijective_costablePairing_of_isAlmostSplit (e : E.Extension A T)
    (he : e.shortComplex.IsAlmostSplit) {φ : E.Ext1 A T →ₗ[R] Q} (hφ : φ (Ext1.mk e) ≠ 0)
    {X : C} (hX : IsFiniteLength R (E.Ext1 A X)) :
    Function.Bijective (costablePairing φ X) ∧ Function.Bijective (costablePairing φ X).flip := by
  refine (bijective_of_injective_of_injective_flip hQ ?_ ?_ hX).2
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨a, rfl⟩ := E.injectivelyTrivialIdeal.quotientFunctor.map_surjective x
    rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff]
    by_contra ha
    obtain ⟨ξ, hξ⟩ := e.exists_pushout_eq_mk_of_notMem_injectivelyTrivialIdeal
      he.isLeftAlmostSplit_f ha
    exact hφ (by rw [← hξ, ← costablePairing_map, hx, LinearMap.zero_apply])
  · refine (injective_iff_map_eq_zero _).mpr fun ξ hξ ↦ ?_
    by_contra hne
    obtain ⟨a, ha⟩ := e.exists_pushout_eq_mk_of_isRightAlmostSplit he.isRightAlmostSplit_g hne
    exact hφ (by
      rw [← ha, ← costablePairing_map, ← LinearMap.flip_apply, hξ, LinearMap.zero_apply])

/-- *One-sided converse from the stable pairing.* Let {lean}`A` have local endomorphism ring, with
{lean}`A` not projective and $`\operatorname{Ext}^1_E(A, T)` of finite length. If
$`\operatorname{stablePairing}(\varphi, B)` is bijective for every $`B`, there is a conflation
$`T \longrightarrow Y \longrightarrow A` whose deflation is right almost split. No locality
assumption is made on {lean}`End T`. -/
theorem exists_isRightAlmostSplit_of_bijective_stablePairing [IsLocalRing (End A)]
    (hA : ¬ E.isProjective A) (hAT : IsFiniteLength R (E.Ext1 A T))
    {φ : E.Ext1 A T →ₗ[R] Q} (hφ : ∀ B, Function.Bijective (stablePairing φ B)) :
    ∃ e : E.Extension A T, IsRightAlmostSplit e.g := by
  have hflip : ∀ B, Function.Injective (stablePairing φ B).flip := fun B ↦
    injective_flip_of_surjective (nontrivial_linearMap_of_isMaximal hQ) (hφ B).2
  -- The class `δ` dual to a linear form on the top of `(E/𝒫)(A, A)`.
  obtain ⟨ψ, hψ1, hψ⟩ := MorphismIdeal.exists_linearMap_quotient_end
    (nontrivial_linearMap_of_isMaximal hQ) E.projectivelyTrivialIdeal A
    ((id_mem_projectivelyTrivialIdeal_iff A).not.mpr hA)
  obtain ⟨δ, hδ⟩ := (bijective_of_injective_of_injective_flip hQ (hφ A).1 (hflip A) hAT).2.2.2 ψ
  have hδc : ∀ c : A ⟶ A,
      φ (δ.pullback c) = ψ (E.projectivelyTrivialIdeal.quotientFunctor.map c) := fun c ↦ by
    rw [← hδ, LinearMap.flip_apply, stablePairing_map]
  obtain ⟨e, rfl⟩ := Ext1.mk_surjective δ
  refine ⟨e, e.isRightAlmostSplit_g_iff_ext1.mpr ⟨fun h0 ↦ hψ1 ?_, fun W u hu ↦ hflip W ?_⟩⟩
  · rw [← hδc, h0, Ext1.zero_pullback, map_zero]
  · -- `u^* δ` pairs to zero with every `c : A ⟶ W`, since `c ≫ u` is not invertible.
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c, rfl⟩ := E.projectivelyTrivialIdeal.quotientFunctor.map_surjective x
    rw [map_zero, LinearMap.zero_apply, LinearMap.flip_apply, stablePairing_map,
      Ext1.pullback_pullback, hδc]
    exact hψ _ fun _ ↦ hu (IsSplitEpi.mk' ⟨inv (c ≫ u) ≫ c,
      by rw [Category.assoc, IsIso.inv_hom_id]⟩)

/-- *One-sided converse from the costable pairing.* Let {lean}`T` have local endomorphism ring, with
{lean}`T` not injective and $`\operatorname{Ext}^1_E(A, T)` of finite length. If
$`\operatorname{costablePairing}(\varphi, X)` is bijective for every $`X`, that is, if {lean}`T`
represents $`D \operatorname{Ext}^1_E(A, -)` on $`E/\mathcal{I}` with universal element {lean}`φ`,
there is a conflation $`T \longrightarrow Y \longrightarrow A` whose inflation is left almost split.
No locality assumption is made on {lean}`End A`. -/
theorem exists_isLeftAlmostSplit_of_bijective_costablePairing [IsLocalRing (End T)]
    (hT : ¬ E.isInjective T) (hAT : IsFiniteLength R (E.Ext1 A T))
    {φ : E.Ext1 A T →ₗ[R] Q} (hφ : ∀ X, Function.Bijective (costablePairing φ X)) :
    ∃ e : E.Extension A T, IsLeftAlmostSplit e.f := by
  have hflip : ∀ X, Function.Injective (costablePairing φ X).flip := fun X ↦
    injective_flip_of_surjective (nontrivial_linearMap_of_isMaximal hQ) (hφ X).2
  -- The class `δ` dual to a linear form on the top of `(E/ℐ)(T, T)`.
  obtain ⟨ψ, hψ1, hψ⟩ := MorphismIdeal.exists_linearMap_quotient_end
    (nontrivial_linearMap_of_isMaximal hQ) E.injectivelyTrivialIdeal T
    ((id_mem_injectivelyTrivialIdeal_iff T).not.mpr hT)
  obtain ⟨δ, hδ⟩ := (bijective_of_injective_of_injective_flip hQ (hφ T).1 (hflip T) hAT).2.2.2 ψ
  have hδa : ∀ a : T ⟶ T,
      φ (δ.pushout a) = ψ (E.injectivelyTrivialIdeal.quotientFunctor.map a) := fun a ↦ by
    rw [← hδ, LinearMap.flip_apply, costablePairing_map]
  obtain ⟨e, rfl⟩ := Ext1.mk_surjective δ
  refine ⟨e, e.isLeftAlmostSplit_f_iff_ext1.mpr ⟨fun h0 ↦ hψ1 ?_, fun W v hv ↦ hflip W ?_⟩⟩
  · rw [← hδa, h0, Ext1.zero_pushout, map_zero]
  · -- `v_* δ` pairs to zero with every `a : W ⟶ T`, since `v ≫ a` is not invertible.
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := E.injectivelyTrivialIdeal.quotientFunctor.map_surjective x
    rw [map_zero, LinearMap.zero_apply, LinearMap.flip_apply, costablePairing_map,
      Ext1.pushout_pushout, hδa]
    exact hψ _ fun _ ↦ hv (IsSplitMono.mk' ⟨a ≫ inv (v ≫ a),
      by rw [← Category.assoc, IsIso.hom_inv_id]⟩)

/-- *The converse from the stable pairing.* Let {lean}`A` and {lean}`T` have local endomorphism
rings, with {lean}`A` not projective and $`\operatorname{Ext}^1_E(A, T)` of finite length. If
$`\operatorname{stablePairing}(\varphi, B)` is bijective for every $`B`, there is an almost-split
conflation $`T \longrightarrow Y \longrightarrow A`. -/
theorem exists_isAlmostSplit_of_bijective_stablePairing [IsLocalRing (End A)]
    [IsLocalRing (End T)] (hA : ¬ E.isProjective A) (hAT : IsFiniteLength R (E.Ext1 A T))
    {φ : E.Ext1 A T →ₗ[R] Q} (hφ : ∀ B, Function.Bijective (stablePairing φ B)) :
    ∃ e : E.Extension A T, e.shortComplex.IsAlmostSplit :=
  have ⟨e, he⟩ := exists_isRightAlmostSplit_of_bijective_stablePairing hQ hA hAT hφ
  ⟨e, e.isAlmostSplit_iff_isRightAlmostSplit_g.mpr he⟩

/-- *The converse from the costable pairing.* Let {lean}`A` and {lean}`T` have local endomorphism
rings, with {lean}`T` not injective and $`\operatorname{Ext}^1_E(A, T)` of finite length. If
$`\operatorname{costablePairing}(\varphi, X)` is bijective for every $`X`, that is, if {lean}`T`
represents $`D \operatorname{Ext}^1_E(A, -)` on $`E/\mathcal{I}` with universal element {lean}`φ`,
there is an almost-split conflation $`T \longrightarrow Y \longrightarrow A`. -/
theorem exists_isAlmostSplit_of_bijective_costablePairing [IsLocalRing (End A)]
    [IsLocalRing (End T)] (hT : ¬ E.isInjective T) (hAT : IsFiniteLength R (E.Ext1 A T))
    {φ : E.Ext1 A T →ₗ[R] Q} (hφ : ∀ X, Function.Bijective (costablePairing φ X)) :
    ∃ e : E.Extension A T, e.shortComplex.IsAlmostSplit :=
  have ⟨e, he⟩ := exists_isLeftAlmostSplit_of_bijective_costablePairing hQ hT hAT hφ
  ⟨e, e.isAlmostSplit_iff_isLeftAlmostSplit_f.mpr he⟩

variable (R Q) in
/-- *The local theorem.* Let {lean}`A` and {lean}`T` be objects with local endomorphism rings,
{lean}`A` not projective and {lean}`T` not injective, such that $`\operatorname{Ext}^1_E(B, T)` and
$`\operatorname{Ext}^1_E(A, X)` have finite length for all $`B` and $`X`. The following are
equivalent:

1. there is an almost-split conflation $`T \longrightarrow Y \longrightarrow A`;
2. $`(E/\mathcal{P})(A, -) \cong D \operatorname{Ext}^1_E(-, T)`: for some $`\varphi`, every
   $`\operatorname{stablePairing}(\varphi, B)` is bijective;
3. $`(E/\mathcal{I})(-, T) \cong D \operatorname{Ext}^1_E(A, -)`, that is, {lean}`T` represents
   $`D \operatorname{Ext}^1_E(A, -)` on $`E/\mathcal{I}`: for some $`\varphi`, every
   $`\operatorname{costablePairing}(\varphi, X)` is bijective.

In 1 ⇒ 2 and 1 ⇒ 3, any $`\varphi` not vanishing on the almost-split class works. -/
theorem tfae_exists_isAlmostSplit [IsLocalRing (End A)] [IsLocalRing (End T)]
    (hA : ¬ E.isProjective A) (hT : ¬ E.isInjective T)
    (hB : ∀ B, IsFiniteLength R (E.Ext1 B T)) (hX : ∀ X, IsFiniteLength R (E.Ext1 A X)) :
    List.TFAE [∃ e : E.Extension A T, e.shortComplex.IsAlmostSplit,
      ∃ φ : E.Ext1 A T →ₗ[R] Q, ∀ B, Function.Bijective (stablePairing φ B),
      ∃ φ : E.Ext1 A T →ₗ[R] Q, ∀ X, Function.Bijective (costablePairing φ X)] := by
  tfae_have 1 → 2 := fun ⟨e, he⟩ ↦
    have ⟨φ, hφ⟩ := exists_apply_mk_ne_zero_of_isAlmostSplit
      (nontrivial_linearMap_of_isMaximal hQ) e he
    ⟨φ, fun B ↦ (bijective_stablePairing_of_isAlmostSplit hQ e he hφ (hB B)).1⟩
  tfae_have 1 → 3 := fun ⟨e, he⟩ ↦
    have ⟨φ, hφ⟩ := exists_apply_mk_ne_zero_of_isAlmostSplit
      (nontrivial_linearMap_of_isMaximal hQ) e he
    ⟨φ, fun X ↦ (bijective_costablePairing_of_isAlmostSplit hQ e he hφ (hX X)).1⟩
  tfae_have 2 → 1 := fun ⟨_, hφ⟩ ↦
    exists_isAlmostSplit_of_bijective_stablePairing hQ hA (hB A) hφ
  tfae_have 3 → 1 := fun ⟨_, hφ⟩ ↦
    exists_isAlmostSplit_of_bijective_costablePairing hQ hT (hB A) hφ
  tfae_finish

end Duality

end ExactStructure

end TauCeti
