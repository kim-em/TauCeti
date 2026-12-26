/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.RingHom
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.AlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The complete local coefficient category

Fix a commutative ring $`\Lambda` and a field $`k` with a $`\Lambda`-algebra structure. The category
$`\hat{C}_{\Lambda}` has as objects the complete Noetherian local $`\Lambda`-algebras $`A` together
with a surjective $`\Lambda`-algebra map $`A \to k`, and as morphisms the $`\Lambda`-algebra maps
compatible with these maps to $`k` (Stacks, Definition 90.4.1 (06GW)). As for the Artinian
coefficient category $`C_{\Lambda}` of {module}`TauCeti.RingTheory.Deformation.ArtinLocalAlg`, the
kernel of the augmentation is the maximal ideal, so the augmentation identifies the residue field
with $`k`, and every morphism is local. We realise $`\hat{C}_{\Lambda}` as a full subcategory of
the over category {name}`CategoryTheory.Over` of $`k` in {name}`CommAlgCat` $`\Lambda`, the ambient
category of $`C_{\Lambda}`.

An Artinian local ring is Noetherian, and complete since its maximal ideal is nilpotent, so
$`C_{\Lambda}` is a full subcategory of $`\hat{C}_{\Lambda}`
({forward}`TauCeti.Deformation.ArtinLocalAlg.toCompleteLocalAlg`). Conversely, every object $`A` of
$`\hat{C}_{\Lambda}` is assembled from objects of $`C_{\Lambda}`: its truncations
$`A / \mathfrak{m}_A^{n + 1}` are Artinian local with the induced augmentation, so they are objects
of $`C_{\Lambda}`, indexed so that level $`0` is the residue field $`k`. Completeness of $`A` says
exactly that $`A` is the limit in $`\hat{C}_{\Lambda}` of its truncations: a morphism
$`B \longrightarrow A` is the same as a compatible family of morphisms from $`B` to all truncations
of $`A`. On the other side, a morphism from $`A` to an object of $`C_{\Lambda}` kills a power of
$`\mathfrak{m}_A`, as the maximal ideal of the target is nilpotent, and so factors through a
truncation of $`A`. These are the two facts used to evaluate a functor on $`C_{\Lambda}` at an
object of $`\hat{C}_{\Lambda}` through its truncations (Stacks, Section 90.7).

## Main definitions

* {forward}`TauCeti.Deformation.IsCompleteLocalAug` Λ k: the property of an object of
  {name}`CategoryTheory.Over` $`k` in {name}`CommAlgCat` $`\Lambda` of being a complete Noetherian
  local algebra with surjective augmentation.
* {forward}`TauCeti.Deformation.CompleteLocalAlg` Λ k: the complete local coefficient category
  $`\hat{C}_{\Lambda}`.
* {forward}`TauCeti.Deformation.ArtinLocalAlg.toCompleteLocalAlg`: the fully faithful inclusion of
  $`C_{\Lambda}` in $`\hat{C}_{\Lambda}`.
* {forward}`TauCeti.Deformation.CompleteLocalAlg.truncation` $`A` $`n`: the object
  $`A / \mathfrak{m}_A^{n + 1}` of $`C_{\Lambda}`, with the quotient morphism
  {forward}`TauCeti.Deformation.CompleteLocalAlg.toTruncation` and the transition morphisms
  {forward}`TauCeti.Deformation.CompleteLocalAlg.truncationMap`.
* {forward}`TauCeti.Deformation.CompleteLocalAlg.truncationHom` $`f` $`h`: the morphism
  $`A / \mathfrak{m}_A^{m + 1} \longrightarrow B / \mathfrak{m}_B^{m' + 1}` induced by a morphism
  $`f : A \longrightarrow B`, for $`m' \le m`, compatible with composition and with the transition
  morphisms.
* {forward}`TauCeti.Deformation.CompleteLocalAlg.truncationDiagram` $`A`: the tower of truncations
  of $`A`, and {forward}`TauCeti.Deformation.CompleteLocalAlg.truncationCone` $`A`: the cone over it
  with vertex $`A`.

## Main results

* {forward}`TauCeti.Deformation.CompleteLocalAlg.ker_augmentation`: the kernel of the augmentation
  is the maximal ideal, and {forward}`TauCeti.Deformation.CompleteLocalAlg.isLocalHom`: morphisms of
  $`\hat{C}_{\Lambda}` are local homomorphisms.
* {forward}`TauCeti.Deformation.CompleteLocalAlg.isLimitTruncationCone`: every object of
  $`\hat{C}_{\Lambda}` is the limit of its truncations.
* {forward}`TauCeti.Deformation.CompleteLocalAlg.exists_toTruncation_comp_eq`: a morphism from an
  object of $`\hat{C}_{\Lambda}` to an object of $`C_{\Lambda}` factors through a truncation.

## References

* [Stacks Project, Definition 90.4.1 (06GW)](https://stacks.math.columbia.edu/tag/06GW)
* M. Schlessinger, _Functors of Artin rings_, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u v

namespace TauCeti.Deformation

variable (Λ : Type u) [CommRing Λ] (k : Type v) [Field k] [Algebra Λ k]

/-- An object $`A \to k` of {lean}`Over (CommAlgCat.of Λ k)` is a _complete local augmented algebra_
if {lean}`A` is a Noetherian local ring, complete and separated for its maximal-ideal-adic topology,
and the augmentation $`A \to k` is surjective. The augmentation then identifies the residue field of
{lean}`A` with {lean}`k` as a {lean}`Λ`-algebra. Stacks, Definition 90.4.1 (06GW). -/
structure IsCompleteLocalAug (A : Over (CommAlgCat.of Λ k)) : Prop where
  /-- The underlying ring is Noetherian. -/
  isNoetherianRing : IsNoetherianRing A.left
  /-- The underlying ring is local. -/
  isLocalRing : IsLocalRing A.left
  /-- The underlying ring is complete and separated for the adic topology of its maximal ideal. -/
  isAdicComplete : IsAdicComplete (maximalIdeal A.left) A.left
  /-- The augmentation $`A \to k` is surjective. -/
  surjective : Function.Surjective A.hom.hom

/-- The _complete local coefficient category_ $`\hat{C}_{\Lambda}`: complete Noetherian local
{lean}`Λ`-algebras $`A` with a surjective {lean}`Λ`-algebra map $`A \to k`, and {lean}`Λ`-algebra
maps compatible with these maps. Stacks, Definition 90.4.1 (06GW). -/
abbrev CompleteLocalAlg := ObjectProperty.FullSubcategory (IsCompleteLocalAug Λ k)

namespace CompleteLocalAlg

variable {Λ k}

instance (A : CompleteLocalAlg Λ k) : IsNoetherianRing A.obj.left := A.property.isNoetherianRing

instance (A : CompleteLocalAlg Λ k) : IsLocalRing A.obj.left := A.property.isLocalRing

instance (A : CompleteLocalAlg Λ k) : IsAdicComplete (maximalIdeal A.obj.left) A.obj.left :=
  A.property.isAdicComplete

/-- The augmentation $`A \to k` of an object {lean}`A` of $`\hat{C}_{\Lambda}`. -/
def augmentation (A : CompleteLocalAlg Λ k) : A.obj.left →ₐ[Λ] k :=
  A.obj.hom.hom

/-- The augmentation of an object of $`\hat{C}_{\Lambda}` is the structure map of its underlying
object of {lean}`Over (CommAlgCat.of Λ k)`. -/
theorem augmentation_def (A : CompleteLocalAlg Λ k) : A.augmentation = A.obj.hom.hom :=
  (rfl)

/-- The augmentation of an object of $`\hat{C}_{\Lambda}` is surjective. -/
theorem augmentation_surjective (A : CompleteLocalAlg Λ k) :
    Function.Surjective A.augmentation :=
  A.property.surjective

/-- The kernel of the augmentation of an object of $`\hat{C}_{\Lambda}` is its maximal ideal. -/
theorem ker_augmentation (A : CompleteLocalAlg Λ k) :
    RingHom.ker (A.augmentation : A.obj.left →+* k) = maximalIdeal A.obj.left :=
  ker_eq_maximalIdeal _ A.augmentation_surjective

/-- An element of an object of $`\hat{C}_{\Lambda}` has augmentation zero exactly when it lies in
the maximal ideal. -/
@[simp]
theorem augmentation_eq_zero_iff {A : CompleteLocalAlg Λ k} {a : A.obj.left} :
    A.augmentation a = 0 ↔ a ∈ maximalIdeal A.obj.left := by
  rw [← ker_augmentation, RingHom.mem_ker, RingHom.coe_coe]

/-- An element of an object of $`\hat{C}_{\Lambda}` is a unit exactly when its augmentation is
nonzero. -/
theorem isUnit_iff_augmentation_ne_zero {A : CompleteLocalAlg Λ k} {a : A.obj.left} :
    IsUnit a ↔ A.augmentation a ≠ 0 := by
  rw [Ne, augmentation_eq_zero_iff, notMem_maximalIdeal]

/-- Morphisms of $`\hat{C}_{\Lambda}` are determined by their underlying {lean}`Λ`-algebra maps. -/
@[ext]
theorem hom_ext {A B : CompleteLocalAlg Λ k} {f g : A ⟶ B}
    (h : f.hom.left.hom = g.hom.left.hom) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (CommAlgCat.hom_ext h))

/-- Morphisms of $`\hat{C}_{\Lambda}` are compatible with the augmentations. -/
@[simp]
theorem augmentation_comp {A B : CompleteLocalAlg Λ k} (f : A ⟶ B) :
    B.augmentation.comp f.hom.left.hom = A.augmentation :=
  congrArg CommAlgCat.Hom.hom f.hom.w

/-- The elementwise form of {name}`augmentation_comp`. -/
@[simp]
theorem augmentation_hom_apply {A B : CompleteLocalAlg Λ k} (f : A ⟶ B) (a : A.obj.left) :
    B.augmentation (f.hom.left.hom a) = A.augmentation a :=
  DFunLike.congr_fun (augmentation_comp f) a

/-- A map $`R \to A` of augmented algebras into an object {lean}`A` of $`\hat{C}_{\Lambda}` is
compatible with the augmentations. -/
theorem augmentation_comp_left_hom {R : Over (CommAlgCat.of Λ k)} {A : CompleteLocalAlg Λ k}
    (f : R ⟶ A.obj) : A.augmentation.comp f.left.hom = R.hom.hom :=
  congrArg CommAlgCat.Hom.hom (Over.w f)

/-- The elementwise form of {name}`augmentation_comp_left_hom`. -/
theorem augmentation_left_hom_apply {R : Over (CommAlgCat.of Λ k)} {A : CompleteLocalAlg Λ k}
    (f : R ⟶ A.obj) (x : R.left) : A.augmentation (f.left.hom x) = R.hom.hom x :=
  DFunLike.congr_fun (augmentation_comp_left_hom f) x

/-- Every morphism of $`\hat{C}_{\Lambda}` is a local homomorphism. -/
instance isLocalHom {A B : CompleteLocalAlg Λ k} (f : A ⟶ B) : IsLocalHom f.hom.left.hom where
  map_nonunit a ha := by
    rw [isUnit_iff_augmentation_ne_zero, augmentation_hom_apply] at ha
    exact isUnit_iff_augmentation_ne_zero.mpr ha

/-- The object of $`\hat{C}_{\Lambda}` given by a complete Noetherian local {lean}`Λ`-algebra
{lean}`A` and a surjective {lean}`Λ`-algebra map $`\pi : A \to k`. -/
-- Exposed because the carrier of `mk' A π hπ` is `A` by definitional unfolding.
@[expose] def mk' (A : Type v) [CommRing A] [Algebra Λ A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (π : A →ₐ[Λ] k) (hπ : Function.Surjective π) :
    CompleteLocalAlg Λ k :=
  ⟨Over.mk (CommAlgCat.ofHom π), ⟨‹_›, ‹_›, ‹_›, hπ⟩⟩

/-- The augmentation of {lean}`mk' A π hπ` is {lean}`π`. -/
@[simp]
theorem augmentation_mk' (A : Type v) [CommRing A] [Algebra Λ A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (π : A →ₐ[Λ] k)
    (hπ : Function.Surjective π) : (mk' A π hπ).augmentation = π :=
  (rfl)

/-- The underlying algebra map of a composite in $`\hat{C}_{\Lambda}`. -/
@[simp]
theorem comp_hom_left_hom_apply {A B C : CompleteLocalAlg Λ k} (f : A ⟶ B) (g : B ⟶ C)
    (a : A.obj.left) : (f ≫ g).hom.left.hom a = g.hom.left.hom (f.hom.left.hom a) :=
  (rfl)

/-- The morphism of $`\hat{C}_{\Lambda}` given by a {lean}`Λ`-algebra map compatible with the
augmentations.
-/
def homMk' {A B : CompleteLocalAlg Λ k} (f : A.obj.left →ₐ[Λ] B.obj.left)
    (h : B.augmentation.comp f = A.augmentation) : A ⟶ B :=
  ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom f) (CommAlgCat.hom_ext h))

/-- The underlying algebra map of {lean}`homMk' f h` is {lean}`f`. -/
@[simp]
theorem homMk'_hom_left_hom {A B : CompleteLocalAlg Λ k} (f : A.obj.left →ₐ[Λ] B.obj.left)
    (h : B.augmentation.comp f = A.augmentation) : (homMk' f h).hom.left.hom = f :=
  (rfl)

end CompleteLocalAlg

section Artinian

variable {Λ k}

/-- An Artinian local augmented algebra is a complete local augmented algebra: an Artinian ring is
Noetherian, and it is complete for its maximal ideal, which is nilpotent (a Mathlib instance). -/
theorem IsArtinLocalAug.isCompleteLocalAug {A : Over (CommAlgCat.of Λ k)}
    (hA : IsArtinLocalAug Λ k A) : IsCompleteLocalAug Λ k A :=
  have := hA.isArtinianRing
  have := hA.isLocalRing
  ⟨inferInstance, inferInstance, inferInstance, hA.surjective⟩

variable (Λ k) in
/-- The Artinian coefficient category $`C_{\Lambda}` is contained in $`\hat{C}_{\Lambda}`. -/
theorem isArtinLocalAug_le_isCompleteLocalAug : IsArtinLocalAug Λ k ≤ IsCompleteLocalAug Λ k :=
  fun _ hA ↦ hA.isCompleteLocalAug

variable (Λ k) in
/-- The inclusion of the Artinian coefficient category $`C_{\Lambda}` in $`\hat{C}_{\Lambda}`. -/
-- Exposed because an object of `C_Λ` and its image in `\hat{C}_Λ` have the same underlying object
-- of `Over (CommAlgCat.of Λ k)` by definitional unfolding.
@[expose] def ArtinLocalAlg.toCompleteLocalAlg : ArtinLocalAlg Λ k ⥤ CompleteLocalAlg Λ k :=
  ObjectProperty.ιOfLE (isArtinLocalAug_le_isCompleteLocalAug Λ k)

variable (Λ k) in
/-- The inclusion of $`C_{\Lambda}` in $`\hat{C}_{\Lambda}` is fully faithful, as both are full
subcategories of {lean}`Over (CommAlgCat.of Λ k)`. -/
def ArtinLocalAlg.fullyFaithfulToCompleteLocalAlg : (toCompleteLocalAlg Λ k).FullyFaithful :=
  ObjectProperty.fullyFaithfulιOfLE _

instance : (ArtinLocalAlg.toCompleteLocalAlg Λ k).Full :=
  (ArtinLocalAlg.fullyFaithfulToCompleteLocalAlg Λ k).full

instance : (ArtinLocalAlg.toCompleteLocalAlg Λ k).Faithful :=
  (ArtinLocalAlg.fullyFaithfulToCompleteLocalAlg Λ k).faithful

/-- The augmentation of an object of $`C_{\Lambda}`, regarded as an object of $`\hat{C}_{\Lambda}`,
is its augmentation in $`C_{\Lambda}`. -/
@[simp]
theorem ArtinLocalAlg.augmentation_toCompleteLocalAlg_obj (A : ArtinLocalAlg Λ k) :
    ((toCompleteLocalAlg Λ k).obj A).augmentation = A.augmentation := by
  rw [CompleteLocalAlg.augmentation_def, ArtinLocalAlg.augmentation_def]
  -- `ObjectProperty.ιOfLE_obj_obj` turns the left side into `A.obj.hom.hom` as well, but the
  -- two sides still differ in the carrier `((toCompleteLocalAlg Λ k).obj A).obj.left`, which is
  -- `A.obj.left` only by unfolding `toCompleteLocalAlg`; `rfl` checks exactly that unfolding.
  rfl

/-- The inclusion into complete local algebras preserves the underlying morphism
in the over category. -/
theorem ArtinLocalAlg.toCompleteLocalAlg_map_hom {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    ((toCompleteLocalAlg Λ k).map f).hom = f.hom :=
  -- The inclusion wraps the same underlying morphism with `ObjectProperty.homMk`.
  (rfl)

/-- The underlying algebra map of a morphism of $`C_{\Lambda}`, regarded as a morphism of
$`\hat{C}_{\Lambda}`, is unchanged. -/
@[simp]
theorem ArtinLocalAlg.toCompleteLocalAlg_map_hom_left_hom {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) : ((toCompleteLocalAlg Λ k).map f).hom.left.hom = f.hom.left.hom :=
  (rfl)

end Artinian

namespace CompleteLocalAlg

open ArtinLocalAlg

variable {Λ k} (A : CompleteLocalAlg Λ k)

section Truncation

/-- The augmentation of {lean}`A` kills every power $`\mathfrak{m}_A^{n + 1}` of its maximal ideal.
-/
theorem augmentation_eq_zero_of_mem_maximalIdeal_pow (n : ℕ) {a : A.obj.left}
    (ha : a ∈ maximalIdeal A.obj.left ^ (n + 1)) : A.augmentation a = 0 :=
  augmentation_eq_zero_iff.mpr (Ideal.pow_le_self n.succ_ne_zero ha)

/-- The truncation $`A / \mathfrak{m}_A^{n + 1}` of an object {lean}`A` of $`\hat{C}_{\Lambda}`, an
object of $`C_{\Lambda}` with the augmentation induced by that of {lean}`A`. Level $`0` is the
residue field {lean}`k`. -/
-- Exposed because the carrier of `truncation A n` is `A ⧸ 𝔪_A ^ (n + 1)` by definitional
-- unfolding.
@[expose] noncomputable def truncation (n : ℕ) : ArtinLocalAlg Λ k :=
  ArtinLocalAlg.mk' (A.obj.left ⧸ maximalIdeal A.obj.left ^ (n + 1))
    (Ideal.Quotient.liftₐ _ A.augmentation fun _ ↦ A.augmentation_eq_zero_of_mem_maximalIdeal_pow n)
    fun c ↦ by
      obtain ⟨a, rfl⟩ := A.augmentation_surjective c
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- The augmentation of the truncation $`A / \mathfrak{m}_A^{n + 1}` takes the class of {lean}`a` to
the augmentation of {lean}`a`. -/
@[simp]
theorem augmentation_truncation_mk (n : ℕ) (a : A.obj.left) :
    (A.truncation n).augmentation (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) a) =
      A.augmentation a := by
  -- The augmentation of `truncation A n` is by construction the map induced by that of `A`.
  rw [ArtinLocalAlg.augmentation_def]
  rfl

/-- The quotient morphism $`A \longrightarrow A / \mathfrak{m}_A^{n + 1}` of $`\hat{C}_{\Lambda}`.
-/
noncomputable def toTruncation (n : ℕ) : A ⟶ (toCompleteLocalAlg Λ k).obj (A.truncation n) :=
  homMk' (Ideal.Quotient.mkₐ Λ (maximalIdeal A.obj.left ^ (n + 1))) <| by
    ext a
    rw [augmentation_toCompleteLocalAlg_obj]
    exact A.augmentation_truncation_mk n a

/-- The quotient morphism $`A \longrightarrow A / \mathfrak{m}_A^{n + 1}` takes {lean}`a` to its
class. -/
@[simp]
theorem toTruncation_hom_left_hom_apply (n : ℕ) (a : A.obj.left) :
    (A.toTruncation n).hom.left.hom a = Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) a :=
  DFunLike.congr_fun (homMk'_hom_left_hom _ _) a

/-- The quotient morphism $`A \longrightarrow A / \mathfrak{m}_A^{n + 1}` is surjective. -/
theorem toTruncation_surjective (n : ℕ) :
    Function.Surjective (A.toTruncation n).hom.left.hom := fun x ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨a, A.toTruncation_hom_left_hom_apply n a⟩

/-- Maps from a truncation to an Artinian coefficient algebra agree if they agree after
precomposition with the quotient morphism. -/
theorem toTruncation_cancel {B : ArtinLocalAlg Λ k} {n : ℕ} {f g : A.truncation n ⟶ B}
    (h : A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map f =
      A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map g) : f = g := by
  apply ArtinLocalAlg.hom_ext
  apply (AlgHom.cancel_right (A.toTruncation_surjective n)).mp
  have h' := congrArg (fun φ ↦ φ.hom.left.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, CommAlgCat.hom_comp,
    toCompleteLocalAlg_map_hom_left_hom] at h'
  -- The inclusion into complete local algebras preserves the carrier of the target.
  exact h'

variable {A} in
/-- An element of an object of $`\hat{C}_{\Lambda}` is determined by its images in all truncations.
-/
theorem eq_of_forall_toTruncation_eq {a b : A.obj.left}
    (h : ∀ n, (A.toTruncation n).hom.left.hom a = (A.toTruncation n).hom.left.hom b) : a = b := by
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A.obj.left)).mpr fun n ↦ ?_
  rcases n with - | n
  · simp [SModEq, Ideal.Quotient.eq]
  · simp only [toTruncation_hom_left_hom_apply] at h
    simpa [SModEq.sub_mem] using Ideal.Quotient.eq.mp (h n)

/-- The transition morphism $`A / \mathfrak{m}_A^{n + 1} \longrightarrow A / \mathfrak{m}_A^{m + 1}`
of $`C_{\Lambda}`, for $`m \le n`. -/
noncomputable def truncationMap {m n : ℕ} (h : m ≤ n) : A.truncation n ⟶ A.truncation m :=
  ArtinLocalAlg.homMk' (Ideal.Quotient.factorₐ Λ
      (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ h))) <| by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (A.augmentation_truncation_mk m a).trans (A.augmentation_truncation_mk n a).symm

/-- The transition morphism takes the class of {lean}`a` to the class of {lean}`a`. -/
@[simp]
theorem truncationMap_hom_left_hom_mk {m n : ℕ} (h : m ≤ n) (a : A.obj.left) :
    (A.truncationMap h).hom.left.hom (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) a) =
      Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) a :=
  DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom _ _) _

/-- The transition morphisms between truncations are surjective. -/
theorem truncationMap_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (A.truncationMap h).hom.left.hom := fun x ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, A.truncationMap_hom_left_hom_mk h a⟩

/-- The transition morphism from a truncation to itself is the identity. -/
@[simp]
theorem truncationMap_refl (n : ℕ) : A.truncationMap le_rfl = 𝟙 (A.truncation n) := by
  ext : 1
  exact (ArtinLocalAlg.homMk'_hom_left_hom _ _).trans (Ideal.Quotient.factorₐ_refl _)

/-- Transition morphisms between truncations compose. -/
@[reassoc (attr := simp)]
theorem truncationMap_comp_truncationMap {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    A.truncationMap hmn ≫ A.truncationMap hlm = A.truncationMap (hlm.trans hmn) := by
  ext : 1
  exact ((congrArg₂ AlgHom.comp (ArtinLocalAlg.homMk'_hom_left_hom _ _)
    (ArtinLocalAlg.homMk'_hom_left_hom _ _)).trans (Ideal.Quotient.factorₐ_comp (R₁ := Λ)
      (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ hmn))
      (Ideal.pow_le_pow_right (Nat.succ_le_succ hlm)))).trans
    (ArtinLocalAlg.homMk'_hom_left_hom _ _).symm

/-- The quotient morphisms of {lean}`A` are compatible with the transition morphisms. -/
@[reassoc (attr := simp)]
theorem toTruncation_comp_truncationMap {m n : ℕ} (h : m ≤ n) :
    A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map (A.truncationMap h) = A.toTruncation m := by
  ext : 1
  exact (congrArg₂ AlgHom.comp (ArtinLocalAlg.homMk'_hom_left_hom _ _)
    (homMk'_hom_left_hom _ _)).trans (Ideal.Quotient.factorₐ_comp_mk (R₁ := Λ)
      (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ h)))

/-- The tower
$`\cdots \longrightarrow A / \mathfrak{m}_A^3 \longrightarrow A / \mathfrak{m}_A^2 \longrightarrow A / \mathfrak{m}_A = k`
of truncations of {lean}`A` in $`C_{\Lambda}`. -/
-- Exposed so that its objects and maps are the truncations and transition morphisms by
-- definitional unfolding, as recorded by the generated `simps` lemmas.
@[expose, simps]
noncomputable def truncationDiagram : ℕᵒᵖ ⥤ ArtinLocalAlg Λ k where
  obj n := A.truncation n.unop
  map f := A.truncationMap (leOfHom f.unop)
  map_id _ := A.truncationMap_refl _
  map_comp _ _ := (A.truncationMap_comp_truncationMap _ _).symm

/-- The cone over the tower of truncations of {lean}`A`, regarded in $`\hat{C}_{\Lambda}`, with
vertex {lean}`A` and the quotient morphisms as legs. -/
-- Exposed so that its vertex and legs are `A` and the quotient morphisms by definitional
-- unfolding, as recorded by the generated `simps` lemmas.
@[expose, simps]
noncomputable def truncationCone : Cone (A.truncationDiagram ⋙ toCompleteLocalAlg Λ k) where
  pt := A
  π :=
    { app n := A.toTruncation n.unop
      naturality _ _ f :=
        (Category.id_comp _).trans (A.toTruncation_comp_truncationMap (leOfHom f.unop)).symm }

variable {A} {B : CompleteLocalAlg Λ k}

/-- A morphism $`f : A \longrightarrow B` of $`\hat{C}_{\Lambda}` maps $`\mathfrak{m}_A^{m + 1}`
into $`\mathfrak{m}_B^{m' + 1}` for $`m' \le m`, since it is a local homomorphism. -/
theorem map_mem_maximalIdeal_pow (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) {a : A.obj.left}
    (ha : a ∈ maximalIdeal A.obj.left ^ (m + 1)) :
    f.hom.left.hom a ∈ maximalIdeal B.obj.left ^ (m' + 1) := by
  have hmap := Ideal.mem_map_of_mem (f.hom.left.hom : A.obj.left →+* B.obj.left) ha
  rw [Ideal.map_pow] at hmap
  exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_right_mono (map_maximalIdeal_le _) _ hmap)

/-- The morphism $`A / \mathfrak{m}_A^{m + 1} \longrightarrow B / \mathfrak{m}_B^{m' + 1}` of
$`C_{\Lambda}` induced by a morphism $`f : A \longrightarrow B` of $`\hat{C}_{\Lambda}`, for
$`m' \le m`. -/
noncomputable def truncationHom (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) :
    A.truncation m ⟶ B.truncation m' :=
  ArtinLocalAlg.homMk' (Ideal.quotientMapₐ _ f.hom.left.hom
      fun _ ha ↦ Ideal.mem_comap.mpr (map_mem_maximalIdeal_pow f h ha)) <| by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (B.augmentation_truncation_mk m' _).trans
      ((augmentation_hom_apply f a).trans (A.augmentation_truncation_mk m a).symm)

/-- The morphism {lean}`truncationHom f h` takes the class of {lean}`a` to the class of $`f(a)`. -/
@[simp]
theorem truncationHom_hom_left_hom_mk (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) (a : A.obj.left) :
    (truncationHom f h).hom.left.hom (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) a) =
      Ideal.Quotient.mk (maximalIdeal B.obj.left ^ (m' + 1)) (f.hom.left.hom a) :=
  (DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom _ _) _).trans
    (Ideal.quotient_map_mkₐ _ _ _)

/-- The morphism {lean}`truncationHom f h` is the morphism of truncations induced by {lean}`f`: it
commutes with the quotient morphisms. -/
@[reassoc (attr := simp)]
theorem toTruncation_comp_truncationHom (f : A ⟶ B) {m m' : ℕ} (h : m' ≤ m) :
    A.toTruncation m ≫ (toCompleteLocalAlg Λ k).map (truncationHom f h) =
      f ≫ B.toTruncation m' := by
  ext a
  simp only [comp_hom_left_hom_apply, toCompleteLocalAlg_map_hom_left_hom,
    toTruncation_hom_left_hom_apply]
  exact truncationHom_hom_left_hom_mk f h a

/-- The morphism of truncations induced by the identity is the transition morphism. -/
@[simp]
theorem truncationHom_id {m m' : ℕ} (h : m' ≤ m) : truncationHom (𝟙 A) h = A.truncationMap h := by
  apply toTruncation_cancel
  simp

/-- Morphisms of truncations induced by composable morphisms of $`\hat{C}_{\Lambda}` compose. -/
@[reassoc (attr := simp)]
theorem truncationHom_comp_truncationHom {C : CompleteLocalAlg Λ k} (f : A ⟶ B) (g : B ⟶ C)
    {l m n : ℕ} (hmn : m ≤ n) (hlm : l ≤ m) :
    truncationHom f hmn ≫ truncationHom g hlm = truncationHom (f ≫ g) (hlm.trans hmn) := by
  apply toTruncation_cancel
  simp only [Functor.map_comp, toTruncation_comp_truncationHom_assoc,
    toTruncation_comp_truncationHom, Category.assoc]

/-- A transition morphism followed by a morphism of truncations is a morphism of truncations. -/
@[reassoc (attr := simp)]
theorem truncationMap_comp_truncationHom (f : A ⟶ B) {l m n : ℕ} (hmn : m ≤ n) (hlm : l ≤ m) :
    A.truncationMap hmn ≫ truncationHom f hlm = truncationHom f (hlm.trans hmn) := by
  apply toTruncation_cancel
  simp only [Functor.map_comp, toTruncation_comp_truncationMap_assoc,
    toTruncation_comp_truncationHom]

/-- A morphism of truncations followed by a transition morphism is a morphism of truncations. -/
@[reassoc (attr := simp)]
theorem truncationHom_comp_truncationMap (f : A ⟶ B) {l m n : ℕ} (hmn : m ≤ n) (hlm : l ≤ m) :
    truncationHom f hmn ≫ B.truncationMap hlm = truncationHom f (hlm.trans hmn) := by
  apply toTruncation_cancel
  simp only [Functor.map_comp, toTruncation_comp_truncationHom_assoc,
    toTruncation_comp_truncationMap, toTruncation_comp_truncationHom]

end Truncation

section Limit

variable {A} {B : CompleteLocalAlg Λ k} (s : Cone (A.truncationDiagram ⋙ toCompleteLocalAlg Λ k))

/-- The leg at level {lean}`n` of a cone over the tower of truncations of {lean}`A`, as an algebra
map to $`A / \mathfrak{m}_A^{n + 1}`. -/
private noncomputable def coneLeg (n : ℕ) :
    s.pt.obj.left →ₐ[Λ] A.obj.left ⧸ maximalIdeal A.obj.left ^ (n + 1) :=
  (s.π.app (.op n)).hom.left.hom

private theorem coneLeg_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ Λ
        (Ideal.pow_le_pow_right (I := maximalIdeal A.obj.left) (Nat.succ_le_succ h))).comp
      (coneLeg s n) = coneLeg s m := by
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (coneLeg s n x)
  refine (congrArg _ ha.symm).trans ((A.truncationMap_hom_left_hom_mk h a).symm.trans ?_)
  exact (congrArg (A.truncationMap h).hom.left.hom ha).trans
    (congrArg (fun φ ↦ φ.hom.left.hom x) (s.w (homOfLE h).op))

/-- The algebra map from the vertex of a cone over the tower of truncations of {lean}`A` to
{lean}`A`, assembled from its legs by completeness of {lean}`A`. -/
private noncomputable def coneLift : s.pt.obj.left →ₐ[Λ] A.obj.left :=
  IsAdicComplete.liftAlgHomSucc (maximalIdeal A.obj.left) (coneLeg s) (coneLeg_compatible s)

private theorem mk_coneLift (n : ℕ) (x : s.pt.obj.left) :
    Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (n + 1)) (coneLift s x) =
      (s.π.app (.op n)).hom.left.hom x :=
  IsAdicComplete.mk_liftAlgHomSucc _ _ _ n x

variable (A) in
/-- *Every object of $`\hat{C}_{\Lambda}` is the limit of its truncations.* A compatible family of
morphisms from an object $`B` of $`\hat{C}_{\Lambda}` to the truncations
$`A / \mathfrak{m}_A^{n + 1}` comes from a unique morphism $`B \longrightarrow A`. -/
noncomputable def isLimitTruncationCone : IsLimit A.truncationCone where
  lift s := homMk' (coneLift s) <| by
    ext x
    exact (A.augmentation_truncation_mk 0 _).symm.trans
      ((congrArg (A.truncation 0).augmentation (mk_coneLift s 0 x)).trans
        ((DFunLike.congr_fun (augmentation_toCompleteLocalAlg_obj (A.truncation 0)).symm _).trans
          (augmentation_hom_apply (s.π.app (.op 0)) x)))
  fac s n := by
    ext x
    exact mk_coneLift s n.unop x
  uniq s f hf := by
    ext x
    refine eq_of_forall_toTruncation_eq fun n ↦ ?_
    exact (congrArg (fun φ ↦ φ.hom.left.hom x) (hf (.op n))).trans
      ((mk_coneLift s n x).symm.trans (A.toTruncation_hom_left_hom_apply n _).symm)

/-- Two morphisms into an object of $`\hat{C}_{\Lambda}` agreeing after composition with every
quotient morphism to its truncations are equal. -/
theorem hom_ext_of_toTruncation {f g : B ⟶ A}
    (h : ∀ n, f ≫ A.toTruncation n = g ≫ A.toTruncation n) : f = g :=
  (isLimitTruncationCone A).hom_ext fun n ↦ h n.unop

end Limit

section Factorization

/-- A morphism of $`\hat{C}_{\Lambda}` from {lean}`A` to an object of $`C_{\Lambda}` kills a power
of the maximal ideal of {lean}`A`: it is local, and the maximal ideal of the Artinian target is
nilpotent.
-/
theorem exists_maximalIdeal_pow_le_ker {B : ArtinLocalAlg Λ k}
    (f : A ⟶ (toCompleteLocalAlg Λ k).obj B) :
    ∃ n, maximalIdeal A.obj.left ^ (n + 1) ≤
      RingHom.ker (f.hom.left.hom : A.obj.left →+* ((toCompleteLocalAlg Λ k).obj B).obj.left) :=
  have : IsArtinianRing ((toCompleteLocalAlg Λ k).obj B).obj.left := B.property.isArtinianRing
  TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_ker
    (f.hom.left.hom : A.obj.left →+* ((toCompleteLocalAlg Λ k).obj B).obj.left)

/-- *Factorization through a truncation.* A morphism of $`\hat{C}_{\Lambda}` from {lean}`A` to an
object of $`C_{\Lambda}` factors through the quotient morphism to some truncation
$`A / \mathfrak{m}_A^{n + 1}`. -/
theorem exists_toTruncation_comp_eq {B : ArtinLocalAlg Λ k}
    (f : A ⟶ (toCompleteLocalAlg Λ k).obj B) :
    ∃ (n : ℕ) (g : A.truncation n ⟶ B), A.toTruncation n ≫ (toCompleteLocalAlg Λ k).map g = f := by
  obtain ⟨n, hn⟩ := A.exists_maximalIdeal_pow_le_ker f
  refine ⟨n, ArtinLocalAlg.homMk' (Ideal.Quotient.liftₐ _ f.hom.left.hom fun a ha ↦ hn ha) ?_, ?_⟩
  · ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (DFunLike.congr_fun (augmentation_toCompleteLocalAlg_obj B).symm _).trans
      ((augmentation_hom_apply f a).trans (A.augmentation_truncation_mk n a).symm)
  · ext a
    exact (congrArg _ (A.toTruncation_hom_left_hom_apply n a)).trans
      ((DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom _ _) _).trans
        (Ideal.Quotient.lift_mk _ _ _))

end Factorization

end CompleteLocalAlg

end TauCeti.Deformation
