/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import scripts.DocRoles

set_option doc.verso true

/-!
# Bilinear, alternating and skew-symmetric morphisms of monoid and group objects

Let $`C` be a cartesian monoidal category and $`A`, $`B`, $`M` monoid objects of $`C`. For every
object $`T`, the morphisms $`T \longrightarrow A` (the $`T`-valued points of $`A`) form a monoid
under the pointwise product (Mathlib's {name}`CategoryTheory.Hom.monoid`, scoped in
{name}`CategoryTheory.MonObj`). A morphism $`e : A \otimes B \longrightarrow M` is _bilinear_
({forward}`TauCeti.CategoryTheory.IsBilinear`) if, for every $`T`, the pairing
$`(a, b) \mapsto \operatorname{lift}(a, b) \gg e` of $`T`-valued points is multiplicative in each
variable, and a morphism $`e : A \otimes A \longrightarrow M` is _alternating_
({forward}`TauCeti.CategoryTheory.IsAlternating`) if $`\operatorname{lift}(a, a) \gg e = 1` for
every point $`a`. When $`M` is a group object, $`e : A \otimes A \longrightarrow M` is
_skew-symmetric_ ({forward}`TauCeti.CategoryTheory.IsSkewSymmetric`) if
$`\operatorname{lift}(b, a) \gg e = (\operatorname{lift}(a, b) \gg e)^{-1}` for all points $`a`,
$`b`; a bilinear alternating morphism is skew-symmetric. For group schemes over a base $`S`, that is
$`C = \operatorname{Over}(S)`, these are the bilinear, alternating and skew-symmetric pairings of
group schemes, such as the Weil pairing $`E[N] \times_S E[N] \longrightarrow \mu_N`.

These conditions are stated on points, so they are preserved by every monoidal functor between
cartesian monoidal categories, which preserves points, products and the pointwise product. For a
faithful functor they are also reflected, so the bijection between morphisms
$`A \otimes B \longrightarrow M` and $`F(A) \otimes F(B) \longrightarrow F(M)` given by a fully
faithful monoidal functor
({name (scope := "TauCeti.CategoryTheory.Monoidal.Functor")}`CategoryTheory.Functor.FullyFaithful.tensorHomEquiv`,
in {module -checked}`TauCeti.CategoryTheory.Monoidal.Functor`) matches bilinear, alternating and
skew-symmetric morphisms on the two sides. Applied to an equivalence of categories, such as
Grothendieck's Galois correspondence between finite étale schemes over a field and finite continuous
Galois sets, this transports alternating and skew-symmetric pairings of group objects.

## Main definitions

* {forward}`TauCeti.CategoryTheory.IsBilinear` $`e`: the morphism
  $`e : A \otimes B \longrightarrow M` is bilinear.
* {forward}`TauCeti.CategoryTheory.IsAlternating` $`e`: the morphism
  $`e : A \otimes A \longrightarrow M` vanishes on the diagonal.
* {forward}`TauCeti.CategoryTheory.IsSkewSymmetric` $`e`: exchanging the variables of
  $`e : A \otimes A \longrightarrow M` inverts it.

## Main results

* {forward}`TauCeti.CategoryTheory.isAlternating_iff`: alternation is the single identity
  $`\operatorname{lift}(\mathbb{1}_A, \mathbb{1}_A) \gg e = 1` for the universal point.
* {forward}`TauCeti.CategoryTheory.IsAlternating.isSkewSymmetric`: a bilinear alternating morphism
  is skew-symmetric.
* {forward}`TauCeti.CategoryTheory.IsBilinear.map`,
  {forward}`TauCeti.CategoryTheory.IsAlternating.map` and
  {forward}`TauCeti.CategoryTheory.IsSkewSymmetric.map`: monoidal functors preserve bilinear,
  alternating and skew-symmetric morphisms.
* {forward}`CategoryTheory.Functor.isBilinear_map_iff`,
  {forward}`CategoryTheory.Functor.isAlternating_map_iff` and
  {forward}`CategoryTheory.Functor.isSkewSymmetric_map_iff`: faithful monoidal functors reflect
  them.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped MonObj Obj

universe v₁ v₂ u₁ u₂

namespace TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]

section Defs

variable {A B M : C} [MonObj M]

/-- A morphism $`e : A \otimes B \longrightarrow M` of monoid objects is _bilinear_ if the induced
pairing $`(a, b) \mapsto \operatorname{lift}(a, b) \gg e` on $`T`-valued points is multiplicative in
each variable, for every object $`T`. -/
structure IsBilinear [MonObj A] [MonObj B] (e : A ⊗ B ⟶ M) : Prop where
  /-- Multiplicativity in the first variable. -/
  lift_mul_left {T : C} (a a' : T ⟶ A) (b : T ⟶ B) :
    lift (a * a') b ≫ e = (lift a b ≫ e) * (lift a' b ≫ e)
  /-- Multiplicativity in the second variable. -/
  lift_mul_right {T : C} (a : T ⟶ A) (b b' : T ⟶ B) :
    lift a (b * b') ≫ e = (lift a b ≫ e) * (lift a b' ≫ e)

/-- A morphism $`e : A \otimes A \longrightarrow M` into a monoid object is _alternating_ if it is
trivial on the diagonal: $`\operatorname{lift}(a, a) \gg e = 1` for every $`T`-valued point $`a` of
{lean}`A`. -/
def IsAlternating (e : A ⊗ A ⟶ M) : Prop :=
  ∀ ⦃T : C⦄ (a : T ⟶ A), lift a a ≫ e = 1

/-- Unfolding {name}`IsAlternating`: {lean}`e` is alternating if and only if
$`\operatorname{lift}(a, a) \gg e = 1` for every $`T`-valued point $`a` of {lean}`A`. -/
theorem isAlternating_def {e : A ⊗ A ⟶ M} :
    IsAlternating e ↔ ∀ ⦃T : C⦄ (a : T ⟶ A), lift a a ≫ e = 1 :=
  Iff.rfl

/-- An alternating morphism is trivial on every diagonal point {lean}`lift a a`. -/
@[simp]
theorem IsAlternating.lift_self {e : A ⊗ A ⟶ M} (h : IsAlternating e) {T : C} (a : T ⟶ A) :
    lift a a ≫ e = 1 :=
  h a

/-- Alternation is a single identity, for the universal point {lean}`𝟙 A`: every point
$`a : T \longrightarrow A` factors as $`a \gg 𝟙 A`. -/
theorem isAlternating_iff {e : A ⊗ A ⟶ M} :
    IsAlternating e ↔ lift (𝟙 A) (𝟙 A) ≫ e = 1 := by
  refine ⟨fun h ↦ h _, fun h T a ↦ ?_⟩
  rw [← Category.comp_id a, ← comp_lift_assoc, h, MonObj.comp_one]

/-- Postcomposing a bilinear morphism with a homomorphism of monoid objects gives a bilinear
morphism. -/
theorem IsBilinear.comp [MonObj A] [MonObj B] {N : C} [MonObj N] {e : A ⊗ B ⟶ M}
    (h : IsBilinear e) (g : M ⟶ N) [IsMonHom g] : IsBilinear (e ≫ g) where
  lift_mul_left a a' b := by
    rw [reassoc_of% h.lift_mul_left a a' b, MonObj.mul_comp, Category.assoc, Category.assoc]
  lift_mul_right a b b' := by
    rw [reassoc_of% h.lift_mul_right a b b', MonObj.mul_comp, Category.assoc, Category.assoc]

/-- Precomposing a bilinear morphism with homomorphisms of monoid objects in each variable gives a
bilinear morphism. -/
theorem IsBilinear.tensorHom_comp [MonObj A] [MonObj B] {A' B' : C} [MonObj A'] [MonObj B']
    {e : A ⊗ B ⟶ M} (h : IsBilinear e) (f : A' ⟶ A) (g : B' ⟶ B) [IsMonHom f] [IsMonHom g] :
    IsBilinear ((f ⊗ₘ g) ≫ e) where
  lift_mul_left a a' b := by
    simp only [lift_map_assoc, MonObj.mul_comp, h.lift_mul_left]
  lift_mul_right a b b' := by
    simp only [lift_map_assoc, MonObj.mul_comp, h.lift_mul_right]

/-- Postcomposing an alternating morphism with a homomorphism of monoid objects gives an
alternating morphism. -/
theorem IsAlternating.comp {N : C} [MonObj N] {e : A ⊗ A ⟶ M} (h : IsAlternating e)
    (g : M ⟶ N) [IsMonHom g] : IsAlternating (e ≫ g) := fun _ a ↦ by
  rw [← Category.assoc, h a, MonObj.one_comp]

/-- Precomposing an alternating morphism with {lean}`f ⊗ₘ f` gives an alternating morphism. -/
theorem IsAlternating.tensorHom_comp {A' : C} {e : A ⊗ A ⟶ M} (h : IsAlternating e)
    (f : A' ⟶ A) : IsAlternating ((f ⊗ₘ f) ≫ e) := fun _ a ↦ by
  rw [lift_map_assoc, h]

end Defs

section Skew

variable {A M : C} [GrpObj M]

/-- A morphism $`e : A \otimes A \longrightarrow M` into a group object is _skew-symmetric_ if
exchanging the two variables inverts it:
$`\operatorname{lift}(b, a) \gg e = (\operatorname{lift}(a, b) \gg e)^{-1}` for all $`T`-valued
points $`a`, $`b` of {lean}`A`. -/
def IsSkewSymmetric (e : A ⊗ A ⟶ M) : Prop :=
  ∀ ⦃T : C⦄ (a b : T ⟶ A), lift b a ≫ e = (lift a b ≫ e)⁻¹

/-- Unfolding {name}`IsSkewSymmetric`: {lean}`e` is skew-symmetric if and only if
$`\operatorname{lift}(b, a) \gg e = (\operatorname{lift}(a, b) \gg e)^{-1}` for all $`T`-valued
points $`a`, $`b` of {lean}`A`. -/
theorem isSkewSymmetric_def {e : A ⊗ A ⟶ M} :
    IsSkewSymmetric e ↔ ∀ ⦃T : C⦄ (a b : T ⟶ A), lift b a ≫ e = (lift a b ≫ e)⁻¹ :=
  Iff.rfl

/-- A skew-symmetric morphism is inverted by exchanging the two points. -/
theorem IsSkewSymmetric.lift_swap {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e) {T : C}
    (a b : T ⟶ A) : lift b a ≫ e = (lift a b ≫ e)⁻¹ :=
  h a b

/-- Skew symmetry is a single identity, for the universal pair of points {lean}`fst A A`,
{lean}`snd A A`: exchanging the factors of $`A \otimes A` inverts {lean}`e`. -/
theorem isSkewSymmetric_iff {e : A ⊗ A ⟶ M} :
    IsSkewSymmetric e ↔ lift (snd A A) (fst A A) ≫ e = e⁻¹ := by
  refine ⟨fun h ↦ by simpa only [lift_fst_snd, Category.id_comp] using h (fst A A) (snd A A),
    fun h T a b ↦ ?_⟩
  have hab : lift b a = lift a b ≫ lift (snd A A) (fst A A) := by
    rw [comp_lift, lift_snd, lift_fst]
  rw [hab, Category.assoc, h, GrpObj.comp_inv]

/-- Postcomposing a skew-symmetric morphism with a homomorphism of group objects gives a
skew-symmetric morphism. -/
theorem IsSkewSymmetric.comp {N : C} [GrpObj N] {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e)
    (g : M ⟶ N) [IsMonHom g] : IsSkewSymmetric (e ≫ g) := fun _ a b ↦ by
  rw [← Category.assoc, h a b, GrpObj.inv_comp, Category.assoc]

/-- Precomposing a skew-symmetric morphism with {lean}`f ⊗ₘ f` gives a skew-symmetric morphism. -/
theorem IsSkewSymmetric.tensorHom_comp {A' : C} {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e)
    (f : A' ⟶ A) : IsSkewSymmetric ((f ⊗ₘ f) ≫ e) := fun _ a b ↦ by
  rw [lift_map_assoc, lift_map_assoc, h]

/-- A bilinear morphism $`e : A \otimes A \longrightarrow M` that is alternating is skew-symmetric:
expanding $`1 = e(a \cdot b, a \cdot b)` by bilinearity gives $`e(a, b) \cdot e(b, a) = 1`. The
converse fails: on $`(\mathbb{Z}/2\mathbb{Z})^2`, the $`\{\pm 1\}`-valued pairing
$`(a, b) \mapsto (-1)^{a_1 b_1 + a_2 b_2}` is bilinear and skew-symmetric, but not alternating. -/
theorem IsAlternating.isSkewSymmetric [MonObj A] {e : A ⊗ A ⟶ M} (ha : IsAlternating e)
    (hb : IsBilinear e) : IsSkewSymmetric e := fun _ a b ↦ by
  have h := ha (a * b)
  rw [hb.lift_mul_left, hb.lift_mul_right, hb.lift_mul_right, ha a, ha b,
    _root_.one_mul, _root_.mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

end Skew

section Functor

variable (F : C ⥤ D) [F.Monoidal] {A B M : C} [MonObj M]

/-- A monoidal functor between cartesian monoidal categories preserves bilinear morphisms: if
$`e : A \otimes B \longrightarrow M` is bilinear, so is
{lean}`(Functor.LaxMonoidal.μ F A B ≫ F.map e : F.obj A ⊗ F.obj B ⟶ F.obj M)`. -/
theorem IsBilinear.map [MonObj A] [MonObj B] {e : A ⊗ B ⟶ M} (h : IsBilinear e) :
    IsBilinear (Functor.LaxMonoidal.μ F A B ≫ F.map e) := by
  -- Every triple of points of `F.obj A`, `F.obj A`, `F.obj B` (resp. `F.obj A`, `F.obj B`,
  -- `F.obj B`) is the image under `F` of the universal triple on `A ⊗ (A ⊗ B)` (resp.
  -- `A ⊗ (B ⊗ B)`), precomposed with a point of the image of that product.
  constructor
  · intro T a a' b
    let c : T ⟶ F.obj (A ⊗ (A ⊗ B)) :=
      lift a (lift a' b ≫ Functor.LaxMonoidal.μ F A B) ≫ Functor.LaxMonoidal.μ F _ _
    have key := congrArg F.map
      (h.lift_mul_left (fst A (A ⊗ B)) (snd _ _ ≫ fst A B) (snd _ _ ≫ snd A B))
    simp only [Functor.map_comp, F.map_mul, ← Functor.Monoidal.lift_μ] at key
    simpa only [c, Category.assoc, MonObj.comp_mul, comp_lift_assoc, Functor.Monoidal.μ_fst,
      Functor.Monoidal.μ_snd_assoc, Functor.Monoidal.μ_snd, lift_fst, lift_snd_assoc, lift_snd]
      using c ≫= key
  · intro T a b b'
    let c : T ⟶ F.obj (A ⊗ (B ⊗ B)) :=
      lift a (lift b b' ≫ Functor.LaxMonoidal.μ F B B) ≫ Functor.LaxMonoidal.μ F _ _
    have key := congrArg F.map
      (h.lift_mul_right (fst A (B ⊗ B)) (snd _ _ ≫ fst B B) (snd _ _ ≫ snd B B))
    simp only [Functor.map_comp, F.map_mul, ← Functor.Monoidal.lift_μ] at key
    simpa only [c, Category.assoc, MonObj.comp_mul, comp_lift_assoc, Functor.Monoidal.μ_fst,
      Functor.Monoidal.μ_snd_assoc, Functor.Monoidal.μ_snd, lift_fst, lift_snd_assoc, lift_snd]
      using c ≫= key

/-- A monoidal functor between cartesian monoidal categories preserves alternating morphisms: if
$`e : A \otimes A \longrightarrow M` is alternating, so is
{lean}`Functor.LaxMonoidal.μ F A A ≫ F.map e`. -/
theorem IsAlternating.map {e : A ⊗ A ⟶ M} (h : IsAlternating e) :
    IsAlternating (Functor.LaxMonoidal.μ F A A ≫ F.map e) := by
  rw [isAlternating_iff] at h ⊢
  rw [← F.map_id, Functor.Monoidal.lift_μ_assoc, ← F.map_comp, h, F.map_one]

/-- A monoidal functor between cartesian monoidal categories preserves skew-symmetric morphisms: if
$`e : A \otimes A \longrightarrow M` is skew-symmetric, so is
{lean}`Functor.LaxMonoidal.μ F A A ≫ F.map e`. -/
theorem IsSkewSymmetric.map {A M : C} [GrpObj M] {e : A ⊗ A ⟶ M} (h : IsSkewSymmetric e) :
    IsSkewSymmetric (Functor.LaxMonoidal.μ F A A ≫ F.map e) := by
  rw [isSkewSymmetric_iff] at h ⊢
  have hswap : lift (snd (F.obj A) (F.obj A)) (fst (F.obj A) (F.obj A)) ≫
      Functor.LaxMonoidal.μ F A A =
        Functor.LaxMonoidal.μ F A A ≫ F.map (lift (snd A A) (fst A A)) := by
    rw [← Functor.Monoidal.lift_μ, comp_lift_assoc, Functor.Monoidal.μ_snd,
      Functor.Monoidal.μ_fst]
  rw [reassoc_of% hswap, ← F.map_comp, h, Functor.map_inv', GrpObj.comp_inv]

end Functor

end TauCeti.CategoryTheory

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {A B M : C} [MonObj M]

/-- A faithful monoidal functor between cartesian monoidal categories reflects bilinear
morphisms. -/
theorem isBilinear_map_iff [F.Faithful] [MonObj A] [MonObj B] {e : A ⊗ B ⟶ M} :
    IsBilinear (Functor.LaxMonoidal.μ F A B ≫ F.map e) ↔ IsBilinear e := by
  refine ⟨fun h ↦ ⟨fun a a' b ↦ F.map_injective ?_, fun a b b' ↦ F.map_injective ?_⟩,
    fun h ↦ h.map F⟩
  · simpa only [F.map_mul, F.map_comp, ← Functor.Monoidal.lift_μ_assoc] using
      h.lift_mul_left (F.map a) (F.map a') (F.map b)
  · simpa only [F.map_mul, F.map_comp, ← Functor.Monoidal.lift_μ_assoc] using
      h.lift_mul_right (F.map a) (F.map b) (F.map b')

/-- A faithful monoidal functor between cartesian monoidal categories reflects alternating
morphisms. -/
theorem isAlternating_map_iff [F.Faithful] {e : A ⊗ A ⟶ M} :
    IsAlternating (Functor.LaxMonoidal.μ F A A ≫ F.map e) ↔ IsAlternating e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map F⟩
  rw [isAlternating_iff] at h ⊢
  apply F.map_injective
  rwa [F.map_one, F.map_comp, ← Functor.Monoidal.lift_μ_assoc, F.map_id]

/-- A faithful monoidal functor between cartesian monoidal categories reflects skew-symmetric
morphisms. -/
theorem isSkewSymmetric_map_iff [F.Faithful] {A M : C} [GrpObj M] {e : A ⊗ A ⟶ M} :
    IsSkewSymmetric (Functor.LaxMonoidal.μ F A A ≫ F.map e) ↔ IsSkewSymmetric e := by
  refine ⟨fun h T a b ↦ F.map_injective ?_, fun h ↦ h.map F⟩
  simpa only [Functor.map_inv', F.map_comp, ← Functor.Monoidal.lift_μ_assoc] using
    h (F.map a) (F.map b)

end CategoryTheory.Functor
