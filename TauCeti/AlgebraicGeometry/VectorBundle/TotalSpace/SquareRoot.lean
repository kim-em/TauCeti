/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Tensor
import scripts.DocRoles

set_option doc.verso true

/-!
# The scheme of square roots of a section of $`E \otimes E`

Let $`E` be a finite locally free sheaf on a scheme $`X` and
$`b : X \longrightarrow \mathbb{V}(E \otimes E)` a section of the geometric total space of
$`E \otimes E` over $`X`. The _scheme of square roots of $`b`_ is the closed subscheme

$`Y_b = \{t \in \mathbb{V}(E) \mid t \otimes t = b\} \subseteq \mathbb{V}(E)`,

the equalizer over $`X` of the squaring map $`t \mapsto t \otimes t` of
{name}`TauCeti.AlgebraicGeometry.totalSpaceSquare` and the constant map with value $`b`. For a
scheme $`q : T \longrightarrow X` over $`X`, morphisms $`T \longrightarrow Y_b` over $`X` are the
sections $`s : \mathcal{O}_T \longrightarrow q^* E` whose tensor square $`s \otimes s` is the
pullback of $`b`
({forward (full := TauCeti.AlgebraicGeometry.squareRootScheme.homEquiv)}`squareRootScheme.homEquiv`).

When $`E = A` is a line bundle this is the double cover of $`X` defined by $`A` and $`b`, the cyclic
cover of degree two of Barth–Hulek–Peters–Van de Ven: classically, over an open of $`X` on which
$`A` is trivialised by a generator, $`b` becomes a function $`f` and $`Y_b` is the spectrum of
$`\mathcal{O}[t] / (t^2 - f)`, a cover of degree two with structure algebra
$`\mathcal{O} \oplus A^{-1}` over $`X` and multiplication given by $`b`. When $`2` is invertible on
$`X`, the cover is branched along the zero locus of $`b`. Double covers of this kind model the
degree-two maps of surfaces to the plane, such as the double-plane models of Enriques surfaces.

Negation $`t \mapsto -t` of the vector bundle preserves $`Y_b`, since
$`(-t) \otimes (-t) = t \otimes t`. The induced involution
{forward (full := TauCeti.AlgebraicGeometry.squareRootScheme.neg)}`squareRootScheme.neg` acts on
points by $`s \mapsto -s`
({forward (full := TauCeti.AlgebraicGeometry.squareRootScheme.homEquiv_comp_neg)}`squareRootScheme.homEquiv_comp_neg`).
For a line bundle and with $`2` invertible on $`X`, this is the deck involution of the double cover.

Since $`\mathbb{V}(E \otimes E)` is affine, hence separated, over $`X`, the inclusion
$`Y_b \longrightarrow \mathbb{V}(E)` is a closed immersion
({forward (full := TauCeti.AlgebraicGeometry.squareRootScheme.isClosedImmersion_ι_left)}`squareRootScheme.isClosedImmersion_ι_left`),
and $`Y_b` is affine over $`X`
({forward (full := TauCeti.AlgebraicGeometry.squareRootScheme.isAffineHom_hom)}`squareRootScheme.isAffineHom_hom`).

## Main declarations

* {forward_lean}`TauCeti.AlgebraicGeometry.squareRootScheme E b`: the scheme $`Y_b` over $`X`;
* {forward}`TauCeti.AlgebraicGeometry.squareRootScheme.ι`: its inclusion into $`\mathbb{V}(E)`, with
  {forward (full := TauCeti.AlgebraicGeometry.squareRootScheme.ι_comp_totalSpaceSquare)}`squareRootScheme.ι_comp_totalSpaceSquare`
  saying that its points square to $`b`;
* {forward}`TauCeti.AlgebraicGeometry.squareRootScheme.homEquiv`: points of $`Y_b` are square roots
  of $`b` in the sections of $`q^* E`;
* {forward}`TauCeti.AlgebraicGeometry.squareRootScheme.negIso`: the involution $`t \mapsto -t`;
* {forward}`TauCeti.AlgebraicGeometry.squareRootScheme.map` and
  {forward}`TauCeti.AlgebraicGeometry.squareRootScheme.mapIso`: functoriality in the vector bundle,
  carrying square roots of $`b` to square roots of its image under $`a \otimes a`, compatibly with
  negation
  ({forward (full := TauCeti.AlgebraicGeometry.squareRootScheme.map_comp_neg)}`squareRootScheme.map_comp_neg`).

## References

* W. Barth, K. Hulek, C. Peters, A. Van de Ven, _Compact Complex Surfaces_, 2nd ed., Section I.17
  (cyclic coverings defined by a line bundle and a section of a tensor power).
* I. Dolgachev, _A brief introduction to Enriques surfaces_, Section 4 (the degree-two map to the
  plane of an Enriques surface).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
  (b : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊗ E)))

/-- *The scheme of square roots of a section of $`E \otimes E`.* For a section {lean}`b` of
$`\mathbb{V}(E \otimes E)` over {lean}`X`, the subscheme $`\{t \mid t \otimes t = b\}` of
$`\mathbb{V}(E)`, the equalizer over {lean}`X` of the squaring map and the constant map with value
{lean}`b`. For a line bundle {lean}`E` it is the double cover of {lean}`X` defined by {lean}`b`. -/
def squareRootScheme : Over X :=
  equalizer (totalSpaceSquare E) (toUnit _ ≫ b)

namespace squareRootScheme

/-- The inclusion of the scheme of square roots of {lean}`b` into the total space $`\mathbb{V}(E)`.
-/
def ι : squareRootScheme E b ⟶
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) :=
  equalizer.ι _ _

/-- The points of the scheme of square roots of {lean}`b` square to {lean}`b`. -/
@[reassoc (attr := simp)]
theorem ι_comp_totalSpaceSquare : ι E b ≫ totalSpaceSquare E = toUnit _ ≫ b :=
  (equalizer.condition (totalSpaceSquare E) (toUnit _ ≫ b)).trans
    (by rw [← Category.assoc, comp_toUnit]; exact congrArg (· ≫ b) (toUnit_unique _ _))

/-- Two points of the scheme of square roots of {lean}`b` agree if their images in $`\mathbb{V}(E)`
agree. -/
@[ext]
theorem hom_ext {T : Over X} {y y' : T ⟶ squareRootScheme E b} (h : y ≫ ι E b = y' ≫ ι E b) :
    y = y' :=
  equalizer.hom_ext h

/-- The point of the scheme of square roots of {lean}`b` given by a point {lean}`t` of
$`\mathbb{V}(E)` with $`t \otimes t = b`. -/
def lift {T : Over X}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (ht : t ≫ totalSpaceSquare E = toUnit _ ≫ b) : T ⟶ squareRootScheme E b :=
  equalizer.lift t (by rw [ht, ← Category.assoc, comp_toUnit])

@[reassoc (attr := simp)]
theorem lift_ι {T : Over X}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (ht : t ≫ totalSpaceSquare E = toUnit _ ≫ b) : lift E b t ht ≫ ι E b = t :=
  equalizer.lift_ι _ _

/-- *Points of the scheme of square roots are square roots of sections.* For a scheme
$`q : T \longrightarrow X` over {lean}`X`, morphisms $`T \longrightarrow Y_b` over {lean}`X`
correspond to the sections $`s : \mathcal{O}_T \longrightarrow q^* E` whose tensor square
$`\mathcal{O}_T \cong \mathcal{O}_T \otimes \mathcal{O}_T \longrightarrow q^* E \otimes q^* E` is
the section of $`q^* E \otimes q^* E` given by the point
$`T \longrightarrow X \longrightarrow \mathbb{V}(E \otimes E)` of {lean}`b`. -/
def homEquiv (T : Over X) :
    (T ⟶ squareRootScheme E b) ≃
      {s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj //
        (λ_ _).inv ≫ (s ⊗ₘ s) = totalSpaceTensorHomEquiv E E T (toUnit T ≫ b)} where
  toFun y := ⟨totalSpaceHomEquiv E T (y ≫ ι E b), by
    rw [← totalSpaceTensorHomEquiv_comp_totalSpaceSquare, Category.assoc,
      ι_comp_totalSpaceSquare, ← Category.assoc, comp_toUnit]⟩
  invFun s := lift E b ((totalSpaceHomEquiv E T).symm s) (by
    apply (totalSpaceTensorHomEquiv E E T).injective
    rw [totalSpaceTensorHomEquiv_comp_totalSpaceSquare, Equiv.apply_symm_apply, s.property])
  left_inv y := hom_ext E b (by simp)
  right_inv s := Subtype.ext (by simp)

/-- The section of a point of the scheme of square roots is the section of its image in
$`\mathbb{V}(E)`. -/
@[simp]
theorem coe_homEquiv_apply {T : Over X} (y : T ⟶ squareRootScheme E b) :
    (homEquiv E b T y : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) =
      totalSpaceHomEquiv E T (y ≫ ι E b) :=
  (rfl)

/-- The image in $`\mathbb{V}(E)` of the point of a square root {lean}`s` is the point of {lean}`s`.
-/
@[simp]
theorem homEquiv_symm_apply_ι {T : Over X}
    (s : {s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj //
      (λ_ _).inv ≫ (s ⊗ₘ s) = totalSpaceTensorHomEquiv E E T (toUnit T ≫ b)}) :
    (homEquiv E b T).symm s ≫ ι E b = (totalSpaceHomEquiv E T).symm s := by
  simp only [homEquiv, Equiv.coe_fn_symm_mk, lift_ι]

/-! ### Negation -/

/-- Negation $`t \mapsto -t` on the scheme of square roots of {lean}`b`, obtained by restricting
negation of the vector bundle $`\mathbb{V}(E)`, which preserves square roots since
$`(-t) \otimes (-t) = t \otimes t`. -/
def neg : squareRootScheme E b ⟶ squareRootScheme E b :=
  lift E b (-ι E b) (by simp)

@[reassoc (attr := simp)]
theorem neg_ι : neg E b ≫ ι E b = -ι E b :=
  lift_ι _ _ _ _

/-- Negating a square root twice returns the original square root. -/
@[reassoc (attr := simp)]
theorem neg_comp_neg : neg E b ≫ neg E b = 𝟙 _ :=
  hom_ext E b (by rw [Category.assoc, neg_ι, AddGrpObj.comp_neg, neg_ι, _root_.neg_neg,
    Category.id_comp])

/-- Negation $`t \mapsto -t` as an involutive automorphism of the scheme of square roots of
{lean}`b`. -/
def negIso : squareRootScheme E b ≅ squareRootScheme E b where
  hom := neg E b
  inv := neg E b
  hom_inv_id := neg_comp_neg E b
  inv_hom_id := neg_comp_neg E b

@[simp]
theorem negIso_hom : (negIso E b).hom = neg E b :=
  (rfl)

@[simp]
theorem negIso_inv : (negIso E b).inv = neg E b :=
  (rfl)

/-- The square root of the point {lean}`y ≫ neg E b` is the negative of the square root of
{lean}`y`. Not a {tactic}`simp` lemma: {tactic}`simp` rewrites its left-hand side by
{name}`coe_homEquiv_apply` and {name}`neg_ι`. -/
theorem homEquiv_comp_neg {T : Over X} (y : T ⟶ squareRootScheme E b) :
    (homEquiv E b T (y ≫ neg E b) :
        𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) =
      -(homEquiv E b T y : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj E.obj) := by
  rw [coe_homEquiv_apply, coe_homEquiv_apply, Category.assoc, neg_ι, AddGrpObj.comp_neg,
    ← totalSpaceHomAddEquiv_apply, map_neg, totalSpaceHomAddEquiv_apply]

/-! ### Functoriality in the vector bundle -/

section Map

variable {E b} {F G : FiniteLocallyFreeSheaf X}
  {b' : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (F ⊗ F))}
  {b'' : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (G ⊗ G))}

/-- A morphism $`a : E \longrightarrow F` of vector bundles carries the square roots of {lean}`b` to
square roots of its image $`(a \otimes a)(b)`, given here as {lean}`b'`. -/
def map (a : E ⟶ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b') :
    squareRootScheme E b ⟶ squareRootScheme F b' :=
  lift F b' (ι E b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a)) (by
    rw [Category.assoc, totalSpaceScheme_map_comp_totalSpaceSquare,
      ι_comp_totalSpaceSquare_assoc, hb])

@[reassoc (attr := simp)]
theorem map_ι (a : E ⟶ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b') :
    map a hb ≫ ι F b' =
      ι E b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a) :=
  lift_ι _ _ _ _

@[simp]
theorem map_id :
    map (𝟙 E) (by simp only [id_tensorHom_id, CategoryTheory.Functor.map_id, Category.comp_id]) =
      𝟙 (squareRootScheme E b) :=
  hom_ext E b (by
    simp only [map_ι, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem map_comp (a : E ⟶ F) (a' : F ⟶ G)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b')
    (hb' : b' ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a' ⊗ₘ a')) =
      b'') :
    map a hb ≫ map a' hb' = map (a ≫ a') (by
      rw [← tensorHom_comp_tensorHom, Functor.map_comp, Functor.map_comp, ← Category.assoc, hb,
        hb']) :=
  hom_ext G b'' (by
    rw [Category.assoc, map_ι, map_ι_assoc, map_ι, Functor.map_comp, Functor.map_comp])

/-- The section {lean}`b'` that is the image of {lean}`b` under $`a \otimes a`, for an isomorphism
{lean}`a`, is carried back to {lean}`b` by $`a^{-1} \otimes a^{-1}`. -/
theorem comp_map_inv_tensorHom_inv (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    b' ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.inv ⊗ₘ a.inv)) =
      b := by
  rw [← hb, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  simp only [← tensorIso_hom, ← tensorIso_inv, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- An isomorphism $`a : E \cong F` of vector bundles identifies the square roots of {lean}`b` with
those of its image $`(a \otimes a)(b)`, given here as {lean}`b'`. -/
def mapIso (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    squareRootScheme E b ≅ squareRootScheme F b' where
  hom := map a.hom hb
  inv := map a.inv (comp_map_inv_tensorHom_inv a hb)
  hom_inv_id := by simp only [map_comp, a.hom_inv_id, map_id]
  inv_hom_id := by simp only [map_comp, a.inv_hom_id, map_id]

@[simp]
theorem mapIso_hom (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    (mapIso a hb).hom = map a.hom hb :=
  (rfl)

@[simp]
theorem mapIso_inv (a : E ≅ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a.hom ⊗ₘ a.hom)) =
      b') :
    (mapIso a hb).inv = map a.inv (comp_map_inv_tensorHom_inv a hb) :=
  (rfl)

/-- *The maps induced by morphisms of vector bundles commute with negation*, since
the maps of total spaces are additive. -/
@[reassoc]
theorem map_comp_neg (a : E ⟶ F)
    (hb : b ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (a ⊗ₘ a)) = b') :
    map a hb ≫ neg F b' = neg E b ≫ map a hb :=
  hom_ext F b' (by
    rw [Category.assoc, neg_ι, AddGrpObj.comp_neg, map_ι, Category.assoc, map_ι, neg_ι_assoc,
      AddGrpObj.neg_comp])

end Map

/-! ### Geometry of the scheme of square roots -/

/-- The scheme of square roots of {lean}`b` is a closed subscheme of the total space
$`\mathbb{V}(E)`: the equalizer of two maps into $`\mathbb{V}(E \otimes E)`, which is separated over
{lean}`X`. -/
instance isClosedImmersion_ι_left : IsClosedImmersion (ι E b).left :=
  have : IsAffineHom ((MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj (E ⊗ E))).hom := ((totalSpaceScheme X).obj (E ⊗ E)).prop
  isClosedImmersion_equalizer_ι_left _ _

/-- The scheme of square roots of {lean}`b` is affine over {lean}`X`. -/
instance isAffineHom_hom : IsAffineHom (squareRootScheme E b).hom := by
  have : IsAffineHom ((MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj E)).hom := ((totalSpaceScheme X).obj E).prop
  rw [← Over.w (ι E b)]
  infer_instance

end squareRootScheme

end

end TauCeti.AlgebraicGeometry
