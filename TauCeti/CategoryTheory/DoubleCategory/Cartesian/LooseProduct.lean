/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Binary products of loose arrows

In a pseudo double category $`D` whose tight category has the binary products $`a \times a'` and
$`b \times b'`, a _product_ of loose arrows $`m \colon \operatorname{Loose}(a, b)` and
$`m' \colon \operatorname{Loose}(a', b')` ({forward}`TauCeti.LooseProduct` of $`m` and $`m'`)
is a loose arrow $`m \times m' \colon \operatorname{Loose}(a \times a', b \times b')` with
projection cells $`\operatorname{Cell}(m \times m', m)` framed by
{name (full := CategoryTheory.Limits.prod.fst)}`prod.fst` on both sides and
$`\operatorname{Cell}(m \times m', m')` framed by
{name (full := CategoryTheory.Limits.prod.snd)}`prod.snd` on both sides that form a binary product
cone in the category of loose arrows: every pair of cells
$`\alpha \colon \operatorname{Cell}(p, m, f, g)` and
$`\alpha' \colon \operatorname{Cell}(p, m', f', g')` with a common top $`p` factors uniquely through
the projections, along the tight arrows into $`a \times a'` and $`b \times b'` induced by the
frames.

These are the binary products of loose arrows lying over binary products of objects with which a
precartesian double category is described in elementary terms (Aleiferi, Definition 4.1.1). The
universal property is carried as data, so that examples can supply explicit choices.

## Main declarations

* {forward}`TauCeti.LooseProduct`: a binary product of two loose arrows over the chosen binary
  products of their endpoints, with its pairing
  {forward (full := TauCeti.LooseProduct.lift)}`LooseProduct.lift`.
* {forward}`TauCeti.LooseProduct.hom_ext`: cells into a product are determined by their projections.
* {forward}`TauCeti.LooseProduct.homEquiv`: cells into $`m \times m'` correspond to pairs of cells
  into $`m` and $`m'`.
* {forward}`TauCeti.LooseProduct.vcomp_lift`: pairing is natural for tight precomposition.

## References

* E. Aleiferi, _Cartesian double categories with an emphasis on characterizing spans_,
  PhD thesis, Dalhousie University (2018), [arXiv:1809.06940](https://arxiv.org/abs/1809.06940),
  Definition 4.1.1 and Proposition 4.1.2.
* M. Grandis and R. Paré, _Limits in double categories_, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques *40* (1999), no. 3, 162–220.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Limits PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A binary product of loose arrows {lean}`m : Loose a b` and {lean}`m' : Loose a' b'` lying over
the binary products {lean}`a ⨯ a'` and {lean}`b ⨯ b'` of the tight category: a loose arrow
$`\operatorname{loose} \colon \operatorname{Loose}(a \times a', b \times b')` with projection cells
{forward (full := TauCeti.LooseProduct.fst)}`fst` and
{forward (full := TauCeti.LooseProduct.snd)}`snd` such that every pair of cells
$`\alpha \colon \operatorname{Cell}(p, m, f, g)` and
$`\alpha' \colon \operatorname{Cell}(p, m', f', g')` factors uniquely as a cell
$`\operatorname{lift}(\alpha, \alpha') \colon \operatorname{Cell}(p, \operatorname{loose}, h, k)`
through the projections, for tight arrows $`h` and $`k` whose composites with the projections are
the frames of $`\alpha` and $`\alpha'`. -/
structure LooseProduct {a b a' b' : D} [HasBinaryProduct a a'] [HasBinaryProduct b b']
    (m : Loose a b) (m' : Loose a' b') where
  /-- The product loose arrow $`m \times m'`. -/
  loose : Loose (a ⨯ a') (b ⨯ b')
  /-- The first projection cell. -/
  fst : Cell loose m prod.fst prod.fst
  /-- The second projection cell. -/
  snd : Cell loose m' prod.snd prod.snd
  /-- Pairing of two cells with a common top into a cell into the product. -/
  lift : ∀ {c d : D} {p : Loose c d} {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'}
    {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'},
    Cell p m f g → Cell p m' f' g' →
    (hf : h ≫ prod.fst = f := by cat_disch) → (hg : k ≫ prod.fst = g := by cat_disch) →
    (hf' : h ≫ prod.snd = f' := by cat_disch) → (hg' : k ≫ prod.snd = g' := by cat_disch) →
    Cell p loose h k
  lift_fst : ∀ {c d : D} {p : Loose c d} {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'}
    {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'}
    (α : Cell p m f g) (α' : Cell p m' f' g')
    (hf : h ≫ prod.fst = f := by cat_disch) (hg : k ≫ prod.fst = g := by cat_disch)
    (hf' : h ≫ prod.snd = f' := by cat_disch) (hg' : k ≫ prod.snd = g' := by cat_disch),
    vcomp (lift α α' hf hg hf' hg') fst hf hg = α
  lift_snd : ∀ {c d : D} {p : Loose c d} {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'}
    {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'}
    (α : Cell p m f g) (α' : Cell p m' f' g')
    (hf : h ≫ prod.fst = f := by cat_disch) (hg : k ≫ prod.fst = g := by cat_disch)
    (hf' : h ≫ prod.snd = f' := by cat_disch) (hg' : k ≫ prod.snd = g' := by cat_disch),
    vcomp (lift α α' hf hg hf' hg') snd hf' hg' = α'
  lift_unique : ∀ {c d : D} {p : Loose c d} {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'}
    {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'}
    (α : Cell p m f g) (α' : Cell p m' f' g')
    (hf : h ≫ prod.fst = f := by cat_disch) (hg : k ≫ prod.fst = g := by cat_disch)
    (hf' : h ≫ prod.snd = f' := by cat_disch) (hg' : k ≫ prod.snd = g' := by cat_disch)
    (φ : Cell p loose h k), vcomp φ fst hf hg = α → vcomp φ snd hf' hg' = α' →
      φ = lift α α' hf hg hf' hg'

attribute [simp] LooseProduct.lift_fst LooseProduct.lift_snd

namespace LooseProduct

variable {a b a' b' : D} [HasBinaryProduct a a'] [HasBinaryProduct b b']
  {m : Loose a b} {m' : Loose a' b'}

/-- Two cells into a product of loose arrows agree when their composites with both projections
agree. -/
theorem hom_ext (P : LooseProduct m m') {c d : D} {p : Loose c d} {h : c ⟶ a ⨯ a'}
    {k : d ⟶ b ⨯ b'} {φ ψ : Cell p P.loose h k}
    (hfst : vcomp φ P.fst rfl rfl = vcomp ψ P.fst rfl rfl)
    (hsnd : vcomp φ P.snd rfl rfl = vcomp ψ P.snd rfl rfl) : φ = ψ :=
  (P.lift_unique _ _ rfl rfl rfl rfl φ rfl rfl).trans
    (P.lift_unique _ _ rfl rfl rfl rfl ψ hfst.symm hsnd.symm).symm

/-- Pairing the projections of a cell into a product recovers the cell. -/
@[simp]
theorem lift_vcomp_fst_vcomp_snd (P : LooseProduct m m') {c d : D} {p : Loose c d}
    {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'} (φ : Cell p P.loose h k) :
    P.lift (vcomp φ P.fst rfl rfl) (vcomp φ P.snd rfl rfl) rfl rfl rfl rfl = φ :=
  (P.lift_unique _ _ rfl rfl rfl rfl φ rfl rfl).symm

/-- Two products of loose arrows with the same loose arrow and projection cells are equal. -/
@[ext (iff := false)]
theorem ext {P₁ P₂ : LooseProduct m m'} (hl : P₁.loose = P₂.loose) (hfst : P₁.fst ≍ P₂.fst)
    (hsnd : P₁.snd ≍ P₂.snd) : P₁ = P₂ := by
  rcases P₁ with ⟨l₁, fst₁, snd₁, lift₁, hl₁, hr₁, hu₁⟩
  rcases P₂ with ⟨l₂, fst₂, snd₂, lift₂, hl₂, hr₂, hu₂⟩
  dsimp at hl hfst hsnd
  subst hl
  obtain rfl := eq_of_heq hfst
  obtain rfl := eq_of_heq hsnd
  congr
  funext c d p h k f g f' g' α α' hf hg hf' hg'
  exact (hu₁ α α' hf hg hf' hg' _ (hl₂ α α' hf hg hf' hg') (hr₂ α α' hf hg hf' hg')).symm

/-- Cells into a product of loose arrows correspond to pairs of cells into the factors, along
the composites of the frames with the projections. -/
noncomputable def homEquiv (P : LooseProduct m m') {c d : D} (p : Loose c d) (h : c ⟶ a ⨯ a')
    (k : d ⟶ b ⨯ b') :
    Cell p P.loose h k ≃
      Cell p m (h ≫ prod.fst) (k ≫ prod.fst) × Cell p m' (h ≫ prod.snd) (k ≫ prod.snd) where
  toFun φ := (vcomp φ P.fst rfl rfl, vcomp φ P.snd rfl rfl)
  invFun α := P.lift α.1 α.2 rfl rfl rfl rfl
  left_inv φ := P.lift_vcomp_fst_vcomp_snd φ
  right_inv α := Prod.ext (P.lift_fst α.1 α.2 rfl rfl rfl rfl) (P.lift_snd α.1 α.2 rfl rfl rfl rfl)

@[simp]
theorem homEquiv_apply (P : LooseProduct m m') {c d : D} (p : Loose c d) (h : c ⟶ a ⨯ a')
    (k : d ⟶ b ⨯ b') (φ : Cell p P.loose h k) :
    P.homEquiv p h k φ = (vcomp φ P.fst rfl rfl, vcomp φ P.snd rfl rfl) := (rfl)

@[simp]
theorem homEquiv_symm_apply (P : LooseProduct m m') {c d : D} (p : Loose c d)
    (h : c ⟶ a ⨯ a') (k : d ⟶ b ⨯ b')
    (α : Cell p m (h ≫ prod.fst) (k ≫ prod.fst) × Cell p m' (h ≫ prod.snd) (k ≫ prod.snd)) :
    (P.homEquiv p h k).symm α = P.lift α.1 α.2 rfl rfl rfl rfl := (rfl)

end LooseProduct

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace LooseProduct

variable {a b a' b' : D} [HasBinaryProduct a a'] [HasBinaryProduct b b']
  {m : Loose a b} {m' : Loose a' b'}

/-- Pairing is natural for tight precomposition: precomposing a pairing with a cell {lean}`φ` pairs
the precomposites of the two cells with {lean}`φ`. -/
theorem vcomp_lift (P : LooseProduct m m') {c d c' d' : D} {p : Loose c d} {q : Loose c' d'}
    {h : c ⟶ a ⨯ a'} {k : d ⟶ b ⨯ b'} {f : c ⟶ a} {g : d ⟶ b} {f' : c ⟶ a'} {g' : d ⟶ b'}
    {u : c' ⟶ c} {v : d' ⟶ d} {h' : c' ⟶ a ⨯ a'} {k' : d' ⟶ b ⨯ b'}
    {uf : c' ⟶ a} {vg : d' ⟶ b} {uf' : c' ⟶ a'} {vg' : d' ⟶ b'}
    (φ : Cell q p u v) (α : Cell p m f g) (α' : Cell p m' f' g')
    (hf : h ≫ prod.fst = f) (hg : k ≫ prod.fst = g)
    (hf' : h ≫ prod.snd = f') (hg' : k ≫ prod.snd = g')
    (hh : u ≫ h = h' := by cat_disch) (hk : v ≫ k = k' := by cat_disch)
    (huf : u ≫ f = uf := by cat_disch) (hvg : v ≫ g = vg := by cat_disch)
    (huf' : u ≫ f' = uf' := by cat_disch) (hvg' : v ≫ g' = vg' := by cat_disch) :
    vcomp φ (P.lift α α' hf hg hf' hg') hh hk =
      P.lift (vcomp φ α huf hvg) (vcomp φ α' huf' hvg')
        (by rw [← hh, Category.assoc, hf, huf]) (by rw [← hk, Category.assoc, hg, hvg])
        (by rw [← hh, Category.assoc, hf', huf']) (by rw [← hk, Category.assoc, hg', hvg']) := by
  apply P.lift_unique
  · rw [PseudoDoubleCategory.vcomp_assoc φ (P.lift α α' hf hg hf' hg') P.fst hh hk hf hg,
      P.lift_fst]
  · rw [PseudoDoubleCategory.vcomp_assoc φ (P.lift α α' hf hg hf' hg') P.snd hh hk hf' hg',
      P.lift_snd]

/-- Pairing the two projection cells gives the identity cell of the product. -/
@[simp]
theorem lift_fst_snd (P : LooseProduct m m') :
    P.lift P.fst P.snd (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) = cellId P.loose :=
  (P.lift_unique _ _ _ _ _ _ (cellId P.loose) (PseudoDoubleCategory.id_vcomp _)
    (PseudoDoubleCategory.id_vcomp _)).symm

end LooseProduct

end Lawful

end TauCeti
