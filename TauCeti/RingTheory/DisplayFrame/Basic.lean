/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Ideal.Span.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frames

Fix a natural number $`p` (in applications a prime). A _frame_ is a quadruple
$`(S, I, \varphi, \varphi_1)` consisting of a commutative ring $`S`, an ideal $`I` of $`S` with
$`I + pS` contained in the Jacobson radical of $`S`, a ring endomorphism $`\varphi` of $`S` lifting
the $`p`-th power map modulo $`p`, and a $`\varphi`-semilinear map $`\varphi_1 : I \to S` whose
image generates the unit ideal of $`S`. Frames are the coefficient rings of windows and displays:
the Witt vectors of a perfect ring with the inverse of the Verschiebung, the Breuil–Kisin ring
$`W(k)[\![u]\!]` with $`\varphi_1(p a) = \varphi(a)`, and Zink's subring of the Witt vectors of a
complete local ring are frames, and a display over a frame is a module with a Frobenius-semilinear
structure modelled on $`(\varphi, \varphi_1)`.

Because the image of $`\varphi_1` generates $`S`, there is a unique _frame constant_ $`\theta \in S`
with $`\varphi(a) = \theta \cdot \varphi_1(a)` for every $`a \in I`
({forward}`TauCeti.DisplayFrame.constant`,
{forward}`TauCeti.DisplayFrame.frobenius_eq_constant_mul`): writing
$`1 = \sum_i s_i \varphi_1(a_i)`, it is $`\theta = \sum_i s_i \varphi(a_i)`. A _$`p`-frame_ is a
frame with $`\theta = p`. For $`p = 2` the Zink frame of $`\mathbb{Z}_2` has
$`\theta = 2 - [4] \ne 2`, which is why the frame constant is not fixed in the definition.

A _strict homomorphism_ of frames is a ring homomorphism carrying the ideal into the ideal and
commuting with $`\varphi` and with $`\varphi_1` ({forward}`TauCeti.DisplayFrame.Hom`). It carries
the frame constant to the frame constant ({forward}`TauCeti.DisplayFrame.Hom.map_constant`) and
induces a ring homomorphism of residue rings $`S / I \to S' / I'`
({forward}`TauCeti.DisplayFrame.Hom.residueMap`). Frames and strict homomorphisms form a category
({forward}`TauCeti.DisplayFrameCat`), with a residue-ring functor to commutative rings
({forward}`TauCeti.DisplayFrameCat.residueFunctor`). Homomorphisms multiplying the divided Frobenius
by a unit are not included.

## Main definitions

* {forward}`TauCeti.DisplayFrame` for $`p` and $`I`: the frame structures $`(\varphi, \varphi_1)` on
  a fixed ring $`S` and ideal $`I`.
* {forward}`TauCeti.DisplayFrame.constant`: the frame constant $`\theta`.
* {forward}`TauCeti.DisplayFrame.IsPFrame`: the frame constant is $`p`.
* {forward}`TauCeti.DisplayFrame.Hom`: strict homomorphisms of frames, with {name}`id` and
  {forward (full := TauCeti.DisplayFrame.Hom.comp)}`comp`.
* {forward}`TauCeti.DisplayFrame.Hom.residueMap`: the induced ring homomorphism
  $`S / I \to S' / I'`.
* {forward_lean}`TauCeti.DisplayFrameCat p`: the category of frames and strict homomorphisms.
* {forward}`TauCeti.DisplayFrameCat.residueFunctor`: the functor
  $`(S, I, \varphi, \varphi_1) \mapsto S / I`.

## Main results

* {forward}`TauCeti.DisplayFrame.ext`: two frame structures on $`(S, I)` with the same $`\varphi`
  and $`\varphi_1` are equal.
* {forward}`TauCeti.DisplayFrame.eq_of_forall_divFrobenius_smul_eq`: an element of an $`S`-module is
  determined by its multiples by the values of $`\varphi_1`.
* {forward}`TauCeti.DisplayFrame.frobenius_eq_constant_mul`,
  {forward}`TauCeti.DisplayFrame.eq_constant_iff`: the frame constant is the unique $`\theta` with
  $`\varphi(a) = \theta \cdot \varphi_1(a)` on $`I`.
* {forward}`TauCeti.DisplayFrame.Hom.map_constant`: strict homomorphisms preserve the frame
  constant.

## References

* E. Lau, _Relations between Dieudonné displays and crystalline Dieudonné theory_, Algebra Number
  Theory 8 (2014), §2A, p. 2214, and Lemma 2.5, p. 2217.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §5.1.1–5.1.2.
-/

public section

universe u v w

open CategoryTheory

namespace TauCeti

/-- A _frame_ structure on a commutative ring {lean}`S` and an ideal {lean}`I`: a ring endomorphism
$`\varphi` of {lean}`S` lifting the {lean}`p`-th power map modulo {lean}`p`, and a
$`\varphi`-semilinear map $`\varphi_1 : I \to S` (the *divided Frobenius*) whose image generates the
unit ideal, such that $`I + pS` lies in the Jacobson radical of {lean}`S` (Lau, §2A). Fixing
{lean}`S` and {lean}`I` as parameters makes a frame structure determined by $`\varphi` and
$`\varphi_1` ({forward}`TauCeti.DisplayFrame.ext`). -/
structure DisplayFrame (p : ℕ) {S : Type u} [CommRing S] (I : Ideal S) where
  /-- The Frobenius lift $`\varphi : S \to S`. -/
  frobenius : S →+* S
  /-- The divided Frobenius $`\varphi_1 : I \to S`, semilinear over $`\varphi`. -/
  divFrobenius : I →ₛₗ[frobenius] S
  /-- $`\varphi` lifts the {lean}`p`-th power map modulo {lean}`p`. -/
  isFrobeniusLift : DeltaRing.IsFrobeniusLift p frobenius
  /-- $`I + pS` lies in the Jacobson radical of {lean}`S`. -/
  sup_span_le_jacobson : I ⊔ Ideal.span {(p : S)} ≤ Ring.jacobson S
  /-- The image of $`\varphi_1` generates the unit ideal of {lean}`S`. -/
  span_range_divFrobenius : Ideal.span (Set.range divFrobenius) = ⊤

namespace DisplayFrame

variable {p : ℕ} {S : Type u} [CommRing S] {I : Ideal S} (F : DisplayFrame p I)

/-- Two frame structures on $`(S, I)` with the same Frobenius and divided Frobenius are equal. -/
@[ext]
theorem ext {G : DisplayFrame p I} (h : F.frobenius = G.frobenius)
    (h₁ : ∀ a, F.divFrobenius a = G.divFrobenius a) : F = G := by
  obtain ⟨φ, φ₁, _, _, _⟩ := F
  obtain ⟨ψ, ψ₁, _, _, _⟩ := G
  obtain rfl : φ = ψ := h
  obtain rfl : φ₁ = ψ₁ := LinearMap.ext h₁
  rfl

/-- $`\varphi_1(s \cdot a) = \varphi(s) \cdot \varphi_1(a)`. -/
theorem divFrobenius_smul (s : S) (a : I) :
    F.divFrobenius (s • a) = F.frobenius s * F.divFrobenius a :=
  F.divFrobenius.map_smulₛₗ s a

/-- The ideal of a frame lies in the Jacobson radical. -/
theorem ideal_le_jacobson (F : DisplayFrame p I) : I ≤ Ring.jacobson S :=
  le_sup_left.trans F.sup_span_le_jacobson

/-- {lean}`p` lies in the Jacobson radical of the ring of a frame. -/
theorem natCast_mem_jacobson (F : DisplayFrame p I) : (p : S) ∈ Ring.jacobson S :=
  F.sup_span_le_jacobson (Ideal.mem_sup_right (Ideal.subset_span rfl))

/-- An element of an {lean}`S`-module is determined by its multiples by the values of $`\varphi_1`,
because these values generate the unit ideal. -/
theorem eq_of_forall_divFrobenius_smul_eq {M : Type*} [AddCommMonoid M] [Module S M] {m m' : M}
    (h : ∀ a : I, F.divFrobenius a • m = F.divFrobenius a • m') : m = m' :=
  Submodule.eq_of_forall_smul_eq_of_span_eq_top F.span_range_divFrobenius
    (Set.forall_mem_range.mpr h)

/-- There is a unique $`\theta` with $`\varphi(a) = \theta \cdot \varphi_1(a)` for every $`a \in I`:
writing $`1 = \sum_i s_i \varphi_1(a_i)`, it is $`\theta = \sum_i s_i \varphi(a_i)`. -/
theorem existsUnique_constant : ∃! θ : S, ∀ a : I, F.frobenius a = θ * F.divFrobenius a :=
  F.divFrobenius.existsUnique_eq_mul_of_span_range_eq_top F.span_range_divFrobenius

/-- The _frame constant_ $`\theta \in S`, the unique element with
$`\varphi(a) = \theta \cdot \varphi_1(a)` for every $`a \in I`
({forward}`TauCeti.DisplayFrame.frobenius_eq_constant_mul`,
{forward}`TauCeti.DisplayFrame.eq_constant_iff`). -/
noncomputable def constant : S :=
  F.existsUnique_constant.exists.choose

/-- The frame constant satisfies $`\varphi(a) = \theta \cdot \varphi_1(a)` for every $`a \in I`. -/
theorem frobenius_eq_constant_mul (a : I) : F.frobenius a = F.constant * F.divFrobenius a :=
  F.existsUnique_constant.exists.choose_spec a

/-- The frame constant is the unique {lean}`θ` with $`\varphi(a) = \theta \cdot \varphi_1(a)` for
every $`a \in I`. -/
theorem eq_constant_iff {θ : S} :
    θ = F.constant ↔ ∀ a : I, F.frobenius a = θ * F.divFrobenius a :=
  ⟨fun h ↦ h ▸ F.frobenius_eq_constant_mul, fun h ↦
    F.existsUnique_constant.unique h F.frobenius_eq_constant_mul⟩

/-- A frame is a _{lean}`p`-frame_ if its frame constant is {lean}`p`. -/
def IsPFrame : Prop :=
  F.constant = p

/-- A frame is a {lean}`p`-frame iff its frame constant is {lean}`p`. -/
theorem isPFrame_iff_constant_eq : F.IsPFrame ↔ F.constant = p :=
  Iff.rfl

/-- A frame is a {lean}`p`-frame iff $`\varphi(a) = p \cdot \varphi_1(a)` for every $`a \in I`. -/
theorem isPFrame_iff : F.IsPFrame ↔ ∀ a : I, F.frobenius a = p * F.divFrobenius a := by
  rw [IsPFrame, eq_comm, eq_constant_iff]

/-- A _strict homomorphism_ of frames
$`(S, I, \varphi, \varphi_1) \to (S', I', \varphi', \varphi_1')`: a ring homomorphism
$`f : S \to S'` with $`f I \subseteq I'`, $`f \circ \varphi = \varphi' \circ f` and
$`f \circ \varphi_1 = \varphi_1' \circ f` on {lean}`I`. -/
structure Hom {S' : Type v} [CommRing S'] {I' : Ideal S'} (F : DisplayFrame p I)
    (F' : DisplayFrame p I') extends S →+* S' where
  /-- $`f` carries {lean}`I` into {lean}`I'`. -/
  map_mem' : ∀ a ∈ I, toRingHom a ∈ I'
  /-- $`f \circ \varphi = \varphi' \circ f`. -/
  map_frobenius' (s : S) : toRingHom (F.frobenius s) = F'.frobenius (toRingHom s)
  /-- $`f \circ \varphi_1 = \varphi_1' \circ f` on {lean}`I`. -/
  map_divFrobenius' (a : I) :
    F'.divFrobenius ⟨toRingHom a, map_mem' a a.property⟩ = toRingHom (F.divFrobenius a)

namespace Hom

variable {F} {S' : Type v} [CommRing S'] {I' : Ideal S'} {F' : DisplayFrame p I'}
  {S'' : Type w} [CommRing S''] {I'' : Ideal S''} {F'' : DisplayFrame p I''}

instance : FunLike (Hom F F') S S' where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _, _, _⟩ := f
    obtain ⟨⟨_, _⟩, _, _, _⟩ := g
    congr
    exact DFunLike.coe_injective h

instance : RingHomClass (Hom F F') S S' where
  map_add f := f.map_add'
  map_mul f := f.map_mul'
  map_zero f := f.map_zero'
  map_one f := f.map_one'

@[simp]
theorem coe_toRingHom (f : Hom F F') : ⇑f.toRingHom = f :=
  (rfl)

@[simp]
theorem coe_mk (f : S →+* S') (h₁ h₂ h₃) : ⇑(Hom.mk f h₁ h₂ h₃ : Hom F F') = f :=
  (rfl)

@[ext]
theorem ext {f g : Hom F F'} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext _ _ h

theorem map_mem (f : Hom F F') {a : S} (ha : a ∈ I) : f a ∈ I' :=
  f.map_mem' a ha

theorem le_comap (f : Hom F F') : I ≤ I'.comap f.toRingHom :=
  fun _ ↦ f.map_mem

@[simp]
theorem map_frobenius (f : Hom F F') (s : S) : f (F.frobenius s) = F'.frobenius (f s) :=
  f.map_frobenius' s

theorem map_divFrobenius (f : Hom F F') (a : I) :
    F'.divFrobenius ⟨f a, f.map_mem a.property⟩ = f (F.divFrobenius a) :=
  f.map_divFrobenius' a

/-- A strict homomorphism carries the frame constant to the frame constant. -/
@[simp]
theorem map_constant (f : Hom F F') : f F.constant = F'.constant :=
  ((f : S →+* S').map_eq_mul_of_span_range_eq_top F.span_range_divFrobenius
    (fun _ ↦ f.map_mem) f.map_frobenius (fun a ↦ (f.map_divFrobenius a).trans (one_mul _).symm)
    F.frobenius_eq_constant_mul F'.frobenius_eq_constant_mul).trans (one_mul _)

variable (F) in
/-- The identity strict homomorphism. -/
-- Reducible, so that `(Hom.id F).toRingHom` is `RingHom.id S` for statements about scalar
-- extension along it.
@[expose, reducible]
protected def id : Hom F F where
  toRingHom := RingHom.id S
  map_mem' _ ha := ha
  map_frobenius' _ := rfl
  map_divFrobenius' _ := rfl

variable (F) in
@[simp]
theorem id_apply (s : S) : Hom.id F s = s :=
  (rfl)

/-- The composite of two strict homomorphisms. -/
-- Reducible, so that `(g.comp f).toRingHom` is `g.toRingHom.comp f.toRingHom` for statements
-- about scalar extension along it.
@[expose, reducible]
def comp (g : Hom F' F'') (f : Hom F F') : Hom F F'' where
  toRingHom := g.toRingHom.comp f.toRingHom
  map_mem' _ ha := g.map_mem (f.map_mem ha)
  map_frobenius' s := by simp
  map_divFrobenius' a := by
    simpa [map_divFrobenius] using g.map_divFrobenius ⟨f a, f.map_mem a.property⟩

@[simp]
theorem comp_apply (g : Hom F' F'') (f : Hom F F') (s : S) : g.comp f s = g (f s) :=
  (rfl)

@[simp]
theorem comp_id (f : Hom F F') : f.comp (Hom.id F) = f :=
  (rfl)

@[simp]
theorem id_comp (f : Hom F F') : (Hom.id F').comp f = f :=
  (rfl)

theorem comp_assoc {S''' : Type*} [CommRing S'''] {I''' : Ideal S'''} {F''' : DisplayFrame p I'''}
    (h : Hom F'' F''') (g : Hom F' F'') (f : Hom F F') : (h.comp g).comp f = h.comp (g.comp f) :=
  (rfl)

/-- The ring homomorphism {lean}`S ⧸ I →+* S' ⧸ I'` induced by a strict homomorphism. -/
noncomputable def residueMap (f : Hom F F') : S ⧸ I →+* S' ⧸ I' :=
  Ideal.quotientMap I' f.toRingHom f.le_comap

@[simp]
theorem residueMap_mk (f : Hom F F') (s : S) :
    f.residueMap (Ideal.Quotient.mk I s) = Ideal.Quotient.mk I' (f s) :=
  (rfl)

variable (F) in
@[simp]
theorem residueMap_id : (Hom.id F).residueMap = RingHom.id (S ⧸ I) :=
  Ideal.Quotient.ringHom_ext rfl

@[simp]
theorem residueMap_comp (g : Hom F' F'') (f : Hom F F') :
    (g.comp f).residueMap = g.residueMap.comp f.residueMap :=
  Ideal.Quotient.ringHom_ext rfl

end Hom

end DisplayFrame

/-- The category of frames: a commutative ring $`S` with an ideal $`I` and a frame structure on
$`(S, I)`. Its morphisms are the strict homomorphisms {name}`TauCeti.DisplayFrame.Hom`. -/
structure DisplayFrameCat (p : ℕ) where
  /-- The underlying ring $`S`. -/
  carrier : Type u
  [commRing : CommRing carrier]
  /-- The ideal $`I`. -/
  ideal : Ideal carrier
  /-- The frame structure on $`(S, I)`. -/
  frame : DisplayFrame p ideal

attribute [instance] DisplayFrameCat.commRing

namespace DisplayFrameCat

variable {p : ℕ}

instance : CoeSort (DisplayFrameCat.{u} p) (Type u) :=
  ⟨carrier⟩

/-- The object of {lean}`DisplayFrameCat p` given by a frame structure on $`(S, I)`. -/
abbrev of {S : Type u} [CommRing S] {I : Ideal S} (F : DisplayFrame p I) : DisplayFrameCat.{u} p :=
  ⟨S, I, F⟩

/-- A morphism in {lean}`DisplayFrameCat p`: a strict homomorphism of the underlying frames. -/
@[ext]
structure Hom (X Y : DisplayFrameCat.{u} p) where
  /-- The underlying strict homomorphism of frames. -/
  hom : DisplayFrame.Hom X.frame Y.frame

instance : Category (DisplayFrameCat.{u} p) where
  Hom := Hom
  id X := ⟨DisplayFrame.Hom.id X.frame⟩
  comp f g := ⟨g.hom.comp f.hom⟩

@[simp]
theorem hom_id (X : DisplayFrameCat.{u} p) : (𝟙 X : X ⟶ X).hom = DisplayFrame.Hom.id X.frame :=
  (rfl)

@[simp]
theorem hom_comp {X Y Z : DisplayFrameCat.{u} p} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  (rfl)

@[ext]
theorem hom_ext {X Y : DisplayFrameCat.{u} p} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The morphism of {lean}`DisplayFrameCat p` given by a strict homomorphism of frames. -/
abbrev ofHom {S S' : Type u} [CommRing S] [CommRing S'] {I : Ideal S} {I' : Ideal S'}
    {F : DisplayFrame p I} {F' : DisplayFrame p I'} (f : DisplayFrame.Hom F F') : of F ⟶ of F' :=
  ⟨f⟩

@[simp]
theorem hom_ofHom {S S' : Type u} [CommRing S] [CommRing S'] {I : Ideal S} {I' : Ideal S'}
    {F : DisplayFrame p I} {F' : DisplayFrame p I'} (f : DisplayFrame.Hom F F') :
    (ofHom f).hom = f :=
  (rfl)

@[simp]
theorem ofHom_hom {X Y : DisplayFrameCat.{u} p} (f : X ⟶ Y) : ofHom f.hom = f :=
  (rfl)

@[simp]
theorem ofHom_id {S : Type u} [CommRing S] {I : Ideal S} (F : DisplayFrame p I) :
    ofHom (DisplayFrame.Hom.id F) = 𝟙 (of F) :=
  (rfl)

@[simp]
theorem ofHom_comp {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S''] {I : Ideal S}
    {I' : Ideal S'} {I'' : Ideal S''} {F : DisplayFrame p I} {F' : DisplayFrame p I'}
    {F'' : DisplayFrame p I''} (f : DisplayFrame.Hom F F') (g : DisplayFrame.Hom F' F'') :
    ofHom (g.comp f) = ofHom f ≫ ofHom g :=
  (rfl)

/-- The residue-ring functor $`(S, I, \varphi, \varphi_1) \mapsto S / I`. -/
@[expose, simps]
noncomputable def residueFunctor : DisplayFrameCat.{u} p ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (X ⧸ X.ideal)
  map f := CommRingCat.ofHom f.hom.residueMap
  map_id X := by
    ext : 1
    simp
  map_comp f g := by
    ext : 1
    simp

end DisplayFrameCat

end TauCeti
