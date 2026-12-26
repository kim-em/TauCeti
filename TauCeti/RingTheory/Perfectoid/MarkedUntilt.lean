/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Category
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import TauCeti.RingTheory.Perfectoid.Plus
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Pair
public import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Marked untilts

Let $`(R, R^+)` be a Huber pair. A _marked untilt_ of $`(R, R^+)` is a Huber pair $`(S, S^+)` on a
complete Hausdorff perfectoid Tate ring $`S`, together with an isomorphism of Huber pairs
$`\iota : (S^\flat, S^{\flat +}) \cong (R, R^+)` from its tilt, the _marking_. A morphism of marked
untilts $`(S, S^+, \iota) \to (S', S'^+, \iota')` is a morphism $`f : (S, S^+) \to (S', S'^+)` of
Huber pairs compatible with the markings, $`\iota' \circ f^\flat = \iota`.

The marking is part of the data. For instance, the marked untilt $`(S, S^+, \iota)` and its
Frobenius twist $`(S, S^+, \varphi \circ \iota)` have the same underlying Huber pair, but for
$`S = \mathbb{C}_p` they are not isomorphic as marked untilts, as Frobenius moves the kernel of
Fontaine's map. In exchange, marked untilts are rigid: a morphism of Huber pairs out of a perfectoid
pair is determined by its tilt ({name}`TauCeti.Huber.Pair.Hom.tilt_injective`), and the tilt of a
morphism of marked untilts is forced to be $`\iota'^{-1} \circ \iota`. So there is at most one
morphism between two marked untilts, every automorphism of a marked untilt is the identity, and
isomorphic marked untilts are uniquely isomorphic. This is what makes isomorphism classes of marked
untilts, as they occur in the points of $`\operatorname{Spd} \mathbb{Q}_p` over a perfectoid space
of characteristic $`p`, well behaved: identifying two of them identifies them in a unique way.

Two families of examples are constructed. For a perfect complete Hausdorff Tate ring $`R` of
characteristic $`p`, the pair $`(R, R^+)` is a marked untilt of itself through the identification
$`R^\flat \cong R` ({forward}`TauCeti.Perfectoid.MarkedUntilt.self`). More generally, for a
primitive element $`\xi \in W(R^+)` of degree one, the untilt
$`(W(R^+)[1/[\varpi]] / (\xi), W(R^+) / (\xi))` is a marked untilt through
{name}`TauCeti.Perfectoid.untilt.tiltEquiv`
({forward}`TauCeti.Perfectoid.MarkedUntilt.ofPrimitive`).

## Main definitions

* {forward}`TauCeti.Huber.Pair.perfectoidTilt`: the tilt of a Huber pair on a complete Hausdorff
  perfectoid Tate ring, as an object of {name}`TauCeti.HuberPairCat`.
* {forward}`TauCeti.Perfectoid.MarkedUntilt` of $`p` and $`P`: the marked untilts of a Huber
  pair $`P = (R, R^+)`.
* {forward}`TauCeti.Perfectoid.MarkedUntilt.Hom`: morphisms of marked untilts, making
  {forward}`TauCeti.Perfectoid.MarkedUntilt` of $`p` and $`P` a category.
* {forward}`TauCeti.Perfectoid.MarkedUntilt.self`: a perfect complete Hausdorff Tate pair of
  characteristic $`p`, marked by $`R^\flat \cong R`.
* {forward}`TauCeti.Perfectoid.MarkedUntilt.ofPrimitive`: the untilt along a primitive element,
  marked by {name}`TauCeti.Perfectoid.untilt.tiltEquiv`.

## Main results

* {forward}`TauCeti.Perfectoid.MarkedUntilt.ofHom_tilt_hom`: the tilt of a morphism of marked
  untilts is $`\iota'^{-1} \circ \iota`.
* {forward}`TauCeti.Perfectoid.MarkedUntilt.subsingleton_hom`: there is at most one morphism between
  two marked untilts. So {forward}`TauCeti.Perfectoid.MarkedUntilt` of $`p` and $`P` is a thin
  category, and {name}`CategoryTheory.subsingleton_iso` shows that isomorphic marked untilts are
  uniquely isomorphic; in particular every automorphism of a marked untilt is the identity.

## References

* P. Scholze and J. Weinstein, _Berkeley lectures on $`p`-adic geometry_, Lemma 6.2.8 and the text
  following it.
* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, Arizona Winter School 2017 notes,
  Definition 2.3.13.
* P. Scholze, _Étale cohomology of diamonds_, §3, the discussion after Theorem 3.13.
-/

public section

open CategoryTheory TauCeti.Huber

universe u

namespace TauCeti

namespace Huber.Pair

variable (p : ℕ) [Fact p.Prime] {S : Type u} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S]
  [Perfectoid.IsPerfectoidTateRing p S]

/-- The tilt $`(S^\flat, S^{\flat +})` of a Huber pair $`(S, S^+)` on a complete Hausdorff
perfectoid Tate ring {lean}`S`, as an object of the category of Huber pairs. It is
{name}`TauCeti.Huber.Pair.tilt`, with the uniformity of {lean}`S`, the topological nilpotence of
{lean}`p` and the Tate structure of $`S^\flat` supplied by the perfectoid hypothesis. -/
noncomputable abbrev perfectoidTilt (P : Pair S) : HuberPairCat.{u} :=
  haveI := Perfectoid.IsPerfectoidTateRing.isUniform p (R := S)
  haveI : Fact (IsTopologicallyNilpotent (p : S)) :=
    ⟨Perfectoid.IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  haveI := (RingHom.id S).isTateRing_uniformTilt (p := p) continuous_id
  HuberPairCat.of (P.tilt (p := p))

end Huber.Pair

namespace Perfectoid

variable (p : ℕ) [Fact p.Prime]

section General

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]

/-- A *marked untilt* of a Huber pair $`P = (R, R^+)`: a Huber pair $`(S, S^+)` on a complete
Hausdorff perfectoid Tate ring $`S`, together with an isomorphism of Huber pairs
$`\iota : (S^\flat, S^{\flat +}) \cong (R, R^+)`, the _marking_. The marking is part of the data. -/
structure MarkedUntilt (P : Pair R) where
  /-- The underlying ring $`S` of the untilt. -/
  carrier : Type u
  /-- The ring structure of $`S`. -/
  [commRing : CommRing carrier]
  /-- The uniformity of $`S`. -/
  [uniformSpace : UniformSpace carrier]
  /-- The uniformity of $`S` is that of its additive group. -/
  [isUniformAddGroup : IsUniformAddGroup carrier]
  /-- The ring operations of $`S` are continuous. -/
  [isTopologicalRing : IsTopologicalRing carrier]
  /-- $`S` is a Tate ring. -/
  [isTateRing : IsTateRing carrier]
  /-- $`S` is complete. -/
  [completeSpace : CompleteSpace carrier]
  /-- $`S` is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- $`S` is a perfectoid Tate ring. -/
  [isPerfectoidTateRing : IsPerfectoidTateRing p carrier]
  /-- The Huber pair $`(S, S^+)`: the ring of integral elements $`S^+`. -/
  pair : Pair carrier
  /-- The marking $`\iota : (S^\flat, S^{\flat +}) \cong (R, R^+)`. -/
  marking : pair.perfectoidTilt p ≅ HuberPairCat.of P

namespace MarkedUntilt

attribute [instance] commRing uniformSpace isUniformAddGroup isTopologicalRing isTateRing
  completeSpace t2Space isPerfectoidTateRing

variable {p} {P : Pair R}

instance : CoeSort (MarkedUntilt p P) (Type u) :=
  ⟨MarkedUntilt.carrier⟩

/-- The underlying ring of a marked untilt is uniform, being perfectoid. -/
instance (X : MarkedUntilt p P) : IsUniform X :=
  IsPerfectoidTateRing.isUniform p

/-- {lean}`p` is topologically nilpotent in the underlying ring of a marked untilt, being
perfectoid. -/
instance (X : MarkedUntilt p P) : Fact (IsTopologicallyNilpotent (p : X)) :=
  ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩

/-- The tilt of the underlying ring of a marked untilt is a Tate ring. -/
instance (X : MarkedUntilt p P) : IsTateRing (uniformTilt p X) :=
  (RingHom.id X).isTateRing_uniformTilt (p := p) continuous_id

/-- A *morphism of marked untilts* $`(S, S^+, \iota) \to (S', S'^+, \iota')`: a morphism $`f` of
Huber pairs $`(S, S^+) \to (S', S'^+)` compatible with the markings,
$`\iota' \circ f^\flat = \iota`. -/
@[ext]
structure Hom (X Y : MarkedUntilt p P) where
  /-- The underlying morphism of Huber pairs $`(S, S^+) \to (S', S'^+)`. -/
  hom : Pair.Hom X.pair Y.pair
  /-- Compatibility with the markings: $`\iota' \circ f^\flat = \iota`. -/
  ofHom_tilt_comp_marking_hom :
    HuberPairCat.ofHom (hom.tilt (p := p)) ≫ Y.marking.hom = X.marking.hom

attribute [reassoc (attr := simp)] Hom.ofHom_tilt_comp_marking_hom

instance : Category (MarkedUntilt p P) where
  Hom := Hom
  id X := ⟨Pair.Hom.id X.pair, by
    rw [Pair.Hom.tilt_id]
    exact Category.id_comp _⟩
  comp f g := ⟨g.hom.comp f.hom, by
    rw [Pair.Hom.tilt_comp, HuberPairCat.ofHom_comp, Category.assoc,
      Hom.ofHom_tilt_comp_marking_hom, Hom.ofHom_tilt_comp_marking_hom]⟩

variable {X Y Z : MarkedUntilt p P}

/-- The underlying morphism of Huber pairs of the identity is the identity. -/
@[simp]
theorem id_hom (X : MarkedUntilt p P) : Hom.hom (𝟙 X) = Pair.Hom.id X.pair :=
  (rfl)

/-- The underlying morphism of Huber pairs of a composite is the composite. -/
@[simp]
theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) : Hom.hom (f ≫ g) = g.hom.comp f.hom :=
  (rfl)

/-- Morphisms of marked untilts are equal when their underlying morphisms of Huber pairs are. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- *The tilt of a morphism of marked untilts is forced by the markings*: it is
$`\iota'^{-1} \circ \iota`. -/
theorem ofHom_tilt_hom (f : X ⟶ Y) :
    HuberPairCat.ofHom (f.hom.tilt (p := p)) = X.marking.hom ≫ Y.marking.inv := by
  rw [← f.ofHom_tilt_comp_marking_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- *Marked untilts are rigid*: there is at most one morphism between two marked untilts. Its tilt
is determined by the markings ({name}`ofHom_tilt_hom`), and a morphism out of a perfectoid Huber
pair is determined by its tilt ({name}`TauCeti.Huber.Pair.Hom.tilt_injective`). Hence isomorphic
marked untilts are uniquely isomorphic, by {name}`CategoryTheory.subsingleton_iso`. -/
instance subsingleton_hom (X Y : MarkedUntilt p P) : Subsingleton (X ⟶ Y) where
  allEq f g := hom_ext <| Pair.Hom.tilt_injective
    (X.pair.isRingOfIntegralElements.exists_natCast_dvd_sub_pow (p := p)) <|
    HuberPairCat.ofHom_inj.mp <| (ofHom_tilt_hom f).trans (ofHom_tilt_hom g).symm

end MarkedUntilt

end General

namespace MarkedUntilt

variable {p}

/-! ### The characteristic $`p` marked untilt -/

section CharP

variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsTateRing R] [CompleteSpace R] [T2Space R] [CharP R p] [PerfectRing R p]

variable (p) in
/-- A perfect complete Hausdorff Tate pair $`(R, R^+)` of characteristic {lean}`p` is a marked
untilt of itself, perfectoid by {name}`TauCeti.Perfectoid.IsPerfectoidTateRing.of_perfectRing` and
marked by the identification $`R^\flat \cong R` of
{name}`TauCeti.Perfectoid.uniformTilt.equivOfCharP`. -/
noncomputable abbrev self (P : Pair R) : MarkedUntilt p P :=
  haveI := IsPerfectoidTateRing.of_perfectRing (p := p) (R := R)
  haveI := IsPerfectoidTateRing.isUniform p (R := R)
  haveI : Fact (IsTopologicallyNilpotent (p : R)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  haveI := (RingHom.id R).isTateRing_uniformTilt (p := p) continuous_id
  { carrier := R
    pair := P
    marking :=
      { hom := HuberPairCat.ofHom (Pair.tiltPairHomOfCharP P)
        inv := HuberPairCat.ofHom (Pair.tiltPairHomOfCharPSymm P)
        hom_inv_id := by
          rw [← HuberPairCat.ofHom_comp, Pair.tiltPairHomOfCharPSymm_comp,
            HuberPairCat.ofHom_id]
        inv_hom_id := by
          rw [← HuberPairCat.ofHom_comp, Pair.tiltPairHomOfCharP_comp_symm,
            HuberPairCat.ofHom_id] } }

/-- The marking of {lean}`self p P` is the identification $`R^\flat \cong R` of
{name}`TauCeti.Perfectoid.uniformTilt.equivOfCharP`, which is the zeroth coordinate
({name}`TauCeti.Perfectoid.uniformTilt.equivOfCharP_apply`). The instance arguments are those that
{name}`TauCeti.Huber.Pair.tiltPairHomOfCharP` needs; they are propositions, so any choice of them
agrees with the ones {name}`self` uses. -/
theorem self_marking_hom [IsUniform R] [Fact (IsTopologicallyNilpotent (p : R))]
    [IsTateRing (uniformTilt p R)] (P : Pair R) :
    (self p P).marking.hom = HuberPairCat.ofHom (Pair.tiltPairHomOfCharP P) :=
  (rfl)

end CharP

/-! ### The marked untilt along a primitive element -/

section Primitive

variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsTateRing R] [CompleteSpace R] [T2Space R] [CharP R p] [PerfectRing R p] {P : Pair R}

/-- The *untilt along a primitive element* $`\xi \in W(R^+)` of degree one, as a marked untilt of a
perfect complete Hausdorff Tate pair $`(R, R^+)` of characteristic {lean}`p`: the Huber pair
$`(W(R^+)[1/[\varpi]] / (\xi), W(R^+) / (\xi))` of {name}`TauCeti.Perfectoid.untilt.pair`, marked by
{name}`TauCeti.Perfectoid.untilt.tiltEquiv`. -/
noncomputable abbrev ofPrimitive (ξ : WittVector p P.plus) [hξ : Fact ξ.IsPrimitive] :
    MarkedUntilt p P :=
  haveI := untilt.isPerfectoidTateRing hξ.out
  { carrier := untilt p P (Ideal.span {ξ})
    pair := untilt.pair hξ.out
    marking :=
      { hom := HuberPairCat.ofHom untilt.tiltPairHom
        inv := HuberPairCat.ofHom untilt.tiltPairHomSymm
        hom_inv_id := by
          rw [← HuberPairCat.ofHom_comp, untilt.tiltPairHomSymm_comp_tiltPairHom,
            HuberPairCat.ofHom_id]
        inv_hom_id := by
          rw [← HuberPairCat.ofHom_comp, untilt.tiltPairHom_comp_tiltPairHomSymm,
            HuberPairCat.ofHom_id] } }

variable (ξ : WittVector p P.plus) [Fact ξ.IsPrimitive]

/-- The marking of {lean}`ofPrimitive ξ` is {name}`TauCeti.Perfectoid.untilt.tiltEquiv`, as the
morphism of Huber pairs {name}`TauCeti.Perfectoid.untilt.tiltPairHom`. -/
theorem ofPrimitive_marking_hom :
    (ofPrimitive ξ).marking.hom = HuberPairCat.ofHom (untilt.tiltPairHom (p := p) (ξ := ξ)) :=
  (rfl)

end Primitive

end MarkedUntilt

end Perfectoid

end TauCeti
