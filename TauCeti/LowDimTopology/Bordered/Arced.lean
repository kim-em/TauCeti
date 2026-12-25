/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Generator
import scripts.DocRoles

set_option doc.verso true

/-!
# Generators of bordered Heegaard diagrams with two boundary circles

A bordered three-manifold with two boundary components, parametrized by pointed matched circles
$`Z_L` and $`Z_R`, is represented by an arced bordered Heegaard diagram of Lipshitz, Ozsváth and
Thurston: a compact surface $`\Sigma` of genus $`g` with two boundary circles, carrying $`g`
disjoint $`\beta`-circles and an $`\alpha`-system made of $`\alpha`-arcs with their ends on the left
boundary circle (the left arcs, whose ends form $`Z_L`), $`\alpha`-arcs with their ends on the right
boundary circle (the right arcs, whose ends form $`Z_R`), and $`\alpha`-circles in the interior. A
generator is a set of $`g` intersection points with exactly one point on each $`\beta`-circle,
exactly one on each $`\alpha`-circle, and at most one on each $`\alpha`-arc. So the intersection
data of such a diagram are those of {name}`TauCeti.BorderedHeegaardIntersectionSystem` with arcs
$`\operatorname{ArcL} \oplus \operatorname{ArcR}`, and its generators are the generators of these
data. The occupancy $`o(x)` of a generator splits into a left occupancy $`o_L(x)` and a right
occupancy $`o_R(x)`, and counting points gives $`\#o_L(x) + \#o_R(x) = g - c` for $`c` the number of
$`\alpha`-circles
({forward}`TauCeti.BorderedHeegaardIntersectionSystem.card_occupiedLeft_add_card_occupiedRight_add_card`).

*Idempotents.* The type $`DA` bimodule $`\operatorname{CFDA}(H)` of such a diagram is a type $`D`
structure over $`A(-Z_L)` and a type $`A` module over $`A(Z_R)`. As for diagrams with one boundary
circle ({name}`TauCeti.BorderedHeegaardIntersectionSystem.typeAIdem`,
{name}`TauCeti.BorderedHeegaardIntersectionSystem.typeDIdem`), a generator $`x` has the left
idempotent $`I(o_L(x)^c)` of the unoccupied left arcs and the right idempotent $`I(o_R(x))` of the
occupied right arcs. Unlike for one boundary circle, the numbers of strands of these idempotents
vary with the generator. If the diagram has $`2k_L` left arcs and $`g - k_L - k_R`
$`\alpha`-circles, they are tied only by $`\#o_L(x)^c + k_R = \#o_R(x) + k_L`
({forward}`TauCeti.BorderedHeegaardIntersectionSystem.card_compl_occupiedLeft_add`): the bimodule is
spread over several pairs of summands $`A(-Z_L, i) \times A(Z_R, i + k_R - k_L)` of the two
algebras.

*Gluing.* Gluing a diagram $`H_1` with boundary circles $`Z_L` and $`Z` to a diagram $`H_2` with
boundary circles $`-Z` and $`Z_R`, along $`Z` and $`-Z`, joins each right arc of $`H_1` to the left
arc of $`H_2` with the same ends into an $`\alpha`-circle, and gives a diagram $`H_1 \cup H_2` of
genus $`g_1 + g_2` with boundary circles $`Z_L` and $`Z_R`
({forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlong`). Its generators are exactly the
pairs $`(x_1, x_2)` of generators with $`o_R(x_1) = o_L(x_2)^c`
({forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquiv`), that is, with
nonzero product $`I(o_R(x_1)) I(o_L(x_2)^c)` of the right idempotent of $`x_1` and the left
idempotent of $`x_2`
({forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquivIdem`). These pairs are
the generators $`x_1 \otimes x_2` of the box tensor product
$`\operatorname{CFDA}(H_1) \boxtimes \operatorname{CFDA}(H_2)` over the idempotents, and the
generator of $`H_1 \cup H_2` given by $`(x_1, x_2)` has the left idempotent of $`x_1` and the right
idempotent of $`x_2`, as $`x_1 \otimes x_2` does. This is the identification of generators in the
gluing theorem
$`\operatorname{CFDA}(H_1 \cup H_2) \simeq \operatorname{CFDA}(H_1) \boxtimes \operatorname{CFDA}(H_2)`.
With $`\operatorname{ArcL}` or $`\operatorname{ArcR}` empty, the same statements describe gluing a
diagram with one boundary circle to one with two. Gluing along every boundary circle at once, into a
closed diagram, is {name}`TauCeti.BorderedHeegaardIntersectionSystem.glue`.

As in {module}`TauCeti.LowDimTopology.Bordered.Generator`, a diagram is recorded only by its
intersection data, and the arcs are labelled by the pairs of the matched circles through maps from
their points to the arcs. The agreement of these data with actual arced diagrams, and of the
generators with intersection points of tori in the symmetric product, is geometric and is not
formalized here.

## Main definitions

* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.occupiedLeft`,
  {forward}`TauCeti.BorderedHeegaardIntersectionSystem.occupiedRight`: the left and right
  occupancies.
* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.leftTypeDIdem`,
  {forward}`TauCeti.BorderedHeegaardIntersectionSystem.rightTypeAIdem`: the idempotents
  $`I(o_L(x)^c)` and $`I(o_R(x))`.
* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlong`: the intersection data of
  $`H_1 \cup H_2`.
* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongLeft`,
  {forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongRight`: the generators of $`H_1` and
  $`H_2` cut out of a generator of $`H_1 \cup H_2`, and
  {forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGenerator` the generator of
  $`H_1 \cup H_2` made of a pair of generators.

## Main results

* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.card_occupiedLeft_add_card_occupiedRight_add_card`:
  $`\#o_L(x) + \#o_R(x) + c = g`.
* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.card_compl_occupiedLeft_add`: the numbers of
  strands of the two idempotents satisfy $`\#o_L(x)^c + k_R = \#o_R(x) + k_L`.
* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquiv`: the generators of
  $`H_1 \cup H_2` are the pairs of generators with $`o_R(x_1) = o_L(x_2)^c`.
* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.occupied_glueAlong`: the occupancy of a
  generator of $`H_1 \cup H_2` is made of the left occupancy of its first piece and the right
  occupancy of its second.
* {forward}`TauCeti.BorderedHeegaardIntersectionSystem.glueAlongGeneratorEquivIdem`: the generators
  of $`H_1 \cup H_2` are the pairs with $`I(o_R(x_1)) I(o_L(x_2)^c) \ne 0`, and
  {forward}`TauCeti.BorderedHeegaardIntersectionSystem.leftTypeDIdem_glueAlong`,
  {forward}`TauCeti.BorderedHeegaardIntersectionSystem.rightTypeAIdem_glueAlong` give their
  idempotents.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bimodules in bordered Heegaard Floer homology_, Geom.
  Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598): arced bordered
  Heegaard diagrams with two boundary components and their generators, the bimodule
  $`\operatorname{CFDA}` and the idempotents of its generators, and the pairing theorem for
  bimodules (the generators of a glued diagram).
-/

public section

open Finset

namespace TauCeti

namespace BorderedHeegaardIntersectionSystem

/-! ### The left and right occupancies -/

section Occupancy

variable {g : ℕ} {ArcL ArcR AlphaCircle Point : Type*}
  (H : BorderedHeegaardIntersectionSystem g (ArcL ⊕ ArcR) AlphaCircle Point)

/-- The left occupancy $`o_L(x)` of a generator of a diagram with two boundary circles: the set of
left $`\alpha`-arcs containing one of its points. -/
def occupiedLeft (x : H.Generator) : Finset ArcL :=
  (H.occupied x).toLeft

/-- The right occupancy $`o_R(x)` of a generator of a diagram with two boundary circles: the set of
right $`\alpha`-arcs containing one of its points. -/
def occupiedRight (x : H.Generator) : Finset ArcR :=
  (H.occupied x).toRight

variable {H} in
@[simp]
theorem mem_occupiedLeft {x : H.Generator} {a : ArcL} :
    a ∈ H.occupiedLeft x ↔ ∃ j, H.alpha (x.point j) = .inl (.inl a) := by
  simp [occupiedLeft]

variable {H} in
@[simp]
theorem mem_occupiedRight {x : H.Generator} {a : ArcR} :
    a ∈ H.occupiedRight x ↔ ∃ j, H.alpha (x.point j) = .inl (.inr a) := by
  simp [occupiedRight]

/-- The occupancy of a generator is made of its left and right occupancies. -/
theorem occupiedLeft_disjSum_occupiedRight (x : H.Generator) :
    (H.occupiedLeft x).disjSum (H.occupiedRight x) = H.occupied x :=
  toLeft_disjSum_toRight

/-- *The occupancies of a generator* of a diagram of genus {lean}`g` with two boundary circles have
$`g - c` elements together, for $`c` the number of $`\alpha`-circles: the {lean}`g` points of a
generator lie on distinct $`\alpha`-curves, one on each $`\alpha`-circle and the others on the
occupied arcs. -/
theorem card_occupiedLeft_add_card_occupiedRight_add_card [Fintype AlphaCircle]
    (x : H.Generator) :
    #(H.occupiedLeft x) + #(H.occupiedRight x) + Fintype.card AlphaCircle = g := by
  rw [occupiedLeft, occupiedRight, card_toLeft_add_card_toRight, H.card_occupied_add_card x]

/-- In a diagram of genus {lean}`g` with $`2k_L` left arcs and $`g - k_L - k_R` $`\alpha`-circles,
the numbers of unoccupied left arcs and of occupied right arcs of a generator satisfy
$`\#o_L(x)^c + k_R = \#o_R(x) + k_L`. -/
theorem card_compl_occupiedLeft_add [Fintype ArcL] [DecidableEq ArcL] [Fintype AlphaCircle]
    {kL kR : ℕ} (hk : Fintype.card AlphaCircle + kL + kR = g)
    (hArcL : Fintype.card ArcL = 2 * kL) (x : H.Generator) :
    #(H.occupiedLeft x)ᶜ + kR = #(H.occupiedRight x) + kL := by
  have hx := H.card_occupiedLeft_add_card_occupiedRight_add_card x
  have hle := card_le_univ (H.occupiedLeft x)
  rw [card_compl]
  omega

end Occupancy

/-! ### The idempotents of a generator -/

section Idempotents

variable {g : ℕ} {ArcL ArcR AlphaCircle Point : Type*}
  (H : BorderedHeegaardIntersectionSystem g (ArcL ⊕ ArcR) AlphaCircle Point)
  (R : Type*) [CommSemiring R] {αL αR : Type*} [LinearOrder αL] [Fintype αL] [LinearOrder αR]
  [Fintype αR] (ML : αL → ArcL) (MR : αR → ArcR)

/-- The left idempotent $`I(o_L(x)^c)` of a generator of a diagram with two boundary circles: the
idempotent of the matched subalgebra for the matching {lean}`ML` of the points of the left boundary
by the left arcs, at the unoccupied left arcs. It is the idempotent of {lean}`x` in the type $`D`
structure of $`\operatorname{CFDA}(H)` over $`A(-Z_L)`, whose matching reads the points of $`Z_L` in
the reversed order. -/
noncomputable def leftTypeDIdem [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    StrandsAlgebra R αL :=
  StrandsAlgebra.matchedIdem R ML (H.occupiedLeft x)ᶜ

/-- The right idempotent $`I(o_R(x))` of a generator of a diagram with two boundary circles: the
idempotent of the matched subalgebra for the matching {lean}`MR` of the points of the right boundary
by the right arcs, at the occupied right arcs. It is the idempotent of {lean}`x` in the type $`A`
module of $`\operatorname{CFDA}(H)` over $`A(Z_R)`. -/
noncomputable def rightTypeAIdem [DecidableEq ArcR] (x : H.Generator) : StrandsAlgebra R αR :=
  StrandsAlgebra.matchedIdem R MR (H.occupiedRight x)

theorem leftTypeDIdem_def [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    H.leftTypeDIdem R ML x = StrandsAlgebra.matchedIdem R ML (H.occupiedLeft x)ᶜ :=
  (rfl)

theorem rightTypeAIdem_def [DecidableEq ArcR] (x : H.Generator) :
    H.rightTypeAIdem R MR x = StrandsAlgebra.matchedIdem R MR (H.occupiedRight x) :=
  (rfl)

theorem isIdempotentElem_leftTypeDIdem [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    IsIdempotentElem (H.leftTypeDIdem R ML x) :=
  StrandsAlgebra.isIdempotentElem_matchedIdem ML _

theorem isIdempotentElem_rightTypeAIdem [DecidableEq ArcR] (x : H.Generator) :
    IsIdempotentElem (H.rightTypeAIdem R MR x) :=
  StrandsAlgebra.isIdempotentElem_matchedIdem MR _

/-- The left idempotent of a generator has one strand for each unoccupied left arc. -/
theorem leftTypeDIdem_mem_matchedSummand [Fintype ArcL] [DecidableEq ArcL] (x : H.Generator) :
    H.leftTypeDIdem R ML x ∈ StrandsAlgebra.matchedSummand R ML #(H.occupiedLeft x)ᶜ :=
  StrandsAlgebra.matchedIdem_mem_matchedSummand ML _

/-- The right idempotent of a generator has one strand for each occupied right arc. -/
theorem rightTypeAIdem_mem_matchedSummand [DecidableEq ArcR] (x : H.Generator) :
    H.rightTypeAIdem R MR x ∈ StrandsAlgebra.matchedSummand R MR #(H.occupiedRight x) :=
  StrandsAlgebra.matchedIdem_mem_matchedSummand MR _

end Idempotents

/-! ### Gluing two diagrams along a boundary circle -/

section GlueAlong

variable {g₁ g₂ : ℕ} {ArcL Arc ArcR AlphaCircle₁ AlphaCircle₂ Point₁ Point₂ : Type*}

/-- The $`\alpha`-curve of the glued diagram containing an $`\alpha`-arc or $`\alpha`-circle of the
first diagram: a left arc stays a left arc, and a right arc becomes the circle made of the two arcs
with its ends. -/
def glueAlongCurveLeft :
    (ArcL ⊕ Arc) ⊕ AlphaCircle₁ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :=
  Sum.elim (Sum.elim (.inl ∘ .inl) (.inr ∘ .inr)) (.inr ∘ .inl ∘ .inl)

/-- The $`\alpha`-curve of the glued diagram containing an $`\alpha`-arc or $`\alpha`-circle of the
second diagram: a left arc becomes the circle made of the two arcs with its ends, and a right arc
stays a right arc. -/
def glueAlongCurveRight :
    (Arc ⊕ ArcR) ⊕ AlphaCircle₂ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) :=
  Sum.elim (Sum.elim (.inr ∘ .inr) (.inl ∘ .inr)) (.inr ∘ .inl ∘ .inr)

@[simp]
theorem glueAlongCurveLeft_inl_inl (a : ArcL) :
    (glueAlongCurveLeft (.inl (.inl a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inl (.inl a) :=
  (rfl)

@[simp]
theorem glueAlongCurveLeft_inl_inr (a : Arc) :
    (glueAlongCurveLeft (.inl (.inr a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inr a) :=
  (rfl)

@[simp]
theorem glueAlongCurveLeft_inr (c : AlphaCircle₁) :
    (glueAlongCurveLeft (.inr c) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inl (.inl c)) :=
  (rfl)

@[simp]
theorem glueAlongCurveRight_inl_inl (a : Arc) :
    (glueAlongCurveRight (.inl (.inl a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inr a) :=
  (rfl)

@[simp]
theorem glueAlongCurveRight_inl_inr (a : ArcR) :
    (glueAlongCurveRight (.inl (.inr a)) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inl (.inr a) :=
  (rfl)

@[simp]
theorem glueAlongCurveRight_inr (c : AlphaCircle₂) :
    (glueAlongCurveRight (.inr c) :
      (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) = .inr (.inl (.inr c)) :=
  (rfl)

/-- The $`\alpha`-curve of the glued diagram containing an $`\alpha`-curve of the first diagram is
the left arc {lean}`a` only for the left arc {lean}`a` itself. -/
@[simp]
theorem glueAlongCurveLeft_eq_inl_inl_iff {y : (ArcL ⊕ Arc) ⊕ AlphaCircle₁} {a : ArcL} :
    (glueAlongCurveLeft y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) =
      .inl (.inl a) ↔ y = .inl (.inl a) := by
  rcases y with (b | b) | c <;> simp

/-- No $`\alpha`-curve of the first diagram becomes a right arc of the glued diagram. -/
@[simp]
theorem glueAlongCurveLeft_ne_inl_inr (y : (ArcL ⊕ Arc) ⊕ AlphaCircle₁) (a : ArcR) :
    (glueAlongCurveLeft y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) ≠
      .inl (.inr a) := by
  rcases y with (b | b) | c <;> simp

/-- The $`\alpha`-curve of the glued diagram containing an $`\alpha`-curve of the second diagram is
the right arc {lean}`a` only for the right arc {lean}`a` itself. -/
@[simp]
theorem glueAlongCurveRight_eq_inl_inr_iff {y : (Arc ⊕ ArcR) ⊕ AlphaCircle₂} {a : ArcR} :
    (glueAlongCurveRight y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) =
      .inl (.inr a) ↔ y = .inl (.inr a) := by
  rcases y with (b | b) | c <;> simp

/-- No $`\alpha`-curve of the second diagram becomes a left arc of the glued diagram. -/
@[simp]
theorem glueAlongCurveRight_ne_inl_inl (y : (Arc ⊕ ArcR) ⊕ AlphaCircle₂) (a : ArcL) :
    (glueAlongCurveRight y : (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) ≠
      .inl (.inl a) := by
  rcases y with (b | b) | c <;> simp

theorem glueAlongCurveLeft_injective :
    Function.Injective (glueAlongCurveLeft :
      (ArcL ⊕ Arc) ⊕ AlphaCircle₁ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) := by
  rintro ((a | a) | c) ((b | b) | d) h <;> simp_all

theorem glueAlongCurveRight_injective :
    Function.Injective (glueAlongCurveRight :
      (Arc ⊕ ArcR) ⊕ AlphaCircle₂ → (ArcL ⊕ ArcR) ⊕ ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc)) := by
  rintro ((a | a) | c) ((b | b) | d) h <;> simp_all

variable (H₁ : BorderedHeegaardIntersectionSystem g₁ (ArcL ⊕ Arc) AlphaCircle₁ Point₁)
  (H₂ : BorderedHeegaardIntersectionSystem g₂ (Arc ⊕ ArcR) AlphaCircle₂ Point₂)

/-- The intersection data of the diagram $`H_1 \cup H_2` obtained by gluing a diagram {lean}`H₁`
with left arcs {lean}`ArcL` and right arcs {lean}`Arc` to a diagram {lean}`H₂` with left arcs
{lean}`Arc` and right arcs {lean}`ArcR` along their common boundary circle: its intersection points
are those of {lean}`H₁` and of {lean}`H₂`, its $`\beta`-circles are those of {lean}`H₁` followed by
those of {lean}`H₂`, its left arcs are those of {lean}`H₁`, its right arcs those of {lean}`H₂`, and
its $`\alpha`-circles are those of {lean}`H₁`, those of {lean}`H₂`, and one circle for each arc of
{lean}`Arc`, made of the right arc of {lean}`H₁` and the left arc of {lean}`H₂` with the same ends.
-/
def glueAlong :
    BorderedHeegaardIntersectionSystem (g₁ + g₂) (ArcL ⊕ ArcR)
      ((AlphaCircle₁ ⊕ AlphaCircle₂) ⊕ Arc) (Point₁ ⊕ Point₂) where
  alpha := Sum.elim (glueAlongCurveLeft ∘ H₁.alpha) (glueAlongCurveRight ∘ H₂.alpha)
  beta := glueBeta H₁ H₂

@[simp]
theorem glueAlong_alpha_inl (p : Point₁) :
    (glueAlong H₁ H₂).alpha (.inl p) = glueAlongCurveLeft (H₁.alpha p) :=
  (rfl)

@[simp]
theorem glueAlong_alpha_inr (p : Point₂) :
    (glueAlong H₁ H₂).alpha (.inr p) = glueAlongCurveRight (H₂.alpha p) :=
  (rfl)

@[simp]
theorem glueAlong_beta_apply (q : Point₁ ⊕ Point₂) :
    (glueAlong H₁ H₂).beta q = glueBeta H₁ H₂ q :=
  (rfl)

variable {H₁ H₂}

/-- The $`\alpha`-curves of the points of a pair of generators, read through the two diagrams. -/
private theorem glueAlong_alpha_comp_gluePoint (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    (glueAlong H₁ H₂).alpha ∘ gluePoint x₁ x₂ =
      Sum.elim (glueAlongCurveLeft ∘ H₁.alpha ∘ x₁.point)
        (glueAlongCurveRight ∘ H₂.alpha ∘ x₂.point) ∘ finSumFinEquiv.symm := by
  ext j
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j <;> simp

/-- The points of a pair of generators lie on distinct $`\alpha`-curves of the glued diagram exactly
when the right occupancy of the first generator and the left occupancy of the second are disjoint:
the $`\alpha`-circles and the outer arcs of the two diagrams stay apart, and an $`\alpha`-circle
made of two glued arcs meets both points only if both generators occupy its arcs. -/
theorem glueAlong_alpha_comp_gluePoint_injective_iff (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    Function.Injective ((glueAlong H₁ H₂).alpha ∘ gluePoint x₁ x₂) ↔
      Disjoint (H₁.occupiedRight x₁) (H₂.occupiedLeft x₂) := by
  rw [glueAlong_alpha_comp_gluePoint, Equiv.injective_comp, Sum.elim_injective, disjoint_left]
  refine ⟨?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨-, -, h⟩ a ha₁ ha₂
    obtain ⟨i, hi⟩ := mem_occupiedRight.1 ha₁
    obtain ⟨j, hj⟩ := mem_occupiedLeft.1 ha₂
    exact h i j (by simp [hi, hj])
  · exact glueAlongCurveLeft_injective.comp x₁.alpha_comp_point_injective
  · exact glueAlongCurveRight_injective.comp x₂.alpha_comp_point_injective
  · intro i j hij
    rcases hi : H₁.alpha (x₁.point i) with (a | a) | c <;>
      rcases hj : H₂.alpha (x₂.point j) with (b | b) | d <;>
      simp only [Function.comp_apply, hi, hj, glueAlongCurveLeft_inl_inl,
        glueAlongCurveLeft_inl_inr, glueAlongCurveLeft_inr, glueAlongCurveRight_inl_inl,
        glueAlongCurveRight_inl_inr, glueAlongCurveRight_inr, reduceCtorEq, Sum.inr.injEq,
        Sum.inl.injEq] at hij
    subst hij
    exact h (mem_occupiedRight.2 ⟨i, hi⟩) (mem_occupiedLeft.2 ⟨j, hj⟩)

/-- The points of a pair of generators meet every $`\alpha`-circle of the glued diagram exactly when
every glued arc is occupied by one of the two generators: each generator already meets every
$`\alpha`-circle of its own diagram. -/
theorem forall_exists_glueAlong_alpha_gluePoint_eq_inr_iff [Fintype Arc] [DecidableEq Arc]
    (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    (∀ c, ∃ j, (glueAlong H₁ H₂).alpha (gluePoint x₁ x₂ j) = .inr c) ↔
      H₁.occupiedRight x₁ ∪ H₂.occupiedLeft x₂ = univ := by
  rw [eq_univ_iff_forall]
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (.inr a)
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · rcases hi : H₁.alpha (x₁.point j) with (b | b) | c
      · simp [hi] at hj
      · obtain rfl : b = a := by simpa [hi] using hj
        exact mem_union.2 (.inl (mem_occupiedRight.2 ⟨j, hi⟩))
      · simp [hi] at hj
    · rcases hi : H₂.alpha (x₂.point j) with (b | b) | c
      · obtain rfl : b = a := by simpa [hi] using hj
        exact mem_union.2 (.inr (mem_occupiedLeft.2 ⟨j, hi⟩))
      · simp [hi] at hj
      · simp [hi] at hj
  · rintro ((c | c) | a)
    · obtain ⟨j, hj⟩ := x₁.exists_alpha_point_eq_inr c
      exact ⟨Fin.castAdd g₂ j, by simp [hj]⟩
    · obtain ⟨j, hj⟩ := x₂.exists_alpha_point_eq_inr c
      exact ⟨Fin.natAdd g₁ j, by simp [hj]⟩
    · rcases mem_union.1 (h a) with ha | ha
      · obtain ⟨j, hj⟩ := mem_occupiedRight.1 ha
        exact ⟨Fin.castAdd g₂ j, by simp [hj]⟩
      · obtain ⟨j, hj⟩ := mem_occupiedLeft.1 ha
        exact ⟨Fin.natAdd g₁ j, by simp [hj]⟩

/-! ### The generators of the glued diagram -/

/-- The generator of the glued diagram made of a pair of generators whose right and left
occupancies along the glued boundary circle are complementary. -/
def glueAlongGenerator [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator) (x₂ : H₂.Generator)
    (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) : (glueAlong H₁ H₂).Generator where
  point := gluePoint x₁ x₂
  beta_point := glueBeta_gluePoint x₁ x₂
  alpha_comp_point_injective :=
    (glueAlong_alpha_comp_gluePoint_injective_iff x₁ x₂).2 (by simp [h, disjoint_compl_left])
  exists_alpha_point_eq_inr :=
    (forall_exists_glueAlong_alpha_gluePoint_eq_inr_iff x₁ x₂).2 (by simp [h])

@[simp]
theorem glueAlongGenerator_point [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator)
    (x₂ : H₂.Generator) (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) :
    (glueAlongGenerator x₁ x₂ h).point = gluePoint x₁ x₂ :=
  (rfl)

/-- The points of a generator of the glued diagram, one on each $`\beta`-circle. -/
theorem glueBeta_point (x : (glueAlong H₁ H₂).Generator) (j : Fin (g₁ + g₂)) :
    glueBeta H₁ H₂ (x.point j) = j :=
  x.beta_point j

/-- The generator of the first diagram cut out of a generator of the glued diagram: its points on
the $`\beta`-circles of the first diagram. -/
noncomputable def glueAlongLeft (x : (glueAlong H₁ H₂).Generator) : H₁.Generator where
  point := glueLeftPoint x.point (glueBeta_point x)
  beta_point := beta_glueLeftPoint x.point (glueBeta_point x)
  alpha_comp_point_injective :=
    alpha_comp_glueLeftPoint_injective (φ := glueAlongCurveLeft) (glueAlong_alpha_inl H₁ H₂) _ _
      x.alpha_comp_point_injective
  exists_alpha_point_eq_inr _ :=
    exists_alpha_glueLeftPoint_eq_inr (φ := glueAlongCurveLeft) (glueAlong_alpha_inl H₁ H₂)
      glueAlongCurveLeft_injective _ _
      (fun p ↦ by rcases hp : H₂.alpha p with (b | b) | d <;> simp [hp])
      (x.exists_alpha_point_eq_inr _)

/-- The generator of the second diagram cut out of a generator of the glued diagram: its points on
the $`\beta`-circles of the second diagram. -/
noncomputable def glueAlongRight (x : (glueAlong H₁ H₂).Generator) : H₂.Generator where
  point := glueRightPoint x.point (glueBeta_point x)
  beta_point := beta_glueRightPoint x.point (glueBeta_point x)
  alpha_comp_point_injective :=
    alpha_comp_glueRightPoint_injective (φ := glueAlongCurveRight) (glueAlong_alpha_inr H₁ H₂) _ _
      x.alpha_comp_point_injective
  exists_alpha_point_eq_inr _ :=
    exists_alpha_glueRightPoint_eq_inr (φ := glueAlongCurveRight) (glueAlong_alpha_inr H₁ H₂)
      glueAlongCurveRight_injective _ _
      (fun p ↦ by rcases hp : H₁.alpha p with (b | b) | d <;> simp [hp])
      (x.exists_alpha_point_eq_inr _)

@[simp]
theorem glueAlongLeft_point (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongLeft x).point = glueLeftPoint x.point (glueBeta_point x) :=
  (rfl)

@[simp]
theorem glueAlongRight_point (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongRight x).point = glueRightPoint x.point (glueBeta_point x) :=
  (rfl)

/-- A generator of the glued diagram consists of the points of the two generators cut out of it. -/
theorem gluePoint_glueAlongLeft_glueAlongRight (x : (glueAlong H₁ H₂).Generator) :
    gluePoint (glueAlongLeft x) (glueAlongRight x) = x.point := by
  ext j
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp

/-- The occupancy of a generator of the glued diagram: its left arcs are those occupied by the
generator of the first diagram cut out of it, and its right arcs those occupied by the generator
of the second diagram. -/
theorem occupied_glueAlong (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).occupied x =
      (H₁.occupiedLeft (glueAlongLeft x)).disjSum (H₂.occupiedRight (glueAlongRight x)) := by
  ext a
  rw [mem_occupied, ← gluePoint_glueAlongLeft_glueAlongRight,
    finSumFinEquiv.symm.exists_congr_left, Sum.exists]
  rcases a with a | a <;> simp [-inl_glueLeftPoint, -inr_glueRightPoint]

@[simp]
theorem occupiedLeft_glueAlong (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).occupiedLeft x = H₁.occupiedLeft (glueAlongLeft x) := by
  rw [occupiedLeft, occupied_glueAlong, toLeft_disjSum]

@[simp]
theorem occupiedRight_glueAlong (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).occupiedRight x = H₂.occupiedRight (glueAlongRight x) := by
  rw [occupiedRight, occupied_glueAlong, toRight_disjSum]

/-- The right occupancy of the first generator cut out of a generator of the glued diagram is the
complement of the left occupancy of the second: each $`\alpha`-circle made of two glued arcs
contains exactly one point of the generator. -/
theorem occupiedRight_glueAlongLeft [Fintype Arc] [DecidableEq Arc]
    (x : (glueAlong H₁ H₂).Generator) :
    H₁.occupiedRight (glueAlongLeft x) = (H₂.occupiedLeft (glueAlongRight x))ᶜ := by
  have hinj := (glueAlong_alpha_comp_gluePoint_injective_iff (glueAlongLeft x)
    (glueAlongRight x)).1 (by
      rw [gluePoint_glueAlongLeft_glueAlongRight]
      exact x.alpha_comp_point_injective)
  have hsurj := (forall_exists_glueAlong_alpha_gluePoint_eq_inr_iff (glueAlongLeft x)
    (glueAlongRight x)).1 (by
      rw [gluePoint_glueAlongLeft_glueAlongRight]
      exact x.exists_alpha_point_eq_inr)
  rw [eq_compl_iff_isCompl, isCompl_iff, codisjoint_iff]
  exact ⟨hinj, by simpa using hsurj⟩

@[simp]
theorem glueAlongLeft_glueAlongGenerator [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator)
    (x₂ : H₂.Generator) (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) :
    glueAlongLeft (glueAlongGenerator x₁ x₂ h) = x₁ := by
  ext j
  apply Sum.inl_injective (β := Point₂)
  simp

@[simp]
theorem glueAlongRight_glueAlongGenerator [Fintype Arc] [DecidableEq Arc] (x₁ : H₁.Generator)
    (x₂ : H₂.Generator) (h : H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ) :
    glueAlongRight (glueAlongGenerator x₁ x₂ h) = x₂ := by
  ext j
  apply Sum.inr_injective (α := Point₁)
  simp

variable [Fintype Arc] [DecidableEq Arc]

/-- *The generators of a diagram glued along a boundary circle.* The generators of $`H_1 \cup H_2`
are the pairs of generators of {lean}`H₁` and of {lean}`H₂` whose occupancies along the glued
boundary circle are complementary: a generator of $`H_1 \cup H_2` has one point on each
$`\alpha`-circle made of two arcs, lying on one of the two arcs. -/
noncomputable def glueAlongGeneratorEquiv :
    (glueAlong H₁ H₂).Generator ≃
      {x : H₁.Generator × H₂.Generator // H₁.occupiedRight x.1 = (H₂.occupiedLeft x.2)ᶜ} where
  toFun x := ⟨(glueAlongLeft x, glueAlongRight x), occupiedRight_glueAlongLeft x⟩
  invFun x := glueAlongGenerator x.val.1 x.val.2 x.property
  left_inv x := Generator.ext (gluePoint_glueAlongLeft_glueAlongRight x)
  right_inv _ := Subtype.ext (Prod.ext (glueAlongLeft_glueAlongGenerator _ _ _)
    (glueAlongRight_glueAlongGenerator _ _ _))

@[simp]
theorem coe_glueAlongGeneratorEquiv (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongGeneratorEquiv x : H₁.Generator × H₂.Generator) =
      (glueAlongLeft x, glueAlongRight x) :=
  (rfl)

@[simp]
theorem glueAlongGeneratorEquiv_symm_apply
    (x : {x : H₁.Generator × H₂.Generator // H₁.occupiedRight x.1 = (H₂.occupiedLeft x.2)ᶜ}) :
    glueAlongGeneratorEquiv.symm x = glueAlongGenerator x.val.1 x.val.2 x.property :=
  (rfl)

/-! ### The idempotents of the generators of the glued diagram -/

section Idempotents

variable (R : Type*) [CommSemiring R] {αL α αR : Type*} [LinearOrder αL] [Fintype αL]
  [LinearOrder α] [Fintype α] [LinearOrder αR] [Fintype αR] (ML : αL → ArcL) (M : α → Arc)
  (MR : αR → ArcR)

omit [Fintype Arc] [DecidableEq Arc] in
/-- The left idempotent of a generator of the glued diagram is that of the generator of the first
diagram cut out of it. -/
@[simp]
theorem leftTypeDIdem_glueAlong [Fintype ArcL] [DecidableEq ArcL]
    (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).leftTypeDIdem R ML x = H₁.leftTypeDIdem R ML (glueAlongLeft x) := by
  rw [leftTypeDIdem_def, leftTypeDIdem_def, occupiedLeft_glueAlong]

omit [Fintype Arc] [DecidableEq Arc] in
/-- The right idempotent of a generator of the glued diagram is that of the generator of the
second diagram cut out of it. -/
@[simp]
theorem rightTypeAIdem_glueAlong [DecidableEq ArcR] (x : (glueAlong H₁ H₂).Generator) :
    (glueAlong H₁ H₂).rightTypeAIdem R MR x = H₂.rightTypeAIdem R MR (glueAlongRight x) := by
  rw [rightTypeAIdem_def, rightTypeAIdem_def, occupiedRight_glueAlong]

/-- The product $`I(o_R(x_1)) I(o_L(x_2)^c)` of the right idempotent of a generator of the first
diagram and the left idempotent of a generator of the second, for the matching {lean}`M` of the
points of the glued boundary circle by the glued arcs, is $`I(o_R(x_1))` when
$`o_R(x_1) = o_L(x_2)^c`, and zero otherwise. -/
theorem rightTypeAIdem_mul_leftTypeDIdem (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    H₁.rightTypeAIdem R M x₁ * H₂.leftTypeDIdem R M x₂ =
      if H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ then H₁.rightTypeAIdem R M x₁ else 0 :=
  StrandsAlgebra.matchedIdem_mul_matchedIdem M _ _

/-- When every glued arc has an end and the coefficients are nontrivial,
$`I(o_R(x_1)) I(o_L(x_2)^c)` is nonzero exactly when $`o_R(x_1)` and $`o_L(x_2)` are complementary.
These are the pairs giving generators $`x_1 \otimes x_2` of the box tensor product of the type $`DA`
bimodules of the two diagrams over the idempotents. -/
theorem rightTypeAIdem_mul_leftTypeDIdem_ne_zero_iff [Nontrivial R] {M : α → Arc}
    (hM : Function.Surjective M) (x₁ : H₁.Generator) (x₂ : H₂.Generator) :
    H₁.rightTypeAIdem R M x₁ * H₂.leftTypeDIdem R M x₂ ≠ 0 ↔
      H₁.occupiedRight x₁ = (H₂.occupiedLeft x₂)ᶜ :=
  StrandsAlgebra.matchedIdem_mul_matchedIdem_ne_zero_iff (by simp [hM.range_eq])

/-- *The generators of a glued diagram are those of the box tensor product.* When every glued arc
has an end and the coefficients are nontrivial, the generators of $`H_1 \cup H_2` are the pairs of
generators $`x_1` of {lean}`H₁` and $`x_2` of {lean}`H₂` with $`I(o_R(x_1)) I(o_L(x_2)^c) \ne 0`,
which index the generators $`x_1 \otimes x_2` of the box tensor product of the type $`DA` bimodules
of {lean}`H₁` and {lean}`H₂` over the idempotents. -/
noncomputable def glueAlongGeneratorEquivIdem [Nontrivial R] {M : α → Arc}
    (hM : Function.Surjective M) :
    (glueAlong H₁ H₂).Generator ≃
      {x : H₁.Generator × H₂.Generator //
        H₁.rightTypeAIdem R M x.1 * H₂.leftTypeDIdem R M x.2 ≠ 0} :=
  glueAlongGeneratorEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ (rightTypeAIdem_mul_leftTypeDIdem_ne_zero_iff R hM _ _).symm)

@[simp]
theorem coe_glueAlongGeneratorEquivIdem [Nontrivial R] {M : α → Arc}
    (hM : Function.Surjective M) (x : (glueAlong H₁ H₂).Generator) :
    (glueAlongGeneratorEquivIdem R hM x : H₁.Generator × H₂.Generator) =
      (glueAlongLeft x, glueAlongRight x) :=
  (rfl)

@[simp]
theorem glueAlongGeneratorEquivIdem_symm_apply [Nontrivial R] {M : α → Arc}
    (hM : Function.Surjective M)
    (x : {x : H₁.Generator × H₂.Generator //
      H₁.rightTypeAIdem R M x.1 * H₂.leftTypeDIdem R M x.2 ≠ 0}) :
    (glueAlongGeneratorEquivIdem R hM).symm x =
      glueAlongGenerator x.val.1 x.val.2
        ((rightTypeAIdem_mul_leftTypeDIdem_ne_zero_iff R hM _ _).1 x.property) :=
  (rfl)

end Idempotents

end GlueAlong

end BorderedHeegaardIntersectionSystem

/-! ### Two generators over different summands

In the genus-two intersection data {forward}`TauCeti.twoSided`, with two left arcs, two right arcs
and no $`\alpha`-circle, the $`\beta`-circle $`0` meets the left arc $`0` in one point, and the
$`\beta`-circle $`1` meets the left arc $`1` and the right arc $`0` in one point each. The generator
through the left arc $`1` occupies both left arcs and no right arc, and the generator through the
right arc $`0` occupies one left arc and one right arc. So, by
{forward (full := TauCeti.BorderedHeegaardIntersectionSystem.leftTypeDIdem_mem_matchedSummand)}`leftTypeDIdem_mem_matchedSummand`
and
{forward (full := TauCeti.BorderedHeegaardIntersectionSystem.rightTypeAIdem_mem_matchedSummand)}`rightTypeAIdem_mem_matchedSummand`,
the left idempotents of the two generators have $`0` and $`1` strands, and so do their right
idempotents: the bimodule of such a diagram is spread over two pairs of summands.
-/

section Examples

open BorderedHeegaardIntersectionSystem

/-- Genus-two intersection data with two left arcs, two right arcs and no $`\alpha`-circle. -/
private abbrev twoSided : BorderedHeegaardIntersectionSystem 2 (Fin 2 ⊕ Fin 2) Empty (Fin 3) :=
  ⟨![.inl (.inl 0), .inl (.inl 1), .inl (.inr 0)], ![0, 1, 1]⟩

/-- The generator of {name}`twoSided` with its points on the left arcs $`0` and $`1` (for $`q = 1`),
or on the left arc $`0` and the right arc $`0` (for $`q = 2`). -/
private def twoSidedGenerator (q : Fin 3) (hq : q ≠ 0 := by decide)
    (hq' : twoSided.beta q = 1 := by decide) : twoSided.Generator where
  point := ![0, q]
  beta_point j := by
    fin_cases j
    · rfl
    · exact hq'
  alpha_comp_point_injective := by
    revert hq hq'
    fin_cases q <;> decide
  exists_alpha_point_eq_inr c := c.elim

example : twoSided.occupiedLeft (twoSidedGenerator 1) = univ ∧
    twoSided.occupiedRight (twoSidedGenerator 1) = ∅ ∧
    twoSided.occupiedLeft (twoSidedGenerator 2) = {0} ∧
    twoSided.occupiedRight (twoSidedGenerator 2) = {0} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a <;> fin_cases a <;>
    simp [twoSidedGenerator, Fin.exists_fin_two]

end Examples

end TauCeti
