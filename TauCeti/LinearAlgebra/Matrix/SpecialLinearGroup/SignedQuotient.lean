/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\{\pm I\}` subgroup and signed quotient $`\operatorname{SL}(n, R) / \{\pm I\}`

For an even-rank special linear group $`\operatorname{SL}(n, R)` over a commutative ring $`R`, the
scalar matrix $`-I` generates the central subgroup $`\{\pm I\}`, the {name}`Subgroup.zpowers` of
$`-1`. Over rings with zero divisors (such as {lean}`ZMod 8` or {lean}`ZMod 12`), the full center
$`Z(\operatorname{SL}(n, R))` can strictly contain $`\{\pm I\}`; the *signed quotient*
{forward}`TauCeti.Matrix.SignedQuotient`, that is $`\operatorname{SL}(n, R) / \{\pm I\}`,
retains the extra central roots of unity and maps surjectively onto $`\operatorname{PSL}(n, R)`
({forward (full := TauCeti.Matrix.SignedQuotient.toPSL)}`toPSL`), agreeing canonically with
$`\operatorname{PSL}(2, R)` when $`R` has no zero divisors
({forward (full := TauCeti.Matrix.SignedQuotient.equivPSL)}`equivPSL`). Its order is that of
$`\operatorname{SL}(n, R)` when $`-I = I`
({forward (full := TauCeti.Matrix.SignedQuotient.card_of_neg_one_eq_one)}`card_of_neg_one_eq_one`)
and half of it otherwise
({forward (full := TauCeti.Matrix.SignedQuotient.two_mul_card_of_neg_one_ne_one)}`two_mul_card_of_neg_one_ne_one`).
Extension of scalars along a ring homomorphism from $`R` to $`S` is functorial
({forward (full := TauCeti.Matrix.SignedQuotient.map)}`map`,
{forward (full := TauCeti.Matrix.SignedQuotient.map_id)}`map_id`,
{forward (full := TauCeti.Matrix.SignedQuotient.map_comp)}`map_comp`).
-/

public section

open scoped MatrixGroups

namespace TauCeti.Matrix.SpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Fact (Even (Fintype.card n))]

/-- The subgroup $`\{\pm I\}`, the {name}`Subgroup.zpowers` of $`-1`, lies inside the center of
$`\operatorname{SL}(n, R)`. -/
theorem zpowers_neg_one_le_center :
    Subgroup.zpowers (-1 : _root_.Matrix.SpecialLinearGroup n R) ≤
      Subgroup.center (_root_.Matrix.SpecialLinearGroup n R) :=
  Subgroup.zpowers_le.mpr <| Subgroup.mem_center_iff.mpr fun _ ↦ by rw [neg_one_mul, mul_neg_one]

end TauCeti.Matrix.SpecialLinearGroup

namespace TauCeti.Matrix

/-- *The signed special linear quotient $`\operatorname{SL}(n, R) / \{\pm I\}`* ($`Q_N` when
{forward_lean}`n = Fin 2` and {forward_lean}`R = ZMod N`), the quotient by $`\{\pm I\}` through
which $`\operatorname{PSL}_2(\mathbb{Z}) = \operatorname{SL}_2(\mathbb{Z}) / \{\pm I\}` acts at
level $`N`. -/
abbrev SignedQuotient (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]
    [Fact (Even (Fintype.card n))] : Type _ :=
  _root_.Matrix.SpecialLinearGroup n R ⧸
    (Subgroup.zpowers (-1) : Subgroup (_root_.Matrix.SpecialLinearGroup n R))

namespace SignedQuotient

open SpecialLinearGroup

/-- When $`-I = I` in $`\operatorname{SL}(n, R)`, the signed quotient
$`\operatorname{SL}(n, R) / \{\pm I\}` has the order of $`\operatorname{SL}(n, R)`. -/
theorem card_of_neg_one_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] (h : (-1 : _root_.Matrix.SpecialLinearGroup n R) = 1) :
    Nat.card (SignedQuotient n R) = Nat.card (_root_.Matrix.SpecialLinearGroup n R) := by
  conv_rhs => rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (-1)),
    Subgroup.card_zpowers_neg_one_of_neg_one_eq_one h, mul_one]

/-- When $`-I \ne I` in $`\operatorname{SL}(n, R)`, twice the order of the signed quotient
$`\operatorname{SL}(n, R) / \{\pm I\}` is the order of $`\operatorname{SL}(n, R)`. If
$`\operatorname{SL}(n, R)` is infinite, both sides are $`0`. -/
theorem two_mul_card_of_neg_one_ne_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] (h : (-1 : _root_.Matrix.SpecialLinearGroup n R) ≠ 1) :
    2 * Nat.card (SignedQuotient n R) = Nat.card (_root_.Matrix.SpecialLinearGroup n R) := by
  conv_rhs => rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (-1)),
    Subgroup.card_zpowers_neg_one_of_neg_one_ne_one h, mul_comm]

/-- The canonical quotient homomorphism
$`\operatorname{SignedQuotient}(n, R) \to \operatorname{PSL}(n, R)`, dividing out any remaining
central roots of unity beyond $`\pm I`. -/
noncomputable def toPSL (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] :
    SignedQuotient n R →* _root_.Matrix.ProjectiveSpecialLinearGroup n R :=
  QuotientGroup.map _ _ (MonoidHom.id _) zpowers_neg_one_le_center

/-- {name}`toPSL` sends the class of {lean}`g` modulo $`\{\pm I\}` to the class of {lean}`g` modulo
the full center. -/
@[simp]
theorem toPSL_mk (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] (g : _root_.Matrix.SpecialLinearGroup n R) :
    toPSL n R (QuotientGroup.mk g) = QuotientGroup.mk g :=
  QuotientGroup.map_mk _ _ _ _ g

/-- The canonical projection a group homomorphism from {lean}`SignedQuotient n R` to
$`\operatorname{PSL}(n, R)` is surjective. -/
theorem toPSL_surjective (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] : Function.Surjective (toPSL n R) :=
  QuotientGroup.map_surjective_of_surjective _ _ (MonoidHom.id _)
    (QuotientGroup.mk'_surjective _) _

/-- The kernel of {lean}`toPSL n R` is the image of the center of $`\operatorname{SL}(n, R)` under
the signed quotient projection. -/
theorem ker_toPSL (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] :
    (toPSL n R).ker =
      (Subgroup.center (_root_.Matrix.SpecialLinearGroup n R)).map
        (QuotientGroup.mk' (Subgroup.zpowers (-1))) := by
  rw [toPSL]
  exact (QuotientGroup.ker_map _ _ (MonoidHom.id _) _).trans (by rw [Subgroup.comap_id])

/-- Over a commutative ring without zero divisors, {lean}`SignedQuotient (Fin 2) R` is canonically
isomorphic to $`\operatorname{PSL}_2(R)`. -/
noncomputable def equivPSL (R : Type*) [CommRing R] [NoZeroDivisors R] :
    SignedQuotient (Fin 2) R ≃* PSL(2, R) :=
  QuotientGroup.quotientMulEquivOfEq
    _root_.Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one.symm

/-- {name}`equivPSL` maps the class of {lean}`g` modulo $`\{\pm I\}` to the class of {lean}`g` in
$`\operatorname{PSL}_2(R)`. -/
@[simp]
theorem equivPSL_mk (R : Type*) [CommRing R] [NoZeroDivisors R] (g : SL(2, R)) :
    equivPSL R (QuotientGroup.mk g) = QuotientGroup.mk g := by
  rw [equivPSL, QuotientGroup.quotientMulEquivOfEq_mk]

/-- {lean}`(equivPSL R).symm` maps the class of {lean}`g` in $`\operatorname{PSL}_2(R)` to the class
of {lean}`g` modulo $`\{\pm I\}`. -/
@[simp]
theorem equivPSL_symm_mk (R : Type*) [CommRing R] [NoZeroDivisors R] (g : SL(2, R)) :
    (equivPSL R).symm (QuotientGroup.mk g) = QuotientGroup.mk g :=
  (equivPSL R).symm_apply_eq.mpr (equivPSL_mk R g).symm

/-- Over a commutative ring without zero divisors, {lean}`toPSL (Fin 2) R` agrees with
{lean}`(equivPSL R).toMonoidHom`. -/
theorem toPSL_eq_equivPSL (R : Type*) [CommRing R] [NoZeroDivisors R] :
    toPSL (Fin 2) R = (equivPSL R).toMonoidHom :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun g ↦ by
    simp only [toPSL_mk, MulEquiv.coe_toMonoidHom, equivPSL_mk]

private theorem map_zpowers_neg_one_le {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] [Fact (Even (Fintype.card n))] (f : R →+* S) :
    (Subgroup.zpowers (-1 : _root_.Matrix.SpecialLinearGroup n R)) ≤
      (Subgroup.zpowers (-1 : _root_.Matrix.SpecialLinearGroup n S)).comap
        (_root_.Matrix.SpecialLinearGroup.map f) :=
  Subgroup.map_le_iff_le_comap.mp (_root_.Matrix.SpecialLinearGroup.map_zpowers_neg_one f).le

/-- Extension of scalars on signed quotients a group homomorphism from
$`\operatorname{SL}(n, R) / \{\pm I\}` to $`\operatorname{SL}(n, S) / \{\pm I\}`. -/
noncomputable def map {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Fact (Even (Fintype.card n))] (f : R →+* S) :
    SignedQuotient n R →* SignedQuotient n S :=
  QuotientGroup.map (Subgroup.zpowers (-1)) (Subgroup.zpowers (-1))
    (_root_.Matrix.SpecialLinearGroup.map f) (map_zpowers_neg_one_le f)

/-- {lean}`SignedQuotient.map (n := n) f` acts on coset representatives by entrywise application of
{lean}`f`. -/
@[simp]
theorem map_mk {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Fact (Even (Fintype.card n))] (f : R →+* S) (g : _root_.Matrix.SpecialLinearGroup n R) :
    map f (QuotientGroup.mk g) = QuotientGroup.mk (_root_.Matrix.SpecialLinearGroup.map f g) :=
  QuotientGroup.map_mk _ _ _ _ g

/-- If the group homomorphism from $`\operatorname{SL}(n, R)` to $`\operatorname{SL}(n, S)` along
{lean}`f` is surjective, then {lean}`SignedQuotient.map (n := n) f` is surjective. -/
theorem map_surjective {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Fact (Even (Fintype.card n))] {f : R →+* S}
    (hf : Function.Surjective (_root_.Matrix.SpecialLinearGroup.map f :
      _root_.Matrix.SpecialLinearGroup n R →* _root_.Matrix.SpecialLinearGroup n S)) :
    Function.Surjective (map (n := n) f) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ ((QuotientGroup.mk'_surjective _).comp hf) _

/-- Extension of scalars by the identity ring homomorphism is the identity on signed quotients. -/
@[simp]
theorem map_id (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] :
    map (n := n) (RingHom.id R) = MonoidHom.id (SignedQuotient n R) := by
  unfold map
  simp_rw [_root_.Matrix.SpecialLinearGroup.map_id]
  exact QuotientGroup.map_id _ _

/-- Extension of scalars on signed quotients respects composition of ring homomorphisms. -/
@[simp]
theorem map_comp {n R S T : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [CommRing T] [Fact (Even (Fintype.card n))] (f : R →+* S) (g : S →+* T) :
    (map (n := n) g).comp (map (n := n) f) = map (n := n) (g.comp f) := by
  unfold map
  simpa only [_root_.Matrix.SpecialLinearGroup.map_comp_map] using
    QuotientGroup.map_comp_map _ _ _ (_root_.Matrix.SpecialLinearGroup.map f)
      (_root_.Matrix.SpecialLinearGroup.map g) (map_zpowers_neg_one_le f)
      (map_zpowers_neg_one_le g) (map_zpowers_neg_one_le (g.comp f))

end SignedQuotient

end TauCeti.Matrix
