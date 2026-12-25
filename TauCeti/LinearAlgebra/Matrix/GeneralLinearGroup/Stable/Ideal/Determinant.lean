/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Units
import TauCeti.Algebra.Group.Subgroup.SplitKernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative determinant and $`\operatorname{SK}_1` of an ideal

Let $`I` be an ideal of a commutative ring $`R`, and $`U(R, I)` the group of units
$`u \equiv 1 \bmod I`. The class in $`K_1(R)` of an element of $`\operatorname{GL}_{\infty}(R, I)`
dies in $`K_1(R / I)`, so its determinant reduces to $`1` modulo $`I`. The determinant of $`K_1(R)`
therefore restricts along $`K_1(R, I) \to K_1(R)` to the *relative determinant*

  $`\det \colon K_1(R, I) \to U(R, I)` (a group homomorphism),

which sends the class $`[(u)]` of $`u \in U(R, I)` to $`u`. So the relative determinant is split
surjective, and its kernel $`\operatorname{SK}_1(R, I)` is a direct factor:

  $`K_1(R, I) \simeq_{*} U(R, I) \times \operatorname{SK}_1(R, I)`,
  $`x \mapsto (\det x, x \cdot [(\det x)^{-1}])`.

$`\operatorname{SK}_1(R, I)` is the preimage of $`\operatorname{SK}_1(R)` under
$`K_1(R, I) \to K_1(R)`. When $`I` lies in the Jacobson radical of $`R`, every class of $`K_1(R, I)`
is the class of a unit ({name}`TauCeti.idealAlgebraicK1.ofUnits_surjective_of_le_jacobson`), so
$`\operatorname{SK}_1(R, I)` is trivial, the relative determinant is an isomorphism
$`K_1(R, I) \simeq_{*} U(R, I)`, and $`K_1(R, I) \to K_1(R)` is injective.

## Main definitions

* {forward}`TauCeti.idealAlgebraicK1.det`: the relative determinant homomorphism
  $`K_1(R, I) \to U(R, I)`.
* {forward}`TauCeti.specialIdealAlgebraicK1`: the subgroup $`\operatorname{SK}_1(R, I)`, the kernel
  of the relative determinant.
* {forward}`TauCeti.idealAlgebraicK1.equivUnitsProdSpecial`: the splitting
  $`K_1(R, I) \simeq_{*} U(R, I) \times \operatorname{SK}_1(R, I)`.
* {forward}`TauCeti.idealAlgebraicK1.detEquiv`: the isomorphism $`K_1(R, I) \simeq_{*} U(R, I)`
  given by the relative determinant when $`\operatorname{SK}_1(R, I)` is trivial, for instance when
  $`I` lies in the Jacobson radical.

## Main results

* {forward}`TauCeti.idealAlgebraicK1.coe_det`: the relative determinant of $`x` is the determinant
  of the image of $`x` in $`K_1(R)`.
* {forward}`TauCeti.idealAlgebraicK1.det_ofUnits`: the relative determinant is a retraction of
  $`u \mapsto [(u)]`.
* {forward}`TauCeti.idealAlgebraicK1.det_map`: the relative determinant is natural in morphisms of
  pairs.
* {forward}`TauCeti.comap_toAlgebraicK1_specialAlgebraicK1`: $`\operatorname{SK}_1(R, I)` is the
  preimage of $`\operatorname{SK}_1(R)`.
* {forward}`TauCeti.specialIdealAlgebraicK1_eq_bot_of_le_jacobson`: $`\operatorname{SK}_1(R, I)` is
  trivial when $`I` lies in the Jacobson radical.
* {forward}`TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_specialIdealAlgebraicK1_eq_bot`,
  {forward}`TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_le_jacobson`:
  $`K_1(R, I) \to K_1(R)` is injective when $`\operatorname{SK}_1(R, I)` is trivial, in particular
  when $`I` lies in the Jacobson radical.

## Implementation notes

The splitting {forward}`TauCeti.idealAlgebraicK1.equivUnitsProdSpecial` is the splitting
{name}`MonoidHom.mulEquivKerProdOfRightInverse` of the relative determinant along
$`u \mapsto [(u)]`, with its factors swapped. It, its component lemmas and
{forward}`TauCeti.idealAlgebraicK1.detEquiv` follow the absolute
{name}`TauCeti.AlgebraicK1.equivUnitsProdSpecial` and {name}`TauCeti.AlgebraicK1.detEquiv` of
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1`, from $`K_1(R)` to
$`K_1(R, I)`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in Mathematics
  145 (2013), Chapter III, §2 (the relative group $`\operatorname{SK}_1(R, I)` and Lemma 2.4).
-/

public section

noncomputable section

open TwoSidedIdeal

namespace TauCeti

open StableGeneralLinearGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The relative determinant -/

namespace idealAlgebraicK1

variable (I : TwoSidedIdeal R)

/-- The determinant of the image in $`K_1(R)` of a class of $`K_1(R, I)` is congruent to one modulo
{lean}`I`. -/
private theorem det_toAlgebraicK1_mem_principalUnitGroup (x : idealAlgebraicK1 I) :
    AlgebraicK1.det R (toAlgebraicK1 I x) ∈ I.asIdeal.principalUnitGroup := by
  -- The class dies in `K₁(R ⧸ I)`, so its determinant reduces to `1` modulo `I`.
  have h := congrArg Units.val (AlgebraicK1.det_map I.ringCon.mk' (toAlgebraicK1 I x))
  rw [(mulExact_toAlgebraicK1_map_mk' (I := I)).apply_apply_eq_one] at h
  rw [Ideal.mem_principalUnitGroup, mem_asIdeal, ← rel_iff, ← RingCon.eq]
  simpa using h.symm

/-- The *relative determinant* homomorphism $`K_1(R, I) \to U(R, I)` of an ideal {lean}`I` of a
commutative ring {lean}`R`: the determinant of the image in $`K_1(R)`, a unit congruent to one
modulo {lean}`I`. -/
def det : idealAlgebraicK1 I →* I.asIdeal.principalUnitGroup :=
  ((AlgebraicK1.det R).comp (toAlgebraicK1 I)).codRestrict _
    (det_toAlgebraicK1_mem_principalUnitGroup I)

variable {I}

/-- The relative determinant of {lean}`x` is the determinant of the image of {lean}`x` in $`K_1(R)`.
-/
theorem coe_det (x : idealAlgebraicK1 I) :
    (det I x : Rˣ) = AlgebraicK1.det R (toAlgebraicK1 I x) :=
  (rfl)

/-- The relative determinant of the class of an invertible matrix congruent to the identity is its
determinant. -/
@[simp]
theorem coe_det_mk_of {n : ℕ} {u : GL (Fin n) R} (hu : of R n u ∈ congruenceSubgroup I) :
    (det I (mk I ⟨of R n u, hu⟩) : Rˣ) = Matrix.GeneralLinearGroup.det u := by
  rw [coe_det, toAlgebraicK1_mk, ← AlgebraicK1.mk_apply, AlgebraicK1.det_mk]

/-- The relative determinant of the class $`[(u)]` of $`u \in U(R, I)` is {lean}`u`. -/
@[simp]
theorem det_ofUnits (u : I.asIdeal.principalUnitGroup) : det I (ofUnits I u) = u :=
  Subtype.ext (by rw [coe_det, toAlgebraicK1_ofUnits, AlgebraicK1.det_ofUnits])

/-- The relative determinant is a retraction of $`u \mapsto [(u)]`. -/
theorem det_comp_ofUnits : (det I).comp (ofUnits I) = MonoidHom.id _ :=
  MonoidHom.ext det_ofUnits

/-- The relative determinant homomorphism $`K_1(R, I) \to U(R, I)` is surjective. -/
theorem det_surjective : Function.Surjective (det I) :=
  fun u ↦ ⟨ofUnits I u, det_ofUnits u⟩

/-- Over a commutative ring, distinct units congruent to one have distinct classes in
$`K_1(R, I)`. -/
theorem ofUnits_injective : Function.Injective (ofUnits I) :=
  Function.LeftInverse.injective det_ofUnits

/-- The relative determinant is natural in morphisms of pairs $`(R, I) \to (S, J)`. -/
@[simp]
theorem det_map {J : TwoSidedIdeal S} (f : R →+* S) (h : I ≤ J.comap f)
    (x : idealAlgebraicK1 I) :
    det J (map f h x) = Ideal.principalUnitGroupMap f
      (fun a ha ↦ by simpa using (mem_comap f).1 (h (mem_asIdeal.1 ha))) (det I x) :=
  Subtype.ext (by simp [coe_det])

end idealAlgebraicK1

/-! ### $`\operatorname{SK}_1` of an ideal and the splitting -/

open idealAlgebraicK1

variable (I : TwoSidedIdeal R)

/-- $`\operatorname{SK}_1(R, I)`, the kernel of the relative determinant homomorphism
$`K_1(R, I) \to U(R, I)` of an ideal {lean}`I` of a commutative ring {lean}`R`. -/
def specialIdealAlgebraicK1 : Subgroup (idealAlgebraicK1 I) :=
  (det I).ker

variable {I}

/-- A class lies in $`\operatorname{SK}_1(R, I)` exactly when its relative determinant is one. -/
@[simp]
theorem mem_specialIdealAlgebraicK1_iff {x : idealAlgebraicK1 I} :
    x ∈ specialIdealAlgebraicK1 I ↔ det I x = 1 :=
  MonoidHom.mem_ker

variable (I) in
/-- $`\operatorname{SK}_1(R, I)` is the preimage of $`\operatorname{SK}_1(R)` under the forgetful
map $`K_1(R, I) \to K_1(R)`. -/
theorem comap_toAlgebraicK1_specialAlgebraicK1 :
    (specialAlgebraicK1 R).comap (toAlgebraicK1 I) = specialIdealAlgebraicK1 I := by
  ext x
  rw [Subgroup.mem_comap, mem_specialAlgebraicK1_iff, mem_specialIdealAlgebraicK1_iff,
    ← coe_det, OneMemClass.coe_eq_one]

namespace idealAlgebraicK1

variable (I) in
/-- The kernel of the relative determinant is $`\operatorname{SK}_1(R, I)`. -/
theorem ker_det : (det I).ker = specialIdealAlgebraicK1 I :=
  (rfl)

variable (I) in
/-- The *determinant splitting* $`K_1(R, I) \simeq_{*} U(R, I) \times \operatorname{SK}_1(R, I)` of
an ideal {lean}`I` of a commutative ring: a class $`x` goes to its relative determinant and to
$`x \cdot [(\det x)^{-1}]`.
-/
def equivUnitsProdSpecial :
    idealAlgebraicK1 I ≃* I.asIdeal.principalUnitGroup × specialIdealAlgebraicK1 I :=
  -- Split along the section `u ↦ [(u)]` of the relative determinant, whose kernel is `SK₁(R, I)`.
  ((det I).mulEquivKerProdOfRightInverse (ofUnits I) det_ofUnits fun _ _ ↦ Commute.all _ _).trans <|
    MulEquiv.prodComm.trans <| .prodCongr (.refl _) (.subgroupCongr (ker_det I))

/-- The first component of the determinant splitting is the relative determinant. -/
@[simp]
theorem equivUnitsProdSpecial_apply_fst (x : idealAlgebraicK1 I) :
    (equivUnitsProdSpecial I x).1 = det I x := by
  simp [equivUnitsProdSpecial, MulEquiv.prodCongr]

/-- The second component of the determinant splitting of {lean}`x` is $`x \cdot [(\det x)^{-1}]`. -/
@[simp]
theorem coe_equivUnitsProdSpecial_apply_snd (x : idealAlgebraicK1 I) :
    ((equivUnitsProdSpecial I x).2 : idealAlgebraicK1 I) = x * ofUnits I (det I x)⁻¹ := by
  simp [equivUnitsProdSpecial, MulEquiv.prodCongr]

/-- The inverse of the determinant splitting multiplies the class of a unit with a class in
$`\operatorname{SK}_1(R, I)`. -/
@[simp]
theorem equivUnitsProdSpecial_symm_apply
    (p : I.asIdeal.principalUnitGroup × specialIdealAlgebraicK1 I) :
    (equivUnitsProdSpecial I).symm p = ofUnits I p.1 * p.2 := by
  rw [mul_comm]
  simp [equivUnitsProdSpecial, MulEquiv.prodCongr]

/-- The relative determinant is injective when $`\operatorname{SK}_1(R, I)` is trivial. -/
theorem det_injective_of_specialIdealAlgebraicK1_eq_bot (h : specialIdealAlgebraicK1 I = ⊥) :
    Function.Injective (det I) :=
  (MonoidHom.ker_eq_bot_iff _).1 h

/-- When $`\operatorname{SK}_1(R, I)` is trivial, the relative determinant is an isomorphism
$`K_1(R, I) \simeq_{*} U(R, I)`. -/
def detEquiv (h : specialIdealAlgebraicK1 I = ⊥) :
    idealAlgebraicK1 I ≃* I.asIdeal.principalUnitGroup :=
  MulEquiv.ofBijective (det I) ⟨det_injective_of_specialIdealAlgebraicK1_eq_bot h, det_surjective⟩

/-- The isomorphism $`K_1(R, I) \simeq_{*} U(R, I)` is the relative determinant. -/
@[simp]
theorem detEquiv_apply (h : specialIdealAlgebraicK1 I = ⊥) (x : idealAlgebraicK1 I) :
    detEquiv h x = det I x :=
  (rfl)

/-- The inverse of the isomorphism $`K_1(R, I) \simeq_{*} U(R, I)` sends {lean}`u` to the class
$`[(u)]`. -/
@[simp]
theorem detEquiv_symm_apply (h : specialIdealAlgebraicK1 I = ⊥)
    (u : I.asIdeal.principalUnitGroup) : (detEquiv h).symm u = ofUnits I u :=
  (detEquiv h).symm_apply_eq.2 (det_ofUnits u).symm

/-- When $`\operatorname{SK}_1(R, I)` is trivial, the forgetful map $`K_1(R, I) \to K_1(R)` is
injective. -/
theorem toAlgebraicK1_injective_of_specialIdealAlgebraicK1_eq_bot
    (h : specialIdealAlgebraicK1 I = ⊥) : Function.Injective (toAlgebraicK1 I) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦
    det_injective_of_specialIdealAlgebraicK1_eq_bot h (Subtype.ext ?_)
  rw [coe_det, hx, map_one, map_one, OneMemClass.coe_one]

end idealAlgebraicK1

/-! ### Ideals in the Jacobson radical -/

/-- *$`\operatorname{SK}_1(R, I)` vanishes for an ideal {lean}`I` in the Jacobson radical* of a
commutative ring {lean}`R`. -/
theorem specialIdealAlgebraicK1_eq_bot_of_le_jacobson (hI : I.asIdeal ≤ Ring.jacobson R) :
    specialIdealAlgebraicK1 I = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ := ofUnits_surjective_of_le_jacobson hI x
  rw [mem_specialIdealAlgebraicK1_iff, det_ofUnits] at hx
  rw [hx, map_one]

/-- For an ideal {lean}`I` in the Jacobson radical of a commutative ring {lean}`R`, the forgetful
map $`K_1(R, I) \to K_1(R)` is injective. -/
theorem idealAlgebraicK1.toAlgebraicK1_injective_of_le_jacobson
    (hI : I.asIdeal ≤ Ring.jacobson R) : Function.Injective (toAlgebraicK1 I) :=
  toAlgebraicK1_injective_of_specialIdealAlgebraicK1_eq_bot
    (specialIdealAlgebraicK1_eq_bot_of_le_jacobson hI)

end TauCeti
