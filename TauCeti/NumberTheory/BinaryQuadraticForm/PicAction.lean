/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ComplexLattice
public import TauCeti.NumberTheory.QuadraticOrder.ComplexFractionalIdeal
import TauCeti.Algebra.Algebra.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# The ideal-class action on CM lattices

Let $`n > 0` with $`-n \equiv 0, 1 \pmod 4`, let $`K = \mathbb{Q}(\sqrt{-n})`, let $`O` be the
quadratic order of discriminant $`-n` and let $`\iota : K \to \mathbb{C}` be the complex embedding
{name}`QuadraticAlgebra.complexEmbedding` sending $`\sqrt{-n}` to $`i \sqrt{n}`. A fractional ideal
$`\mathfrak{a}` of $`O` gives the $`\mathbb{Z}`-submodule $`\iota(\mathfrak{a})` of $`\mathbb{C}`
({name}`TauCeti.QuadraticOrder.complexFractionalIdeal`), which sends the ideal of a form to its
complex submodule
({forward (full := TauCeti.BinaryQuadraticForm.complexFractionalIdeal_fractionalIdeal)}`complexFractionalIdeal_fractionalIdeal`).

For an invertible ideal $`\mathfrak{a}`, $`\iota(\mathfrak{a})` is a period lattice
({forward (full := TauCeti.BinaryQuadraticForm.exists_periodPair_lattice_eq_complexFractionalIdeal)}`exists_periodPair_lattice_eq_complexFractionalIdeal`)
with multiplier order $`O`
({forward (full := TauCeti.BinaryQuadraticForm.leftOrder_lattice_eq_complexOrder_of_lattice_eq)}`leftOrder_lattice_eq_complexOrder_of_lattice_eq`),
whose homothety class is the CM class attached to the Picard class $`[\mathfrak{a}]` by the
dictionary {forward_lean (ns := TauCeti.BinaryQuadraticForm)}`cmHomothetyClassEquivPic`
({forward (full := TauCeti.BinaryQuadraticForm.mk_eq_posDefProperClassToHomothetyClass_of_lattice_eq)}`mk_eq_posDefProperClassToHomothetyClass_of_lattice_eq`,
{forward (full := TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic_mk_of_lattice_eq)}`cmHomothetyClassEquivPic_mk_of_lattice_eq`).
So $`\operatorname{Pic}(O)` acts on the homothety classes of lattices with multiplier order $`O` by
multiplication of lattices,

```
[𝔞] • [Λ] = [ι(𝔞) Λ]
```

({forward (full := TauCeti.BinaryQuadraticForm.coe_smul_of_lattice_eq_mul)}`coe_smul_of_lattice_eq_mul`,
the product being a period lattice by
{forward (full := TauCeti.BinaryQuadraticForm.exists_periodPair_lattice_eq_complexFractionalIdeal_mul)}`exists_periodPair_lattice_eq_complexFractionalIdeal_mul`),
and this action is simply transitive
({forward (full := TauCeti.BinaryQuadraticForm.instIsPretransitivePicCMHomothetyClass)}`instIsPretransitivePicCMHomothetyClass`,
{forward (full := TauCeti.BinaryQuadraticForm.stabilizer_pic_eq_bot)}`stabilizer_pic_eq_bot`). Since
$`j` determines the homothety class, the CM $`j`-values of discriminant $`-n`, the roots of the
Hilbert class polynomial, are exactly the $`j`-invariants of the lattices $`\iota(\mathfrak{a})` of
the invertible ideals $`\mathfrak{a}` of $`O`
({forward (full := TauCeti.BinaryQuadraticForm.isRoot_hilbertClassPolynomial_iff_exists_lattice_eq)}`isRoot_hilbertClassPolynomial_iff_exists_lattice_eq`),
and $`[\mathfrak{a}]` sends $`j(\Lambda)` to $`j(\iota(\mathfrak{a}) \Lambda)`.

The action is the one through which the reciprocity law of complex multiplication describes the
Artin action on the ring class field; that comparison is not made here.

## Main definitions

* {forward}`TauCeti.BinaryQuadraticForm.instMulActionPicCMHomothetyClass`: the action of
  $`\operatorname{Pic}(O)` on homothety classes of lattices with multiplier order $`O`.

## Main results

* {forward}`TauCeti.BinaryQuadraticForm.mk_eq_posDefProperClassToHomothetyClass_of_lattice_eq`,
  {forward}`TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic_mk_of_lattice_eq`: the homothety
  class of $`\iota(\mathfrak{a})` corresponds to $`[\mathfrak{a}]`.
* {forward}`TauCeti.BinaryQuadraticForm.exists_lattice_eq_map_mulLeft_complexFractionalIdeal`: a
  lattice with multiplier order $`O` is $`c \iota(\mathfrak{J})` for an invertible ideal
  $`\mathfrak{J}` whose class corresponds to its homothety class.
* {forward}`TauCeti.BinaryQuadraticForm.coe_smul_of_lattice_eq_mul`:
  $`[\mathfrak{a}] \cdot [\Lambda] = [\iota(\mathfrak{a}) \Lambda]`.
* {forward}`TauCeti.BinaryQuadraticForm.instIsPretransitivePicCMHomothetyClass`,
  {forward}`TauCeti.BinaryQuadraticForm.stabilizer_pic_eq_bot`: the action is simply transitive.
* {forward}`TauCeti.BinaryQuadraticForm.isRoot_hilbertClassPolynomial_iff_exists_lattice_eq`: the CM
  $`j`-values are the $`j`-invariants of the lattices of invertible ideals.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §10 and §11.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Chapter II, §1,
  Proposition 1.2 (stated there with the inverse convention
  $`[\mathfrak{a}] \cdot [\Lambda] = [\mathfrak{a}^{-1} \Lambda]`).
-/

public section
noncomputable section

open QuadraticAlgebra FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.BinaryQuadraticForm

open GlobalNumberFields QuadraticOrder

/-- The complex lattice of the fractional ideal of a form is the complex submodule of the form. -/
@[simp] theorem complexFractionalIdeal_fractionalIdeal (f : BinaryQuadraticForm ℤ) {D : ℤ}
    (hD0 : D ≤ 0) (hf : f.discrim = D) [Fact (¬ IsSquare D)] :
    complexFractionalIdeal hD0 (f.fractionalIdeal D hf) = f.complexOrderIdeal D hD0 hf := by
  rw [complexFractionalIdeal_def, fractionalIdeal_restrictScalars, complexOrderIdeal_def]

section PicAction

variable (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)

/-- Every invertible ideal of the order of discriminant $`-n` has, up to a positive rational factor,
the ideal of a primitive positive definite form $`g`, so its complex lattice is a rescaling of
$`\mathbb{Z} \cdot \operatorname{root}(g) + \mathbb{Z}`, and its Picard class is the class of $`g`.
-/
private theorem exists_complexFractionalIdeal_eq_lattice_smul
    (I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals) :
    ∃ (g : ↥(posDef n ⊓ primitiveForms (-n))) (c : ℂˣ),
      complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
          (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) =
        (c • (root ⟨g, inf_le_left (b := primitiveForms (-n)) g.property⟩).periodPair).lattice ∧
      (numberFieldOrder (-n : ℤ) hn).mkPic I = posDefProperClassToPic n hn (Quotient.mk _ g) := by
  obtain ⟨f, hf, hp, ha, -, u, -, -, hI⟩ :=
    exists_pos_primitive_form_invertibleFractionalIdeal_eq (-n : ℤ) hn I
  let g : ↥(posDef n ⊓ primitiveForms (-n)) :=
    ⟨f, (mem_posDef_inf_primitiveForms n).mpr ⟨hf, ha, hp⟩⟩
  have hn0 : ((-n : ℤ) : ℚ) ≤ 0 :=
    Int.cast_nonpos.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
  have hu0 : complexEmbedding hn0 (u : QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) ≠ 0 :=
    (_root_.map_ne_zero _).mpr u.ne_zero
  refine ⟨g, Units.mk0 _ hu0 * Units.mk0 (f.a : ℂ) (Int.cast_ne_zero.mpr ha.ne'), ?_, ?_⟩
  · rw [hI, Units.val_mul, coe_toPrincipalIdeal, coe_invertibleFractionalIdeal,
      complexFractionalIdeal_spanSingleton_mul, complexFractionalIdeal_fractionalIdeal,
      mul_smul, PeriodPair.lattice_smul _ (Units.mk0 _ hu0)]
    exact congrArg (Submodule.map _)
      (complexOrderIdeal_eq_lattice_smul_periodPair_root
        ⟨f, inf_le_left (b := primitiveForms (-n)) g.property⟩)
  · rw [hI, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul, posDefProperClassToPic_mk,
      picClass_def]

/-- *The complex lattice of an invertible ideal is a period lattice.* -/
theorem exists_periodPair_lattice_eq_complexFractionalIdeal
    (I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals) :
    ∃ L : PeriodPair, L.lattice = complexFractionalIdeal
      (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
      (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) := by
  obtain ⟨g, c, h, -⟩ := exists_complexFractionalIdeal_eq_lattice_smul n hn I
  exact ⟨_, h.symm⟩

/-- *The CM class of an invertible ideal.* If {lean}`L` has the complex lattice
$`\iota(\mathfrak{a})` of an invertible ideal $`\mathfrak{a}` of the order of discriminant $`-n`,
and {lean}`q` is the proper class of forms with Picard class $`[\mathfrak{a}]`, then the homothety
class of {lean}`L` is the CM class of {lean}`q`. -/
theorem mk_eq_posDefProperClassToHomothetyClass_of_lattice_eq
    {I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals} {L : PeriodPair}
    (hL : L.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
      (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
    {q : PosDefProperClass n} (hq : posDefProperClassToPic n hn q =
      (numberFieldOrder (-n : ℤ) hn).mkPic I) :
    PeriodPairHomothetyClass.mk L = posDefProperClassToHomothetyClass n q := by
  obtain ⟨g, c, h, hc⟩ := exists_complexFractionalIdeal_eq_lattice_smul n hn I
  rw [posDefProperClassToPic_injective n hn (hq.trans hc), posDefProperClassToHomothetyClass_mk,
    PeriodPairHomothetyClass.mk_eq_of_lattice_eq (hL.trans h), PeriodPairHomothetyClass.mk_smul]

/-- The lattice of an invertible ideal of the order of discriminant $`-n` has multiplier order
{lean}`complexOrder (-n)`. -/
theorem leftOrder_lattice_eq_complexOrder_of_lattice_eq
    {I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals} {L : PeriodPair}
    (hL : L.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
      (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))) :
    L.lattice.leftOrder = complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn := by
  obtain ⟨q, hq⟩ := posDefProperClassToPic_surjective n hn ((numberFieldOrder (-n : ℤ) hn).mkPic I)
  rw [← PeriodPairHomothetyClass.leftOrder_mk,
    mk_eq_posDefProperClassToHomothetyClass_of_lattice_eq n hn hL hq]
  exact leftOrder_posDefProperClassToHomothetyClass n hn q

/-- *The CM dictionary on ideal lattices*: {name}`cmHomothetyClassEquivPic` sends the homothety
class of the complex lattice $`\iota(\mathfrak{a})` of an invertible ideal $`\mathfrak{a}` to the
Picard class $`[\mathfrak{a}]`. -/
theorem cmHomothetyClassEquivPic_mk_of_lattice_eq
    {I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals} {L : PeriodPair}
    (hL : L.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
      (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))) :
    cmHomothetyClassEquivPic n hn ⟨PeriodPairHomothetyClass.mk L,
      (PeriodPairHomothetyClass.leftOrder_mk L).trans
        (leftOrder_lattice_eq_complexOrder_of_lattice_eq n hn hL)⟩ =
      (numberFieldOrder (-n : ℤ) hn).mkPic I := by
  obtain ⟨q, hq⟩ := posDefProperClassToPic_surjective n hn ((numberFieldOrder (-n : ℤ) hn).mkPic I)
  rw [cmHomothetyClassEquivPic_apply]
  refine Eq.trans (congrArg (posDefProperClassToPic n hn) ?_) hq
  rw [← cmHomothetyClassEquivPosDefProperClass_posDefProperClassToHomothetyClass n hn q
    (leftOrder_posDefProperClassToHomothetyClass n hn q)]
  exact congrArg _ (Subtype.ext (mk_eq_posDefProperClassToHomothetyClass_of_lattice_eq n hn hL hq))

/-- *The ideal-class action on CM lattices.* $`\operatorname{Pic}(O)` acts on the homothety classes
of period lattices with multiplier order $`O = \operatorname{complexOrder}(-n)`, transported from
its regular action through the dictionary {name}`cmHomothetyClassEquivPic`. The class
$`[\mathfrak{a}]` sends $`[\Lambda]` to $`[\iota(\mathfrak{a}) \Lambda]`
({forward}`coe_smul_of_lattice_eq_mul`). -/
instance instMulActionPicCMHomothetyClass :
    MulAction (Pic (numberFieldOrder (-n : ℤ) hn))
      {x : PeriodPairHomothetyClass // x.leftOrder =
        complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn} :=
  -- `β` restates the codomain of `cmHomothetyClassEquivPic`, written there with `-((n : ℤ) : ℚ)`,
  -- in the definitionally equal form `((-n : ℤ) : ℚ)` that carries the group structure used here
  Equiv.mulAction (β := Pic (numberFieldOrder (-n : ℤ) hn)) _ (cmHomothetyClassEquivPic n hn)

/-- The CM dictionary is equivariant for the ideal-class action: the Picard class of $`c \cdot x` is
{name}`c` times the Picard class of {lean}`x`. -/
@[simp] theorem posDefProperClassToPic_cmHomothetyClassEquivPosDefProperClass_smul
    (c : Pic (numberFieldOrder (-n : ℤ) hn))
    (x : {x : PeriodPairHomothetyClass // x.leftOrder =
      complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn}) :
    posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn (c • x)) =
      c * posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn x) := by
  rw [Equiv.smul_def (β := Pic (numberFieldOrder (-n : ℤ) hn)) (cmHomothetyClassEquivPic n hn),
    ← cmHomothetyClassEquivPic_apply, ← cmHomothetyClassEquivPic_apply]
  exact (cmHomothetyClassEquivPic n hn).apply_symm_apply _

/-- A CM homothety class is determined by its Picard class. -/
private theorem eq_of_posDefProperClassToPic_eq
    {x y : {x : PeriodPairHomothetyClass // x.leftOrder =
      complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn}}
    (h : posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn x) =
      posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn y)) : x = y :=
  (cmHomothetyClassEquivPosDefProperClass n hn).injective (posDefProperClassToPic_injective n hn h)

/-- *The ideal-class action is transitive.* -/
instance instIsPretransitivePicCMHomothetyClass :
    MulAction.IsPretransitive (Pic (numberFieldOrder (-n : ℤ) hn))
      {x : PeriodPairHomothetyClass // x.leftOrder =
        complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn} := by
  refine ⟨fun x y ↦ ⟨posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn y) *
    (posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn x))⁻¹,
    eq_of_posDefProperClassToPic_eq n hn ?_⟩⟩
  rw [posDefProperClassToPic_cmHomothetyClassEquivPosDefProperClass_smul, inv_mul_cancel_right]

/-- *The ideal-class action is free*: every stabilizer is trivial. -/
theorem stabilizer_pic_eq_bot
    (x : {x : PeriodPairHomothetyClass // x.leftOrder =
      complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn}) :
    MulAction.stabilizer (Pic (numberFieldOrder (-n : ℤ) hn)) x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun c hc ↦ ?_
  have h := congrArg
    (fun y ↦ posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn y))
    (MulAction.mem_stabilizer_iff.mp hc)
  simp only [posDefProperClassToPic_cmHomothetyClassEquivPosDefProperClass_smul] at h
  exact mul_eq_right.mp h

/-- *An ideal representative of a CM lattice.* A lattice $`\Lambda` with multiplier order $`O` is a
rescaling $`c \iota(\mathfrak{J})` of the complex lattice of an invertible ideal $`\mathfrak{J}` of
$`O` whose Picard class is the image of the homothety class of $`\Lambda` under the dictionary
{name}`cmHomothetyClassEquivPic`. -/
theorem exists_lattice_eq_map_mulLeft_complexFractionalIdeal {L : PeriodPair}
    (hL : L.lattice.leftOrder =
      complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn) :
    ∃ (J : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals) (c : ℂˣ),
      cmHomothetyClassEquivPic n hn
          ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩ =
        (numberFieldOrder (-n : ℤ) hn).mkPic J ∧
      L.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        (J : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))).map
          (LinearMap.mulLeft ℤ (c : ℂ)) := by
  obtain ⟨J, hJ⟩ := (numberFieldOrder (-n : ℤ) hn).mkPic_surjective (cmHomothetyClassEquivPic n hn
    ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩)
  obtain ⟨LJ, hLJ⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal n hn J
  have hmk := congrArg Subtype.val ((cmHomothetyClassEquivPic n hn).injective
    ((cmHomothetyClassEquivPic_mk_of_lattice_eq n hn hLJ).trans hJ))
  obtain ⟨c, hc⟩ := PeriodPair.homothetic_def.mp (PeriodPairHomothetyClass.mk_eq_mk_iff.mp hmk)
  exact ⟨J, c, hJ.symm, by rw [hc, PeriodPair.lattice_smul, hLJ]⟩

/-- If the lattice $`\Lambda` lies in the CM class {lean}`x`, then for every invertible ideal
$`\mathfrak{a}` of $`O` there are an invertible ideal $`\mathfrak{J}` with Picard class
corresponding to {lean}`x` and a period lattice of lattice $`\iota(\mathfrak{a}\mathfrak{J})` whose
rescaling by some {name}`c` is $`\iota(\mathfrak{a}) \Lambda`. -/
private theorem exists_lattice_smul_eq_complexFractionalIdeal_mul
    (I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals)
    {x : {x : PeriodPairHomothetyClass // x.leftOrder =
      complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn}} {L : PeriodPair}
    (hx : (x : PeriodPairHomothetyClass) = PeriodPairHomothetyClass.mk L) :
    ∃ (J : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals) (c : ℂˣ)
      (LIJ : PeriodPair),
      posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn x) =
        (numberFieldOrder (-n : ℤ) hn).mkPic J ∧
      LIJ.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        ((I * J : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals) :
          FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ∧
      (c • LIJ).lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) * L.lattice := by
  obtain ⟨x, hxO⟩ := x
  subst hx
  obtain ⟨J, c, hJ, hc⟩ := exists_lattice_eq_map_mulLeft_complexFractionalIdeal n hn
    ((PeriodPairHomothetyClass.leftOrder_mk L).symm.trans hxO)
  obtain ⟨LIJ, hLIJ⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal n hn (I * J)
  refine ⟨J, c, LIJ, (cmHomothetyClassEquivPic_apply n hn _).symm.trans hJ, hLIJ, ?_⟩
  rw [PeriodPair.lattice_smul, hLIJ, hc, Submodule.mul_map_mulLeft, Units.val_mul,
    complexFractionalIdeal_mul]

/-- *The product of an ideal lattice and a CM lattice is a period lattice*: if $`\Lambda` has
multiplier order $`O`, then $`\iota(\mathfrak{a}) \Lambda` is a period lattice for every invertible
ideal $`\mathfrak{a}` of $`O`. -/
theorem exists_periodPair_lattice_eq_complexFractionalIdeal_mul
    (I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals) {L : PeriodPair}
    (hL : L.lattice.leftOrder =
      complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn) :
    ∃ L' : PeriodPair, L'.lattice = complexFractionalIdeal
      (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
      (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) * L.lattice := by
  obtain ⟨-, c, LIJ, -, -, h⟩ := exists_lattice_smul_eq_complexFractionalIdeal_mul n hn I
    (x := ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩) rfl
  exact ⟨c • LIJ, h⟩

/-- *The ideal-class action is multiplication of lattices*: if $`x = [\Lambda]` and $`\Lambda'` is
the product $`\iota(\mathfrak{a}) \Lambda` of the complex lattice of an invertible ideal
$`\mathfrak{a}` with $`\Lambda`, then $`[\mathfrak{a}] \cdot x = [\Lambda']`. -/
theorem coe_smul_of_lattice_eq_mul
    {I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals}
    {x : {x : PeriodPairHomothetyClass // x.leftOrder =
      complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn}} {L L' : PeriodPair}
    (hx : (x : PeriodPairHomothetyClass) = PeriodPairHomothetyClass.mk L)
    (hL' : L'.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
      (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) * L.lattice) :
    (((numberFieldOrder (-n : ℤ) hn).mkPic I • x : {x : PeriodPairHomothetyClass //
      x.leftOrder = complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn}) :
        PeriodPairHomothetyClass) = PeriodPairHomothetyClass.mk L' := by
  obtain ⟨J, c, LIJ, hJ, hLIJ, h⟩ := exists_lattice_smul_eq_complexFractionalIdeal_mul n hn I hx
  have hq : posDefProperClassToPic n hn
      (cmHomothetyClassEquivPosDefProperClass n hn ((numberFieldOrder (-n : ℤ) hn).mkPic I • x)) =
        (numberFieldOrder (-n : ℤ) hn).mkPic (I * J) := by
    rw [posDefProperClassToPic_cmHomothetyClassEquivPosDefProperClass_smul, hJ, map_mul]
  rw [PeriodPairHomothetyClass.mk_eq_of_lattice_eq (hL'.trans h.symm),
    PeriodPairHomothetyClass.mk_smul,
    mk_eq_posDefProperClassToHomothetyClass_of_lattice_eq n hn hLIJ hq,
    posDefProperClassToHomothetyClass_cmHomothetyClassEquivPosDefProperClass]

/-- *CM $`j`-values are $`j`-invariants of ideal lattices.* A complex number is a root of the
Hilbert class polynomial of discriminant $`-n` if and only if it is the $`j`-invariant of the
complex lattice $`\iota(\mathfrak{a})` of an invertible ideal $`\mathfrak{a}` of the order of
discriminant $`-n`. -/
theorem isRoot_hilbertClassPolynomial_iff_exists_lattice_eq {z : ℂ} :
    (hilbertClassPolynomial n).IsRoot z ↔
      ∃ (I : (numberFieldOrder (-n : ℤ) hn).invertibleProperFractionalIdeals) (L : PeriodPair),
        L.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
          (I : FractionalIdeal _ (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ∧
        L.weierstrassCurve.j = z := by
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := PeriodPairHomothetyClass.j_surjective z
    obtain ⟨L, rfl⟩ := PeriodPairHomothetyClass.mk_surjective x
    have hL := (PeriodPairHomothetyClass.leftOrder_eq_complexOrder_iff_isRoot_hilbertClassPolynomial
      _ n hn).mpr hz
    obtain ⟨J, c, -, hc⟩ := exists_lattice_eq_map_mulLeft_complexFractionalIdeal n hn
      ((PeriodPairHomothetyClass.leftOrder_mk L).symm.trans hL)
    obtain ⟨LJ, hLJ⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal n hn J
    refine ⟨J, LJ, hLJ, ?_⟩
    rw [← PeriodPairHomothetyClass.j_mk,
      PeriodPairHomothetyClass.mk_eq_of_lattice_eq (L := L) (L' := c • LJ)
        (by rw [hc, PeriodPair.lattice_smul, hLJ]), PeriodPairHomothetyClass.mk_smul]
  · rintro ⟨I, L, hL, rfl⟩
    rw [← PeriodPairHomothetyClass.j_mk,
      ← PeriodPairHomothetyClass.leftOrder_eq_complexOrder_iff_isRoot_hilbertClassPolynomial _ n hn,
      PeriodPairHomothetyClass.leftOrder_mk]
    exact leftOrder_lattice_eq_complexOrder_of_lattice_eq n hn hL

end PicAction

end TauCeti.BinaryQuadraticForm
