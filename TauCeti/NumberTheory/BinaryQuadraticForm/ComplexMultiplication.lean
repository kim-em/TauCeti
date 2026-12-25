/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Quadratic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.RingClassField
public import TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import Mathlib.Algebra.Polynomial.RingDivision
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ComplexLattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex scalar multiplication of period lattices and singular moduli

Let $`n > 0` with $`-n \equiv 0, 1 \pmod 4`, and let $`O_{-n} = \operatorname{complexOrder}(-n)` be
the imaginary quadratic order of discriminant $`-n` in $`\mathbb{C}`. Building on the exact
form-root multiplier orders in
{module}`TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ComplexLattice`, this file proves the
complex-lattice dictionary connecting binary quadratic forms, period-lattice scalar multiplier
orders ({name}`Submodule.leftOrder`), singular moduli, Picard groups, and ring class fields (no
comparison with algebraic elliptic-curve endomorphisms is asserted here):

1. *Homothety classes, Picard group, and ring class Galois group*: sending $`[f]` to
   the class under {name}`TauCeti.PeriodPairHomothetyClass.mk` of the period pair
   ({name}`UpperHalfPlane.periodPair`) of {name}`TauCeti.BinaryQuadraticForm.root` $`f` identifies
   {name}`TauCeti.BinaryQuadraticForm.PosDefProperClass` $`n`,
   $`\operatorname{Pic}(\operatorname{numberFieldOrder}(-n))`, and $`\operatorname{Gal}(H_O / K)`
   with homothety classes of lattices having left order $`O_{-n}`
   ({forward (full := TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPosDefProperClass)}`cmHomothetyClassEquivPosDefProperClass`,
   {forward (full := TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic)}`cmHomothetyClassEquivPic`,
   {forward (full := TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivGal)}`cmHomothetyClassEquivGal`).
   Under {name (full := TauCeti.PeriodPairHomothetyClass.j)}`PeriodPairHomothetyClass.j`, these map
   onto the roots of $`\operatorname{hilbertClassPolynomial}(n)`, and an elliptic curve
   $`E / \mathbb{C}` has period-lattice scalar multiplier order
   $`\operatorname{leftOrder}(\operatorname{periodLattice}(E)) = O_{-n}` iff
   {name}`WeierstrassCurve.j` of $`E` is a root of $`\operatorname{hilbertClassPolynomial}(n)`
   ({forward}`WeierstrassCurve.leftOrder_periodLattice_eq_complexOrder_iff_isRoot_hilbertClassPolynomial`).
2. *Discriminant uniqueness*: a singular modulus uniquely determines the discriminant of its CM
   order
   ({forward (full := TauCeti.BinaryQuadraticForm.eq_of_singularModulus_eq)}`eq_of_singularModulus_eq`),
   so Hilbert class polynomials of distinct discriminants are coprime in $`\mathbb{C}[X]`
   ({forward (full := TauCeti.BinaryQuadraticForm.isCoprime_hilbertClassPolynomial_of_ne)}`isCoprime_hilbertClassPolynomial_of_ne`).
   In particular, since $`\tau_{-3} = \rho + 2` and $`\tau_{-4} = i`, $`j(\tau_D) = 0` exactly for
   $`D = -3` and $`j(\tau_D) = 1728` exactly for $`D = -4`
   ({forward (full := TauCeti.BinaryQuadraticForm.j_cmPoint_eq_zero_iff)}`j_cmPoint_eq_zero_iff`,
   {forward (full := TauCeti.BinaryQuadraticForm.j_cmPoint_eq_1728_iff)}`j_cmPoint_eq_1728_iff`).
3. *Canonical CM points $`\tau_D` and $`f \cdot \tau_D`*: for $`D < 0`,
   {forward_lean (ns := TauCeti.BinaryQuadraticForm)}`cmPoint D` ($`i \sqrt{-D} / 2` if
   $`D \equiv 0 \pmod 4`, $`(3 + i \sqrt{-D}) / 2` if $`D \not\equiv 0 \pmod 4`, following D. H.
   Shin) and its positive multiples
   $`\operatorname{cmPointOfIndex}(D, \mathit{hD0}, f) = f \cdot \tau_D` have real $`j`-invariants
   ({forward (full := TauCeti.BinaryQuadraticForm.im_j_cmPoint)}`im_j_cmPoint`,
   {forward (full := TauCeti.BinaryQuadraticForm.im_j_cmPointOfIndex)}`im_j_cmPointOfIndex`). For
   $`D \equiv 0, 1 \pmod 4`, {forward_lean (ns := TauCeti.BinaryQuadraticForm)}`cmPoint D` satisfies
   $`\tau_D^2 + B \tau_D + C = 0`, spans $`\operatorname{complexOrder}(D)`, and has principal
   singular modulus $`j(\tau_{-n})`
   ({forward (full := TauCeti.BinaryQuadraticForm.j_cmPoint_neg_natCast)}`j_cmPoint_neg_natCast`),
   while {forward}`TauCeti.BinaryQuadraticForm.cmPointOfIndex` applied to $`D`, hD0 and $`f` spans
   the index-$`f` suborder
   $`\operatorname{complexOrder}(f^2(D)) = \mathbb{Z} + \mathbb{Z} \cdot f(\omega_D)` (of conductor
   $`f` when $`D` is fundamental) with left order $`\operatorname{complexOrder}(f^2(D))`
   ({forward (full := TauCeti.BinaryQuadraticForm.leftOrder_lattice_periodPair_cmPointOfIndex)}`leftOrder_lattice_periodPair_cmPointOfIndex`).
4. *The ring of integers in the basis $`(\tau_D, 1)`*: for an imaginary quadratic field $`K` of
   discriminant $`D` and a complex embedding $`\varphi`,
   $`\varphi(\mathcal{O}_K) = \mathbb{Z} \tau_D + \mathbb{Z}`
   ({forward (full := TauCeti.BinaryQuadraticForm.exists_map_ringOfIntegers_eq_iff)}`exists_map_ringOfIntegers_eq_iff`),
   and {forward (full := TauCeti.BinaryQuadraticForm.cmPointRingEquiv)}`cmPointRingEquiv` identifies
   $`\mathcal{O} K` with {forward_lean}`QuadraticAlgebra ℤ (-C) (-B)` so that $`t + s \omega`
   corresponds to the algebraic integer $`\varphi^{-1}(t + s \tau_D)`; multiplication by it acts on
   $`\mathbb{Z} \tau_D + \mathbb{Z}` through the multiplication matrix
   $`\begin{pmatrix} t - B s & -C s \\ s & t \end{pmatrix}` in row coordinates
   ({forward (full := TauCeti.BinaryQuadraticForm.map_coe_cmPointRingEquiv_symm_mul)}`map_coe_cmPointRingEquiv_symm_mul`).

## Main definitions

* {forward}`TauCeti.BinaryQuadraticForm.CMHomothetyClass`: the homothety classes of lattices with
  left order $`O_{-n}`.
* {forward}`TauCeti.BinaryQuadraticForm.posDefProperClassToHomothetyClass`,
  {forward}`TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPosDefProperClass`,
  {forward}`TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic`,
  {forward}`TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivGal`: map and bijections between CM
  lattice homothety classes, {name}`TauCeti.BinaryQuadraticForm.PosDefProperClass` $`n`,
  $`\operatorname{Pic}(O_{-n})`, and $`\operatorname{Gal}(H_O / \mathbb{Q}(\sqrt{-n}))`.
* {forward}`TauCeti.BinaryQuadraticForm.cmTraceCoeff`,
  {forward}`TauCeti.BinaryQuadraticForm.cmNormCoeff`, {forward}`TauCeti.BinaryQuadraticForm.cmForm`,
  {forward}`TauCeti.BinaryQuadraticForm.cmPoint`,
  {forward}`TauCeti.BinaryQuadraticForm.cmPointOfIndex`: $`\tau_D`, its monic form, and
  $`f \cdot \tau_D`.
* {forward}`TauCeti.BinaryQuadraticForm.cmPointRingEquiv`:
  $`\mathcal{O}_K \simeq_{+*} \operatorname{QuadraticAlgebra}(\mathbb{Z}, -C, -B)` with
  $`\omega \mapsto \varphi^{-1}(\tau_D)`, where $`X^2 + B X + C` is the minimal polynomial of
  $`\tau_D`.

## Main results

* {forward}`TauCeti.PeriodPairHomothetyClass.leftOrder_eq_complexOrder_iff_isRoot_hilbertClassPolynomial`,
  {forward}`WeierstrassCurve.leftOrder_periodLattice_eq_complexOrder_iff_isRoot_hilbertClassPolynomial`:
  period-lattice scalar multiplier order $`O_{-n}` iff $`j` is a root of
  $`\operatorname{hilbertClassPolynomial}(n)`.
* {forward}`TauCeti.BinaryQuadraticForm.eq_of_singularModulus_eq`,
  {forward}`TauCeti.BinaryQuadraticForm.isCoprime_hilbertClassPolynomial_of_ne`: discriminant
  uniqueness and coprimality of Hilbert class polynomials.
* {forward}`TauCeti.BinaryQuadraticForm.j_cmPoint_eq_zero_iff`,
  {forward}`TauCeti.BinaryQuadraticForm.j_cmPoint_eq_1728_iff`: $`j(\tau_D) = 0` only for $`D = -3`
  and $`j(\tau_D) = 1728` only for $`D = -4`, with the values
  {forward (full := TauCeti.BinaryQuadraticForm.j_cmPoint_neg_three)}`j_cmPoint_neg_three` and
  {forward (full := TauCeti.BinaryQuadraticForm.j_cmPoint_neg_four)}`j_cmPoint_neg_four`.
* {forward}`TauCeti.BinaryQuadraticForm.cmPoint_quadratic`,
  {forward}`TauCeti.BinaryQuadraticForm.lattice_periodPair_cmPoint`,
  {forward}`TauCeti.BinaryQuadraticForm.j_cmPoint_neg_natCast`,
  {forward}`TauCeti.BinaryQuadraticForm.im_j_cmPoint`,
  {forward}`TauCeti.BinaryQuadraticForm.im_j_cmPointOfIndex`,
  {forward}`TauCeti.BinaryQuadraticForm.leftOrder_lattice_periodPair_cmPointOfIndex`: properties of
  $`\tau_D` and $`f \cdot \tau_D`.
* {forward (full := TauCeti.BinaryQuadraticForm.toSubmodule_map_toSubalgebra_intAddMulOrder_eq_lattice_periodPair_cmPointOfIndex)}`toSubmodule_map_toSubalgebra_intAddMulOrder_eq_lattice_periodPair_cmPointOfIndex`
  and
  {forward (full := TauCeti.BinaryQuadraticForm.mul_mem_lattice_periodPair_cmPointOfIndex_iff)}`mul_mem_lattice_periodPair_cmPointOfIndex_iff`
  (in {name}`TauCeti.BinaryQuadraticForm`): for an imaginary quadratic field $`K` of discriminant
  $`D`, every complex embedding maps $`\mathbb{Z} + f \mathcal{O}_K` onto
  $`\mathbb{Z} \cdot (f \tau_D) + \mathbb{Z}`, and the elements of $`K` preserving this lattice are
  exactly $`\mathbb{Z} + f \mathcal{O}_K`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §7, §10–11, and §13.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Chapter II, §1–2.
* B. H. Gross and D. B. Zagier, _On singular moduli_, J. Reine Angew. Math. *355* (1985),
  191–220, §1.
* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §§4–5, for the
  canonical CM point normalization $`\tau_D` with trace coefficient $`B \in \{0, -3\}`.
-/

public noncomputable section

open Complex MulAction Polynomial QuadraticAlgebra
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

/-! ### Homothety classes of CM lattices, Picard group, and ring class Galois group -/

section CMDictionary

variable (n : ℕ) [NeZero n]

/-- Proper equivalence of forms preserves the homothety class of the period pair
({name}`UpperHalfPlane.periodPair`) of {name}`root` $`f`. -/
private theorem homothetyClass_periodPair_root_eq_of_orbitRel
    {f g : ↥(posDef n ⊓ primitiveForms (-n))} (h : orbitRel SL(2, ℤ) _ f g) :
    PeriodPairHomothetyClass.mk (root ⟨f, inf_le_left (b := primitiveForms
        (-n)) f.property⟩).periodPair =
      PeriodPairHomothetyClass.mk
        (root ⟨g, inf_le_left (b := primitiveForms (-n)) g.property⟩).periodPair := by
  obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp h
  rw [← PeriodPairHomothetyClass.mk_periodPair_smul γ
    (root ⟨g, inf_le_left (b := primitiveForms (-n)) g.property⟩), ← root_smul]
  exact congrArg (fun z : ℍ ↦ PeriodPairHomothetyClass.mk z.periodPair)
    (congrArg root (Subtype.ext ((SubMulAction.val_smul γ g).trans
      (SubMulAction.val_smul γ _).symm)))

/-- *Complex-lattice homothety class of a proper form class*: sends
$`[f] \in \operatorname{PosDefProperClass}(n)` to the homothety class of the period pair
({name}`UpperHalfPlane.periodPair`) of {name}`root` $`f`
(equivalently, of $`\operatorname{complexOrderIdeal}(f, -n)`). -/
def posDefProperClassToHomothetyClass : PosDefProperClass n → PeriodPairHomothetyClass :=
  Quotient.lift (fun f ↦ PeriodPairHomothetyClass.mk
    (root ⟨f, inf_le_left (b := primitiveForms (-n)) f.property⟩).periodPair)
    fun _ _ ↦ homothetyClass_periodPair_root_eq_of_orbitRel n

/-- Evaluation of {name}`posDefProperClassToHomothetyClass` on a representative form. -/
@[simp] theorem posDefProperClassToHomothetyClass_mk (f : ↥(posDef n ⊓ primitiveForms (-n))) :
    posDefProperClassToHomothetyClass n (Quotient.mk _ f) =
      PeriodPairHomothetyClass.mk
        (root ⟨f, inf_le_left (b := primitiveForms (-n)) f.property⟩).periodPair := (rfl)

/-- The $`j`-invariant of {lean}`posDefProperClassToHomothetyClass n q` is
{lean}`singularModulus n q`. -/
@[simp] theorem j_posDefProperClassToHomothetyClass (q : PosDefProperClass n) :
    (posDefProperClassToHomothetyClass n q).j = singularModulus n q := by
  induction q using Quotient.inductionOn with | h f
  rw [posDefProperClassToHomothetyClass_mk, PeriodPairHomothetyClass.j_mk_periodPair,
    singularModulus_mk]

variable {n} in
/-- {name}`posDefProperClassToHomothetyClass` is injective: distinct proper classes give
non-homothetic complex lattices. -/
theorem posDefProperClassToHomothetyClass_injective :
    Function.Injective (posDefProperClassToHomothetyClass n) := fun _ _ h ↦
  singularModulus_injective
    (by simpa only [j_posDefProperClassToHomothetyClass] using
      congrArg PeriodPairHomothetyClass.j h)

/-- Every homothety class in the image of {lean}`posDefProperClassToHomothetyClass n` has left order
{lean}`QuadraticOrder.complexOrder (-n)`. -/
theorem leftOrder_posDefProperClassToHomothetyClass
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (q : PosDefProperClass n) :
    (posDefProperClassToHomothetyClass n q).leftOrder =
      QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn := by
  induction q using Quotient.inductionOn with | h f
  rw [posDefProperClassToHomothetyClass_mk, PeriodPairHomothetyClass.leftOrder_mk]
  exact leftOrder_lattice_periodPair_root_eq_complexOrder_of_isPrimitive
    ⟨f, inf_le_left (b := primitiveForms (-n)) f.property⟩
    ((mem_posDef_inf_primitiveForms n).mp f.property).2.2

/-- *Image of {name}`posDefProperClassToHomothetyClass`*: a homothety class of complex period
lattices lies in the image of {lean}`PosDefProperClass n` if and only if its left order is
$`\operatorname{complexOrder}(-n)`. -/
theorem mem_range_posDefProperClassToHomothetyClass_iff
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) {x : PeriodPairHomothetyClass} :
    x ∈ Set.range (posDefProperClassToHomothetyClass n) ↔
      x.leftOrder = QuadraticOrder.complexOrder (-n)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn := by
  refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ leftOrder_posDefProperClassToHomothetyClass n hn q, fun hx ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := PeriodPairHomothetyClass.mk_periodPair_surjective x
  rw [PeriodPairHomothetyClass.leftOrder_mk,
    leftOrder_lattice_periodPair_eq_complexOrder_iff hn] at hx
  obtain ⟨f, rfl⟩ := hx
  exact ⟨Quotient.mk _ f, rfl⟩

/-- The homothety classes of complex period lattices whose left order is the quadratic order
$`\operatorname{complexOrder}(-n)` of discriminant $`-n`. These are the classes with complex
multiplication by that order when $`n \ne 0`, the case assumed by every result about them; at
$`n = 0` the order is $`\mathbb{Z}`. -/
abbrev CMHomothetyClass (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) : Type :=
  {x : PeriodPairHomothetyClass // x.leftOrder = QuadraticOrder.complexOrder (-n)
    (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn}

/-- *Bijection between CM lattice homothety classes and proper classes of forms*: homothety
classes of period pairs with left order $`\operatorname{complexOrder}(-n)` correspond bijectively to
{lean}`PosDefProperClass n`. -/
def cmHomothetyClassEquivPosDefProperClass (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    CMHomothetyClass n hn ≃ PosDefProperClass n :=
  ((Equiv.ofInjective (posDefProperClassToHomothetyClass n)
    posDefProperClassToHomothetyClass_injective).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_range_posDefProperClassToHomothetyClass_iff n hn)).symm

/-- Inverse evaluation of {name}`cmHomothetyClassEquivPosDefProperClass` is
{name}`posDefProperClassToHomothetyClass`. -/
@[simp] theorem coe_cmHomothetyClassEquivPosDefProperClass_symm
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (q : PosDefProperClass n) :
    (((cmHomothetyClassEquivPosDefProperClass n hn).symm q) : PeriodPairHomothetyClass) =
      posDefProperClassToHomothetyClass n q := by simp [cmHomothetyClassEquivPosDefProperClass]

/-- Forward evaluation of {name}`cmHomothetyClassEquivPosDefProperClass` on the homothety class of
{lean}`q` recovers {lean}`q`. -/
@[simp] theorem cmHomothetyClassEquivPosDefProperClass_posDefProperClassToHomothetyClass
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (q : PosDefProperClass n)
    (hq : (posDefProperClassToHomothetyClass n q).leftOrder =
      QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn) :
    cmHomothetyClassEquivPosDefProperClass n hn ⟨posDefProperClassToHomothetyClass n q, hq⟩ = q :=
  (cmHomothetyClassEquivPosDefProperClass n hn).symm.injective <| by
    rw [Equiv.symm_apply_apply]; ext1
    exact (coe_cmHomothetyClassEquivPosDefProperClass_symm n hn q).symm

/-- Applying {name}`posDefProperClassToHomothetyClass` after
{name}`cmHomothetyClassEquivPosDefProperClass` recovers the underlying homothety class. -/
@[simp] theorem posDefProperClassToHomothetyClass_cmHomothetyClassEquivPosDefProperClass
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (x : CMHomothetyClass n hn) :
    posDefProperClassToHomothetyClass n (cmHomothetyClassEquivPosDefProperClass n hn x) = x.val
        := by
  simpa only [coe_cmHomothetyClassEquivPosDefProperClass_symm] using
    congrArg Subtype.val ((cmHomothetyClassEquivPosDefProperClass n hn).symm_apply_apply x)

/-- *Bijection between CM lattice homothety classes and the Picard group* of the quadratic order
of discriminant $`-n`. -/
def cmHomothetyClassEquivPic (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    CMHomothetyClass n hn ≃
      @GlobalNumberFields.Pic (QuadraticAlgebra ℚ (-((n : ℤ) : ℚ)) 0)
        (inferInstanceAs (Field (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
        (inferInstanceAs (NumberField (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
        (QuadraticOrder.numberFieldOrder (-n : ℤ) hn) :=
  (cmHomothetyClassEquivPosDefProperClass n hn).trans (posDefProperClassEquivPic n hn)

/-- {name}`cmHomothetyClassEquivPic` sends a CM homothety class to the Picard class of its
corresponding proper form class. -/
@[simp] theorem cmHomothetyClassEquivPic_apply (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (x : CMHomothetyClass n hn) :
    cmHomothetyClassEquivPic n hn x =
      posDefProperClassToPic n hn (cmHomothetyClassEquivPosDefProperClass n hn x) :=
  posDefProperClassEquivPic_apply n hn (cmHomothetyClassEquivPosDefProperClass n hn x)

/-- Inverse evaluation of {name}`cmHomothetyClassEquivPic` maps a Picard class to the homothety
class of its corresponding proper form class. -/
@[simp] theorem coe_cmHomothetyClassEquivPic_symm (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (c : @GlobalNumberFields.Pic (QuadraticAlgebra ℚ (-((n : ℤ) : ℚ)) 0)
      (inferInstanceAs (Field (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
      (inferInstanceAs (NumberField (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)))
      (QuadraticOrder.numberFieldOrder (-n : ℤ) hn)) :
    (((cmHomothetyClassEquivPic n hn).symm c) : PeriodPairHomothetyClass) =
      posDefProperClassToHomothetyClass n ((posDefProperClassEquivPic n hn).symm c) :=
  coe_cmHomothetyClassEquivPosDefProperClass_symm n hn ((posDefProperClassEquivPic n hn).symm c)

/-- *Bijection between CM lattice homothety classes and the ring class Galois group*
$`\operatorname{Gal}(H_O / \mathbb{Q}(\sqrt{-n}))`. -/
def cmHomothetyClassEquivGal (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    CMHomothetyClass n hn ≃
      Gal(ClassFieldTheory.ringClassField (QuadraticOrder.numberFieldOrder (-n) hn) /
        QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) :=
  (cmHomothetyClassEquivPosDefProperClass n hn).trans (posDefProperClassEquivGal n hn)

-- Not `@[simp]`: `Rat.intCast_neg` rewrites `((-n : ℤ) : ℚ)` in `DFunLike.coe`'s codomain.
/-- {name}`cmHomothetyClassEquivGal` sends a CM homothety class to the ring class Artin symbol of
its corresponding proper form class. -/
theorem cmHomothetyClassEquivGal_apply (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (x : CMHomothetyClass n hn) :
    cmHomothetyClassEquivGal n hn x =
      posDefProperClassEquivGal n hn (cmHomothetyClassEquivPosDefProperClass n hn x) := (rfl)

-- Not `@[simp]`: `Rat.intCast_neg` rewrites `((-n : ℤ) : ℚ)` in `Equiv.symm`'s codomain.
/-- Inverse evaluation of {name}`cmHomothetyClassEquivGal` maps an Artin element to the homothety
class of its corresponding proper form class. -/
theorem coe_cmHomothetyClassEquivGal_symm (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (σ : Gal(ClassFieldTheory.ringClassField
      (QuadraticOrder.numberFieldOrder (-n) hn)/QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) :
    (((cmHomothetyClassEquivGal n hn).symm σ) : PeriodPairHomothetyClass) =
      posDefProperClassToHomothetyClass n ((posDefProperClassEquivGal n hn).symm σ) :=
  coe_cmHomothetyClassEquivPosDefProperClass_symm n hn ((posDefProperClassEquivGal n hn).symm σ)

/-- There are finitely many homothety classes of complex period lattices with left order
$`\operatorname{complexOrder}(-n)`: they correspond to the proper classes of forms of discriminant
$`-n`. -/
instance finite_cmHomothetyClass (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    Finite (CMHomothetyClass n hn) :=
  Finite.of_equiv _ (cmHomothetyClassEquivPosDefProperClass n hn).symm

/-- The number of homothety classes of complex period lattices with left order
$`\operatorname{complexOrder}(-n)` equals $`\#\operatorname{Pic}(O_{-n})`. -/
theorem nat_card_cmHomothetyClass (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    Nat.card (CMHomothetyClass n hn) =
      Nat.card (GlobalNumberFields.Pic (QuadraticOrder.numberFieldOrder (-n) hn)) :=
  Nat.card_congr (cmHomothetyClassEquivPic n hn)

end CMDictionary

end TauCeti.BinaryQuadraticForm

namespace TauCeti.PeriodPairHomothetyClass

open TauCeti.BinaryQuadraticForm

/-- *Hilbert class polynomial characterization on homothety classes*: a homothety class {lean}`x` of
complex period lattices has left order $`\operatorname{complexOrder}(-n)` if and only if {lean}`x.j`
is a root of {lean}`hilbertClassPolynomial n`. -/
theorem leftOrder_eq_complexOrder_iff_isRoot_hilbertClassPolynomial (x : PeriodPairHomothetyClass)
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    x.leftOrder = QuadraticOrder.complexOrder (-n)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn ↔
      (hilbertClassPolynomial n).IsRoot x.j := by
  rw [← mem_range_posDefProperClassToHomothetyClass_iff n hn, isRoot_hilbertClassPolynomial_iff]
  exact ⟨fun ⟨q, h⟩ ↦ ⟨q, h ▸ (j_posDefProperClassToHomothetyClass n q).symm⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, j_injective ((j_posDefProperClassToHomothetyClass n q).trans hq)⟩⟩

end TauCeti.PeriodPairHomothetyClass

namespace TauCeti.BinaryQuadraticForm

/-- A point $`\tau \in \mathbb{H}` has
$`\operatorname{leftOrder}(\mathbb{Z} \tau + \mathbb{Z}) = \operatorname{complexOrder}(-n)` if and
only if $`j(\tau)` is a root of {lean}`hilbertClassPolynomial n`. -/
theorem leftOrder_lattice_periodPair_eq_complexOrder_iff_isRoot_hilbertClassPolynomial (n : ℕ)
    [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) {τ : ℍ} :
    τ.periodPair.lattice.leftOrder =
        QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn ↔
      (hilbertClassPolynomial n).IsRoot (ModularForm.j τ) := by
  simpa only [PeriodPairHomothetyClass.leftOrder_mk,
    PeriodPairHomothetyClass.j_mk_periodPair] using
    PeriodPairHomothetyClass.leftOrder_eq_complexOrder_iff_isRoot_hilbertClassPolynomial
      (PeriodPairHomothetyClass.mk τ.periodPair) n hn

end TauCeti.BinaryQuadraticForm

namespace WeierstrassCurve

open TauCeti TauCeti.BinaryQuadraticForm

/-- *Period-lattice multiplier-order characterization for complex Weierstrass elliptic curves*: for
an elliptic curve $`E / \mathbb{C}` and $`n > 0` with $`-n \equiv 0, 1 \pmod 4`, the period-lattice
scalar multiplier order {lean}`E.periodLattice.leftOrder` equals $`\operatorname{complexOrder}(-n)`
if and only if {lean}`E.j` is a root of {lean}`hilbertClassPolynomial n`. -/
theorem leftOrder_periodLattice_eq_complexOrder_iff_isRoot_hilbertClassPolynomial
    (E : WeierstrassCurve ℂ) [E.IsElliptic] (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    E.periodLattice.leftOrder =
        QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn ↔
      (hilbertClassPolynomial n).IsRoot E.j := by
  obtain ⟨L, C, -, rfl⟩ := E.exists_periodPair_variableChange_smul_eq
  simpa using
    (PeriodPairHomothetyClass.mk L).leftOrder_eq_complexOrder_iff_isRoot_hilbertClassPolynomial n
      hn

end WeierstrassCurve

namespace TauCeti.BinaryQuadraticForm

/-! ### Uniqueness of the CM discriminant from a singular modulus -/

section Uniqueness

/-- *A singular modulus uniquely determines the discriminant of its CM order*: if
{lean}`singularModulus m q₁ = singularModulus n q₂`, then $`m = n`. -/
theorem eq_of_singularModulus_eq {m n : ℕ} [NeZero m] [NeZero n]
    {q₁ : PosDefProperClass m} {q₂ : PosDefProperClass n}
    (h : singularModulus m q₁ = singularModulus n q₂) : m = n := by
  obtain ⟨f₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨f₂, rfl⟩ := Quotient.exists_rep q₂
  have hm : (-m : ℤ) % 4 = 0 ∨ (-m : ℤ) % 4 = 1 :=
    ((mem_posDef_inf_primitiveForms m).mp f₁.property).1 ▸ f₁.val.discrim_emod_four_eq_zero_or_one
  have hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1 :=
    ((mem_posDef_inf_primitiveForms n).mp f₂.property).1 ▸ f₂.val.discrim_emod_four_eq_zero_or_one
  have hx : posDefProperClassToHomothetyClass m (Quotient.mk _ f₁) =
      posDefProperClassToHomothetyClass n (Quotient.mk _ f₂) :=
    PeriodPairHomothetyClass.j_injective
      (by simpa only [j_posDefProperClassToHomothetyClass] using h)
  have hord := congrArg PeriodPairHomothetyClass.leftOrder hx
  rw [leftOrder_posDefProperClassToHomothetyClass m hm,
    leftOrder_posDefProperClassToHomothetyClass n hn] at hord
  have := QuadraticOrder.complexOrder_eq_iff.mp hord; omega

/-- *Hilbert class polynomials of distinct discriminants share no roots*: if $`z \in \mathbb{C}` is
a root of both {lean}`hilbertClassPolynomial m` and {lean}`hilbertClassPolynomial n`, then $`m = n`.
-/
theorem eq_of_isRoot_hilbertClassPolynomial {m n : ℕ} [NeZero m] [NeZero n] {z : ℂ}
    (hm : (hilbertClassPolynomial m).IsRoot z) (hn : (hilbertClassPolynomial n).IsRoot z) :
    m = n := by
  obtain ⟨q₁, rfl⟩ := (isRoot_hilbertClassPolynomial_iff m).mp hm
  obtain ⟨q₂, hq₂⟩ := (isRoot_hilbertClassPolynomial_iff n).mp hn
  exact eq_of_singularModulus_eq hq₂.symm

/-- *Hilbert class polynomials of distinct discriminants are coprime* in $`\mathbb{C}[X]`. -/
theorem isCoprime_hilbertClassPolynomial_of_ne {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≠ n) :
    IsCoprime (hilbertClassPolynomial m) (hilbertClassPolynomial n) := by
  have := Fintype.ofFinite (PosDefProperClass m); have := Fintype.ofFinite (PosDefProperClass n)
  rw [hilbertClassPolynomial_eq_prod, hilbertClassPolynomial_eq_prod]
  exact IsCoprime.prod_left fun q₁ _ ↦ IsCoprime.prod_right fun q₂ _ ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr fun heq ↦ hmn (eq_of_singularModulus_eq heq)).isUnit

end Uniqueness

/-! ### Canonical CM point $`\tau_D` and rescaled CM point $`f \cdot \tau_D` -/

section CanonicalCMPoint

/-- Middle coefficient $`B \in \{0, -3\}` of {lean}`cmForm D`: $`0` when $`D \equiv 0 \pmod 4`, and
$`-3` whenever $`D \not\equiv 0 \pmod 4` (in particular when $`D \equiv 1 \pmod 4`). -/
def cmTraceCoeff (D : ℤ) : ℤ := if D % 4 = 0 then 0 else -3

/-- Definitional expansion of {name}`cmTraceCoeff`. -/
theorem cmTraceCoeff_def (D : ℤ) : cmTraceCoeff D = if D % 4 = 0 then 0 else -3 := (rfl)

/-- When {lean}`D % 4 = 0`, {lean}`cmTraceCoeff D = 0`. -/
theorem cmTraceCoeff_of_emod_four_eq_zero {D : ℤ} (h : D % 4 = 0) : cmTraceCoeff D = 0 := by
  simp [cmTraceCoeff, h]

/-- When {lean}`D % 4 ≠ 0`, {lean}`cmTraceCoeff D = -3`. -/
theorem cmTraceCoeff_of_emod_four_ne_zero {D : ℤ} (h : D % 4 ≠ 0) : cmTraceCoeff D = -3 := by
  simp [cmTraceCoeff, h]

/-- When {lean}`D % 4 = 1`, {lean}`cmTraceCoeff D = -3`. -/
theorem cmTraceCoeff_of_emod_four_eq_one {D : ℤ} (h : D % 4 = 1) : cmTraceCoeff D = -3 :=
  cmTraceCoeff_of_emod_four_ne_zero (by omega)

/-- {lean}`cmTraceCoeff D` is always $`0` or $`-3`. -/
theorem cmTraceCoeff_eq_zero_or_neg_three (D : ℤ) :
    cmTraceCoeff D = 0 ∨ cmTraceCoeff D = -3 := by
  unfold cmTraceCoeff; split_ifs <;> simp

/-- Integer quotient $`(\operatorname{cmTraceCoeff}(D)^2 - D) / 4`; exact when
$`D \equiv 0, 1 \pmod 4` ({forward}`four_mul_cmNormCoeff`), giving the constant term of
$`\tau_D^2 + B \tau_D + C = 0` for $`D < 0`. -/
def cmNormCoeff (D : ℤ) : ℤ := ((cmTraceCoeff D) ^ 2 - D) / 4

/-- Definitional expansion of {name}`cmNormCoeff`. -/
theorem cmNormCoeff_def (D : ℤ) : cmNormCoeff D = ((cmTraceCoeff D) ^ 2 - D) / 4 := (rfl)

/-- When {lean}`D % 4 = 0`, {lean}`cmNormCoeff D = -D / 4`. -/
theorem cmNormCoeff_of_emod_four_eq_zero {D : ℤ} (h : D % 4 = 0) : cmNormCoeff D = -D / 4 := by
  simp [cmNormCoeff, cmTraceCoeff_of_emod_four_eq_zero h]

/-- When {lean}`D % 4 ≠ 0`, {lean}`cmNormCoeff D = (9 - D) / 4`. -/
theorem cmNormCoeff_of_emod_four_ne_zero {D : ℤ} (h : D % 4 ≠ 0) :
    cmNormCoeff D = (9 - D) / 4 := by
  rw [cmNormCoeff, cmTraceCoeff_of_emod_four_ne_zero h]; norm_num

/-- When {lean}`D % 4 = 1`, {lean}`cmNormCoeff D = (9 - D) / 4`. -/
theorem cmNormCoeff_of_emod_four_eq_one {D : ℤ} (h : D % 4 = 1) : cmNormCoeff D = (9 - D) / 4 :=
  cmNormCoeff_of_emod_four_ne_zero (by omega)

/-- For $`D \equiv 0, 1 \pmod 4`,
$`4 \cdot \operatorname{cmNormCoeff}(D) = \operatorname{cmTraceCoeff}(D)^2 - D`. -/
theorem four_mul_cmNormCoeff {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    4 * cmNormCoeff D = (cmTraceCoeff D) ^ 2 - D := by
  refine Int.mul_ediv_cancel' ?_
  rcases hD with h0 | h1
  · rw [cmTraceCoeff_of_emod_four_eq_zero h0]; omega
  · rw [cmTraceCoeff_of_emod_four_eq_one h1]; omega

/-- For $`D \equiv 0, 1 \pmod 4`, the quadratic algebra
{lean}`QuadraticAlgebra ℤ (-cmNormCoeff D) (-cmTraceCoeff D)`, whose generator $`\omega` satisfies
$`\omega^2 + B \omega + C = 0` like $`\tau_D`, has discriminant {lean}`D`. -/
theorem discr_neg_cmNormCoeff_neg_cmTraceCoeff {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    QuadraticAlgebra.discr (-cmNormCoeff D) (-cmTraceCoeff D) = D := by
  rw [QuadraticAlgebra.discr_def]
  linear_combination -four_mul_cmNormCoeff hD

/-- Monic form
$`x^2 + \operatorname{cmTraceCoeff}(D) \cdot x(y) + \operatorname{cmNormCoeff}(D) \cdot y^2`
(totalized on $`\mathbb{Z}`); has discriminant {lean}`D` when $`D \equiv 0, 1 \pmod 4`, and is
positive definite with root $`\tau_D` when $`D < 0` and $`D \equiv 0, 1 \pmod 4`. -/
def cmForm (D : ℤ) : BinaryQuadraticForm ℤ := ⟨1, cmTraceCoeff D, cmNormCoeff D⟩

/-- Leading coefficient of {lean}`cmForm D`. -/
@[simp] theorem cmForm_a (D : ℤ) : (cmForm D).a = 1 := (rfl)

/-- Middle coefficient of {lean}`cmForm D`. -/
@[simp] theorem cmForm_b (D : ℤ) : (cmForm D).b = cmTraceCoeff D := (rfl)

/-- Last coefficient of {lean}`cmForm D`. -/
@[simp] theorem cmForm_c (D : ℤ) : (cmForm D).c = cmNormCoeff D := (rfl)

/-- For $`D \equiv 0, 1 \pmod 4`, {lean}`cmForm D` has discriminant {lean}`D`. -/
theorem discrim_cmForm {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) : (cmForm D).discrim = D := by
  have h4 := four_mul_cmNormCoeff hD
  rw [discrim_def, discrim, cmForm_a, cmForm_b, cmForm_c]; linear_combination -h4

/-- {lean}`cmForm D` is primitive. -/
@[simp] theorem isPrimitive_cmForm (D : ℤ) : (cmForm D).IsPrimitive :=
  isPrimitive_of_linearCombination_eq_one _ 1 0 0 (by simp)

/-- For $`n > 0` with $`-n \equiv 0, 1 \pmod 4`, {lean}`cmForm (-n)` is primitive positive definite
of discriminant $`-n`. -/
theorem cmForm_mem_posDef_inf_primitiveForms (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    cmForm (-n) ∈ posDef n ⊓ primitiveForms (-n) :=
  (mem_posDef_inf_primitiveForms n).mpr ⟨discrim_cmForm hn, by simp, isPrimitive_cmForm _⟩

/-- *Canonical CM point $`\tau_D \in \mathbb{H}`* for $`D < 0`: $`i \sqrt{-D} / 2` when
$`D \equiv 0 \pmod 4`, and $`(3 + i \sqrt{-D}) / 2` when $`D \not\equiv 0 \pmod 4` (in particular
for $`D \equiv 1 \pmod 4`). -/
def cmPoint (D : ℤ) (hD0 : D < 0) : ℍ :=
  ⟨⟨-(cmTraceCoeff D : ℝ) / 2, √(-(D : ℝ)) / 2⟩,
    half_pos (Real.sqrt_pos.mpr (neg_pos.mpr (Int.cast_lt_zero.mpr hD0)))⟩

/-- Real part of {lean}`cmPoint D hD0`. -/
@[simp] theorem re_cmPoint (D : ℤ) (hD0 : D < 0) :
    (cmPoint D hD0).re = -(cmTraceCoeff D : ℝ) / 2 := (rfl)

/-- Imaginary part of {lean}`cmPoint D hD0`. -/
@[simp] theorem im_cmPoint (D : ℤ) (hD0 : D < 0) : (cmPoint D hD0).im = √(-(D : ℝ)) / 2 := (rfl)

/-- Complex value of {lean}`cmPoint D hD0`. -/
theorem coe_cmPoint (D : ℤ) (hD0 : D < 0) :
    (cmPoint D hD0 : ℂ) = (-(cmTraceCoeff D : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2 := by
  simp [← (cmPoint D hD0).re_add_im, add_div, mul_div_right_comm]

/-- When {lean}`D % 4 = 0`, $`\operatorname{cmPoint}(D, \mathit{hD0}) = i \sqrt{-D} / 2`. -/
theorem coe_cmPoint_of_emod_four_eq_zero {D : ℤ} (hD0 : D < 0) (h0 : D % 4 = 0) :
    (cmPoint D hD0 : ℂ) = (√(-(D : ℝ)) : ℂ) * I / 2 := by
  simp [coe_cmPoint, cmTraceCoeff_of_emod_four_eq_zero h0]

/-- When {lean}`D % 4 = 1`, $`\operatorname{cmPoint}(D, \mathit{hD0}) = (3 + i \sqrt{-D}) / 2`. -/
theorem coe_cmPoint_of_emod_four_eq_one {D : ℤ} (hD0 : D < 0) (h1 : D % 4 = 1) :
    (cmPoint D hD0 : ℂ) = (3 + (√(-(D : ℝ)) : ℂ) * I) / 2 := by
  rw [coe_cmPoint, cmTraceCoeff_of_emod_four_eq_one h1]; norm_num

/-- *Monic integral quadratic satisfied by $`\tau_D`* for $`D < 0` with $`D \equiv 0, 1 \pmod 4`. -/
theorem cmPoint_quadratic {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (cmPoint D hD0 : ℂ) ^ 2 + cmTraceCoeff D * (cmPoint D hD0 : ℂ) + cmNormCoeff D = 0 := by
  have h4 : (4 : ℂ) * (cmNormCoeff D : ℂ) = (cmTraceCoeff D : ℂ) ^ 2 - D := by
    exact_mod_cast four_mul_cmNormCoeff hD
  have hs : (√(-(D : ℝ)) : ℂ) * (√(-(D : ℝ)) : ℂ) = -(D : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (neg_nonneg.mpr (Int.cast_nonpos.mpr hD0.le))]
    push_cast; ring
  have hsqrt : ((√(-(D : ℝ)) : ℂ) * I) ^ 2 = D := by
    linear_combination (I * I) * hs - I_mul_I * (D : ℂ)
  rw [coe_cmPoint]; linear_combination (hsqrt + h4) / 4

/-- {lean}`cmPoint D hD0` equals
{lean}`QuadraticOrder.complexGenerator D - (D + cmTraceCoeff D) / 2`. -/
theorem coe_cmPoint_eq_complexGenerator_sub {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (cmPoint D hD0 : ℂ) =
      QuadraticOrder.complexGenerator D - (((D + cmTraceCoeff D) / 2 : ℤ) : ℂ) := by
  have hdiv : (2 : ℤ) ∣ D + cmTraceCoeff D := by
    rcases hD with h0 | h1
    · rw [cmTraceCoeff_of_emod_four_eq_zero h0]; omega
    · rw [cmTraceCoeff_of_emod_four_eq_one h1]; omega
  have h2 : (2 : ℂ) * (((D + cmTraceCoeff D) / 2 : ℤ) : ℂ) = (D : ℂ) + cmTraceCoeff D := by
    exact_mod_cast Int.mul_ediv_cancel' hdiv
  rw [coe_cmPoint, QuadraticOrder.complexGenerator_def]; linear_combination h2 / 2

/-- *Rescaled CM point $`f \cdot \tau_D \in \mathbb{H}`* ($`f > 0`): spans the suborder
$`\operatorname{complexOrder}(f^2(D))` of index {lean}`f` in $`\operatorname{complexOrder}(D)` for
$`D \equiv 0, 1 \pmod 4` (conductor {lean}`f` when {lean}`D` is fundamental). -/
def cmPointOfIndex (D : ℤ) (hD0 : D < 0) (f : ℕ) [NeZero f] : ℍ :=
  ⟨(f : ℂ) * (cmPoint D hD0 : ℂ), by
    simpa [mul_im, coe_im] using
      mul_pos (Nat.cast_pos.mpr (NeZero.pos f)) (cmPoint D hD0).im_pos⟩

/-- Coercion of {lean}`cmPointOfIndex D hD0 f` to $`\mathbb{C}` is $`f \cdot \tau_D`. -/
@[simp] theorem coe_cmPointOfIndex (D : ℤ) (hD0 : D < 0) (f : ℕ) [NeZero f] :
    (cmPointOfIndex D hD0 f : ℂ) = (f : ℂ) * (cmPoint D hD0 : ℂ) := (rfl)

/-- Real part of {lean}`cmPointOfIndex D hD0 f`. -/
@[simp] theorem re_cmPointOfIndex (D : ℤ) (hD0 : D < 0) (f : ℕ) [NeZero f] :
    (cmPointOfIndex D hD0 f).re = -(f : ℝ) * (cmTraceCoeff D : ℝ) / 2 := by
  rw [← coe_re, coe_cmPointOfIndex]
  simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, coe_re, re_cmPoint]; ring

/-- Imaginary part of {lean}`cmPointOfIndex D hD0 f`. -/
@[simp] theorem im_cmPointOfIndex (D : ℤ) (hD0 : D < 0) (f : ℕ) [NeZero f] :
    (cmPointOfIndex D hD0 f).im = (f : ℝ) * √(-(D : ℝ)) / 2 := by
  rw [← coe_im, coe_cmPointOfIndex]
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero, coe_im, im_cmPoint]; ring

/-- At $`f = 1`, {lean}`cmPointOfIndex D hD0 1` equals {lean}`cmPoint D hD0`. -/
@[simp] theorem cmPointOfIndex_one (D : ℤ) (hD0 : D < 0) :
    cmPointOfIndex D hD0 1 = cmPoint D hD0 := by ext1; simp

/-- *Monic integral quadratic satisfied by $`f \cdot \tau_D`* for $`D < 0` with
$`D \equiv 0, 1 \pmod 4`. -/
theorem cmPointOfIndex_quadratic {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (f : ℕ) [NeZero f] :
    (cmPointOfIndex D hD0 f : ℂ) ^ 2 +
      (((f : ℤ) * cmTraceCoeff D : ℤ) : ℂ) * (cmPointOfIndex D hD0 f : ℂ) +
      (((f : ℤ) ^ 2 * cmNormCoeff D : ℤ) : ℂ) = 0 := by
  rw [coe_cmPointOfIndex]; push_cast
  linear_combination (f : ℂ) ^ 2 * cmPoint_quadratic hD0 hD

/-- *The period lattice $`\mathbb{Z} \cdot (f \tau_D) + \mathbb{Z}` equals
$`\operatorname{complexOrder}(f^2(D))`*. -/
theorem lattice_periodPair_cmPointOfIndex {D : ℤ} (hD0 : D < 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ) [NeZero f] :
    (cmPointOfIndex D hD0 f).periodPair.lattice =
      Subalgebra.toSubmodule (QuadraticOrder.complexOrder ((f : ℤ) ^ 2 * D)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0.le)
        (Int.sq_mul_emod_four_eq_zero_or_one hD f)) := by
  ext z
  rw [PeriodPair.mem_lattice, Subalgebra.mem_toSubmodule,
    QuadraticOrder.mem_complexOrder_sq_mul_iff hD0.le hD f]
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one, coe_cmPointOfIndex,
    coe_cmPoint_eq_complexGenerator_sub hD0 hD]
  set q : ℤ := (D + cmTraceCoeff D) / 2
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨n - m * f * q, m, by rw [← h]; push_cast; ring⟩,
    fun ⟨m, k, h⟩ ↦ ⟨k, m + k * f * q, by rw [h]; push_cast; ring⟩⟩

/-- *The multiplier order of $`\mathbb{Z} \cdot (f \tau_D) + \mathbb{Z}` is
$`\operatorname{complexOrder}(f^2(D))`*, the suborder of index {lean}`f` in
$`\operatorname{complexOrder}(D)` (and of conductor {lean}`f` when {lean}`D` is a negative
fundamental discriminant). -/
theorem leftOrder_lattice_periodPair_cmPointOfIndex {D : ℤ} (hD0 : D < 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℕ) [NeZero f] :
    (cmPointOfIndex D hD0 f).periodPair.lattice.leftOrder =
      QuadraticOrder.complexOrder ((f : ℤ) ^ 2 * D)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0.le)
        (Int.sq_mul_emod_four_eq_zero_or_one hD f) := by
  rw [lattice_periodPair_cmPointOfIndex hD0 hD f, Subalgebra.leftOrder_toSubmodule]

/-- Under every complex embedding of an imaginary quadratic field {lean}`K` of discriminant $`D`,
the order $`\mathbb{Z} + f \mathcal{O}_K` maps onto the period lattice
$`\mathbb{Z} \cdot (f \tau_D) + \mathbb{Z}`. -/
theorem toSubmodule_map_toSubalgebra_intAddMulOrder_eq_lattice_periodPair_cmPointOfIndex
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (f : ℕ) [NeZero f] (φ : K →+* ℂ) :
    Subalgebra.toSubmodule
        (((GlobalNumberFields.intAddMulOrder K f).toSubalgebra).map φ.toIntAlgHom) =
      (cmPointOfIndex (NumberField.discr K) hD0 f).periodPair.lattice := by
  rw [QuadraticOrder.map_toSubalgebra_intAddMulOrder_eq_complexOrder hK hD0.le f φ,
    lattice_periodPair_cmPointOfIndex hD0 (NumberField.discr_emod_four_eq_zero_or_one K)]

/-- An element {lean}`α` of an imaginary quadratic field {lean}`K` of discriminant $`D` multiplies
the period lattice $`\mathbb{Z} \cdot (f \tau_D) + \mathbb{Z}` into itself, under either complex
embedding {lean}`φ`, exactly when {lean}`α` belongs to the order $`\mathbb{Z} + f \mathcal{O}_K`. -/
theorem mul_mem_lattice_periodPair_cmPointOfIndex_iff
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (f : ℕ) [NeZero f] (φ : K →+* ℂ) (α : K) :
    (∀ z ∈ (cmPointOfIndex (NumberField.discr K) hD0 f).periodPair.lattice,
      φ α * z ∈ (cmPointOfIndex (NumberField.discr K) hD0 f).periodPair.lattice) ↔
      α ∈ (GlobalNumberFields.intAddMulOrder K f).toSubalgebra := by
  rw [← Submodule.mem_leftOrder_iff, leftOrder_lattice_periodPair_cmPointOfIndex hD0
      (NumberField.discr_emod_four_eq_zero_or_one K),
    ← QuadraticOrder.map_toSubalgebra_intAddMulOrder_eq_complexOrder hK hD0.le f φ,
    Subalgebra.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ ↦ φ.injective h ▸ hx, fun h ↦ ⟨α, h, rfl⟩⟩

/-- {name}`UpperHalfPlane.quadraticOrder` at {lean}`cmPointOfIndex D hD0 f` agrees with
$`\operatorname{complexOrder}(f^2(D))`. -/
theorem quadraticOrder_cmPointOfIndex {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (f : ℕ) [NeZero f] :
    (cmPointOfIndex D hD0 f).quadraticOrder (cmPointOfIndex_quadratic hD0 hD f) =
      QuadraticOrder.complexOrder ((f : ℤ) ^ 2 * D)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hD0.le)
        (Int.sq_mul_emod_four_eq_zero_or_one hD f) := by
  rw [← UpperHalfPlane.leftOrder_lattice_periodPair_eq_quadraticOrder]
  exact leftOrder_lattice_periodPair_cmPointOfIndex hD0 hD f

/-- *The period lattice $`\mathbb{Z} \cdot \tau_D + \mathbb{Z}` equals
$`\operatorname{complexOrder}(D)`* on the nose. -/
theorem lattice_periodPair_cmPoint {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (cmPoint D hD0).periodPair.lattice =
      Subalgebra.toSubmodule (QuadraticOrder.complexOrder D hD0.le hD) := by
  rw [← cmPointOfIndex_one D hD0, lattice_periodPair_cmPointOfIndex hD0 hD 1]
  exact congrArg Subalgebra.toSubmodule (QuadraticOrder.complexOrder_eq_iff.mpr (by simp))

/-- *The multiplier order of $`\mathbb{Z} \cdot \tau_D + \mathbb{Z}` is
$`\operatorname{complexOrder}(D)`.* -/
theorem leftOrder_lattice_periodPair_cmPoint {D : ℤ} (hD0 : D < 0)
    (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (cmPoint D hD0).periodPair.lattice.leftOrder = QuadraticOrder.complexOrder D hD0.le hD := by
  rw [lattice_periodPair_cmPoint hD0 hD, Subalgebra.leftOrder_toSubmodule]

/-- {name}`UpperHalfPlane.quadraticOrder` at {lean}`cmPoint D hD0` agrees with
$`\operatorname{complexOrder}(D)`. -/
theorem quadraticOrder_cmPoint {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (cmPoint D hD0).quadraticOrder (cmPoint_quadratic hD0 hD) =
      QuadraticOrder.complexOrder D hD0.le hD := by
  rw [← UpperHalfPlane.leftOrder_lattice_periodPair_eq_quadraticOrder,
    leftOrder_lattice_periodPair_cmPoint]

/-- At $`D = -n`, {lean}`cmPoint (-n)` is the root of {lean}`cmForm (-n)`. -/
theorem cmPoint_neg_natCast_eq_root_cmForm (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    cmPoint (-n) (Int.neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n))) =
      root ⟨cmForm (-n), inf_le_left (b := primitiveForms (-n))
        (cmForm_mem_posDef_inf_primitiveForms n hn)⟩ := by
  rw [eq_root_iff]
  simpa only [cmForm_a, cmForm_b, cmForm_c, Int.cast_one, one_mul] using
    cmPoint_quadratic (Int.neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n))) hn

/-- For $`D \equiv 0, 1 \pmod 4`, {lean}`cmForm D` is properly
$`\operatorname{SL}(2, \mathbb{Z})`-equivalent to {lean}`principalForm D`. -/
theorem exists_smul_principalForm_eq_cmForm {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ∃ γ : SL(2, ℤ), γ • principalForm D = cmForm D := by
  rcases hD with h0 | h1
  · refine ⟨1, ?_⟩
    have h2 : D % 2 = 0 := by omega
    ext <;> simp [cmTraceCoeff_of_emod_four_eq_zero h0, cmNormCoeff_of_emod_four_eq_zero h0, h2]
  · refine ⟨_root_.ModularGroup.T ^ (2 : ℤ), ?_⟩
    have h2 : D % 2 = 1 := by omega
    rw [T_zpow_smul]
    ext <;> simp [cmTraceCoeff_of_emod_four_eq_one h1, cmNormCoeff_of_emod_four_eq_one h1, h2]
    omega

/-- *The $`j`-invariant of {lean}`cmPoint (-n)` is the principal singular modulus*, hence a root of
{lean}`hilbertClassPolynomial n`. -/
theorem j_cmPoint_neg_natCast (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    ModularForm.j (cmPoint (-n) (Int.neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n)))) =
      singularModulus n (Quotient.mk _
        ⟨principalForm (-n), principalForm_mem_posDef_inf_primitiveForms n hn⟩) := by
  obtain ⟨γ, hγ⟩ := exists_smul_principalForm_eq_cmForm hn
  rw [cmPoint_neg_natCast_eq_root_cmForm n hn, singularModulus_mk]
  let p : posDef n := ⟨principalForm (-n), inf_le_left (b := primitiveForms (-n))
    (principalForm_mem_posDef_inf_primitiveForms n hn)⟩
  have hsub : (⟨cmForm (-n), inf_le_left (b := primitiveForms (-n))
      (cmForm_mem_posDef_inf_primitiveForms n hn)⟩ : posDef n) = γ • p :=
    Subtype.ext (hγ.symm.trans (SubMulAction.val_smul γ p).symm)
  rw [hsub, root_smul, ModularForm.j_smul_SL2Z]

/-- *$`j(f \cdot \tau_D)` is real* for every $`D < 0` and positive {lean}`f`. -/
@[simp] theorem im_j_cmPointOfIndex {D : ℤ} (hD0 : D < 0) (f : ℕ) [NeZero f] :
    (ModularForm.j (cmPointOfIndex D hD0 f)).im = 0 :=
  ModularForm.im_j_eq_zero_of_two_mul_re_eq_intCast (k := -(f : ℤ) * cmTraceCoeff D)
    (by rw [re_cmPointOfIndex]; push_cast; ring)

/-- *$`j(\tau_D)` is real* for every $`D < 0`. -/
@[simp] theorem im_j_cmPoint {D : ℤ} (hD0 : D < 0) : (ModularForm.j (cmPoint D hD0)).im = 0 := by
  rw [← cmPointOfIndex_one D hD0, im_j_cmPointOfIndex]

end CanonicalCMPoint

/-! ### The ring of integers in the basis $`(\tau_D, 1)` -/

section CMPointModel

open scoped _root_.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- *The image of {lean}`𝓞 K` is $`\mathbb{Z} \tau_D + \mathbb{Z}`.* Under any complex embedding
{lean}`φ` of an imaginary quadratic field {lean}`K` of discriminant $`D`, a complex number is the
image of an algebraic integer exactly when it is $`t + s \tau_D` for integers $`s, t`. -/
theorem exists_map_ringOfIntegers_eq_iff (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ) (z : ℂ) :
    (∃ x : 𝓞 K, φ x = z) ↔ ∃ s t : ℤ, (t : ℂ) + s * cmPoint (NumberField.discr K) hD0 = z := by
  have h := toSubmodule_map_toSubalgebra_intAddMulOrder_eq_lattice_periodPair_cmPointOfIndex
    hK hD0 1 φ
  rw [cmPointOfIndex_one] at h
  have hz : z ∈ (cmPoint (NumberField.discr K) hD0).periodPair.lattice ↔ ∃ x : 𝓞 K, φ x = z := by
    simp only [← h, Subalgebra.mem_toSubmodule, Subalgebra.mem_map,
      GlobalNumberFields.NumberFieldOrder.mem_intAddMulOrder, Nat.cast_one, one_mul]
    refine ⟨fun ⟨_, ⟨m, y, rfl⟩, hxz⟩ ↦ ⟨m + y, by simpa using hxz⟩, fun ⟨x, hxz⟩ ↦
      ⟨x, ⟨0, x, by simp⟩, hxz⟩⟩
  rw [← hz, PeriodPair.mem_lattice]
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨m, n, by rw [← h]; ring⟩, fun ⟨s, t, h⟩ ↦ ⟨s, t, by rw [← h]; ring⟩⟩

omit [NumberField K] in
/-- Composing the inclusion of {lean}`𝓞 K` with a field embedding is injective. -/
private theorem map_coe_injective (φ : K →+* ℂ) : Function.Injective fun x : 𝓞 K ↦ φ x :=
  φ.injective.comp NumberField.RingOfIntegers.coe_injective

/-- $`\tau_D` is the image of an algebraic integer. -/
private theorem exists_map_eq_cmPoint (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ) :
    ∃ x : 𝓞 K, φ x = cmPoint (NumberField.discr K) hD0 :=
  (exists_map_ringOfIntegers_eq_iff hK hD0 φ _).mpr ⟨1, 0, by simp⟩

/-- The algebraic integer sent to $`\tau_D` satisfies $`x^2 + B x + C = 0`. -/
private theorem cmPointPreimage_mul_self (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ) :
    (exists_map_eq_cmPoint hK hD0 φ).choose * (exists_map_eq_cmPoint hK hD0 φ).choose =
      (-cmNormCoeff (NumberField.discr K)) • 1 +
        (-cmTraceCoeff (NumberField.discr K)) • (exists_map_eq_cmPoint hK hD0 φ).choose := by
  apply map_coe_injective φ
  have hq := cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K)
  simp only [zsmul_eq_mul, mul_one]
  push_cast
  simp only [map_mul, map_add, map_neg, map_intCast, (exists_map_eq_cmPoint hK hD0 φ).choose_spec]
  linear_combination hq

/-- The $`\mathbb{Z}`-algebra map $`\mathbb{Z}[\omega] \to \mathcal{O} K` sending $`\omega` to the
algebraic integer above $`\tau_D`. -/
private noncomputable def cmPointLift (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ) :
    QuadraticAlgebra ℤ (-cmNormCoeff (NumberField.discr K)) (-cmTraceCoeff (NumberField.discr K))
      →ₐ[ℤ] 𝓞 K :=
  QuadraticAlgebra.lift ⟨_, cmPointPreimage_mul_self hK hD0 φ⟩

private theorem map_cmPointLift (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ)
    (z : QuadraticAlgebra ℤ (-cmNormCoeff (NumberField.discr K))
      (-cmTraceCoeff (NumberField.discr K))) :
    φ (cmPointLift hK hD0 φ z) = z.re + z.im * cmPoint (NumberField.discr K) hD0 := by
  simp [cmPointLift, (exists_map_eq_cmPoint hK hD0 φ).choose_spec]

private theorem cmPointLift_bijective (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ) : Function.Bijective (cmPointLift hK hD0 φ) := by
  refine ⟨fun z w h ↦ ?_, fun y ↦ ?_⟩
  · have h' := congrArg (fun x : 𝓞 K ↦ φ x) h
    simp only [map_cmPointLift] at h'
    have him : (z.im : ℝ) * (cmPoint (NumberField.discr K) hD0).im =
        w.im * (cmPoint (NumberField.discr K) hD0).im := by
      simpa using congrArg Complex.im h'
    have him' : z.im = w.im := by
      exact_mod_cast mul_right_cancel₀ (cmPoint (NumberField.discr K) hD0).im_pos.ne' him
    have hre : z.re = w.re := by
      rw [him'] at h'
      exact_mod_cast add_right_cancel h'
    exact QuadraticAlgebra.ext hre him'
  · obtain ⟨s, t, h⟩ := (exists_map_ringOfIntegers_eq_iff hK hD0 φ (φ y)).mp ⟨y, rfl⟩
    exact ⟨⟨t, s⟩, map_coe_injective φ (by simp [map_cmPointLift, h])⟩

/-- *The ring of integers in the basis $`(\tau_D, 1)`.* For an imaginary quadratic field {lean}`K`
of discriminant $`D` and a complex embedding {lean}`φ`, the ring isomorphism
$`\mathcal{O}_K \simeq_{+*} \operatorname{QuadraticAlgebra}(\mathbb{Z}, -C, -B)` sending the
algebraic integer $`\varphi^{-1}(\tau_D)` to $`\omega`, where $`\tau_D = \operatorname{cmPoint}(D)`
has minimal polynomial $`X^2 + B X + C` ({forward_lean}`B = cmTraceCoeff D`,
$`C = \operatorname{cmNormCoeff}(D)`). It is characterized by
$`\varphi(\operatorname{cmPointRingEquiv}(\mathit{hK}, \mathit{hD0}, \varphi)^{-1}(t + s \omega)) = t + s \tau_D`
({forward}`map_coe_cmPointRingEquiv_symm`). -/
noncomputable def cmPointRingEquiv (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ) :
    𝓞 K ≃+* QuadraticAlgebra ℤ (-cmNormCoeff (NumberField.discr K))
      (-cmTraceCoeff (NumberField.discr K)) :=
  (RingEquiv.ofBijective (cmPointLift hK hD0 φ) (cmPointLift_bijective hK hD0 φ)).symm

/-- Under {lean}`φ`, the algebraic integer with coordinates $`t + s \omega` is $`t + s \tau_D`. -/
@[simp]
theorem map_coe_cmPointRingEquiv_symm (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ)
    (z : QuadraticAlgebra ℤ (-cmNormCoeff (NumberField.discr K))
      (-cmTraceCoeff (NumberField.discr K))) :
    φ ((cmPointRingEquiv hK hD0 φ).symm z) = z.re + z.im * cmPoint (NumberField.discr K) hD0 :=
  map_cmPointLift hK hD0 φ z

/-- The coordinates of {lean}`x` in the basis $`(1, \tau_D)` determine {lean}`x`:
{lean}`cmPointRingEquiv hK hD0 φ x = z` exactly when
$`\varphi(x) = \operatorname{re}(z) + \operatorname{im}(z) \tau_D`. -/
theorem cmPointRingEquiv_apply_eq_iff (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ) {x : 𝓞 K}
    {z : QuadraticAlgebra ℤ (-cmNormCoeff (NumberField.discr K))
      (-cmTraceCoeff (NumberField.discr K))} :
    cmPointRingEquiv hK hD0 φ x = z ↔ φ x = z.re + z.im * cmPoint (NumberField.discr K) hD0 := by
  rw [← map_coe_cmPointRingEquiv_symm hK hD0 φ z, (map_coe_injective φ).eq_iff]
  exact ((cmPointRingEquiv hK hD0 φ).toEquiv.eq_symm_apply).symm

/-- *Multiplication matrices on the lattice $`\mathbb{Z} \tau_D + \mathbb{Z}`.* Multiplication by
$`\alpha = \varphi(\operatorname{cmPointRingEquiv}(\mathit{hK}, \mathit{hD0}, \varphi)^{-1}(z))`
sends $`m \tau_D + n` to $`m' \tau_D + n'`, where $`(m', n') = (m, n) M` for the multiplication
matrix $`M` = {lean}`z.periodMulMatrix`; for $`z = t + s \omega` this is
$`\begin{pmatrix} t - B s & -C s \\ s & t \end{pmatrix}`. -/
theorem map_coe_cmPointRingEquiv_symm_mul (hK : Module.finrank ℚ K = 2)
    (hD0 : NumberField.discr K < 0) (φ : K →+* ℂ)
    (z : QuadraticAlgebra ℤ (-cmNormCoeff (NumberField.discr K))
      (-cmTraceCoeff (NumberField.discr K))) (m n : ℂ) :
    φ ((cmPointRingEquiv hK hD0 φ).symm z) * (m * cmPoint (NumberField.discr K) hD0 + n) =
      (m * z.periodMulMatrix 0 0 + n * z.periodMulMatrix 1 0) *
          cmPoint (NumberField.discr K) hD0 +
        (m * z.periodMulMatrix 0 1 + n * z.periodMulMatrix 1 1) := by
  have hq := cmPoint_quadratic hD0 (NumberField.discr_emod_four_eq_zero_or_one K)
  simp only [map_coe_cmPointRingEquiv_symm, QuadraticAlgebra.periodMulMatrix_eq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  push_cast
  linear_combination m * z.im * hq

end CMPointModel

/-! ### Concrete discriminants -/

section Examples

/-- At discriminant $`-4`, {lean}`cmPoint (-4)` is $`i` ({name}`Complex.I`). -/
theorem coe_cmPoint_neg_four : (cmPoint (-4) (by decide) : ℂ) = I := by
  rw [coe_cmPoint_of_emod_four_eq_zero (by decide) (by decide)]
  have h4 : -((-4 : ℤ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]
  push_cast; ring

/-- At discriminant $`-4`, the canonical CM point is the upper half-plane point $`i`. -/
theorem cmPoint_neg_four : cmPoint (-4) (by decide) = UpperHalfPlane.I :=
  UpperHalfPlane.ext (coe_cmPoint_neg_four.trans UpperHalfPlane.coe_I.symm)

/-- At discriminant $`-3`, {lean}`cmPoint (-3)` is $`(3 + i \sqrt{3}) / 2`. -/
theorem coe_cmPoint_neg_three :
    (cmPoint (-3) (by decide) : ℂ) = (3 + (√(3 : ℝ) : ℂ) * I) / 2 := by
  rw [coe_cmPoint_of_emod_four_eq_one (by decide) (by decide)]; norm_num

/-- At discriminant $`-4` and any positive {lean}`f`, {lean}`cmPointOfIndex (-4) _ f` is
$`f \cdot i`. -/
theorem coe_cmPointOfIndex_neg_four (f : ℕ) [NeZero f] :
    (cmPointOfIndex (-4) (by decide) f : ℂ) = (f : ℂ) * I := by
  rw [coe_cmPointOfIndex, coe_cmPoint_neg_four]

/-- *$`j(\tau_{-4}) = 1728`*, since $`\tau_{-4} = i`. -/
@[simp]
theorem j_cmPoint_neg_four : ModularForm.j (cmPoint (-4) (by decide)) = 1728 := by
  rw [cmPoint_neg_four, ModularForm.j_I]

/-- *$`j(\tau_{-3}) = 0`*, since $`\tau_{-3} = (3 + i \sqrt{3}) / 2 = \rho + 2` with
$`\rho = (-1 + i \sqrt{3}) / 2`. -/
@[simp]
theorem j_cmPoint_neg_three : ModularForm.j (cmPoint (-3) (by decide)) = 0 := by
  have h : cmPoint (-3) (by decide) = ModularGroup.T ^ (2 : ℤ) • UpperHalfPlane.ρ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, coe_cmPoint_neg_three]
    apply Complex.ext <;> simp [UpperHalfPlane.ρ]
    norm_num
  rw [h, ModularForm.j_smul_SL2Z, ModularForm.j_ρ]

/-- *$`j(\tau_D)` vanishes only at $`D = -3`.* For a negative discriminant $`D \equiv 0, 1 \pmod 4`,
$`j(\tau_D) = 0` exactly when $`D = -3`: a singular modulus determines its discriminant. -/
theorem j_cmPoint_eq_zero_iff {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ModularForm.j (cmPoint D hD0) = 0 ↔ D = -3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact j_cmPoint_neg_three⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, D = -n := ⟨D.natAbs, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have h3 := j_cmPoint_neg_three.symm.trans (j_cmPoint_neg_natCast 3 (by decide))
  have := eq_of_singularModulus_eq ((j_cmPoint_neg_natCast n hD).symm.trans (h.trans h3))
  omega

/-- *$`j(\tau_D) = 1728` only at $`D = -4`.* For a negative discriminant $`D \equiv 0, 1 \pmod 4`,
$`j(\tau_D) = 1728` exactly when $`D = -4`: a singular modulus determines its discriminant. -/
theorem j_cmPoint_eq_1728_iff {D : ℤ} (hD0 : D < 0) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ModularForm.j (cmPoint D hD0) = 1728 ↔ D = -4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact j_cmPoint_neg_four⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, D = -n := ⟨D.natAbs, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have h4 := j_cmPoint_neg_four.symm.trans (j_cmPoint_neg_natCast 4 (by decide))
  have := eq_of_singularModulus_eq ((j_cmPoint_neg_natCast n hD).symm.trans (h.trans h4))
  omega

end Examples

end TauCeti.BinaryQuadraticForm
