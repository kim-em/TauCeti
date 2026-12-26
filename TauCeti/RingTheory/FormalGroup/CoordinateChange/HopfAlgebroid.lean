/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Lazard
public import TauCeti.RingTheory.FormalGroup.Height.Ideal
import Mathlib.Algebra.MvPolynomial.Monad
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf algebroid $`(L, L[b_1, b_2, \ldots])` of strict coordinate changes

Write $`\Gamma = L[b_1, b_2, \ldots]`, that is {lean}`MvPolynomial ℕ+ TauCeti.LazardRing`. Ring
homomorphisms from $`\Gamma` to $`R` classify pairs $`(F, \varphi)` of a commutative formal group
law $`F` over $`R` and a strict coordinate $`\varphi = X + \sum b_i X^{i + 1}`, that is, strict
isomorphisms $`\varphi : F \to \varphi \cdot F` ({name}`TauCeti.LazardRing.coordinateChangeLift`).
The source and target of $`\varphi` are classified by the left unit $`\eta_L = C` and the right unit
$`\eta_R =` {name}`TauCeti.LazardRing.rightUnit`, and the identity isomorphisms by the counit
$`\varepsilon`. This file constructs the remaining structure maps, which classify composition and
inversion of strict isomorphisms, and proves the Hopf algebroid equations: the pair $`(L, \Gamma)`
is a cogroupoid object in commutative rings, corepresenting the groupoid of commutative formal group
laws and their strict isomorphisms.

Composable pairs $`F \to \varphi \cdot F \to \psi \cdot (\varphi \cdot F)` are classified by the
pushout $`\Gamma \otimes_L \Gamma` of $`\eta_R` on the left factor and $`\eta_L` on the right
factor. As $`\Gamma` is a polynomial ring over $`L` through $`\eta_L`, this pushout is the
polynomial ring $`\Gamma[b_1', b_2', \ldots] = \operatorname{MvPolynomial}(\mathbb{N}^+, \Gamma)`,
with left factor $`C` and right factor the coefficientwise map {name}`MvPolynomial.map` of
$`\eta_R`; {forward}`TauCeti.LazardRing.tensorLift` is its universal property. The *coproduct*
$`\Delta : \Gamma \to \Gamma \otimes_L \Gamma` classifies the composite
$`\psi \cdot \varphi = \psi \circ \varphi`, and the *conjugation* $`c : \Gamma \to \Gamma`
classifies the inverse $`\varphi^{-1} : \varphi \cdot F \to F`.

The equations are proved by comparing classified data: a ring homomorphism out of $`\Gamma` is
determined by its restriction to $`L` and by its base change of the universal strict coordinate
({name}`TauCeti.FormalCoordinate.ringHom_ext_universalStrictCoordinate`), and then each equation is
a groupoid law in the group of strict coordinates. In the tensor model, the composite
$`\mu \circ (f \otimes g) : \Gamma \otimes_L \Gamma \to R` of a tensor product of maps with
multiplication is {forward}`TauCeti.LazardRing.tensorLift` of $`(f, g)`.

## Main definitions

* {forward}`TauCeti.LazardRing.tensorLift`: the universal property of
  $`\Gamma \otimes_L \Gamma = \operatorname{MvPolynomial}(\mathbb{N}^+, \Gamma)` as the pushout of
  $`\eta_R` and $`\eta_L`.
* {forward}`TauCeti.LazardRing.coproduct`: the coproduct ring homomorphism
  $`\Delta : \Gamma \to \Gamma \otimes_L \Gamma`.
* {forward}`TauCeti.LazardRing.conjugation`: the conjugation ring homomorphism
  $`c : \Gamma \to \Gamma`.

## Main results

* {forward}`TauCeti.LazardRing.map_comp_coproduct_universalStrictCoordinate`,
  {forward}`TauCeti.LazardRing.comp_coproduct_comp_C`: the coproduct classifies the composite of a
  composable pair of strict isomorphisms.
* {forward}`TauCeti.LazardRing.coproduct_comp_C`,
  {forward}`TauCeti.LazardRing.coproduct_comp_rightUnit`:
  $`\Delta \eta_L = (\eta_L \otimes 1) \eta_L` and $`\Delta \eta_R = (1 \otimes \eta_R) \eta_R`.
* {forward}`TauCeti.LazardRing.tensorLift_counit_id_comp_coproduct`,
  {forward}`TauCeti.LazardRing.tensorLift_id_counit_comp_coproduct`:
  $`(\varepsilon \otimes id) \Delta = id = (id \otimes \varepsilon) \Delta`.
* {forward}`TauCeti.LazardRing.coproduct_coassoc`: coassociativity,
  $`(\Delta \otimes id) \Delta = (id \otimes \Delta) \Delta`.
* {forward}`TauCeti.LazardRing.conjugation_comp_C`,
  {forward}`TauCeti.LazardRing.conjugation_comp_rightUnit`,
  {forward}`TauCeti.LazardRing.conjugation_comp_conjugation`: $`c \eta_L = \eta_R`,
  $`c \eta_R = \eta_L` and $`c c = id`.
* {forward}`TauCeti.LazardRing.counit_comp_conjugation`: $`\varepsilon c = \varepsilon`.
* {forward}`TauCeti.LazardRing.tensorLift_conjugation_id_comp_coproduct`,
  {forward}`TauCeti.LazardRing.tensorLift_id_conjugation_comp_coproduct`: the antipode equations
  $`\mu (c \otimes id) \Delta = \eta_R \varepsilon` and
  $`\mu (id \otimes c) \Delta = \eta_L \varepsilon`.
* {forward}`TauCeti.LazardRing.map_rightUnit_eq_map_C_iff_le`: an ideal $`I` of $`L` is invariant,
  $`\eta_R(I) \Gamma = \eta_L(I) \Gamma`, as soon as $`\eta_R(I) \Gamma \le \eta_L(I) \Gamma`.
* {forward}`TauCeti.LazardRing.map_rightUnit_heightIdeal`: the height ideals $`I_n` of the Lazard
  ring ({name}`FormalGroup.heightIdeal`) are invariant ideals:
  $`\eta_R(I_n) \Gamma = \eta_L(I_n) \Gamma`.
* {forward}`TauCeti.LazardRing.map_rightUnit_iSup_heightIdeal`: so is their union $`I_{\infty}`.
* {forward}`TauCeti.LazardRing.rightUnit_sub_C_mem_map_heightIdeal`:
  $`\eta_R(v_n) \equiv \eta_L(v_n)` modulo $`I_n \Gamma`, where $`v_n` is the coefficient of
  $`X^{p^n}` in the $`p`-series of the universal formal group law.

## References

* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A1.1
  (Hopf algebroids) and A2.1 (the Hopf algebroid $`(L, LB)`).
* J. Lurie, _Chromatic Homotopy Theory_ (Harvard lecture notes, 2010), Lecture 3.
-/

public section

noncomputable section

namespace TauCeti

namespace LazardRing

variable {R : Type*} [CommRing R]

open MvPolynomial
open FormalCoordinate (universalStrictCoordinate map_universalStrictCoordinate_mem_ker
  ringHom_ext_universalStrictCoordinate)

/-! ### The tensor square $`\Gamma \otimes_L \Gamma` -/

/-- *The universal property of $`\Gamma \otimes_L \Gamma`*, for $`\Gamma = L[b_1, b_2, \ldots]`:
ring homomorphisms out of
$`\Gamma[b_1', b_2', \ldots] = \operatorname{MvPolynomial}(\mathbb{N}^+, \Gamma)` correspond to
pairs $`(f, g)` of ring homomorphisms out of $`\Gamma` with $`f \circ \eta_R = g \circ \eta_L`, by
restriction along the left factor {name}`C` and the right factor the coefficientwise map
{name}`MvPolynomial.map` of $`\eta_R`. Thus $`\operatorname{MvPolynomial}(\mathbb{N}^+, \Gamma)` is
the pushout $`\Gamma \otimes_L \Gamma` of the right unit on the left factor and the left unit on the
right factor, and its homomorphisms to {lean}`R` classify composable pairs
$`F \to \varphi \cdot F \to \psi \cdot (\varphi \cdot F)` of strict isomorphisms. -/
def tensorLift :
    {p : (MvPolynomial ℕ+ LazardRing →+* R) × (MvPolynomial ℕ+ LazardRing →+* R) //
      p.1.comp rightUnit = p.2.comp C} ≃ (MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* R) where
  toFun p := eval₂Hom p.val.1 (p.val.2 ∘ X)
  invFun k := ⟨(k.comp C, k.comp (map rightUnit)), by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, map_comp_C]⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (RingHom.ext (eval₂Hom_C _ _)) ?_)
    refine ringHom_ext' ?_ fun i ↦ by simp
    ext r
    simpa using RingHom.congr_fun p.property r
  right_inv k := ringHom_ext' (RingHom.ext fun r ↦ by simp) fun i ↦ by simp

/-- The left component of the pair classified by the ring homomorphism
$`k : \Gamma \otimes_L \Gamma \to R` is its restriction along the left factor {name}`C`. -/
@[simp]
theorem tensorLift_symm_apply_fst (k : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* R) :
    (tensorLift.symm k).val.1 = k.comp C :=
  (rfl)

/-- The right component of the pair classified by the ring homomorphism
$`k : \Gamma \otimes_L \Gamma \to R` is its restriction along the right factor the coefficientwise
map {name}`MvPolynomial.map` of $`\eta_R`. -/
@[simp]
theorem tensorLift_symm_apply_snd (k : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* R) :
    (tensorLift.symm k).val.2 = k.comp (map rightUnit) :=
  (rfl)

/-- {forward}`TauCeti.LazardRing.tensorLift` of $`(f, g)` restricts to $`f` on the left factor. -/
@[simp]
theorem tensorLift_comp_C
    (p : {p : (MvPolynomial ℕ+ LazardRing →+* R) × (MvPolynomial ℕ+ LazardRing →+* R) //
      p.1.comp rightUnit = p.2.comp C}) :
    (tensorLift p).comp C = p.val.1 :=
  congrArg (fun q ↦ q.val.1) (tensorLift.left_inv p)

/-- {forward}`TauCeti.LazardRing.tensorLift` of $`(f, g)` restricts to $`g` on the right factor. -/
@[simp]
theorem tensorLift_comp_map_rightUnit
    (p : {p : (MvPolynomial ℕ+ LazardRing →+* R) × (MvPolynomial ℕ+ LazardRing →+* R) //
      p.1.comp rightUnit = p.2.comp C}) :
    (tensorLift p).comp (map rightUnit) = p.val.2 :=
  congrArg (fun q ↦ q.val.2) (tensorLift.left_inv p)

/-- {forward}`TauCeti.LazardRing.tensorLift` of $`(f, g)` agrees with $`f` on the left factor. -/
@[simp]
theorem tensorLift_C
    (p : {p : (MvPolynomial ℕ+ LazardRing →+* R) × (MvPolynomial ℕ+ LazardRing →+* R) //
      p.1.comp rightUnit = p.2.comp C}) (x : MvPolynomial ℕ+ LazardRing) :
    tensorLift p (C x) = p.val.1 x :=
  RingHom.congr_fun (tensorLift_comp_C p) x

/-- {forward}`TauCeti.LazardRing.tensorLift` of $`(f, g)` agrees with $`g` on the right factor. -/
@[simp]
theorem tensorLift_map_rightUnit
    (p : {p : (MvPolynomial ℕ+ LazardRing →+* R) × (MvPolynomial ℕ+ LazardRing →+* R) //
      p.1.comp rightUnit = p.2.comp C}) (x : MvPolynomial ℕ+ LazardRing) :
    tensorLift p (map rightUnit x) = p.val.2 x :=
  RingHom.congr_fun (tensorLift_comp_map_rightUnit p) x

/-- {forward}`TauCeti.LazardRing.tensorLift` of $`(f, g)` agrees with $`g` on the generators of the
right factor. -/
@[simp]
theorem tensorLift_X
    (p : {p : (MvPolynomial ℕ+ LazardRing →+* R) × (MvPolynomial ℕ+ LazardRing →+* R) //
      p.1.comp rightUnit = p.2.comp C}) (i : ℕ+) :
    tensorLift p (X i) = p.val.2 (X i) := by
  simpa using tensorLift_map_rightUnit p (X i)

/-- A ring homomorphism out of $`\Gamma \otimes_L \Gamma` is determined by its restrictions to both
factors. -/
theorem tensor_ringHom_ext {k k' : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* R}
    (h₁ : k.comp C = k'.comp C) (h₂ : k.comp (map rightUnit) = k'.comp (map rightUnit)) :
    k = k' :=
  tensorLift.symm.injective (Subtype.ext (Prod.ext h₁ h₂))

/-! ### The coproduct -/

/-- The *coproduct* ring homomorphism $`\Delta : \Gamma \to \Gamma \otimes_L \Gamma`, classifying
the composite $`\psi \cdot \varphi = \psi \circ \varphi` of the universal composable pair
$`F \to \varphi \cdot F \to \psi \cdot (\varphi \cdot F)` of strict isomorphisms: $`F` and
$`\varphi` come from the left factor and $`\psi` from the right factor. -/
def coproduct : MvPolynomial ℕ+ LazardRing →+* MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) :=
  coordinateChangeLift (⟨formalGroup.map (C.comp C), inferInstance⟩,
    ⟨FormalCoordinate.map (map rightUnit) universalStrictCoordinate *
        FormalCoordinate.map C universalStrictCoordinate,
      mul_mem (map_universalStrictCoordinate_mem_ker _) (map_universalStrictCoordinate_mem_ker _)⟩)

/-- $`\Delta \eta_L = (\eta_L \otimes 1) \eta_L`: the source of a composite is the source of its
first factor. -/
@[simp]
theorem coproduct_comp_C : coproduct.comp C = C.comp C :=
  (coordinateChangeLift_comp_C _).trans (hom_ext (map_lift _))

/-- The coproduct agrees with the left factor on $`L`. -/
@[simp]
theorem coproduct_C (r : LazardRing) : coproduct (C r) = C (C r) :=
  RingHom.congr_fun coproduct_comp_C r

/-- The coproduct sends the universal strict coordinate to the composite $`\psi \cdot \varphi` of
the universal strict coordinates $`\varphi` of the left factor and $`\psi` of the right factor. -/
@[simp]
theorem map_coproduct_universalStrictCoordinate :
    FormalCoordinate.map coproduct universalStrictCoordinate =
      FormalCoordinate.map (map rightUnit) universalStrictCoordinate *
        FormalCoordinate.map C universalStrictCoordinate :=
  map_coordinateChangeLift_universalStrictCoordinate _

/-- *The coproduct classifies composition*: if the ring homomorphism
$`k : \Gamma \otimes_L \Gamma \to R` classifies the composable pair
$`F \to \varphi \cdot F \to \psi \cdot (\varphi \cdot F)`, then $`k \circ \Delta` classifies the
composite $`\psi \cdot \varphi`. This is its coordinate;
{forward}`TauCeti.LazardRing.comp_coproduct_comp_C` is its source. -/
theorem map_comp_coproduct_universalStrictCoordinate
    (k : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* R) :
    FormalCoordinate.map (k.comp coproduct) universalStrictCoordinate =
      FormalCoordinate.map (k.comp (map rightUnit)) universalStrictCoordinate *
        FormalCoordinate.map (k.comp C) universalStrictCoordinate := by
  rw [FormalCoordinate.map_comp, map_coproduct_universalStrictCoordinate, map_mul,
    ← FormalCoordinate.map_comp, ← FormalCoordinate.map_comp]

/-- The source of the composite classified by $`k \circ \Delta` is the source classified by the left
factor of {lean}`k`. -/
theorem comp_coproduct_comp_C (k : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* R) :
    (k.comp coproduct).comp C = (k.comp C).comp C := by
  rw [RingHom.comp_assoc, coproduct_comp_C, RingHom.comp_assoc]

/-- $`\Delta \eta_R = (1 \otimes \eta_R) \eta_R`: the target of a composite is the target of its
second factor. -/
@[simp]
theorem coproduct_comp_rightUnit : coproduct.comp rightUnit = (map rightUnit).comp rightUnit := by
  refine hom_ext ?_
  rw [map_comp_rightUnit, map_coproduct_universalStrictCoordinate, coproduct_comp_C,
    map_comp_rightUnit, map_comp_C, map_comp_rightUnit, mul_smul]

/-- The coproduct agrees with the right factor on the image of the right unit. -/
@[simp]
theorem coproduct_rightUnit (r : LazardRing) :
    coproduct (rightUnit r) = map rightUnit (rightUnit r) :=
  RingHom.congr_fun coproduct_comp_rightUnit r

/-- *The left counit law* $`(\varepsilon \otimes id) \Delta = id`: composing with an identity on the
left does nothing. Here $`\varepsilon \otimes id` is
$`\operatorname{tensorLift}(\eta_L \varepsilon, id)`. -/
theorem tensorLift_counit_id_comp_coproduct :
    (tensorLift ⟨(C.comp counit, RingHom.id _), by
        rw [RingHom.comp_assoc, counit_comp_rightUnit, RingHom.comp_id, RingHom.id_comp]⟩).comp
          coproduct =
      RingHom.id (MvPolynomial ℕ+ LazardRing) := by
  refine ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [comp_coproduct_comp_C, tensorLift_comp_C, RingHom.comp_assoc, counit_comp_C,
      RingHom.comp_id, RingHom.id_comp]
  · rw [map_comp_coproduct_universalStrictCoordinate, tensorLift_comp_map_rightUnit,
      tensorLift_comp_C]
    simp [FormalCoordinate.map_comp]

/-- *The right counit law* $`(id \otimes \varepsilon) \Delta = id`: composing with an identity on
the right does nothing. Here $`id \otimes \varepsilon` is
$`\operatorname{tensorLift}(id, \eta_R \varepsilon)`. -/
theorem tensorLift_id_counit_comp_coproduct :
    (tensorLift ⟨(RingHom.id _, rightUnit.comp counit), by
        rw [RingHom.comp_assoc, counit_comp_C, RingHom.comp_id, RingHom.id_comp]⟩).comp
          coproduct =
      RingHom.id (MvPolynomial ℕ+ LazardRing) := by
  refine ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [comp_coproduct_comp_C, tensorLift_comp_C]
  · rw [map_comp_coproduct_universalStrictCoordinate, tensorLift_comp_map_rightUnit,
      tensorLift_comp_C]
    simp [FormalCoordinate.map_comp]

/-- *Coassociativity* $`(\Delta \otimes id) \Delta = (id \otimes \Delta) \Delta` of the coproduct:
composition of strict isomorphisms is associative. Both sides take values in the triple tensor
product
$`\Gamma \otimes_L \Gamma \otimes_L \Gamma = \operatorname{MvPolynomial}(\mathbb{N}^+, \Gamma \otimes_L \Gamma)`,
the pushout of $`\Gamma \otimes_L \Gamma` along the target of its right factor and of $`\Gamma`
along $`\eta_L`, whose three factors are $`C \circ C`,
$`C \circ \operatorname{MvPolynomial.map}(\eta_R)` and
$`\operatorname{MvPolynomial.map}(\operatorname{MvPolynomial.map}(\eta_R) \circ \eta_R)`, where
{name}`MvPolynomial.map` is coefficientwise. In it, $`\Delta \otimes id` is
$`\operatorname{tensorLift}(C \circ \Delta, \iota_3)` with $`\iota_3` the third factor, and
$`id \otimes \Delta` is $`\operatorname{tensorLift}(C \circ C, \iota_{23} \circ \Delta)` with
$`\iota_{23} = \operatorname{MvPolynomial.map}(\operatorname{MvPolynomial.map}(\eta_R))`
the inclusion of the last two factors. -/
theorem coproduct_coassoc :
    (tensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing)))
        ⟨(C.comp coproduct, map ((map (σ := ℕ+) rightUnit).comp rightUnit)),
          RingHom.ext fun r ↦ by simp⟩).comp coproduct =
      (tensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing)))
        ⟨((C : MvPolynomial ℕ+ (MvPolynomial ℕ+ LazardRing) →+* _).comp C,
          (map (map (σ := ℕ+) rightUnit)).comp coproduct), RingHom.ext fun r ↦ by simp⟩).comp
          coproduct := by
  refine ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [comp_coproduct_comp_C, comp_coproduct_comp_C, tensorLift_comp_C, tensorLift_comp_C,
      RingHom.comp_assoc, coproduct_comp_C, RingHom.comp_assoc]
  · -- Both sides are the triple composite `χ₃ * χ₂ * χ₁` of the strict coordinates of the three
    -- factors.
    have h : (map (map (σ := ℕ+) rightUnit)).comp (map (σ := ℕ+) rightUnit) =
        map ((map rightUnit).comp rightUnit) :=
      RingHom.ext fun p ↦ map_map rightUnit (map rightUnit) p
    simp [map_comp_coproduct_universalStrictCoordinate, mul_assoc, h]

/-! ### The conjugation -/

/-- The *conjugation* ring homomorphism $`c : \Gamma \to \Gamma`, classifying the inverse
$`\varphi^{-1} : \varphi \cdot F \to F` of the universal strict isomorphism
$`\varphi : F \to \varphi \cdot F`. -/
def conjugation : MvPolynomial ℕ+ LazardRing →+* MvPolynomial ℕ+ LazardRing :=
  coordinateChangeLift (⟨formalGroup.map rightUnit, inferInstance⟩,
    ⟨universalStrictCoordinate⁻¹, inv_mem (by
      simpa using map_universalStrictCoordinate_mem_ker (RingHom.id _))⟩)

/-- $`c \eta_L = \eta_R`: the source of the inverse is the target. -/
@[simp]
theorem conjugation_comp_C : conjugation.comp C = rightUnit :=
  (coordinateChangeLift_comp_C _).trans (hom_ext (map_lift _))

/-- The conjugation agrees with the right unit on $`L`. -/
@[simp]
theorem conjugation_C (r : LazardRing) : conjugation (C r) = rightUnit r :=
  RingHom.congr_fun conjugation_comp_C r

/-- The conjugation sends the universal strict coordinate to its inverse. -/
@[simp]
theorem map_conjugation_universalStrictCoordinate :
    FormalCoordinate.map conjugation universalStrictCoordinate = universalStrictCoordinate⁻¹ :=
  map_coordinateChangeLift_universalStrictCoordinate _

/-- $`c \eta_R = \eta_L`: the target of the inverse is the source. -/
@[simp]
theorem conjugation_comp_rightUnit : conjugation.comp rightUnit = C := by
  refine hom_ext ?_
  rw [map_comp_rightUnit, map_conjugation_universalStrictCoordinate, conjugation_comp_C,
    map_rightUnit, inv_smul_smul]

/-- The conjugation agrees with the left unit on the image of the right unit. -/
@[simp]
theorem conjugation_rightUnit (r : LazardRing) : conjugation (rightUnit r) = C r :=
  RingHom.congr_fun conjugation_comp_rightUnit r

/-- $`c c = id`: the inverse of the inverse is the original strict isomorphism. -/
@[simp]
theorem conjugation_comp_conjugation :
    conjugation.comp conjugation = RingHom.id (MvPolynomial ℕ+ LazardRing) := by
  refine ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [RingHom.comp_assoc, conjugation_comp_C, conjugation_comp_rightUnit,
      RingHom.id_comp]
  · rw [FormalCoordinate.map_comp, map_conjugation_universalStrictCoordinate, map_inv,
      map_conjugation_universalStrictCoordinate, inv_inv]
    simp

/-- The conjugation is an involution. -/
@[simp]
theorem conjugation_conjugation (x : MvPolynomial ℕ+ LazardRing) :
    conjugation (conjugation x) = x :=
  RingHom.congr_fun conjugation_comp_conjugation x

/-- $`\varepsilon c = \varepsilon`: the inverse of an identity is an identity. -/
@[simp]
theorem counit_comp_conjugation : counit.comp conjugation = counit := by
  refine ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [RingHom.comp_assoc, conjugation_comp_C, counit_comp_rightUnit, counit_comp_C]
  · rw [FormalCoordinate.map_comp, map_conjugation_universalStrictCoordinate, map_inv,
      map_counit_universalStrictCoordinate, inv_one]

/-- The counit is invariant under the conjugation. -/
@[simp]
theorem counit_conjugation (x : MvPolynomial ℕ+ LazardRing) :
    counit (conjugation x) = counit x :=
  RingHom.congr_fun counit_comp_conjugation x

/-- *The left antipode equation* $`\mu (c \otimes id) \Delta = \eta_R \varepsilon`: composing the
inverse of a strict isomorphism with it gives the identity of its target. Here $`\mu (c \otimes id)`
is $`\operatorname{tensorLift}(c, id)`. -/
theorem tensorLift_conjugation_id_comp_coproduct :
    (tensorLift ⟨(conjugation, RingHom.id _), by
        rw [conjugation_comp_rightUnit, RingHom.id_comp]⟩).comp coproduct =
      rightUnit.comp counit := by
  refine ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [comp_coproduct_comp_C, tensorLift_comp_C, conjugation_comp_C, RingHom.comp_assoc,
      counit_comp_C, RingHom.comp_id]
  · rw [map_comp_coproduct_universalStrictCoordinate, tensorLift_comp_map_rightUnit,
      tensorLift_comp_C, map_conjugation_universalStrictCoordinate, FormalCoordinate.map_comp,
      map_counit_universalStrictCoordinate, map_one]
    simp

/-- *The right antipode equation* $`\mu (id \otimes c) \Delta = \eta_L \varepsilon`: composing a
strict isomorphism with its inverse gives the identity of its source. Here $`\mu (id \otimes c)` is
$`\operatorname{tensorLift}(id, c)`. -/
theorem tensorLift_id_conjugation_comp_coproduct :
    (tensorLift ⟨(RingHom.id _, conjugation), by
        rw [conjugation_comp_C, RingHom.id_comp]⟩).comp coproduct = C.comp counit := by
  refine ringHom_ext_universalStrictCoordinate ?_ ?_
  · rw [comp_coproduct_comp_C, tensorLift_comp_C, RingHom.comp_assoc, counit_comp_C,
      RingHom.comp_id, RingHom.id_comp]
  · rw [map_comp_coproduct_universalStrictCoordinate, tensorLift_comp_map_rightUnit,
      tensorLift_comp_C, map_conjugation_universalStrictCoordinate, FormalCoordinate.map_comp,
      map_counit_universalStrictCoordinate, map_one]
    simp

/-! ### Invariant ideals -/

/-- *Invariance is a single inclusion.* The extensions of an ideal of the Lazard ring along the two
units of $`(L, L[b_1, b_2, \ldots])` agree as soon as the extension along the right unit is
contained in the extension along the left unit, since the conjugation exchanges the two units. -/
theorem map_rightUnit_eq_map_C_iff_le {I : Ideal LazardRing} :
    I.map rightUnit = I.map MvPolynomial.C ↔ I.map rightUnit ≤ I.map MvPolynomial.C := by
  refine ⟨le_of_eq, fun h ↦ le_antisymm h ?_⟩
  simpa only [Ideal.map_map, conjugation_comp_rightUnit, conjugation_comp_C] using
    Ideal.map_mono (f := conjugation) h

/-- *The height ideals of the Lazard ring are invariant.* Their extensions to the ring
$`L[b_1, b_2, \ldots]` of strict coordinate changes along the left unit $`\eta_L = C` and the right
unit $`\eta_R` agree. -/
theorem map_rightUnit_heightIdeal (p n : ℕ) :
    (formalGroup.heightIdeal p n).map rightUnit =
      (formalGroup.heightIdeal p n).map MvPolynomial.C := by
  rw [FormalGroup.map_heightIdeal, FormalGroup.map_heightIdeal, map_rightUnit,
    FormalGroup.heightIdeal_smul]

/-- The union $`I_{\infty} = \bigvee_n I_n` of the height ideals of the Lazard ring is invariant:
its extensions to $`L[b_1, b_2, \ldots]` along the two units agree. -/
theorem map_rightUnit_iSup_heightIdeal (p : ℕ) :
    (⨆ n, formalGroup.heightIdeal p n).map rightUnit =
      (⨆ n, formalGroup.heightIdeal p n).map MvPolynomial.C := by
  simp only [Ideal.map_iSup, map_rightUnit_heightIdeal]

/-- *The right unit fixes $`v_n` modulo $`I_n`.* Let $`v_n \in L` be the coefficient of $`X^{p^n}`
in the {lean}`p`-series of the universal formal group law. Then $`\eta_R(v_n) \equiv \eta_L(v_n)`
modulo the extension of the height ideal $`I_n` to $`L[b_1, b_2, \ldots]`, so the class of $`v_n`
modulo $`I_n` is primitive. -/
theorem rightUnit_sub_C_mem_map_heightIdeal (p n : ℕ) :
    rightUnit (PowerSeries.coeff (p ^ n) (formalGroup.nsmulSeries p)) -
        C (PowerSeries.coeff (p ^ n) (formalGroup.nsmulSeries p)) ∈
      (formalGroup.heightIdeal p n).map C := by
  have : (FormalGroup.smulIso universalStrictCoordinate (formalGroup.map C)).IsStrict :=
    (FormalGroup.isStrict_smulIso_iff _ _).mpr <| MonoidHom.mem_ker.mp <| by
      simpa using map_universalStrictCoordinate_mem_ker (RingHom.id _)
  have h := (FormalGroup.smulIso universalStrictCoordinate
    (formalGroup.map C)).coeff_nsmulSeries_sub_mem_heightIdeal_of_isStrict p n
  rwa [← map_rightUnit, FormalGroup.coeff_nsmulSeries_map, FormalGroup.coeff_nsmulSeries_map,
    ← FormalGroup.map_heightIdeal] at h

end LazardRing

end TauCeti
