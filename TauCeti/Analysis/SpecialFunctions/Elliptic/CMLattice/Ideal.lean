/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.PicAction
import scripts.DocRoles

set_option doc.verso true

/-!
# CM lattices and ideal classes

Let $`d > 0` be a natural number with $`-d \equiv 0, 1 \pmod 4`, $`\omega = (1 + \sqrt{-}d) / 2`
({forward_lean}`TauCeti.cmOmega d`), $`K = \mathbb{Q}(\sqrt{-}d)`, $`O` the order of discriminant
$`-d` of $`K` and $`\iota : K \to \mathbb{C}` the complex embedding sending $`\sqrt{-}d` to
$`i \sqrt{d}`. An invertible fractional ideal $`\mathfrak{a}` of $`O` gives the lattice
$`\iota(\mathfrak{a}) \subseteq \mathbb{C}` ({name}`TauCeti.QuadraticOrder.complexFractionalIdeal`).
This file shows that the lattices whose multiplier order is exactly $`O` are the complex multiples
of the lattices $`\iota(\mathfrak{a})` of invertible ideals, and sorts them by the ideal class of
$`\mathfrak{a}`. For squarefree $`d` with $`d \equiv 3 \pmod 4` these include every lattice stable
under $`\omega`, in particular the lattices of CM lattices ({name}`PeriodPair.IsCMLattice`); for
$`d \equiv 3 \pmod 4` with a square factor a lattice stable under $`\omega` can have a larger
multiplier order, and then it lies in no class.

* *Classes.* $`L` _lies in the class_ $`\mathcal{C} \in \operatorname{Pic}(O)`
  ({forward}`PeriodPair.IsInIdealClass`) if its lattice is $`c \iota(\mathfrak{a})` for some
  $`c \in \mathbb{C}^x` and some invertible ideal $`\mathfrak{a}` with
  $`[\mathfrak{a}] = \mathcal{C}`. A lattice lies in some class exactly when its multiplier order is
  $`O` ({forward}`PeriodPair.exists_isInIdealClass_iff_leftOrder_eq`). For squarefree $`d` with
  $`d \equiv 3 \pmod 4`, where $`O = \mathbb{Z}[\omega]` is the ring of integers of $`K`, every
  lattice stable under $`\omega` lies in a class ({forward}`PeriodPair.exists_isInIdealClass`,
  through the multiplier-order criterion {name}`PeriodPair.leftOrder_lattice_eq_complexOrder_iff`).
  A lattice lies in only one class ({forward}`PeriodPair.IsInIdealClass.unique`). The class of a
  lattice is its image under the dictionary
  {name}`TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic`
  ({forward}`PeriodPair.isInIdealClass_iff_cmHomothetyClassEquivPic_eq`), two lattices in the same
  class are homothetic ({forward}`PeriodPair.IsInIdealClass.homothetic`), and multiplying by
  $`\iota(\mathfrak{b})` for an invertible ideal $`\mathfrak{b}` multiplies the class by
  $`[\mathfrak{b}]` ({forward}`PeriodPair.IsInIdealClass.mul`,
  {forward}`PeriodPair.IsInIdealClass.exists_lattice_eq_map_mulLeft_mul`).
* *CM lattices in every class.* For $`d \equiv 3 \pmod 4`, every class contains a CM lattice
  ({forward}`PeriodPair.exists_isCMLattice_isInIdealClass`); the lattice
  $`\iota(\mathfrak{b}) \Lambda` of an invertible ideal times a lattice in a class is, up to a
  complex factor, the lattice of a CM lattice
  ({forward}`PeriodPair.IsInIdealClass.exists_isCMLattice_lattice_eq_map_mulLeft_mul`); and a CM
  lattice extends to a family of CM lattices indexed by the classes, one in each class
  ({forward}`PeriodPair.exists_forall_isCMLattice_isInIdealClass`).

These are the forms in which the theory of the theta functions of CM elliptic curves walks through
the class group, along chains of isogenies between CM lattices in the classes
$`\mathcal{C}, \mathfrak{g}\mathcal{C}, \mathfrak{g}^2\mathcal{C}, \ldots`.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Chapter II, §1.
* D. A. Cox, _Primes of the Form x² + ny²_, §10 and §11.
* The statements follow the source's lemma that the lattice of a CM lattice is a scaled ideal, its
  lemma that a scaled ideal is the lattice of a CM lattice, its lemma that the lattice of a CM
  lattice is a scaled product of ideals, its predicate for a CM lattice lying in a class, its lemma
  giving a family of CM lattices, one in each class and its lemma
  [that multiplying the class by that of an ideal multiplies the lattice by a scaled
  ideal][GoodReduction-679] in [grh/src/Lib/CM/GoodReduction.lean][GoodReduction] of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic PBC); the
  proofs here go through the dictionary between homothety classes of lattices and the Picard group.

[GoodReduction]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/GoodReduction.lean
[GoodReduction-679]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/GoodReduction.lean#L679
-/

public section

noncomputable section

open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields TauCeti.BinaryQuadraticForm

namespace PeriodPair

variable {L L' : PeriodPair} {d : ℕ}

/-! ### The ideal class of a lattice -/

/-- {lean}`L` *lies in the ideal class* {lean}`𝒞` of the order $`O` of discriminant $`-d`: its
lattice is a complex multiple $`c \iota(\mathfrak{a})` of the lattice of an invertible ideal
$`\mathfrak{a}` of $`O` with class {lean}`𝒞`. -/
def IsInIdealClass [NeZero d] {hn : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1} (L : PeriodPair)
    (𝒞 : Pic (numberFieldOrder (-d : ℤ) hn)) : Prop :=
  ∃ (𝔞 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals) (c : ℂˣ),
    (numberFieldOrder (-d : ℤ) hn).mkPic 𝔞 = 𝒞 ∧
      L.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
        (𝔞 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))).map
          (LinearMap.mulLeft ℤ (c : ℂ))

variable [NeZero d] {hn : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1}
  {𝒞 𝒞' : Pic (numberFieldOrder (-d : ℤ) hn)}

/-- Unfolding {name}`PeriodPair.IsInIdealClass`. -/
theorem isInIdealClass_iff : L.IsInIdealClass 𝒞 ↔
    ∃ (𝔞 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals) (c : ℂˣ),
      (numberFieldOrder (-d : ℤ) hn).mkPic 𝔞 = 𝒞 ∧
        L.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
          (𝔞 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))).map
            (LinearMap.mulLeft ℤ (c : ℂ)) :=
  Iff.rfl

/-- A complex multiple of the lattice of an invertible ideal {lean}`𝔞` lies in the class of
{lean}`𝔞`. -/
theorem isInIdealClass_mkPic {𝔞 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals}
    {c : ℂˣ}
    (h : L.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
      (𝔞 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))).map
        (LinearMap.mulLeft ℤ (c : ℂ))) :
    L.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔞) :=
  ⟨𝔞, c, rfl, h⟩

/-- Lying in an ideal class is invariant under homothety. -/
theorem IsInIdealClass.of_homothetic (h : L.IsInIdealClass 𝒞) (hL : L.Homothetic L') :
    L'.IsInIdealClass 𝒞 := by
  obtain ⟨𝔞, c, h𝔞, hc⟩ := h
  obtain ⟨c', hc'⟩ := homothetic_def.mp hL
  refine ⟨𝔞, c' * c, h𝔞, ?_⟩
  rw [hc', lattice_smul, hc, ← Submodule.map_comp, ← LinearMap.mulLeft_mul, Units.val_mul]

/-- Lying in an ideal class is invariant under rescaling by a complex unit. -/
@[simp] theorem isInIdealClass_smul_iff {c : ℂˣ} : (c • L).IsInIdealClass 𝒞 ↔ L.IsInIdealClass 𝒞 :=
  ⟨fun h ↦ h.of_homothetic (homothetic_smul_left c L),
    fun h ↦ h.of_homothetic (homothetic_smul_right c L)⟩

/-- A lattice in an ideal class has multiplier order {lean}`complexOrder (-d)`. -/
theorem IsInIdealClass.leftOrder_eq (h : L.IsInIdealClass 𝒞) :
    L.lattice.leftOrder = complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn := by
  obtain ⟨𝔞, c, -, hc⟩ := h
  obtain ⟨L𝔞, hL𝔞⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal d hn 𝔞
  rw [hc, ← hL𝔞, ← lattice_smul, leftOrder_lattice_smul]
  exact leftOrder_lattice_eq_complexOrder_of_lattice_eq d hn hL𝔞

/-- A lattice in an ideal class is stable under $`\omega` when $`d \equiv 3 \pmod 4`. -/
theorem IsInIdealClass.cmOmega_mul_mem (hd : d % 4 = 3) (h : L.IsInIdealClass 𝒞) :
    ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice :=
  Submodule.mem_leftOrder_iff.mp (h.leftOrder_eq ▸ cmOmega_mem_complexOrder hd)

/-- *The class of a lattice through the CM dictionary.* A lattice with multiplier order
{lean}`complexOrder (-d)` lies in the class {lean}`𝒞` exactly when the bijection
{name}`TauCeti.BinaryQuadraticForm.cmHomothetyClassEquivPic` between homothety classes and the
Picard group sends its homothety class to {lean}`𝒞`. -/
theorem isInIdealClass_iff_cmHomothetyClassEquivPic_eq
    (hL : L.lattice.leftOrder =
      complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn) :
    L.IsInIdealClass 𝒞 ↔ cmHomothetyClassEquivPic d hn
      ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL⟩ = 𝒞 := by
  constructor
  · rintro ⟨𝔞, c, rfl, hc⟩
    obtain ⟨L𝔞, hL𝔞⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal d hn 𝔞
    have hmk : PeriodPairHomothetyClass.mk L = PeriodPairHomothetyClass.mk L𝔞 := by
      rw [PeriodPairHomothetyClass.mk_eq_of_lattice_eq (L' := c • L𝔞)
        (by rw [hc, lattice_smul, hL𝔞]), PeriodPairHomothetyClass.mk_smul]
    refine Eq.trans ?_ (cmHomothetyClassEquivPic_mk_of_lattice_eq d hn hL𝔞)
    exact congrArg _ (Subtype.ext hmk)
  · intro h
    obtain ⟨𝔞, c, h𝔞, hc⟩ := exists_lattice_eq_map_mulLeft_complexFractionalIdeal d hn hL
    exact ⟨𝔞, c, h𝔞.symm.trans h, hc⟩

/-- *The lattices in some ideal class.* A lattice lies in some ideal class of the order $`O` of
discriminant $`-d` exactly when its multiplier order is $`O = \operatorname{complexOrder}(-d)`. -/
theorem exists_isInIdealClass_iff_leftOrder_eq :
    (∃ 𝒞 : Pic (numberFieldOrder (-d : ℤ) hn), L.IsInIdealClass 𝒞) ↔
      L.lattice.leftOrder = complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn :=
  ⟨fun ⟨_, h⟩ ↦ h.leftOrder_eq,
    fun hO ↦ ⟨_, (isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO).mpr rfl⟩⟩

omit [NeZero d] in
/-- *A CM lattice lies in an ideal class.* For squarefree {lean}`d`, a lattice stable under
$`\omega = (1 + \sqrt{-}d) / 2` lies in some ideal class of the order of discriminant $`-d` (here
$`d \equiv 3 \pmod 4` is forced by the stability under $`\omega`): it is $`c \iota(\mathfrak{a})`
for some $`c \in \mathbb{C}^x` and some invertible ideal $`\mathfrak{a}`. -/
theorem exists_isInIdealClass (hd : Squarefree d)
    (hL : ∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    ∃ 𝒞 : Pic (numberFieldOrder (-d : ℤ)
        (Or.inr (by have := mod_four_eq_three_of_cmOmega_mul_mem hL; omega))),
      L.IsInIdealClass 𝒞 :=
  haveI : NeZero d := ⟨hd.ne_zero⟩
  exists_isInIdealClass_iff_leftOrder_eq.mpr ((leftOrder_lattice_eq_complexOrder_iff hd _).mpr hL)

/-- A lattice lies in at most one ideal class. -/
theorem IsInIdealClass.unique (h : L.IsInIdealClass 𝒞) (h' : L.IsInIdealClass 𝒞') : 𝒞 = 𝒞' :=
  ((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h.leftOrder_eq).mp h).symm.trans
    ((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h.leftOrder_eq).mp h')

/-- Two lattices in the same ideal class are homothetic. -/
theorem IsInIdealClass.homothetic (h : L.IsInIdealClass 𝒞) (h' : L'.IsInIdealClass 𝒞) :
    L.Homothetic L' :=
  PeriodPairHomothetyClass.mk_eq_mk_iff.mp (congrArg Subtype.val
    ((cmHomothetyClassEquivPic d hn).injective
      (((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h.leftOrder_eq).mp h).trans
        ((isInIdealClass_iff_cmHomothetyClassEquivPic_eq h'.leftOrder_eq).mp h').symm)))

/-- *Multiplying by an ideal multiplies the class.* If {lean}`L` lies in the class {lean}`𝒞` and the
lattice of {lean}`L'` is $`\iota(\mathfrak{b}) \Lambda_L` for an invertible ideal {lean}`𝔟`, then
{lean}`L'` lies in the class $`[\mathfrak{b}] \mathcal{C}`. -/
theorem IsInIdealClass.mul (h : L.IsInIdealClass 𝒞)
    {𝔟 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals}
    (hL' : L'.lattice = complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
      (𝔟 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) * L.lattice) :
    L'.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞) := by
  have hO := h.leftOrder_eq
  set x : {x : PeriodPairHomothetyClass // x.leftOrder =
      complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn} :=
    ⟨PeriodPairHomothetyClass.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hO⟩
  have hx := coe_smul_of_lattice_eq_mul d hn (x := x) rfl hL'
  have hO' : L'.lattice.leftOrder =
      complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn := by
    rw [← PeriodPairHomothetyClass.leftOrder_mk, ← hx]
    exact ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 • x).property
  -- The homothety class of `L'` is `[𝔟] • x`.
  have hx' : (⟨PeriodPairHomothetyClass.mk L',
      (PeriodPairHomothetyClass.leftOrder_mk L').trans hO'⟩ :
        {x : PeriodPairHomothetyClass // x.leftOrder =
          complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hn}) =
      (numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 • x := Subtype.ext hx.symm
  have h𝒞 := (isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO).mp h
  rw [cmHomothetyClassEquivPic_apply] at h𝒞
  rw [isInIdealClass_iff_cmHomothetyClassEquivPic_eq hO', hx', cmHomothetyClassEquivPic_apply,
    posDefProperClassToPic_cmHomothetyClassEquivPosDefProperClass_smul, h𝒞]

/-- *Lattices in the classes {lean}`𝒞` and $`[\mathfrak{b}] \mathcal{C}`.* If {lean}`L` lies in the
class {lean}`𝒞` and {lean}`L'` in the class $`[\mathfrak{b}] \mathcal{C}`, then the lattice of
{lean}`L'` is $`c \iota(\mathfrak{b}) \Lambda_L` for some $`c \in \mathbb{C}^x`. -/
theorem IsInIdealClass.exists_lattice_eq_map_mulLeft_mul (h : L.IsInIdealClass 𝒞)
    {𝔟 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals}
    (h' : L'.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞)) :
    ∃ c : ℂˣ, L'.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
      (𝔟 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) * L.lattice).map
        (LinearMap.mulLeft ℤ (c : ℂ)) := by
  obtain ⟨M, hM⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal_mul d hn 𝔟 h.leftOrder_eq
  obtain ⟨c, hc⟩ := homothetic_def.mp ((h.mul hM).homothetic h')
  exact ⟨c, by rw [hc, lattice_smul, hM]⟩

/-! ### CM lattices in every class -/

/-- *Every ideal class contains a CM lattice*: for $`d \equiv 3 \pmod 4`, every class {lean}`𝒞` in
the Picard group of the order of discriminant $`-d` contains a period pair satisfying
{forward_lean}`IsCMLattice d t a₁` for some $`t` and $`a_1`. -/
theorem exists_isCMLattice_isInIdealClass (hd : d % 4 = 3)
    (𝒞 : Pic (numberFieldOrder (-d : ℤ) hn)) :
    ∃ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ ∧ L.IsInIdealClass 𝒞 := by
  obtain ⟨𝔞, rfl⟩ := (numberFieldOrder (-d : ℤ) hn).mkPic_surjective 𝒞
  obtain ⟨L𝔞, hL𝔞⟩ := exists_periodPair_lattice_eq_complexFractionalIdeal d hn 𝔞
  have h𝔞 : L𝔞.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔞) :=
    isInIdealClass_mkPic (c := 1) (by simp [hL𝔞])
  obtain ⟨c, t, a₁, hc⟩ := L𝔞.exists_isCMLattice_smul (h𝔞.cmOmega_mul_mem hd)
  exact ⟨c • L𝔞, t, a₁, hc, h𝔞.of_homothetic (homothetic_smul_right c L𝔞)⟩

/-- *The product of an ideal and a CM lattice.* For $`d \equiv 3 \pmod 4`, if {lean}`L` lies in the
class {lean}`𝒞`, then for every invertible ideal {lean}`𝔟` there is a CM lattice in the class
$`[\mathfrak{b}] \mathcal{C}` whose lattice is $`c \iota(\mathfrak{b}) \Lambda_L` for some
$`c \in \mathbb{C}^x`. -/
theorem IsInIdealClass.exists_isCMLattice_lattice_eq_map_mulLeft_mul (hd : d % 4 = 3)
    (h : L.IsInIdealClass 𝒞) (𝔟 : (numberFieldOrder (-d : ℤ) hn).invertibleProperFractionalIdeals) :
    ∃ (D : PeriodPair) (t a₁ : ℂ) (c : ℂˣ), D.IsCMLattice d t a₁ ∧
      D.IsInIdealClass ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞) ∧
      D.lattice = (complexFractionalIdeal (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d))
        (𝔟 : FractionalIdeal _ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) * L.lattice).map
          (LinearMap.mulLeft ℤ (c : ℂ)) := by
  obtain ⟨D, t, a₁, hD, hD𝒞⟩ :=
    exists_isCMLattice_isInIdealClass hd ((numberFieldOrder (-d : ℤ) hn).mkPic 𝔟 * 𝒞)
  obtain ⟨c, hc⟩ := h.exists_lattice_eq_map_mulLeft_mul hD𝒞
  exact ⟨D, t, a₁, c, hD, hD𝒞, hc⟩

/-- *A family of CM lattices indexed by the ideal classes.* A CM lattice $`C = (L, t, a_1)` in the
class {lean}`𝒞₀` extends to a family $`(D_{\mathcal{C}})` of CM lattices, $`D_{\mathcal{C}}` in the
class $`\mathcal{C}`, with $`D_{\mathcal{C}_0} = C`. -/
theorem exists_forall_isCMLattice_isInIdealClass {t a₁ : ℂ}
    (hC : L.IsCMLattice d t a₁) {𝒞₀ : Pic (numberFieldOrder (-d : ℤ) hn)}
    (h : L.IsInIdealClass 𝒞₀) :
    ∃ D : Pic (numberFieldOrder (-d : ℤ) hn) → PeriodPair × ℂ × ℂ,
      (∀ 𝒞, (D 𝒞).1.IsCMLattice d (D 𝒞).2.1 (D 𝒞).2.2 ∧ (D 𝒞).1.IsInIdealClass 𝒞) ∧
        D 𝒞₀ = (L, t, a₁) := by
  classical
  have hd := mod_four_eq_three_of_cmOmega_mul_mem fun _ hl ↦ hC.isCMPoint.cmOmega_mul_mem hl
  choose L' t' a₁' hL' using fun 𝒞 ↦ exists_isCMLattice_isInIdealClass (hn := hn) hd 𝒞
  refine ⟨Function.update (fun 𝒞 ↦ (L' 𝒞, t' 𝒞, a₁' 𝒞)) 𝒞₀ (L, t, a₁), ?_,
    Function.update_self ..⟩
  exact (Function.forall_update_iff _ (p := fun (𝒞 : Pic (numberFieldOrder (-d : ℤ) hn))
    (D : PeriodPair × ℂ × ℂ) ↦ D.1.IsCMLattice d D.2.1 D.2.2 ∧ D.1.IsInIdealClass 𝒞)).mpr
      ⟨⟨hC, h⟩, fun 𝒞 _ ↦ hL' 𝒞⟩

end PeriodPair
