/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Extend
public import TauCeti.RingTheory.MennickeSymbol.Matrix
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
import scripts.DocRoles

set_option doc.verso true

/-!
# Mennicke symbols from homomorphisms on $`\operatorname{SL}_n(A, I)`, $`n \ge 3`

Let $`A` be a commutative ring, $`I` an ideal of $`A`, and $`n` a finite index type with at least
three elements. Write $`\operatorname{SL}_n(A, I)` for the principal congruence subgroup of level
$`I`, the kernel of reduction $`\operatorname{SL}_n(A) \to \operatorname{SL}_n(A / I)`. Let
$`\kappa \colon \operatorname{SL}_n(A, I) \to C` be a homomorphism to an arbitrary group which is
invariant under conjugation by elementary matrices: $`\kappa(x g x^{-1}) = \kappa(g)` whenever the
image of $`x \in \operatorname{SL}_n(A)` in $`\operatorname{GL}_n(A)` lies in the elementary
subgroup $`E_n(A)`. Fix an embedding $`e \colon \operatorname{Fin}(2) \hookrightarrow n`, such as
the inclusion of the first two indices, and write $`g \oplus 1` for the extension by the identity
along $`e` of $`g \in \operatorname{SL}_2(A, I)`.

Bass, Milnor and Serre prove that $`(a, b) \mapsto \kappa (g \oplus 1)`, for any
$`g \in \operatorname{SL}_2(A, I)` with first row $`(a, b)`, is a well-defined Mennicke symbol on
$`W(A, I)` (Theorem 5.4). Such homomorphisms include the class map of $`\operatorname{SL}_n(A, I)`
into relative $`K_1(A, I)`, by the relative Whitehead lemma, and the projection onto
$`\operatorname{SL}_n(A, I) / E_n(A, I)` whenever
$`[E_n(A), \operatorname{SL}_n(A, I)] \le E_n(A, I)`. The induced Mennicke symbol factors through
the universal Mennicke group ({name}`Ideal.MennickeGroup.lift`), which is how Bass, Milnor and Serre
compute these groups.

The argument only uses three-by-three products.

* $`\kappa` kills every transvection $`e_{ij}(t)` of $`\operatorname{SL}_n(A, I)`
  ({name}`TauCeti.map_transvectionKer_eq_one`): it is the commutator of $`e_{il}(t)`, for a third
  index $`l`, with the elementary matrix $`e_{lj}(1)`.
* Two matrices of $`\operatorname{SL}_2(A, I)` with the same first row differ by a lower
  transvection with parameter in $`I` ({name}`Ideal.MennickePair.ofSL_eq_ofSL_iff`), so the value
  does not depend on the completion.
* The first Mennicke move $`(a, b) \mapsto (a, b + t a)`, $`t \in I`, is right multiplication by
  $`e_{01}(t)`; the second, $`(a, b) \mapsto (a + t b, b)` with $`t \in A`, is conjugation by
  $`e_{10}(-t)`.
* For $`\alpha_1 = [[a, b_1], [c_1, d_1]]` and $`\alpha_2 = [[a, b_2], [c_2, d_2]]` in
  $`\operatorname{SL}_2(A, I)`, in $`\operatorname{SL}_3(A)`
  $`(\alpha_1 \oplus 1) (1 \oplus \alpha_2) = e_{21}(c_2) F e_{10}(c_1) e_{12}(d_1 b_2) e_{01}(b_1)`,
  where $`F` is the matrix $`\beta = [[a, b_1 b_2], [-c_1 c_2, d_2 - c_2 d_1 b_2]]` of
  $`\operatorname{SL}_2(A, I)` placed on the coordinates $`0` and $`2`. Since $`1 \oplus \alpha_2`
  is conjugate to $`\alpha_2 \oplus 1` by a cyclic permutation matrix and $`F` to $`\beta \oplus 1`
  by a signed permutation matrix, both elementary, this gives $`[b_1 b_2/a] = [b_1/a] [b_2/a]`.

## Main definitions

* {forward}`Ideal.mennickeSymbolOfSL`: the first-row symbol $`(a, b) \mapsto \kappa (g \oplus 1)` of
  $`\kappa`, evaluated on the Bézout completion {name}`Ideal.MennickePair.toSL`.

## Main results

* {forward}`Ideal.mennickeSymbolOfSL_ofSL`: the symbol does not depend on the completion.
* {forward}`Ideal.eq_mennickeSymbolOfSL`: it is the only function on $`W(A, I)` with these values.
* {forward}`Ideal.isMennickeSymbol_mennickeSymbolOfSL`: it is a Mennicke symbol (Bass–Milnor–Serre,
  Theorem 5.4).

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for
  $`\operatorname{SL}_n` ($`n \ge 3`) and $`\operatorname{Sp}_{2n}` ($`n \ge 2`)*, Publ. Math. IHÉS
  33 (1967), 59–137, §5, Theorem 5.4, pp. 101–103.
-/

public section

open Matrix (SpecialLinearGroup GeneralLinearGroup)
open Matrix.SpecialLinearGroup (apply_mem_of_mem_ker_map_quotientMk
  apply_self_sub_one_mem_of_mem_ker_map_quotientMk coe_transvectionKer transvectionKer)
open TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A} {C : Type*} [Group C]

/-! ### The block computation in $`\operatorname{SL}_3` -/

section FinThree

/-- The inclusion {lean}`Fin 2 ↪ Fin 3` of the first two indices. -/
private abbrev incl : Fin 2 ↪ Fin 3 :=
  Fin.castLEEmb (by decide)

private theorem coe_extendSL_incl (g : SpecialLinearGroup (Fin 2) A) :
    ((incl.extendSL A g : SpecialLinearGroup (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) =
      !![g 0 0, g 0 1, 0; g 1 0, g 1 1, 0; 0, 0, 1] := by
  have h2 : (2 : Fin 3) ∉ Set.range incl := by
    rintro ⟨k, hk⟩
    have := congrArg Fin.val hk
    simp at this
    omega
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact Function.Embedding.coe_extendSL_apply_apply g 0 0
    | exact Function.Embedding.coe_extendSL_apply_apply g 0 1
    | exact Function.Embedding.coe_extendSL_apply_apply g 1 0
    | exact Function.Embedding.coe_extendSL_apply_apply g 1 1
    | exact Function.Embedding.coe_extendSL_apply_of_notMem_left g h2 _
    | exact Function.Embedding.coe_extendSL_apply_of_notMem_right g _ h2

/-- The permutation matrix of the cycle $`0 \mapsto 1 \mapsto 2 \mapsto 0`. -/
private def cycleSL : SpecialLinearGroup (Fin 3) A :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by simp [Matrix.det_fin_three]⟩

/-- The signed permutation matrix $`e_1 \mapsto e_2 \mapsto -e_1`. -/
private def swapSL : SpecialLinearGroup (Fin 3) A :=
  ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by simp [Matrix.det_fin_three]⟩

private theorem coe_cycleSL_inv :
    ((cycleSL⁻¹ : SpecialLinearGroup (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) =
      !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
  simp [cycleSL]

private theorem coe_swapSL_inv :
    ((swapSL⁻¹ : SpecialLinearGroup (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) =
      !![1, 0, 0; 0, 0, 1; 0, -1, 0] := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
  simp [swapSL]

/-- The cyclic permutation matrix is the product $`n_{02} n_{10}` of two signed Weyl words. -/
private theorem toGL_cycleSL_mem :
    SpecialLinearGroup.toGL (cycleSL : SpecialLinearGroup (Fin 3) A) ∈
      elementarySubgroup (Fin 3) A := by
  have h : SpecialLinearGroup.toGL (cycleSL : SpecialLinearGroup (Fin 3) A) =
      transvectionWeylElement (show (0 : Fin 3) ≠ 2 by decide) *
        transvectionWeylElement (show (1 : Fin 3) ≠ 0 by decide) := by
    refine Units.ext ?_
    rw [SpecialLinearGroup.coe_GL_coe_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleSL, transvectionWeylElement_def, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
  rw [h]
  exact mul_mem (transvectionWeylElement_mem_elementarySubgroup _)
    (transvectionWeylElement_mem_elementarySubgroup _)

/-- The signed permutation matrix is the signed Weyl word $`n_{21}`. -/
private theorem toGL_swapSL_mem :
    SpecialLinearGroup.toGL (swapSL : SpecialLinearGroup (Fin 3) A) ∈
      elementarySubgroup (Fin 3) A := by
  have h : SpecialLinearGroup.toGL (swapSL : SpecialLinearGroup (Fin 3) A) =
      transvectionWeylElement (show (2 : Fin 3) ≠ 1 by decide) := by
    refine Units.ext ?_
    rw [SpecialLinearGroup.coe_GL_coe_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapSL, transvectionWeylElement_def, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
  rw [h]
  exact transvectionWeylElement_mem_elementarySubgroup _

/-- For $`\alpha_1 = [[a, b_1], [c_1, d_1]]` and $`\alpha_2 = [[a, b_2], [c_2, d_2]]` in
$`\operatorname{SL}_2(A, I)` with the same upper-left entry, the matrix
$`[[a, b_1 b_2], [-c_1 c_2, d_2 - c_2 d_1 b_2]]` of $`\operatorname{SL}_2(A, I)`, whose first row is
$`(a, b_1 b_2)`. -/
private def mulSndSL (α₁ α₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (α₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (α₂ : SpecialLinearGroup (Fin 2) A) 0 0) :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker :=
  ⟨⟨!![(α₁ : SpecialLinearGroup (Fin 2) A) 0 0,
      (α₁ : SpecialLinearGroup (Fin 2) A) 0 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1;
      -((α₁ : SpecialLinearGroup (Fin 2) A) 1 0 * (α₂ : SpecialLinearGroup (Fin 2) A) 1 0),
      (α₂ : SpecialLinearGroup (Fin 2) A) 1 1 - (α₂ : SpecialLinearGroup (Fin 2) A) 1 0 *
        (α₁ : SpecialLinearGroup (Fin 2) A) 1 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1], by
    have d₁ := (α₁ : SpecialLinearGroup (Fin 2) A).det_coe
    have d₂ := (α₂ : SpecialLinearGroup (Fin 2) A).det_coe
    rw [Matrix.det_fin_two] at d₁ d₂
    rw [Matrix.det_fin_two_of]
    linear_combination d₂ - (α₂ : SpecialLinearGroup (Fin 2) A) 0 1 *
      (α₂ : SpecialLinearGroup (Fin 2) A) 1 0 * d₁ + (α₂ : SpecialLinearGroup (Fin 2) A) 1 1 * h⟩,
    SpecialLinearGroup.mem_ker_map_quotientMk_iff.2 fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simpa using apply_self_sub_one_mem_of_mem_ker_map_quotientMk α₁.property 0
      · simpa using I.mul_mem_right _
          (apply_mem_of_mem_ker_map_quotientMk α₁.property zero_ne_one)
      · simpa using I.neg_mem (I.mul_mem_right _
          (apply_mem_of_mem_ker_map_quotientMk α₁.property one_ne_zero))
      · -- `d₂ - c₂ d₁ b₂ - 1 = (d₂ - 1) - c₂ d₁ b₂`
        simpa [sub_right_comm] using
          I.sub_mem (apply_self_sub_one_mem_of_mem_ker_map_quotientMk α₂.property 1)
            (I.mul_mem_right _ (I.mul_mem_right _
              (apply_mem_of_mem_ker_map_quotientMk α₂.property one_ne_zero)))⟩

private theorem coe_mulSndSL
    (α₁ α₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (α₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (α₂ : SpecialLinearGroup (Fin 2) A) 0 0) :
    ((mulSndSL α₁ α₂ h : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
      Matrix (Fin 2) (Fin 2) A) =
      !![(α₁ : SpecialLinearGroup (Fin 2) A) 0 0,
        (α₁ : SpecialLinearGroup (Fin 2) A) 0 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1;
        -((α₁ : SpecialLinearGroup (Fin 2) A) 1 0 * (α₂ : SpecialLinearGroup (Fin 2) A) 1 0),
        (α₂ : SpecialLinearGroup (Fin 2) A) 1 1 - (α₂ : SpecialLinearGroup (Fin 2) A) 1 0 *
          (α₁ : SpecialLinearGroup (Fin 2) A) 1 1 * (α₂ : SpecialLinearGroup (Fin 2) A) 0 1] :=
  (rfl)

/-- The block identity behind multiplicativity:
$`(\alpha_1 \oplus 1) \cdot \operatorname{cycle} (\alpha_2 \oplus 1) \operatorname{cycle}^{-1} = e_{21}(c_2) \cdot \operatorname{swap} (\beta \oplus 1) \operatorname{swap}^{-1} \cdot e_{10}(c_1) e_{12}(d_1 b_2) e_{01}(b_1)`
in $`\operatorname{SL}_3(A, I)`, for $`\beta` = {lean}`Ideal.mulSndSL α₁ α₂`. -/
private theorem mulSndSL_identity
    (α₁ α₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (α₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (α₂ : SpecialLinearGroup (Fin 2) A) 0 0) :
    incl.extendSLKer (Ideal.Quotient.mk I) α₁ *
        MulAut.conjNormal cycleSL (incl.extendSLKer (Ideal.Quotient.mk I) α₂) =
      transvectionKer (show (2 : Fin 3) ≠ 1 by decide)
          (apply_mem_of_mem_ker_map_quotientMk α₂.property one_ne_zero) *
        MulAut.conjNormal swapSL (incl.extendSLKer (Ideal.Quotient.mk I) (mulSndSL α₁ α₂ h)) *
        transvectionKer (show (1 : Fin 3) ≠ 0 by decide)
          (apply_mem_of_mem_ker_map_quotientMk α₁.property one_ne_zero) *
        transvectionKer (show (1 : Fin 3) ≠ 2 by decide)
          (I.mul_mem_left ((α₁ : SpecialLinearGroup (Fin 2) A) 1 1)
            (apply_mem_of_mem_ker_map_quotientMk α₂.property zero_ne_one)) *
        transvectionKer (show (0 : Fin 3) ≠ 1 by decide)
          (apply_mem_of_mem_ker_map_quotientMk α₁.property zero_ne_one) := by
  have d₁ := (α₁ : SpecialLinearGroup (Fin 2) A).det_coe
  rw [Matrix.det_fin_two] at d₁
  refine Subtype.ext (Subtype.ext ?_)
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, SpecialLinearGroup.coe_mul,
    Function.Embedding.coe_extendSLKer, coe_extendSL_incl, coe_cycleSL_inv,
    coe_swapSL_inv, coe_transvectionKer, SpecialLinearGroup.transvection_coe, coe_mulSndSL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleSL, swapSL, h, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
      Matrix.one_apply] <;>
    grind

end FinThree

/-! ### The first-row symbol of a homomorphism on $`\operatorname{SL}_n(A, I)` -/

section Symbol

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- An embedding of {lean}`Fin 2` into an index type with at least three elements extends to an
embedding of {lean}`Fin 3` ({name}`Fin.Embedding.restrictSurjective_of_le_natCard`). -/
private theorem exists_trans_eq (hn : 3 ≤ Fintype.card n) (e : Fin 2 ↪ n) :
    ∃ f : Fin 3 ↪ n, incl.trans f = e :=
  Fin.Embedding.restrictSurjective_of_le_natCard (by decide)
    (by rwa [Nat.card_eq_fintype_card]) e

variable (I) in
/-- *The first-row symbol of a homomorphism on $`\operatorname{SL}_n(A, I)`.* For an embedding
{lean}`e : Fin 2 ↪ n` and a homomorphism $`\kappa \colon \operatorname{SL}_n(A, I) \to C`, the value
at $`(a, b) \in W(A, I)` is {lean}`κ` of the extension by the identity along {lean}`e` of the Bézout
completion {name}`Ideal.MennickePair.toSL` of $`(a, b)` in $`\operatorname{SL}_2(A, I)`. When
{lean}`n` has at least three elements and {lean}`κ` is invariant under conjugation by elementary
matrices, any other completion gives the same value ({forward}`Ideal.mennickeSymbolOfSL_ofSL`) and
this is a Mennicke symbol ({forward}`Ideal.isMennickeSymbol_mennickeSymbolOfSL`). -/
noncomputable def mennickeSymbolOfSL (e : Fin 2 ↪ n)
    (κ : (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* C)
    (p : MennickePair I) : C :=
  κ (e.extendSLKer (Ideal.Quotient.mk I) p.toSL)

theorem mennickeSymbolOfSL_def (e : Fin 2 ↪ n)
    (κ : (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* C) (p : MennickePair I) :
    I.mennickeSymbolOfSL e κ p = κ (e.extendSLKer (Ideal.Quotient.mk I) p.toSL) :=
  (rfl)

variable {e : Fin 2 ↪ n} {κ : (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →* C}

/-- *Independence of the completion.* If {lean}`n` has at least three elements and {lean}`κ` is
invariant under conjugation by elementary matrices, the first-row symbol of {lean}`κ` takes the
value $`\kappa (g \oplus 1)` on the first row of every $`g \in \operatorname{SL}_2(A, I)`. -/
theorem mennickeSymbolOfSL_ofSL (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
    I.mennickeSymbolOfSL e κ (MennickePair.ofSL g) =
      κ (e.extendSLKer (Ideal.Quotient.mk I) g) := by
  -- `g = τ c` for the chosen completion `c` and a lower transvection `τ` at level `I`
  obtain ⟨t, ht, hτ⟩ := MennickePair.mem_stabilizerSL_iff.1
    (MennickePair.ofSL_eq_ofSL_iff.1 (MennickePair.ofSL_toSL (MennickePair.ofSL g)))
  have hτ' : g * (MennickePair.ofSL g).toSL⁻¹ = transvectionKer one_ne_zero ht :=
    Subtype.ext (hτ.trans (coe_transvectionKer _ ht).symm)
  have hg : g = transvectionKer one_ne_zero ht * (MennickePair.ofSL g).toSL := by
    rw [← hτ', inv_mul_cancel_right]
  rw [mennickeSymbolOfSL_def]
  conv_rhs => rw [hg]
  rw [map_mul, map_mul, Function.Embedding.extendSLKer_transvectionKer,
    map_transvectionKer_eq_one_of_three_le_card hn hκ, one_mul]

/-- *Uniqueness of the first-row symbol.* A function on $`W(A, I)` taking the value
$`\kappa (g \oplus 1)` on the first row of every $`g \in \operatorname{SL}_2(A, I)` is the first-row
symbol of {lean}`κ`. -/
theorem eq_mennickeSymbolOfSL {s : MennickePair I → C}
    (hs : ∀ g, s (MennickePair.ofSL g) = κ (e.extendSLKer (Ideal.Quotient.mk I) g)) :
    s = I.mennickeSymbolOfSL e κ :=
  funext fun p ↦ by rw [← MennickePair.ofSL_toSL p, hs, MennickePair.ofSL_toSL, mennickeSymbolOfSL]

/-- The first Mennicke move: $`(a, b + t a)` with $`t \in I` is the first row of $`g e_{01}(t)`. -/
private theorem mennickeSymbolOfSL_shiftSnd (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) (t : A) (ht : t ∈ I) :
    I.mennickeSymbolOfSL e κ ((MennickePair.ofSL g).shiftSnd t ht) =
      I.mennickeSymbolOfSL e κ (MennickePair.ofSL g) := by
  have hrow : MennickePair.ofSL (g * transvectionKer zero_ne_one ht) =
      (MennickePair.ofSL g).shiftSnd t ht := by
    ext <;> simp [coe_transvectionKer, SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
      Fin.sum_univ_two, add_comm, mul_comm]
  rw [← hrow, mennickeSymbolOfSL_ofSL hn hκ, mennickeSymbolOfSL_ofSL hn hκ, map_mul, map_mul,
    Function.Embedding.extendSLKer_transvectionKer,
    map_transvectionKer_eq_one_of_three_le_card hn hκ, mul_one]

/-- The second Mennicke move: $`(a + t b, b)` is the first row of $`e_{10}(-t) g e_{10}(-t)^{-1}`.
-/
private theorem mennickeSymbolOfSL_shiftFst (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) (t : A) :
    I.mennickeSymbolOfSL e κ ((MennickePair.ofSL g).shiftFst t) =
      I.mennickeSymbolOfSL e κ (MennickePair.ofSL g) := by
  have hL : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection
      (one_ne_zero : (1 : Fin 2) ≠ 0) (-t)) ∈ elementarySubgroup (Fin 2) A := by
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_elementarySubgroup _ _
  have hrow : MennickePair.ofSL (MulAut.conjNormal (SpecialLinearGroup.transvection
      (one_ne_zero : (1 : Fin 2) ≠ 0) (-t)) g) = (MennickePair.ofSL g).shiftFst t := by
    ext <;> simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [← hrow, mennickeSymbolOfSL_ofSL hn hκ, mennickeSymbolOfSL_ofSL hn hκ,
    Function.Embedding.extendSLKer_conjNormal,
    hκ _ (Function.Embedding.toGL_extendSL_mem_elementarySubgroup _ hL)]

/-- Multiplicativity in the second entry, from the block identity {name}`Ideal.mulSndSL_identity`.
-/
private theorem mennickeSymbolOfSL_mulSnd (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (g₁ g₂ : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker)
    (h : (MennickePair.ofSL g₁).fst = (MennickePair.ofSL g₂).fst) :
    I.mennickeSymbolOfSL e κ ((MennickePair.ofSL g₁).mulSnd (MennickePair.ofSL g₂) h) =
      I.mennickeSymbolOfSL e κ (MennickePair.ofSL g₁) *
        I.mennickeSymbolOfSL e κ (MennickePair.ofSL g₂) := by
  obtain ⟨f, rfl⟩ := exists_trans_eq hn e
  have h' : (g₁ : SpecialLinearGroup (Fin 2) A) 0 0 = (g₂ : SpecialLinearGroup (Fin 2) A) 0 0 := by
    simpa using h
  have hrow : MennickePair.ofSL (mulSndSL g₁ g₂ h') =
      (MennickePair.ofSL g₁).mulSnd (MennickePair.ofSL g₂) h := by
    ext <;> simp [coe_mulSndSL]
  have key := congrArg (κ ∘ f.extendSLKer (Ideal.Quotient.mk I)) (mulSndSL_identity g₁ g₂ h')
  simp only [Function.comp_apply, map_mul, Function.Embedding.extendSLKer_conjNormal,
    hκ _ (Function.Embedding.toGL_extendSL_mem_elementarySubgroup f toGL_cycleSL_mem),
    hκ _ (Function.Embedding.toGL_extendSL_mem_elementarySubgroup f toGL_swapSL_mem),
    Function.Embedding.extendSLKer_transvectionKer,
    map_transvectionKer_eq_one_of_three_le_card hn hκ, one_mul, mul_one,
    Function.Embedding.extendSLKer_extendSLKer] at key
  rw [← hrow, mennickeSymbolOfSL_ofSL hn hκ, mennickeSymbolOfSL_ofSL hn hκ,
    mennickeSymbolOfSL_ofSL hn hκ, key]

/-- *The first-row symbol is a Mennicke symbol* (Bass–Milnor–Serre, Theorem 5.4). If {lean}`n` has
at least three elements and $`\kappa \colon \operatorname{SL}_n(A, I) \to C` is invariant under
conjugation by elementary matrices, then $`(a, b) \mapsto \kappa (g \oplus 1)`, for
$`g \in \operatorname{SL}_2(A, I)` with first row $`(a, b)`, is a Mennicke symbol on $`W(A, I)`. -/
theorem isMennickeSymbol_mennickeSymbolOfSL (hn : 3 ≤ Fintype.card n)
    (hκ : ∀ x : SpecialLinearGroup n A, SpecialLinearGroup.toGL x ∈ elementarySubgroup n A →
      ∀ g, κ (MulAut.conjNormal x g) = κ g) :
    IsMennickeSymbol (I.mennickeSymbolOfSL e κ) where
  map_shiftSnd p t ht := by
    obtain ⟨g, rfl⟩ := MennickePair.ofSL_surjective p
    exact mennickeSymbolOfSL_shiftSnd hn hκ g t ht
  map_shiftFst p t := by
    obtain ⟨g, rfl⟩ := MennickePair.ofSL_surjective p
    exact mennickeSymbolOfSL_shiftFst hn hκ g t
  map_mulSnd p q h := by
    obtain ⟨g₁, rfl⟩ := MennickePair.ofSL_surjective p
    obtain ⟨g₂, rfl⟩ := MennickePair.ofSL_surjective q
    exact mennickeSymbolOfSL_mulSnd hn hκ g₁ g₂ h

end Symbol

end Ideal
