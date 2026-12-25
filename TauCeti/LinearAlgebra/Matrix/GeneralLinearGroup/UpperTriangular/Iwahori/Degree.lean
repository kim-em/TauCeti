/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import TauCeti.Data.Fintype.Card.FilterOrder
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of cosets in a dominant pro-$`p` Iwahori double coset

Let $`K` be a field with a valuation subring $`\mathcal{O}` and valuation $`v`, and let
$`I_1 \subseteq \operatorname{GL}_m(K)` be the image of the pro-$`p` Iwahori subgroup
{name}`TauCeti.iwahoriOne` of $`m` and 𝒪. For a diagonal matrix $`t` that is _dominant_,
$`v(t(i)) \le v(t(j))` for $`i \le j`, the cosets $`h I_1` contained in $`I_1 t I_1` are in
bijection with $`I_1 / (I_1 \cap t I_1 t^{-1})`, and this file counts them:

$`[I_1 : I_1 \cap t I_1 t^{-1}] = \prod_{i < j} [\mathcal{O} : \{x \mid v(x) \le v(t(i) / t(j))\}]`

({forward}`TauCeti.relIndex_toConjAct_diagGL_smul_map_iwahoriOne`). This number is the degree of
$`t`: on $`I_1`-fixed vectors of a smooth representation the operator of $`I_1 t I_1` is the degree
times $`U_t = e_{I_1} \circ \rho(t)`
({name (scope := "TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori")}`Representation.doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator`).
For the ring of integers of a nonarchimedean local field with residue field of $`q` elements, the
factor at $`(i, j)` is classically
$`q^{\operatorname{ord}(t(i)) - \operatorname{ord}(t(j))} = |t j / t i|`; the indices are not
converted to absolute values here.

## The count

By the Iwahori factorisation every $`k \in I_1` is $`u \cdot l` with $`u \in I_1` upper
unitriangular and $`l` lower triangular; conjugation by the dominant $`t^{-1}` keeps $`l` in $`I_1`,
so $`k` and $`u` have the same coset modulo $`I_1 \cap t I_1 t^{-1}`. An upper-unitriangular $`w`
lies in $`t I_1 t^{-1}` exactly when $`v(w(i, j)) \le v(t(i) / t(j))` for $`i < j`
({forward}`TauCeti.diagGL_inv_mul_mul_mem_map_iwahoriOne_iff`). For a family $`c` of classes
$`c(i, j) \in \mathcal{O} / \{x \mid v(x) \le v(t(i) / t(j))\}` let $`r c \in I_1` be the
upper-unitriangular matrix with chosen representatives as entries. Then $`c \mapsto r c` is
injective modulo $`I_1 \cap t I_1 t^{-1}`: the entries of $`u^{-1} \cdot r(c)` determine $`c`,
column by column from the bottom up, since multiplying by the upper-unitriangular $`u^{-1}` changes
an entry only by entries below it. When there are finitely many families, this injectivity for a
fixed $`u` makes the families of classes of the entries of $`u^{-1} \cdot r(c)` exhaust all
families, so some $`r(c)` has the coset of $`u`; otherwise both sides of the count are infinite, and
both indices are $`0`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
* The count by upper-unitriangular representatives follows grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), the file
  grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean (the source's definition New.iwahoriDegree, the
  source's lemma expressing the Hecke operator of an Iwahori double coset as the Iwahori degree
  times a scalar, the source's lemma on the Hecke coset of a single-entry diagonal matrix); here it
  is stated as an index for an arbitrary valuation subring, the infinite case included, and
  evaluated explicitly for minuscule uniformizer coweights
  ({forward}`ValuationSubring.relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne`,
  {forward}`ValuationSubring.relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne`).
-/

public section

namespace TauCeti

open Matrix
open scoped Pointwise

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [LinearOrder m]

/-- *Conjugating an upper-unitriangular matrix into $`I_1`.* For an upper-unitriangular {lean}`u`
and a diagonal {lean}`t`, the conjugate $`\operatorname{diag}(t)^{-1} u \operatorname{diag}(t)` lies
in the pro-$`p` Iwahori subgroup $`I_1` exactly when $`v(u(i, j)) \le v(t(i) / t(j))` for all
$`i < j`; equivalently, {lean}`u` lies in $`\operatorname{diag}(t) I_1 \operatorname{diag}(t)^{-1}`.
-/
theorem diagGL_inv_mul_mul_mem_map_iwahoriOne_iff {t : m → Kˣ} {u : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K) :
    (GeneralLinearGroup.diagonal t)⁻¹ * u * GeneralLinearGroup.diagonal t ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      ∀ ⦃i j⦄, i < j → A.valuation ((u : Matrix m m K) i j) ≤ A.valuation ((t i : K) / t j) := by
  -- Conjugation divides the entry `(i, j)` by `t i / t j`.
  have hdiv (i j : m) : A.valuation ((((t i)⁻¹ : Kˣ) : K) * (u : Matrix m m K) i j * t j) ≤ 1 ↔
      A.valuation ((u : Matrix m m K) i j) ≤ A.valuation ((t i : K) / t j) := by
    have hpos : 0 < A.valuation ((t i : K) / t j) := by simp [pos_iff_ne_zero]
    rw [← div_le_one₀ hpos, ← map_div₀, Units.val_inv_eq_inv_val]
    congr! 2
    field_simp
  have hu' := UpperUnitriangularGroup.mem_iff.mp hu
  have hlow {i j : m} (hji : j < i) : (u : Matrix m m K) i j = 0 := hu'.isUpperTriangular hji
  rw [mem_map_iwahoriOne_iff]
  simp only [diagGL_inv_mul_mul_apply]
  refine ⟨fun ⟨h1, _, _⟩ i j _ ↦ (hdiv i j).mp (h1 i j), fun h ↦ ⟨fun i j ↦ ?_, fun i j hji ↦ ?_,
    fun i ↦ ?_⟩⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hdiv i j).mpr (h hij)
    · simp [hu'.apply_diag]
    · simp [hlow hji]
  · simp [hlow hji]
  · simp [hu'.apply_diag]

/-! ### Upper-unitriangular representatives of the cosets -/

section Representatives

variable {A} (t : m → Kˣ)

/-- The families of classes $`c(i, j) \in \mathcal{O} / \{x \mid v(x) \le v(t(i) / t(j))\}` over the
pairs $`i < j`. -/
private abbrev Classes : Type _ :=
  ∀ p : {p : m × m // p.1 < p.2}, A.toSubring.toAddSubgroup ⧸
    (A.valuation.leAddSubgroup (A.valuation ((t p.val.1 : K) / t p.val.2))).addSubgroupOf
      A.toSubring.toAddSubgroup

variable {t}

/-- The upper-unitriangular matrix whose entries above the diagonal are the chosen representatives
of a family of classes. -/
private noncomputable def classRep (c : Classes (A := A) t) : upperUnitriangularGroup m K :=
  upperUnitriangularOfEntries fun p ↦ ((Quotient.out (c p) : A.toSubring.toAddSubgroup) : K)

/-- The entries of {lean}`classRep c`: $`1` on the diagonal, the representatives above it, $`0`
below. -/
private theorem classRep_apply (c : Classes (A := A) t) (i j : m) :
    ((classRep c : GL m K) : Matrix m m K) i j =
      if i = j then 1 else if h : i < j then
        ((Quotient.out (c ⟨(i, j), h⟩) : A.toSubring.toAddSubgroup) : K) else 0 := by
  rw [classRep, coe_upperUnitriangularOfEntries_apply]
  split_ifs with h1 h2
  · subst h1
    exact unitDiagonalMatrixOfEntries_apply_self _ _ _
  · exact unitDiagonalMatrixOfEntries_apply_of_mem _ _ h1 h2
  · exact unitDiagonalMatrixOfEntries_apply_of_notMem _ _ h1 h2

/-- The representative {lean}`classRep c` lies in the pro-$`p` Iwahori subgroup $`I_1`. -/
private theorem classRep_mem_map_iwahoriOne (c : Classes (A := A) t) :
    (classRep c : GL m K) ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [classRep_apply]
    split_ifs with hij h
    · simp
    · exact (A.valuation_le_one_iff _).mpr (Quotient.out (c ⟨(i, j), h⟩)).property
    · simp
  · simp [classRep_apply, hji.ne', hji.not_gt]
  · simp

/-- Two families of classes agree when, for one upper-unitriangular {lean}`u`, the entries of
{lean}`u⁻¹ * classRep c` and {lean}`u⁻¹ * classRep d` are congruent modulo
$`\{x \mid v(x) \le v(t(i) / t(j))\}`. The entries are compared column by column, from the bottom
up: multiplying on the left by $`u^{-1}` changes an entry only by multiples of the entries below it.
-/
private theorem eq_of_valuation_inv_mul_classRep_sub_le {u : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K) {c d : Classes (A := A) t}
    (h : ∀ p : {p : m × m // p.1 < p.2},
      A.valuation (((u⁻¹ * classRep c : GL m K) : Matrix m m K) p.val.1 p.val.2 -
        ((u⁻¹ * classRep d : GL m K) : Matrix m m K) p.val.1 p.val.2) ≤
          A.valuation ((t p.val.1 : K) / t p.val.2)) :
    c = d := by
  have hu' : ((u⁻¹ : GL m K) : Matrix m m K).IsUpperUnitriangular :=
    UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
  suffices ∀ j i (hij : i < j), c ⟨(i, j), hij⟩ = d ⟨(i, j), hij⟩ from
    funext fun ⟨(i, j), hij⟩ ↦ this j i hij
  intro j i
  induction i using WellFoundedGT.induction with | ind i ih =>
  intro hij
  -- Below row `i`, column `j` of `classRep c - classRep d` vanishes.
  set D : Matrix m m K :=
    ((classRep c : GL m K) : Matrix m m K) - ((classRep d : GL m K) : Matrix m m K)
  have hD : ∀ a, i < a → D a j = 0 := by
    intro a hia
    rcases lt_trichotomy a j with haj | rfl | hja
    · simp [D, classRep_apply, haj.ne, haj, ih a hia haj]
    · simp [D]
    · simp [D, classRep_apply, hja.ne', hja.not_gt]
  have hsub : ((u⁻¹ * classRep c : GL m K) : Matrix m m K) i j -
      ((u⁻¹ * classRep d : GL m K) : Matrix m m K) i j =
        ((Quotient.out (c ⟨(i, j), hij⟩) : A.toSubring.toAddSubgroup) : K) -
          ((Quotient.out (d ⟨(i, j), hij⟩) : A.toSubring.toAddSubgroup) : K) := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.sub_apply, ← Matrix.mul_sub,
      hu'.mul_apply_of_forall_lt_eq_zero D hD]
    simp [D, classRep_apply, hij.ne, hij]
  have hv := h ⟨(i, j), hij⟩
  rw [hsub] at hv
  rw [← QuotientAddGroup.out_eq' (c _), ← QuotientAddGroup.out_eq' (d _),
    Valuation.quotientMk_eq_iff_map_sub_le]
  exact hv

/-- Let {lean}`u` be upper unitriangular with $`u^{-1} \cdot k \in t(I_1, t^{-1})` for some
$`k \in I_1`. Then {lean}`classRep c` has the coset of {lean}`k` modulo $`I_1 \cap t I_1 t^{-1}`
exactly when the entries of {lean}`u⁻¹ * classRep c` satisfy the valuation bounds
$`v(\cdot) \le v(t(i) / t(j))`. -/
private theorem mk_classRep_eq_mk_iff {k : (iwahoriOne m A).map
      (GeneralLinearGroup.map (algebraMap A K))} {u : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K)
    (hk : (GeneralLinearGroup.diagonal t)⁻¹ * (u⁻¹ * k) * GeneralLinearGroup.diagonal t ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
    (c : Classes (A := A) t) :
    (QuotientGroup.mk ⟨classRep c, classRep_mem_map_iwahoriOne c⟩ :
        _ ⧸ (ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subgroupOf
          ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) =
        QuotientGroup.mk k ↔
      ∀ p : {p : m × m // p.1 < p.2},
        A.valuation (((u⁻¹ * classRep c : GL m K) : Matrix m m K) p.val.1 p.val.2) ≤
          A.valuation ((t p.val.1 : K) / t p.val.2) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_conjAct_smul_iff]
  -- Factor the conjugate of `(classRep c)⁻¹ * k` through `u`.
  have heq : (GeneralLinearGroup.diagonal t)⁻¹ * (((⟨classRep c, classRep_mem_map_iwahoriOne c⟩ :
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))⁻¹ * k : _) : GL m K) *
        GeneralLinearGroup.diagonal t = ((GeneralLinearGroup.diagonal t)⁻¹ * (u⁻¹ *
            classRep c) * GeneralLinearGroup.diagonal t)⁻¹ *
          ((GeneralLinearGroup.diagonal t)⁻¹ * (u⁻¹ * k) * GeneralLinearGroup.diagonal t) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [heq, Subgroup.mul_mem_cancel_right _ hk, inv_mem_iff,
    diagGL_inv_mul_mul_mem_map_iwahoriOne_iff A (mul_mem (inv_mem hu) (classRep c).property)]
  exact ⟨fun h p ↦ h p.property, fun h i j hij ↦ h ⟨(i, j), hij⟩⟩

/-- With finitely many families of classes, for a dominant {lean}`t` every coset of
$`I_1 \cap t I_1 t^{-1}` in $`I_1` is that of a representative {name}`classRep` $`c`. -/
private theorem exists_mk_classRep_eq_mk [Finite (Classes (A := A) t)]
    (ht : Monotone fun i ↦ A.valuation (t i : K))
    (k : (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ c : Classes (A := A) t,
      (QuotientGroup.mk ⟨classRep c, classRep_mem_map_iwahoriOne c⟩ :
        _ ⧸ (ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subgroupOf
          ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) =
        QuotientGroup.mk k := by
  -- By the Iwahori factorisation `k = u * l`, and the dominant `t` conjugates `l` into `I₁`.
  obtain ⟨u, hu, hu_mem, hlow⟩ :=
    A.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul k.property
  have hk : (GeneralLinearGroup.diagonal t)⁻¹ * (u⁻¹ * k) * GeneralLinearGroup.diagonal t ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) :=
    diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular A ht
      (mul_mem (inv_mem hu_mem) k.property) hlow
  -- The classes of the entries of `u⁻¹ * classRep c` determine `c`, so every family occurs.
  have hint (c : Classes (A := A) t) (p : {p : m × m // p.1 < p.2}) :
      ((u⁻¹ * classRep c : GL m K) : Matrix m m K) p.val.1 p.val.2 ∈
        A.toSubring.toAddSubgroup :=
    (A.valuation_le_one_iff _).mp (((mem_map_iwahoriOne_iff A).mp
      (mul_mem (inv_mem hu_mem) (classRep_mem_map_iwahoriOne c))).1 _ _)
  let Ψ : Classes (A := A) t → Classes (A := A) t := fun c p ↦
    QuotientAddGroup.mk ⟨_, hint c p⟩
  have hΨ : Ψ.Injective := by
    intro c d hcd
    exact eq_of_valuation_inv_mul_classRep_sub_le hu fun p ↦
      (Valuation.quotientMk_eq_iff_map_sub_le _ _).mp (congrFun hcd p)
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hΨ) 0
  exact ⟨c, (mk_classRep_eq_mk_iff hu hk c).mpr fun p ↦
    (Valuation.quotientMk_eq_zero_iff_map_le _).mp (congrFun hc p)⟩

end Representatives

/-- *The number of cosets in a dominant pro-$`p` Iwahori double coset.* For a diagonal {lean}`t`
with weakly increasing valuations along {lean}`m`, the index of $`I_1 \cap t I_1 t^{-1}` in the
pro-$`p` Iwahori subgroup $`I_1` (the number of cosets $`h I_1` in $`I_1 t I_1`) is the product over
the pairs $`i < j` of the indices $`[\mathcal{O} : \{x \mid v(x) \le v(t(i) / t(j))\}]`. -/
theorem relIndex_toConjAct_diagGL_smul_map_iwahoriOne {t : m → Kˣ}
    (ht : Monotone fun i ↦ A.valuation (t i : K)) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).relIndex
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) =
      ∏ p : {p : m × m // p.1 < p.2},
        (A.valuation.leAddSubgroup (A.valuation ((t p.val.1 : K) / t p.val.2))).relIndex
          A.toSubring.toAddSubgroup := by
  classical
  set I : Subgroup (GL m K) := (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))
  -- The cosets of the representatives `classRep c`, over all families `c` of classes.
  set f : Classes (A := A) t → I ⧸ (ConjAct.toConjAct (GeneralLinearGroup.diagonal t) •
      I).subgroupOf I :=
    fun c ↦ QuotientGroup.mk ⟨classRep c, classRep_mem_map_iwahoriOne c⟩
  have hf_inj : f.Injective := by
    intro c d hcd
    -- Compare with `u = classRep d`, for which `u⁻¹ * classRep d = 1`.
    have h := (mk_classRep_eq_mk_iff (k := ⟨classRep d, classRep_mem_map_iwahoriOne d⟩)
      (classRep d).property (by simp [one_mem]) c).mp hcd
    refine eq_of_valuation_inv_mul_classRep_sub_le (classRep d).property fun p ↦ ?_
    simpa [p.property.ne] using h p
  have hf_surj [Finite (Classes (A := A) t)] : f.Surjective := fun q ↦
    QuotientGroup.induction_on q fun k ↦ exists_mk_classRep_eq_mk ht k
  -- Count: the families of classes are in bijection with the cosets, or both are infinite.
  have hcard : Nat.card (Classes (A := A) t) =
      ∏ p : {p : m × m // p.1 < p.2},
        (A.valuation.leAddSubgroup (A.valuation ((t p.val.1 : K) / t p.val.2))).relIndex
          A.toSubring.toAddSubgroup := by
    simp only [Nat.card_pi, AddSubgroup.relIndex, AddSubgroup.index]
  rw [← hcard, Subgroup.relIndex, Subgroup.index]
  by_cases hfin : Finite (Classes (A := A) t)
  · exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
  · rw [not_finite_iff_infinite] at hfin
    have := Infinite.of_injective f hf_inj
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

end TauCeti

namespace ValuationSubring

open Matrix TauCeti
open scoped Pointwise

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [LinearOrder m]
  {ϖ : Kˣ} (hϖ_lt : A.valuation (ϖ : K) < 1)
  (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K))
include hϖ_lt hϖ_max

/-- For a uniformizer $`\varpi : K^x` of {lean}`A` and a downward-closed predicate
{lean}`P : m → Prop`, the pro-$`p` Iwahori double-coset index of
{lean}`fun i : m ↦ if P i then ϖ else 1` is
$`q^{\operatorname{card}\{i \mid P(i)\} \cdot \operatorname{card}\{i \mid \neg P(i)\}}`, where $`q`
= {lean}`Nat.card (IsLocalRing.ResidueField A)`. -/
theorem relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne (P : m → Prop) [DecidablePred P]
    (hP : ∀ ⦃a b : m⦄, a ≤ b → P b → P a) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal fun i : m ↦ if P i then ϖ else 1) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).relIndex
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) =
      Nat.card (IsLocalRing.ResidueField A) ^
        (Fintype.card {i : m // P i} * Fintype.card {i : m // ¬P i}) := by
  have hmono : Monotone fun i : m ↦ A.valuation ((if P i then ϖ else 1 : Kˣ) : K) := by
    intro a b hab
    by_cases ha : P a <;> by_cases hb : P b
    · simp [ha, hb]
    · simp [ha, hb, hϖ_lt.le]
    · exact absurd (hP hab hb) ha
    · simp [ha, hb]
  rw [relIndex_toConjAct_diagGL_smul_map_iwahoriOne A hmono]
  have hfac (p : {p : m × m // p.fst < p.snd}) :
      (A.valuation.leAddSubgroup (A.valuation
        ((((if P p.val.fst then ϖ else 1 : Kˣ) : K) /
          ((if P p.val.snd then ϖ else 1 : Kˣ) : K))))).relIndex A.toSubring.toAddSubgroup =
        if P p.val.fst ∧ ¬P p.val.snd then Nat.card (IsLocalRing.ResidueField A) else 1 := by
    by_cases h1 : P p.val.fst <;> by_cases h2 : P p.val.snd
    · simp [h1, h2]
    · simp [h1, h2, A.relIndex_leAddSubgroup_eq_card_residueField hϖ_lt hϖ_max]
    · exact absurd (hP p.property.le h2) h1
    · simp [h1, h2]
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [← Fintype.card_subtype]
  exact card_subtype_lt_and_not hP

/-- For a uniformizer $`\varpi : K^x` of {lean}`A` and {lean}`[OrderBot m]`, the pro-$`p` Iwahori
double-coset index of {lean}`GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)` is
$`q^{\operatorname{card}(m) - 1}`. -/
theorem relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne [OrderBot m] :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle (⊥ : m) ϖ)) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).relIndex
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) =
      Nat.card (IsLocalRing.ResidueField A) ^ (Fintype.card m - 1) := by
  rw [funext (Pi.mulSingle_apply (⊥ : m) ϖ),
    A.relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne hϖ_lt hϖ_max (· = ⊥)
      (fun _ _ hab hb ↦ le_bot_iff.mp (hb ▸ hab))]
  simp [Fintype.card_subtype_compl]

end ValuationSubring
