/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TwistedConjugacy
import scripts.DocRoles

set_option doc.verso true

/-!
# Strictly dominant pro-$`p` Iwahori double cosets of $`\operatorname{GL}_m`

Let $`K` be a field with a valuation subring $`A`, and let $`I_1 \subseteq \operatorname{GL}_m(K)`
be the image of the pro-$`p` Iwahori subgroup {name}`TauCeti.iwahoriOne` of
$`\operatorname{GL}_m(A)`.
Double cosets $`I_1 \cdot \operatorname{diag}(t) \cdot I_1` of dominant diagonal elements multiply
like the diagonal elements themselves.

Now let $`K` carry a {name}`Valued` structure on $`K` with values in $`\Gamma_0`, take $`A` equal to
the {name}`Valuation.valuationSubring` of {name}`Valued.v`, and assume $`A` compact
({name}`CompactSpace`) and $`\Gamma_0^\times` multiplicatively Archimedean ({name}`MulArchimedean`).
Then an element of a double coset $`I_1 \cdot \operatorname{diag}(s) \cdot I_1` with strictly
increasing entry valuations is regular: its characteristic polynomial is separable. The case of a
general valuation subring is not treated here.

## Main results

* {forward}`TauCeti.mul_mem_doubleCoset_diagGL_mul`: for $`t, s` in the dominant torus,
  $`(I_1 \cdot \operatorname{diag}(t) \cdot I_1) \cdot (I_1 \cdot \operatorname{diag}(s) \cdot I_1) \subseteq I_1 \cdot \operatorname{diag}(t \cdot s) \cdot I_1`.
* {forward}`TauCeti.strictlyDominant`: the subsemigroup of $`\operatorname{GL}_m(K)` of the elements
  lying in some $`I_1 \cdot \operatorname{diag}(s) \cdot I_1` with
  $`i \mapsto \operatorname{valuation}_A(s(i))` strictly increasing.
* {forward}`TauCeti.separable_charpoly_of_mem_strictlyDominant`: for a {name}`Valued` structure
  on $`K` with values in $`\Gamma_0` and $`A` equal to the {name}`Valuation.valuationSubring` of
  {name}`Valued.v`, $`A` compact ({name}`CompactSpace`) and $`\Gamma_0^\times` multiplicatively
  Archimedean ({name}`MulArchimedean`), every element of {forward}`TauCeti.strictlyDominant`
  (for $`m` and $`A`) has separable characteristic polynomial.

## References

* Adapted from the file src/Lib/Shimura/TraceFormula/TestFunction.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): grh-lean's lemma
  on products of dominant double cosets, grh-lean's definition of elements strictly dominant at a
  place, grh-lean's lemma that strictly dominant elements are closed under multiplication and the
  local step of grh-lean's regularity theorem for Hecke elements strictly dominant at a place. The
  local statements here drop the inverse transpose dual component of grh-lean and work at a single
  place.
-/

public section

namespace TauCeti

open Matrix DoubleCoset Polynomial

section ValuationSubring

variable {K : Type*} [Field K] {m : Type*} [Fintype m] [LinearOrder m]

/-- *Products of dominant pro-$`p` Iwahori double cosets.* If $`t, s : m \to K^x` are dominant
(weakly increasing entry valuations), the product of an element of
$`I_1 \cdot \operatorname{diag}(t) \cdot I_1` and an element of
$`I_1 \cdot \operatorname{diag}(s) \cdot I_1` lies in
$`I_1 \cdot \operatorname{diag}(t \cdot s) \cdot I_1`. -/
theorem mul_mem_doubleCoset_diagGL_mul {A : ValuationSubring K} {t s : m → Kˣ}
    (ht : t ∈ dominantTorus m A.valuation) (hs : s ∈ dominantTorus m A.valuation)
    {g g' : GL m K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal t)
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))))
    (hg' : g' ∈ doubleCoset (GeneralLinearGroup.diagonal s)
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) :
    g * g' ∈ doubleCoset (GeneralLinearGroup.diagonal (t * s))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) := by
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_doubleCoset.mp hg
  obtain ⟨k', hk', l', hl', rfl⟩ := mem_doubleCoset.mp hg'
  obtain ⟨a, b, hab, ha, hb⟩ := A.exists_map_iwahoriOne_split (mul_mem hl hk')
  refine mem_doubleCoset.mpr
    ⟨k * (GeneralLinearGroup.diagonal t * a * (GeneralLinearGroup.diagonal t)⁻¹),
    mul_mem hk (ha t ((mem_dominantTorus_iff m A.valuation).mp ht)),
    (GeneralLinearGroup.diagonal s)⁻¹ * b * GeneralLinearGroup.diagonal s * l',
    mul_mem (hb s ((mem_dominantTorus_iff m A.valuation).mp hs)) hl', ?_⟩
  calc k * GeneralLinearGroup.diagonal t * l * (k' * GeneralLinearGroup.diagonal s * l')
      = k * GeneralLinearGroup.diagonal t * (l * k') * GeneralLinearGroup.diagonal s * l' := by
        group
    _ = _ := by rw [hab, map_mul]; group

variable (m) (A : ValuationSubring K) in
/-- The _strictly dominant_ elements of $`\operatorname{GL}_m(K)`: those lying in a pro-$`p` Iwahori
double coset $`I_1 \cdot \operatorname{diag}(s) \cdot I_1` whose diagonal entries have strictly
increasing valuations. They form a subsemigroup by {name}`TauCeti.mul_mem_doubleCoset_diagGL_mul`.
-/
def strictlyDominant : Subsemigroup (GL m K) where
  carrier := {g | ∃ s : m → Kˣ, StrictMono (fun i ↦ A.valuation (s i : K)) ∧
    g ∈ doubleCoset (GeneralLinearGroup.diagonal s)
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))}
  mul_mem' := by
    rintro g g' ⟨s, hs, hg⟩ ⟨s', hs', hg'⟩
    refine ⟨s * s', fun i j hij ↦ ?_, mul_mem_doubleCoset_diagGL_mul
      ((mem_dominantTorus_iff m _).mpr hs.monotone) ((mem_dominantTorus_iff m _).mpr hs'.monotone)
      hg hg'⟩
    simp only [Pi.mul_apply, Units.val_mul, map_mul]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hs hij) (hs'.monotone hij.le) zero_le
      (pos_iff_ne_zero.mpr (by simp))

/-- Membership in the subsemigroup {lean}`TauCeti.strictlyDominant m A`. -/
@[simp]
theorem mem_strictlyDominant_iff {A : ValuationSubring K} {g : GL m K} :
    g ∈ strictlyDominant m A ↔ ∃ s : m → Kˣ, StrictMono (fun i ↦ A.valuation (s i : K)) ∧
      g ∈ doubleCoset (GeneralLinearGroup.diagonal s)
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :=
  Iff.rfl

end ValuationSubring

section Valued

variable {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [LinearOrder m]

/-- *Strictly dominant elements are regular.* Let {lean}`[Valued K Γ₀]` with
{lean}`[MulArchimedean Γ₀ˣ]`, and let $`A` equal to the {name}`Valuation.valuationSubring` of
{name}`Valued.v` with $`A` compact ({name}`CompactSpace`). Every element {lean}`g` of
{lean}`strictlyDominant m (Valued.v (R := K)).valuationSubring` has separable characteristic
polynomial. -/
theorem separable_charpoly_of_mem_strictlyDominant [MulArchimedean Γ₀ˣ]
    [CompactSpace (Valued.v (R := K)).valuationSubring] {g : GL m K}
    (hg : g ∈ strictlyDominant m (Valued.v (R := K)).valuationSubring) :
    (g : Matrix m m K).charpoly.Separable := by
  -- `g` is `I₁`-conjugate to `diag(s * d)` with `v (d i) = 1`, whose entries have pairwise
  -- distinct valuations.
  obtain ⟨s, hs, hg⟩ := mem_strictlyDominant_iff.mp hg
  have hequiv := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hs' : StrictMono fun i : m ↦ Valued.v (s i : K) :=
    fun i j hij ↦ hequiv.lt_iff_lt.mpr (hs hij)
  obtain ⟨k, -, d, hd, hk⟩ := exists_inv_mul_mul_map_eq_diagGL_mul hs' (RingHom.id K)
    (fun _ ↦ rfl) Function.surjective_id hg
  rw [GeneralLinearGroup.map_id, MonoidHom.id_apply] at hk
  have hk' : g * k = k * GeneralLinearGroup.diagonal (s * d) := by rw [← hk]; group
  have hconj : (g : Matrix m m K) * (k : Matrix m m K) =
      k * diagonal fun i ↦ ((s * d) i : K) := by
    simpa [GeneralLinearGroup.coe_diagonal_apply] using congrArg Units.val hk'
  rw [charpoly_eq_prod_of_mul_eq_mul_diagonal hconj, separable_prod_X_sub_C_iff]
  have hv (i : m) : Valued.v ((s * d) i : K) = Valued.v (s i : K) := by
    have hdi : Valued.v (d i : K) = 1 :=
      hequiv.eq_one_iff_eq_one.mpr (valuation_eq_one_of_diagGL_mem_map_iwahoriOne hd i)
    simp [hdi]
  have hcomp : (Valued.v ∘ fun i ↦ ((s * d) i : K)) = fun i ↦ Valued.v (s i : K) := funext hv
  exact .of_comp (f := Valued.v) (hcomp ▸ hs'.injective)

end Valued

end TauCeti
