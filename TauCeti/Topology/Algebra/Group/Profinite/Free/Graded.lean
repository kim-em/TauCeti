/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Span
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Abelianization
import TauCeti.Topology.Algebra.Group.Profinite.Free.Rank
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
import TauCeti.Topology.Algebra.Group.Heisenberg.Basic
import Mathlib.FieldTheory.Finiteness
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree-one graded piece of a free pro-$`p` group

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP p X` be the free pro-$`p` group on a finite
linearly ordered type $`X`, with canonical generators $`x_i` = {name}`TauCeti.freeProP.of` $`i`. The
degree-one graded piece $`gr_1(F) = \lambda_1(F) / \lambda_2(F)` of the lower $`p`-series is an
$`\mathbb{F}_p`-vector space with basis

  $`\pi x'_i` for $`i \in X`, and $`[x'_i, x'_j]` for $`i < j`,

the $`p`-power classes and the brackets of the generator classes $`x'_i \in gr_0(F)`. So
$`gr_1(F) \cong \mathbb{F}_p^X \oplus \Lambda^2(\mathbb{F}_p^X)` has dimension
$`\#X + \binom{\#X}{2}`.

The basis is the degree-one family {name}`TauCeti.degreeOneFamily` of the canonical generators,
indexed by $`X \oplus \{(i, j) : i < j\}`, so its coordinates split a class in $`gr_1(F)` into its
$`p`-power part, with one coefficient per generator, and its commutator part, with one coefficient
per unordered pair of generators. These coordinates are what reading off the class of a relator of a
pro-$`p` group presented on the generators $`x_i` requires. The results hold for any universe of
$`X`; the two finite $`p`-groups of $`p`-class two used as detecting groups for this degree-one
basis are $`\mathbb{Z}/p^2` and the Heisenberg group over $`\mathbb{F}_p`.

In every degree $`j`, the iterated $`p`-power classes $`\pi^j x'_i \in gr_j(F)` of the generators
are linearly independent, detected in the cyclic groups $`\mathbb{Z}/p^{j+1}` of $`p`-class $`j + 1`
through the exponent sums modulo $`p^{j + 1}` ({name}`TauCeti.freeProP.exponentSumZModPow`): the
graded map induced by the $`i`-th of these characters reads off the coefficient of $`\pi^j x'_i`,
and on the class of an element of $`\lambda_j(F)` it detects whether $`p^{j + 1}` divides the
$`i`-th exponent sum. For $`j = 1` the classes $`\pi x'_i` are the $`p`-power part of the basis
above. They span the tails of the successive approximation of relators in normal form.

At $`p = 2` the bracket $`[x'_0, x'_1]` in $`gr_1` of
{forward_lean (ns := TauCeti.freeProP)}`freeProP 2 (Fin 2)` is therefore nonzero, and the
degree-zero power-defect formula shows that the $`2`-power operator on this free pro-$`2` group is
not additive.

## Main definitions

* {forward}`TauCeti.freeProP.degreeZeroBasis`: the basis $`x'_i` of $`gr_0(F)` formed by the
  generator classes.
* {forward}`TauCeti.freeProP.degreeOneBasis`: the basis $`\pi x'_i`, $`[x'_i, x'_j]` ($`i < j`) of
  $`gr_1(F)`.
* {forward}`TauCeti.freeProP.gradedPowIterSpan`: the span in $`gr_j(F)` of the $`\pi^j x'_i` over a
  set $`S` of generators.

## Main results

* {forward}`TauCeti.freeProP.linearIndependent_degreeOneFamily_of`: the family is linearly
  independent.
* {forward}`TauCeti.freeProP.dvd_exponentSum_of_mem_pLowerCentralSeries`: the exponent sums of an
  element of $`\lambda_k(F)` are divisible by $`p^k`.
* {forward}`TauCeti.freeProP.padicPow_mem_pLowerCentralSeries_iff`: a $`p`-adic power $`x_i^a` of a
  free generator lies in $`\lambda_k(F)` exactly when $`p^k` divides $`a` in $`\mathbb{Z}_p`.
* {forward}`TauCeti.freeProP.mem_topologicalClosure_closure_singleton_inf_pLowerCentralSeries_iff`:
  the resulting description of $`\operatorname{closure}\langle x_i \rangle \cap \lambda_k(F)`.
* {forward}`TauCeti.freeProP.gradedMap_exponentSumZModPow_gradedMk_eq_zero_iff`: the graded map
  induced on $`gr_k(F)` by the $`i`-th exponent sum modulo $`p^{k + 1}` kills the class of
  $`y \in \lambda_k(F)` exactly when $`p^{k + 1}` divides the $`i`-th exponent sum of $`y`.
* {forward}`TauCeti.freeProP.linearIndependent_gradedPowIter_gradedMkZero_of`: the classes
  $`\pi^j x'_i` are linearly independent in $`gr_j(F)`, for every $`j`.
* {forward}`TauCeti.freeProP.finrank_gradedPowIterSpan`,
  {forward}`TauCeti.freeProP.gradedPowIterSpan_succ`: the span of the $`\pi^j x'_i` over a finite
  $`S` has dimension $`\#S`, and for $`j \ge 1` the operator $`\pi` carries it onto the span in
  degree $`j + 1`.
* {forward}`TauCeti.freeProP.finrank_gradedPiece_one`: $`\dim gr_1(F) = \#X + \binom{\#X}{2}`;
  {forward}`TauCeti.freeProP.natCard_gradedPiece_one`: so $`gr_1(F)` has $`p^{\#X + \binom{\#X}{2}}`
  elements.
* {forward}`TauCeti.gradedBracket_freeProP_two_ne_zero`: the bracket of the two generator classes of
  {forward_lean (ns := TauCeti.freeProP)}`freeProP 2 (Fin 2)` is nonzero.
* {forward}`TauCeti.gradedPow_freeProP_two_not_additive`: the $`2`-power operator is not additive in
  degree zero on {forward_lean (ns := TauCeti.freeProP)}`freeProP 2 (Fin 2)`.

## References

* J. Labute, _Classification of Demushkin groups_, Canadian J. Math. 19 (1967), §1 and §3.
-/

public section

namespace TauCeti

open Subgroup Submodule
open scoped commutatorElement

universe u

/-! ### The detecting groups

The lower $`p`-series of a finite discrete group is its abstract lower $`p`-central series, so the
computations below are transported from
{name}`TauCeti.HeisenbergGroup.pLowerCentralSeries_top_two_eq_bot` along a group isomorphism, which
lets the detecting groups live in any universe. The cyclic detecting groups $`\mathbb{Z}/p^n` are
handled in the same way by {name}`MulEquiv.pLowerCentralSeries_eq_bot_multiplicative_zmod_pow` and
{name}`MulEquiv.gradedPowIter_gradedMkZero_ne_zero_multiplicative_zmod_pow`. -/

section Detecting

variable {p : ℕ} {H : Type u} [Group H] [TopologicalSpace H] [DiscreteTopology H]

/-- A discrete group isomorphic to the Heisenberg group over {lean}`ZMod p` has {lean}`p`-class at
most two. -/
theorem _root_.MulEquiv.pLowerCentralSeries_two_eq_bot_heisenbergGroup
    (e : H ≃* HeisenbergGroup (ZMod p)) : pLowerCentralSeries p H 2 = ⊥ := by
  rw [← Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom) _ e.injective,
    e.map_pLowerCentralSeries_eq_of_discreteTopology, pLowerCentralSeries_eq_of_discreteTopology,
    HeisenbergGroup.pLowerCentralSeries_top_two_eq_bot]

/-- In a discrete group isomorphic to the Heisenberg group over {lean}`ZMod p`, the {lean}`p`-power
classes of the two standard generators $`(1, 0, 0)` and $`(0, 1, 0)` vanish: their {lean}`p`-th
powers are trivial. -/
theorem _root_.MulEquiv.gradedPow_gradedMkZero_eq_zero_heisenbergGroup
    (e : H ≃* HeisenbergGroup (ZMod p)) {a : HeisenbergGroup (ZMod p)}
    (ha' : a.x * a.y = 0) : gradedPow p H 0 (gradedMkZero p H (e.symm a)) = 0 := by
  have hpow : a ^ p = 1 := by
    rw [HeisenbergGroup.pow_eq]
    ext <;> simp [ha', nsmul_eq_mul]
  rw [gradedPow_gradedMkZero, gradedMk_eq_zero_iff, Subgroup.coe_mk, ← map_pow, hpow, map_one]
  exact one_mem _

variable [Fact p.Prime]

/-- In a discrete group isomorphic to the Heisenberg group over $`\mathbb{F}_p`, the bracket of the
classes of the two standard generators $`(1, 0, 0)` and $`(0, 1, 0)` is nonzero. -/
theorem _root_.MulEquiv.gradedBracket_gradedMkZero_ne_zero_heisenbergGroup
    (e : H ≃* HeisenbergGroup (ZMod p)) :
    gradedBracket p H 0 0 (gradedMkZero p H (e.symm ⟨1, 0, 0⟩))
      (gradedMkZero p H (e.symm ⟨0, 1, 0⟩)) ≠ 0 := by
  rw [gradedBracket_gradedMkZero, ne_eq, gradedMk_eq_zero_iff, Subgroup.coe_mk]
  simp only [Nat.reduceAdd]
  rw [e.pLowerCentralSeries_two_eq_bot_heisenbergGroup, Subgroup.mem_bot,
    ← map_commutatorElement, e.symm.map_eq_one_iff, HeisenbergGroup.commutatorElement_eq]
  intro h
  have hz := congrArg HeisenbergGroup.z h
  simp only [mul_one, mul_zero, HeisenbergGroup.one_z] at hz
  exact one_ne_zero ((sub_zero (1 : ZMod p)).symm.trans hz)

end Detecting

/-! ### Exponent sums along the lower $`p`-series

The character {name}`TauCeti.freeProP.exponentSumZModPow` at $`k + 1` and $`i` of the $`i`-th
exponent sum modulo $`p^{k + 1}` takes values in the discrete cyclic group $`\mathbb{Z}/p^{k+1}`,
whose lower $`p`-series stops at $`\lambda_{k+1} = 1`. So the graded map it induces on $`gr_k(F)`
detects the divisibility of the $`i`-th exponent sum by $`p^{k + 1}`, and it reads off the
coefficient of $`\pi^k x'_i`. -/

namespace freeProP

section ExponentSum

variable {p : ℕ} [Fact p.Prime] {X : Type u}

/-- *Exponent sums along the lower {lean}`p`-series*: the exponent sums of an element of
$`\lambda_k(F)` are divisible by $`p^k`. -/
theorem dvd_exponentSum_of_mem_pLowerCentralSeries {k : ℕ} {y : freeProP p X}
    (hy : y ∈ pLowerCentralSeries p (freeProP p X) k) (i : X) :
    (p : ℤ_[p]) ^ k ∣ (exponentSum p X y).toAdd i := by
  rw [← exponentSumZModPow_eq_one_iff]
  have h := (exponentSumZModPow p X k i).toMonoidHom.map_pLowerCentralSeries_le
    (exponentSumZModPow p X k i).continuous k ⟨y, hy, rfl⟩
  rwa [MulEquiv.ulift.pLowerCentralSeries_eq_bot_multiplicative_zmod_pow, Subgroup.mem_bot] at h

/-- A {lean}`p`-adic power of a free generator lies in the {lean}`k`-th lower {lean}`p`-series
subgroup exactly when its exponent is divisible by $`p^k` in $`\mathbb{Z}_p`. -/
@[simp]
theorem padicPow_mem_pLowerCentralSeries_iff (i : X) (a : ℤ_[p]) (k : ℕ) :
    (isProP_freeProP p X).padicPow (of i) a ∈ pLowerCentralSeries p (freeProP p X) k ↔
      (p : ℤ_[p]) ^ k ∣ a := by
  classical
  constructor
  · intro h
    simpa only [exponentSum_padicPow_of, toAdd_ofAdd, Pi.single_eq_same] using
      dvd_exponentSum_of_mem_pLowerCentralSeries h i
  · rintro ⟨b, rfl⟩
    rw [(isProP_freeProP p X).padicPow_mul, ← Nat.cast_pow,
      (isProP_freeProP p X).padicPow_natCast]
    have hpow := pow_pow_mem_pLowerCentralSeries
      (mem_pLowerCentralSeries_zero p (of i : freeProP p X)) k
    rw [zero_add] at hpow
    exact (isProP_freeProP p X).padicPow_mem (isClosed_pLowerCentralSeries k)
      hpow b

/-- The intersection of the closed procyclic subgroup generated by $`x_i` with $`\lambda_k(F)`
consists exactly of the {lean}`p`-adic powers $`x_i^a` whose exponent is divisible by $`p^k`. -/
theorem mem_topologicalClosure_closure_singleton_inf_pLowerCentralSeries_iff
    (i : X) (y : freeProP p X) (k : ℕ) :
    y ∈ (Subgroup.closure {of i}).topologicalClosure ⊓
        pLowerCentralSeries p (freeProP p X) k ↔
      ∃ a : ℤ_[p], (p : ℤ_[p]) ^ k ∣ a ∧ (isProP_freeProP p X).padicPow (of i) a = y := by
  rw [Subgroup.mem_inf, (isProP_freeProP p X).mem_topologicalClosure_closure_singleton_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, (padicPow_mem_pLowerCentralSeries_iff i a k).1 ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, (padicPow_mem_pLowerCentralSeries_iff i a k).2 ha⟩

/-- *Detecting divisibility on a graded piece*: the graded map induced on $`gr_k(F)` by the
{lean}`i`-th exponent sum modulo $`p^{k + 1}` kills the class of $`y \in \lambda_k(F)` exactly when
$`p^{k + 1}` divides the {lean}`i`-th exponent sum of {lean}`y`. -/
theorem gradedMap_exponentSumZModPow_gradedMk_eq_zero_iff {k : ℕ} (i : X)
    (y : pLowerCentralSeries p (freeProP p X) k) :
    gradedMap p (exponentSumZModPow p X (k + 1) i).toMonoidHom
      (exponentSumZModPow p X (k + 1) i).continuous k (gradedMk p (freeProP p X) k y) = 0 ↔
      (p : ℤ_[p]) ^ (k + 1) ∣ (exponentSum p X (y : freeProP p X)).toAdd i := by
  rw [gradedMap_gradedMk, gradedMk_eq_zero_iff, Subgroup.coe_mk,
    MulEquiv.ulift.pLowerCentralSeries_eq_bot_multiplicative_zmod_pow, Subgroup.mem_bot,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, exponentSumZModPow_eq_one_iff]

/-- The graded map induced by the {lean}`i`-th exponent sum modulo $`p^{k + 1}` sends $`\pi^k x'_i`
to the class $`\pi^k` of the standard generator of $`\mathbb{Z}/p^{k+1}`. -/
theorem gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_self (k : ℕ) (i : X) :
    gradedMap p (exponentSumZModPow p X (k + 1) i).toMonoidHom
      (exponentSumZModPow p X (k + 1) i).continuous k
        (gradedPowIter p (freeProP p X) k (gradedMkZero p (freeProP p X) (of i))) =
      gradedPowIter p _ k (gradedMkZero p _ (MulEquiv.ulift.symm (Multiplicative.ofAdd 1))) := by
  rw [gradedMap_gradedPowIter, gradedMap_gradedMkZero, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass, exponentSumZModPow_of_self]

/-- The graded map induced by the {lean}`i`-th exponent sum modulo $`p^{k + 1}` does not kill
$`\pi^k x'_i`: the class $`\pi^k` of the standard generator of $`\mathbb{Z}/p^{k+1}` is nonzero. -/
theorem gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_self_ne_zero (k : ℕ) (i : X) :
    gradedMap p (exponentSumZModPow p X (k + 1) i).toMonoidHom
      (exponentSumZModPow p X (k + 1) i).continuous k
        (gradedPowIter p (freeProP p X) k (gradedMkZero p (freeProP p X) (of i))) ≠ 0 := by
  rw [gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_self]
  exact MulEquiv.ulift.gradedPowIter_gradedMkZero_ne_zero_multiplicative_zmod_pow
    (Fact.out : p.Prime).one_lt

/-- The graded map induced by the {lean}`i`-th exponent sum modulo $`p^{k + 1}` kills $`\pi^k x'_j`
for $`j \ne i`. -/
theorem gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_of_ne (k : ℕ) {i j : X}
    (hij : j ≠ i) :
    gradedMap p (exponentSumZModPow p X (k + 1) i).toMonoidHom
      (exponentSumZModPow p X (k + 1) i).continuous k
        (gradedPowIter p (freeProP p X) k (gradedMkZero p (freeProP p X) (of j))) = 0 := by
  rw [gradedMap_gradedPowIter, gradedMap_gradedMkZero, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass, exponentSumZModPow_of_of_ne p X _ hij, gradedMkZero_one,
    gradedPowIter_zero_right]

end ExponentSum

end freeProP

/-! ### The basis of $`gr_1` of a free pro-$`p` group -/

namespace freeProP

variable (p : ℕ) [Fact p.Prime] (X : Type u)

section DegreeOneSpan

variable [Finite X] [LinearOrder X]

/-- *Spanning*: the {lean}`p`-power classes and the brackets of the generator classes span
$`gr_1(\operatorname{freeProP}(p, X))`. -/
theorem span_range_degreeOneFamily_of_eq_top :
    span (ZMod p) (Set.range (degreeOneFamily p (of : X → freeProP p X))) = ⊤ :=
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  span_range_degreeOneFamily_eq_top
    ((isTopologicallyFinitelyGenerated_freeProP p X).isOpen_pLowerCentralSeries Fact.out 2)
    (topologicalClosure_closure_range_of_eq_top p X)

end DegreeOneSpan

section DegreeOneLinearIndependent

variable [LinearOrder X]

/-- A linear relation among the degree-one family of the generators of {lean}`freeProP p X` maps to
the same relation among the degree-one family of any family $`y : X \to H` in a pro-{lean}`p` group
{lean}`H`. -/
private theorem sum_smul_degreeOneFamily_eq_zero {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hH : IsProP p H)
    (y : X → H) {s : Finset (X ⊕ {ij : X × X // ij.1 < ij.2})}
    {c : X ⊕ {ij : X × X // ij.1 < ij.2} → ZMod p}
    (hc : ∑ k ∈ s, c k • degreeOneFamily p (of : X → freeProP p X) k = 0) :
    ∑ k ∈ s, c k • degreeOneFamily p y k = 0 := by
  have hcomp : ⇑(lift hH y).toMonoidHom ∘ of = y := funext fun x ↦ by simp [lift_of]
  have h := congrArg ((gradedMap p (lift hH y).toMonoidHom (lift hH y).continuous 1).toZModLinearMap
    p) hc
  simpa only [map_sum, map_smul, map_zero, AddMonoidHom.coe_toZModLinearMap,
    gradedMap_degreeOneFamily, hcomp] using h

/-- The coefficient of $`[x'_i, x'_j]` in a vanishing linear combination of the degree-one family of
the generators of {lean}`freeProP p X` is zero, for $`i < j`: it is read off in the Heisenberg group
over $`\mathbb{F}_p`, sending $`x_i, x_j` to the standard generators and the others to $`1`. -/
private theorem coeff_inr_eq_zero_of_sum_smul_degreeOneFamily_eq_zero
    {s : Finset (X ⊕ {ij : X × X // ij.1 < ij.2})} {c : X ⊕ {ij : X × X // ij.1 < ij.2} → ZMod p}
    (hc : ∑ k ∈ s, c k • degreeOneFamily p (of : X → freeProP p X) k = 0) {i j : X} (hij : i < j)
    (hs : Sum.inr ⟨(i, j), hij⟩ ∈ s) :
    c (Sum.inr ⟨(i, j), hij⟩) = 0 := by
  classical
  let e : ULift.{u} (HeisenbergGroup (ZMod p)) ≃* HeisenbergGroup (ZMod p) := MulEquiv.ulift
  have hP : IsProP p (ULift.{u} (HeisenbergGroup (ZMod p))) :=
    ((HeisenbergGroup.isPGroup_zmod p).of_equiv e.symm).isProP
  let y : X → ULift.{u} (HeisenbergGroup (ZMod p)) := fun k ↦
    if k = i then e.symm ⟨1, 0, 0⟩ else if k = j then e.symm ⟨0, 1, 0⟩ else 1
  have hpow (k : X) : gradedPow p _ 0 (gradedMkZero p _ (y k)) = 0 := by
    simp only [y]
    split_ifs
    · exact e.gradedPow_gradedMkZero_eq_zero_heisenbergGroup (mul_zero _)
    · exact e.gradedPow_gradedMkZero_eq_zero_heisenbergGroup (zero_mul _)
    · rw [gradedMkZero_one, gradedPow_zero]
  have h := sum_smul_degreeOneFamily_eq_zero p X hP y hc
  rw [Finset.sum_eq_single_of_mem (Sum.inr ⟨(i, j), hij⟩) hs] at h
  · refine (smul_eq_zero_iff_left ?_).mp h
    rw [degreeOneFamily_inr]
    simpa [y, hij.ne'] using e.gradedBracket_gradedMkZero_ne_zero_heisenbergGroup
  · intro k _ hk
    refine smul_eq_zero_of_right _ ?_
    rcases k with k | ⟨⟨k, l⟩, hkl⟩
    · rw [degreeOneFamily_inl, hpow]
    · rw [degreeOneFamily_inr]
      -- Unless `(k, l) = (i, j)`, one of `y k`, `y l` is `1` and its class is `0`.
      have hzero : y k = 1 ∨ y l = 1 := by
        by_cases hki : k = i
        · right
          have hlj : l ≠ j := fun hlj ↦ hk (by subst hki hlj; rfl)
          have hli : l ≠ i := (hki ▸ hkl).ne'
          simp [y, hli, hlj]
        · by_cases hkj : k = j
          · right
            have hli : l ≠ i := (hij.trans (hkj ▸ hkl)).ne'
            have hlj : l ≠ j := (hkj ▸ hkl).ne'
            simp [y, hli, hlj]
          · left
            simp [y, hki, hkj]
      rcases hzero with h | h
      · rw [h, gradedMkZero_one, map_zero, AddMonoidHom.zero_apply]
      · rw [h, gradedMkZero_one, map_zero]

/-- *Linear independence*: the {lean}`p`-power classes $`\pi x'_i` and the brackets $`[x'_i, x'_j]`
for $`i < j` of the generator classes are linearly independent in
$`gr_1(\operatorname{freeProP}(p, X))`. The coefficient of $`\pi x'_i` is read off in
$`\mathbb{Z}/p^2`, and the coefficient of $`[x'_i, x'_j]` in the Heisenberg group over
$`\mathbb{F}_p`. -/
theorem linearIndependent_degreeOneFamily_of :
    LinearIndependent (ZMod p) (degreeOneFamily p (of : X → freeProP p X)) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc k hk ↦ ?_
  rcases k with i | ⟨⟨i, j⟩, hij⟩
  · -- The coefficient of `π x'_i`: send `x_i` to the generator of `ℤ/p²` and the others to `1`.
    let e : ULift.{u} (Multiplicative (ZMod (p ^ (1 + 1)))) ≃*
        Multiplicative (ZMod (p ^ (1 + 1))) :=
      MulEquiv.ulift
    have hP : IsProP p (ULift.{u} (Multiplicative (ZMod (p ^ (1 + 1))))) :=
      ((isProP_iff_isPGroup.mp (isProP_multiplicative_zmod_pow p (1 + 1))).of_equiv
        e.symm).isProP
    have h := sum_smul_degreeOneFamily_eq_zero p X hP
      (fun k ↦ if k = i then e.symm (Multiplicative.ofAdd 1) else 1) hc
    rw [Finset.sum_eq_single_of_mem (Sum.inl i) hk] at h
    · refine (smul_eq_zero_iff_left ?_).mp h
      rw [degreeOneFamily_inl]
      simpa using e.gradedPowIter_gradedMkZero_ne_zero_multiplicative_zmod_pow
        (Fact.out : p.Prime).one_lt
    · intro k _ hk
      refine smul_eq_zero_of_right _ ?_
      rcases k with k | ⟨⟨k, l⟩, hkl⟩
      · have hki : k ≠ i := fun h ↦ hk (by rw [h])
        rw [degreeOneFamily_inl]
        simp [hki]
      · rw [degreeOneFamily_inr, gradedBracket_gradedMkZero, gradedMk_eq_zero_iff, Subgroup.coe_mk,
          commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
        exact one_mem _
  · exact coeff_inr_eq_zero_of_sum_smul_degreeOneFamily_eq_zero p X hc hij hk

end DegreeOneLinearIndependent

/-- *The iterated {lean}`p`-powers of the generator classes are linearly independent*: for every
{lean}`j`, the classes $`\pi^j x'_i \in gr_j(\operatorname{freeProP}(p, X))` of the $`p^j`-th powers
of the generators are linearly independent. The coefficient of $`\pi^j x'_i` is read off in
$`\mathbb{Z}/p^{j+1}`, by sending $`x_i` to the generator and the other generators to $`1`. -/
theorem linearIndependent_gradedPowIter_gradedMkZero_of (j : ℕ) :
    LinearIndependent (ZMod p)
      fun i : X ↦ gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  have h := congrArg ((gradedMap p (exponentSumZModPow p X (j + 1) i).toMonoidHom
    (exponentSumZModPow p X (j + 1) i).continuous j).toZModLinearMap p) hc
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi fun k _ hk ↦ by
    rw [map_smul, AddMonoidHom.coe_toZModLinearMap,
      gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_of_ne j hk, smul_zero],
    map_smul, AddMonoidHom.coe_toZModLinearMap] at h
  exact (smul_eq_zero_iff_left
    (gradedMap_exponentSumZModPow_gradedPowIter_gradedMkZero_of_self_ne_zero j i)).mp h

section DegreeOneBasis

variable [Finite X] [LinearOrder X]

/-- *The standard basis of $`gr_1` of a free pro-{lean}`p` group of finite rank*: the
{lean}`p`-power classes $`\pi x'_i` for $`i \in X` and the brackets $`[x'_i, x'_j]` for $`i < j` of
the generator classes, indexed by {lean}`X ⊕ {ij : X × X // ij.1 < ij.2}`. -/
noncomputable def degreeOneBasis :
    Module.Basis (X ⊕ {ij : X × X // ij.1 < ij.2}) (ZMod p) (gradedPiece p (freeProP p X) 1) :=
  Module.Basis.mk (linearIndependent_degreeOneFamily_of p X)
    (span_range_degreeOneFamily_of_eq_top p X).ge

@[simp]
theorem degreeOneBasis_apply (k : X ⊕ {ij : X × X // ij.1 < ij.2}) :
    degreeOneBasis p X k = degreeOneFamily p (of : X → freeProP p X) k :=
  Module.Basis.mk_apply _ _ k

end DegreeOneBasis

section DegreeZero

variable [Finite X]

/-- *The generator classes span $`gr_0` of a free pro-{lean}`p` group of finite rank.* -/
theorem span_gradedMkZero_image_range_of_eq_top :
    span (ZMod p) (gradedMkZero p (freeProP p X) '' Set.range of) = ⊤ :=
  span_gradedMkZero_image_eq_top
    ((isTopologicallyFinitelyGenerated_freeProP p X).isOpen_pLowerCentralSeries Fact.out 1)
    (topologicalClosure_closure_range_of_eq_top p X)

variable {p X} in
/-- A bracket $`[\tau, y]` with a class $`y \in gr_0(F)` of the free pro-{lean}`p` group lies in a
subspace as soon as the brackets $`[\tau, \xi_j]` with the generator classes do, by bilinearity. -/
theorem gradedBracket_mem_of_forall_gradedMkZero_of {m : ℕ} {τ : gradedPiece p (freeProP p X) m}
    {W : Submodule (ZMod p) (gradedPiece p (freeProP p X) (m + 0 + 1))}
    (hW : ∀ j : X, gradedBracket p (freeProP p X) m 0 τ (gradedMkZero p (freeProP p X) (of j)) ∈ W)
    (y : gradedPiece p (freeProP p X) 0) : gradedBracket p (freeProP p X) m 0 τ y ∈ W := by
  have hle : span (ZMod p) (gradedMkZero p (freeProP p X) '' Set.range of) ≤
      W.comap (gradedBracketLinear p (freeProP p X) m 0 τ) := by
    rw [span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, gradedBracketLinear_apply]
    exact hW j
  have h := hle (by rw [span_gradedMkZero_image_range_of_eq_top]; exact mem_top : y ∈ _)
  rwa [Submodule.mem_comap, gradedBracketLinear_apply] at h

/-- *The basis of $`gr_0` of a free pro-{lean}`p` group of finite rank* formed by the classes
$`x'_i = [\![x_i]\!]` of the generators: the basis {name}`TauCeti.freeProP.frattiniQuotientBasis` of
the Frattini quotient $`F / \Phi(F)`, transported along
$`gr_0(F) \cong F / \lambda_1(F) = F / \Phi(F)`. -/
noncomputable def degreeZeroBasis : Module.Basis X (ZMod p) (gradedPiece p (freeProP p X) 0) :=
  (frattiniQuotientBasis p X).map <| AddEquiv.toLinearEquiv (R := ZMod p)
    ((gradedPieceZeroEquiv p (freeProP p X)).trans (MulEquiv.toAdditive
      (QuotientGroup.quotientMulEquivOfEq (pLowerCentralSeries_one_eq_proPFrattini Fact.out)))).symm
    (ZMod.map_smul _)

@[simp]
theorem degreeZeroBasis_apply (i : X) :
    degreeZeroBasis p X i = gradedMkZero p (freeProP p X) (of i) := by
  rw [degreeZeroBasis, Module.Basis.map_apply, AddEquiv.coe_toLinearEquiv, AddEquiv.symm_apply_eq]
  -- The identification `gr_0(F) ≅ F ⧸ Φ(F)` carries `x'_i` to the class `⟦x_i⟧`.
  simp

/-- The coordinate of the class of a generator {lean}`a` at $`\xi_i` is $`1` if $`a = i` and $`0`
otherwise. -/
@[simp]
theorem degreeZeroBasis_repr_gradedMkZero [DecidableEq X] (a i : X) :
    (degreeZeroBasis p X).repr (gradedMkZero p (freeProP p X) (of a)) i =
      if a = i then 1 else 0 := by
  rw [← degreeZeroBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end DegreeZero

/-- *The dimension of $`gr_1` of a free pro-{lean}`p` group of finite rank* is
$`\#X + \binom{\#X}{2}`: $`gr_1(F) \cong \mathbb{F}_p^X \oplus \Lambda^2(\mathbb{F}_p^X)`. -/
theorem finrank_gradedPiece_one [Fintype X] :
    Module.finrank (ZMod p) (gradedPiece p (freeProP p X) 1) =
      Fintype.card X + (Fintype.card X).choose 2 := by
  -- The degree-one basis is indexed through a linear order on `X`; any one will do.
  let _ := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  rw [Module.finrank_eq_card_basis (degreeOneBasis p X), Fintype.card_sum, Fintype.card_subtype,
    Fintype.card_product_filter_lt]

section DegreeOneCard

variable [Finite X]

/-- The degree-one graded piece of the free pro-{lean}`p` group on a finite type {lean}`X` has
$`p^{\#X + \binom{\#X}{2}}` elements. -/
@[simp]
theorem natCard_gradedPiece_one :
    Nat.card (gradedPiece p (freeProP p X) 1) = p ^ (Nat.card X + (Nat.card X).choose 2) := by
  have := Fintype.ofFinite X
  have := (isTopologicallyFinitelyGenerated_freeProP p X).finite_gradedPiece (Fact.out : p.Prime) 1
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, finrank_gradedPiece_one,
    Nat.card_eq_fintype_card]

end DegreeOneCard

end freeProP

namespace freeProP

/-! ### The spans of the iterated $`p`-power classes -/

section PowIterSpan

variable {p : ℕ} [Fact p.Prime] {X : Type u}

variable (p X) in
/-- *The span of the {lean}`p`-power classes of a set of generators*: for {lean}`S : Set X`, the
subspace of $`gr_j(F)` spanned by the iterated {lean}`p`-powers $`\pi^j x'_i` of the generator
classes $`x'_i \in gr_0(F)` with $`i \in S`. The vectors $`\pi^j x'_i` are linearly independent, so
when {lean}`S` is finite it has dimension $`\#S`
({forward}`TauCeti.freeProP.finrank_gradedPowIterSpan`), and above degree zero $`\pi` carries it
onto the span in the next degree ({forward}`TauCeti.freeProP.gradedPowIterSpan_succ`). The tails of
the successive-approximation arguments of the classification of Demushkin groups are its instances
at the index sets those arguments leave free. -/
noncomputable def gradedPowIterSpan (S : Set X) (j : ℕ) :
    Submodule (ZMod p) (gradedPiece p (freeProP p X) j) :=
  span (ZMod p)
    ((fun i ↦ gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i))) '' S)

/-- The span of the {lean}`p`-power classes over {lean}`S` is the span of the image of {lean}`S`
under $`i \mapsto \pi^j x'_i`. -/
theorem gradedPowIterSpan_def (S : Set X) (j : ℕ) :
    gradedPowIterSpan p X S j =
      span (ZMod p)
        ((fun i ↦ gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i))) '' S) :=
  (rfl)

/-- *Generator membership in the span of the {lean}`p`-power classes*: an iterated power
$`\pi^j x'_i` belongs to the span over {lean}`S` if and only if $`i \in S`, because the
$`\pi^j x'_i` are linearly independent
({name}`TauCeti.freeProP.linearIndependent_gradedPowIter_gradedMkZero_of`). -/
-- `simp↓`: this must fire before `TauCeti.gradedPowIter_gradedMkZero` rewrites the generator.
@[simp↓]
theorem gradedPowIter_mem_gradedPowIterSpan_iff {S : Set X} {i : X} {j : ℕ} :
    gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) ∈
      gradedPowIterSpan p X S j ↔ i ∈ S :=
  ⟨fun h ↦ by_contra fun hi ↦
    (linearIndependent_gradedPowIter_gradedMkZero_of p X j).notMem_span_image hi h,
    fun hi ↦ subset_span ⟨i, hi, rfl⟩⟩

/-- A submodule contains the span of the {lean}`p`-power classes over {lean}`S` if and only if it
contains every generator $`\pi^j x'_i` with $`i \in S`. -/
@[simp]
theorem gradedPowIterSpan_le_iff {S : Set X} {j : ℕ}
    {W : Submodule (ZMod p) (gradedPiece p (freeProP p X) j)} :
    gradedPowIterSpan p X S j ≤ W ↔
      ∀ i ∈ S, gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) ∈ W := by
  simp only [gradedPowIterSpan, span_le, Set.subset_def, SetLike.mem_coe, Set.forall_mem_image]

/-- The span of the {lean}`p`-power classes is monotone in the index set. -/
@[gcongr]
theorem gradedPowIterSpan_mono {S T : Set X} (h : S ⊆ T) (j : ℕ) :
    gradedPowIterSpan p X S j ≤ gradedPowIterSpan p X T j :=
  span_mono (Set.image_mono h)

/-- *$`\pi` carries the span of the {lean}`p`-power classes onto the span in the next degree above
degree zero*: for $`j \ge 1`, the span over {lean}`S` in degree $`j + 1` is the image under $`\pi`
of the span over {lean}`S` in degree {lean}`j`, since $`\pi` is additive on $`gr_j(F)` and
$`\pi(\pi^j x'_i) = \pi^{j+1} x'_i`. -/
theorem gradedPowIterSpan_succ (S : Set X) {j : ℕ} (hj : 1 ≤ j) :
    gradedPowIterSpan p X S (j + 1) =
      (gradedPowIterSpan p X S j).map
        ((gradedPowAddMonoidHom p (freeProP p X) hj).toZModLinearMap p) := by
  rw [gradedPowIterSpan, gradedPowIterSpan, map_span, Set.image_image]
  simp only [AddMonoidHom.coe_toZModLinearMap, gradedPowAddMonoidHom_apply, gradedPowIter_succ]

/-- *The dimension of the span of the {lean}`p`-power classes over {lean}`S`*: the
{name}`Module.finrank` of the span equals {lean}`Nat.card S`, because the $`\pi^j x'_i` are linearly
independent ({name}`TauCeti.freeProP.linearIndependent_gradedPowIter_gradedMkZero_of`). For finite
{lean}`S` this says that the dimension is the cardinality of {lean}`S`; for infinite {lean}`S` both
sides are $`0` (the {name}`Module.finrank` of an infinite-dimensional space and {name}`Nat.card` of
an infinite type are both $`0`), so the statement then carries no information. -/
theorem finrank_gradedPowIterSpan (S : Set X) (j : ℕ) :
    Module.finrank (ZMod p) (gradedPowIterSpan p X S j) = Nat.card S := by
  rw [gradedPowIterSpan, Set.image_eq_range]
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span
    ((linearIndependent_gradedPowIter_gradedMkZero_of p X j).comp
      (Subtype.val : S → X) Subtype.val_injective))

/-- *Membership in the span of the {lean}`p`-power classes*: the elements of the span over {lean}`S`
are the finitely supported linear combinations of the $`\pi^j x'_i` over the indices $`i \in S`. For
a finite index set, {forward}`TauCeti.freeProP.mem_gradedPowIterSpan_iff` states this with a plain
coefficient function. -/
theorem mem_gradedPowIterSpan_iff_exists_finsupp {S : Set X} {j : ℕ}
    {v : gradedPiece p (freeProP p X) j} :
    v ∈ gradedPowIterSpan p X S j ↔
      ∃ c : S →₀ ZMod p,
        (c.sum fun i a ↦
          a • gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of (i : X)))) =
          v := by
  rw [gradedPowIterSpan, Set.image_eq_range]
  exact Finsupp.mem_span_range_iff_exists_finsupp

/-- *Membership in the span of the {lean}`p`-power classes over a finite index set*: the elements of
the span over a finite {lean}`S` are the linear combinations of the $`\pi^j x'_i` over the indices
$`i \in S`. This is the finite-sum form of
{name}`TauCeti.freeProP.mem_gradedPowIterSpan_iff_exists_finsupp`. -/
theorem mem_gradedPowIterSpan_iff {S : Set X} [Fintype S] {j : ℕ}
    {v : gradedPiece p (freeProP p X) j} :
    v ∈ gradedPowIterSpan p X S j ↔
      ∃ c : S → ZMod p,
        ∑ i, c i • gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of (i : X))) =
          v := by
  rw [gradedPowIterSpan, Set.image_eq_range]
  exact mem_span_range_iff_exists_fun _

/-- *Membership in the span of the {lean}`p`-power classes, with coefficients on all generators.* A
vector {lean}`y` of the span of the iterated {lean}`p`-powers $`\pi^j \xi_i` over a set {lean}`S` of
generators is the combination $`\Sigma_i c_i \pi^j \xi_i` of the $`\pi^j \xi_i` over all generators,
with coefficients $`c_i` that vanish outside {lean}`S`. -/
theorem exists_fun_of_mem_gradedPowIterSpan [Fintype X] {S : Set X} {j : ℕ}
    {y : gradedPiece p (freeProP p X) j} (hy : y ∈ gradedPowIterSpan p X S j) :
    ∃ c : X → ZMod p, (∀ i, c i ≠ 0 → i ∈ S) ∧
      ∑ i, c i • gradedPowIter p (freeProP p X) j (gradedMkZero p (freeProP p X) (of i)) = y := by
  rw [gradedPowIterSpan_def] at hy
  obtain ⟨f, hfS, hf⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp hy
  refine ⟨f, fun i hi ↦ by_contra fun hiS ↦ hi ((Finsupp.mem_supported' _ _).mp hfS i hiS), ?_⟩
  rw [← hf, Finsupp.linearCombination_apply_of_mem_supported (s := Finset.univ) (ZMod p)
    (Finset.subset_univ _)]

end PowIterSpan

end freeProP

/-! ### The dyadic failure of additivity -/

/-- In the free pro-$`2` group of rank two, the bracket of the two canonical generator
classes is nonzero in degree one. -/
theorem gradedBracket_freeProP_two_ne_zero
    (x y : gradedPiece 2 (freeProP 2 (Fin 2)) 0)
    (hx : x = gradedMk 2 _ 0 ⟨freeProP.of (p := 2) (0 : Fin 2), by simp⟩)
    (hy : y = gradedMk 2 _ 0 ⟨freeProP.of (p := 2) (1 : Fin 2), by simp⟩) :
    gradedBracket 2 (freeProP 2 (Fin 2)) 0 0 x y ≠ 0 := by
  subst hx hy
  have h := (freeProP.degreeOneBasis 2 (Fin 2)).ne_zero (Sum.inr ⟨(0, 1), by decide⟩)
  rw [freeProP.degreeOneBasis_apply, degreeOneFamily_inr] at h
  rw [gradedMk_zero, gradedMk_zero, Subgroup.coe_mk, Subgroup.coe_mk]
  exact h

/-- The $`2`-power operator fails additivity on the two canonical generator classes of
the free pro-$`2` group of rank two. -/
theorem gradedPow_add_freeProP_two_ne
    (x y : gradedPiece 2 (freeProP 2 (Fin 2)) 0)
    (hx : x = gradedMk 2 _ 0 ⟨freeProP.of (p := 2) (0 : Fin 2), by simp⟩)
    (hy : y = gradedMk 2 _ 0 ⟨freeProP.of (p := 2) (1 : Fin 2), by simp⟩) :
    gradedPow 2 (freeProP 2 (Fin 2)) 0 (x + y) ≠
      gradedPow 2 (freeProP 2 (Fin 2)) 0 x + gradedPow 2 (freeProP 2 (Fin 2)) 0 y := by
  intro h
  apply gradedBracket_freeProP_two_ne_zero x y hx hy
  rw [gradedPow_add_zero_of_two rfl] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- The degree-zero $`2`-power operator of the free pro-$`2` group of rank two is not additive. -/
theorem gradedPow_freeProP_two_not_additive :
    ¬ ∀ x y : gradedPiece 2 (freeProP 2 (Fin 2)) 0,
      gradedPow 2 (freeProP 2 (Fin 2)) 0 (x + y) =
        gradedPow 2 (freeProP 2 (Fin 2)) 0 x + gradedPow 2 (freeProP 2 (Fin 2)) 0 y := by
  intro h
  exact gradedPow_add_freeProP_two_ne _ _ rfl rfl (h _ _)

end TauCeti
