/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Tactic.LinearCombination
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frøyshov's reduced instanton homology

The instanton chain complex $`C` of an integral homology sphere, with $`d : C_i \to C_{i-1}` and
grading in {lean}`ZMod 8`, carries three maps counting trajectories to and from the trivial
connection and the point class:

$`\delta : C_1 \to R`,  $`\delta' : R \to C_4`,  $`\nu : C_i \to C_{i-4}`,

subject to $`\delta d = 0`, $`d \delta' = 0` and $`d \nu - \nu d + 2 \delta' \delta = 0`. This file
develops the homological algebra Frøyshov extracts from these relations. The maps
$`\delta_j = \delta \nu^j` vanish on boundaries, so they are maps on homology, and the elements
$`\nu^j \delta'(1)` are cycles, so they have homology classes $`\delta'_j`. The *reduced homology*
is the subquotient

$`\hat{I} = Z(I) / B(I)`,  $`Z(I) = \bigcap_j \ker \delta_j`,  $`B(I) = \Sigma_j R \delta'_j`

of the homology, and {forward (full := TauCeti.Instanton.ReducibleMaps.ν)}`ν` descends to a degree
$`-4` endomorphism $`u` of {forward_lean}`Î`. On a cycle $`x` with $`\delta x = 0` the extra term of
the commutator vanishes, so $`\nu x` is a cycle; changing $`x` by a boundary $`d(y)` changes
$`\nu x` by the boundary $`d(\nu(y))` plus $`2 \delta(y) \delta'(1)`, which lies in $`B(I)`.

The proofs only use the gradings through one fact: $`\delta \nu^j \delta'(1) = 0` for every $`j`,
since $`\nu^j \delta'(1)` lies in degree $`4 - 4j`, which is $`0` or $`4`, never $`1`. For the same
reason $`Z(I)` is all of the homology outside degrees $`1` and $`5`, and $`B(I)` vanishes outside
degrees $`0` and $`4`.

The maps are recorded as families over all degrees that vanish off their degree, following
{name}`Homotopy`, so that the relations are stated without transporting along equalities of degrees.
The coefficient ring is arbitrary: the integral counts, their localization away from $`2` and their
complexification all fit.

## Main definitions and results

* {forward}`TauCeti.Instanton.ReducibleMaps`: the maps
  {forward (full := TauCeti.Instanton.ReducibleMaps.δ)}`δ`,
  {forward (full := TauCeti.Instanton.ReducibleMaps.δ')}`δ'` and
  {forward (full := TauCeti.Instanton.ReducibleMaps.ν)}`ν` with their relations.
* {forward}`TauCeti.Instanton.ReducibleMaps.homologyδ`: the map $`\delta_j` on homology, computed on
  classes of cycles by
  {forward}`TauCeti.Instanton.ReducibleMaps.homologyδ_moduleCatKerHomologyClass`.
* {forward}`TauCeti.Instanton.ReducibleMaps.homologyδ'`: the class $`\delta'_j` of the cycle
  $`\nu^j \delta'(1)`.
* {forward}`TauCeti.Instanton.ReducibleMaps.reducedCycles`,
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedBoundaries`: the submodules $`Z(I)` and $`B(I)`
  of the homology, with
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedBoundaries_le_reducedCycles`.
* {forward}`TauCeti.Instanton.ReducibleMaps.comap_reducedBoundaries`: the cycles whose classes lie
  in $`B(I)` are the sums of boundaries and combinations of the cycles $`\nu^j \delta'(1)`.
* {forward}`TauCeti.Instanton.ReducibleMaps.reducedHomology`: the subquotient
  $`\hat{I} = Z(I) / B(I)`.
* {forward}`TauCeti.Instanton.ReducibleMaps.reducedPointMap`: the endomorphism
  $`u : \hat{I}_i \to \hat{I}_{i-4}` induced by
  {forward (full := TauCeti.Instanton.ReducibleMaps.ν)}`ν`, computed on classes by
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedPointMap_mk`.
* {forward}`TauCeti.Instanton.ReducibleMaps.reducedCycles_eq_top`,
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedBoundaries_eq_bot`: the degrees where $`Z(I)` and
  $`B(I)` are trivial.
* {forward}`TauCeti.Instanton.ReducibleMaps.reducedCycles_eq_iInf_fin`,
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedBoundaries_eq_span_fin`: over a commutative ring,
  if $`\nu^2` on $`C_i` is a root of a monic polynomial of degree $`n`, then $`Z(I)` and $`B(I)` in
  degree $`i` are cut out by the $`\delta_j` and spanned by the $`\delta'_j` with $`j < 2n`.
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedCycles_eq_iInf_fin_minpoly` and
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedBoundaries_eq_span_fin_minpoly` take the minimal
  polynomial of $`\nu^2` for finitely generated $`C_i`, and
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedCycles_eq_iInf_fin_charpoly` and
  {forward}`TauCeti.Instanton.ReducibleMaps.reducedBoundaries_eq_span_fin_charpoly` its
  characteristic polynomial for finite free $`C_i` (Cayley–Hamilton).

## References

* K. A. Frøyshov, _Equivariant aspects of Yang–Mills Floer theory_, Topology 41 (2002),
  Section 2 and Definition 1, in the dual cohomological convention.
* C. Scaduto, _Instantons and odd Khovanov homology_, J. Topology 8 (2015), Section 9.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace TauCeti.Instanton

variable {R : Type*} [Ring R]

variable (C : ChainComplex (ModuleCat R) (ZMod 8)) in
/-- *Reducible maps* on a {lean}`ZMod 8`-graded chain complex {lean}`C` with $`d : C_i \to C_{i-1}`:
the maps $`\delta : C_1 \to R`, $`\delta' : R \to C_4`, given by the element $`\delta'(1)`, and
$`\nu : C_i \to C_{i-4}`, satisfying $`\delta d = 0`, $`d \delta' = 0` and
$`d \nu - \nu d + 2 \delta' \delta = 0`. Each map is recorded as a family over all degrees which
vanishes off its degree, so that a structure is determined by $`\delta_1`, $`\delta'_4` and the maps
$`C_i \to C_{i-4}`. -/
@[ext]
structure ReducibleMaps where
  /-- The map {forward (full := TauCeti.Instanton.ReducibleMaps.δ)}`δ`, as a family vanishing
  outside degree $`1`. -/
  δ (i : ZMod 8) : C.X i →ₗ[R] R
  /-- The element $`\delta'(1)`, as a family vanishing outside degree $`4`. -/
  δ' (i : ZMod 8) : C.X i
  /-- The map {forward (full := TauCeti.Instanton.ReducibleMaps.ν)}`ν`, as a family $`C_i \to C_j`
  vanishing unless $`j = i - 4`. -/
  ν (i j : ZMod 8) : C.X i →ₗ[R] C.X j
  δ_eq_zero (i : ZMod 8) (hi : i ≠ 1) : δ i = 0
  δ'_eq_zero (i : ZMod 8) (hi : i ≠ 4) : δ' i = 0
  ν_eq_zero (i j : ZMod 8) (hij : i ≠ j + 4) : ν i j = 0
  /-- $`\delta d = 0`. -/
  δ_comp_d (i j : ZMod 8) : δ j ∘ₗ (C.d i j).hom = 0
  /-- $`d \delta' = 0`. -/
  d_δ' (i j : ZMod 8) : (C.d i j).hom (δ' i) = 0
  /-- $`d \nu - \nu d + 2 \delta' \delta = 0`, as maps $`C_i \to C_j`; only $`j = i - 5` carries
  information. -/
  comm (i j : ZMod 8) : (C.d (j + 1) j).hom ∘ₗ ν i (j + 1) - ν (i - 1) j ∘ₗ (C.d i (i - 1)).hom +
    2 • (δ i).smulRight (δ' j) = 0

namespace ReducibleMaps

variable {C : ChainComplex (ModuleCat R) (ZMod 8)} (D : ReducibleMaps C)

/-- The relation $`d \nu - \nu d + 2 \delta' \delta = 0` on an element, for any presentation of the
degrees. -/
lemma d_ν_apply {i m n j : ZMod 8} (hm : m + 1 = i) (hn : j + 1 = n) (x : C.X i) :
    (C.d n j).hom (D.ν i n x) = D.ν m j ((C.d i m).hom x) - (2 * D.δ i x) • D.δ' j := by
  obtain rfl : m = i - 1 := eq_sub_of_add_eq hm
  subst hn
  have h := LinearMap.congr_fun (D.comm i j) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.zero_apply] at h
  rw [two_nsmul] at h
  rw [mul_smul, two_smul, eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  abel

/-- The relation $`\nu d = d \nu + 2 \delta' \delta` on an element, for any presentation of the
degrees. -/
lemma ν_d_apply {i m n j : ZMod 8} (hm : m + 1 = i) (hn : j + 1 = n) (x : C.X i) :
    D.ν m j ((C.d i m).hom x) = (C.d n j).hom (D.ν i n x) + (2 * D.δ i x) • D.δ' j := by
  rw [D.d_ν_apply hm hn, sub_add_cancel]

/-- The iterate $`\delta \nu^k : C_i \to R`, vanishing unless $`i = 1 + 4k`. -/
def δIter : ℕ → (i : ZMod 8) → C.X i →ₗ[R] R
  | 0, i => D.δ i
  | k + 1, i => δIter k (i - 4) ∘ₗ D.ν i (i - 4)

/-- The iterate $`\nu^k \delta'(1)`, an element of $`C_i` vanishing unless $`i = 4 - 4k`. -/
def δ'Iter : ℕ → (i : ZMod 8) → C.X i
  | 0, i => D.δ' i
  | k + 1, i => D.ν (i + 4) i (δ'Iter k (i + 4))

@[simp]
lemma δIter_zero (i : ZMod 8) : D.δIter 0 i = D.δ i := (rfl)

lemma δIter_succ (k : ℕ) (i : ZMod 8) :
    D.δIter (k + 1) i = D.δIter k (i - 4) ∘ₗ D.ν i (i - 4) := (rfl)

/-- $`\delta \nu^{k+1} = \delta \nu^k \nu`, for any presentation of the degrees. -/
lemma δIter_succ' (k : ℕ) {i j : ZMod 8} (h : j + 4 = i) :
    D.δIter (k + 1) i = D.δIter k j ∘ₗ D.ν i j := by
  obtain rfl : j = i - 4 := eq_sub_of_add_eq h
  exact (rfl)

@[simp]
lemma δ'Iter_zero (i : ZMod 8) : D.δ'Iter 0 i = D.δ' i := (rfl)

/-- $`\nu^{k+1} \delta'(1) = \nu (\nu^k \delta'(1))`, for any presentation of the degrees. -/
lemma δ'Iter_succ (k : ℕ) {i j : ZMod 8} (h : j + 4 = i) :
    D.δ'Iter (k + 1) j = D.ν i j (D.δ'Iter k i) := by
  subst h
  exact (rfl)

lemma δIter_eq_zero (k : ℕ) {i : ZMod 8} (hi : i ≠ 1 + 4 * k) : D.δIter k i = 0 := by
  induction k generalizing i with
  | zero => exact D.δ_eq_zero i (by simpa using hi)
  | succ k ih =>
    rw [δIter_succ, ih fun h ↦ hi (by push_cast; linear_combination h), LinearMap.zero_comp]

lemma δ'Iter_eq_zero (k : ℕ) {i : ZMod 8} (hi : i + 4 * k ≠ 4) : D.δ'Iter k i = 0 := by
  induction k generalizing i with
  | zero => exact D.δ'_eq_zero i (by simpa using hi)
  | succ k ih =>
    rw [D.δ'Iter_succ k rfl, ih fun h ↦ hi (by push_cast; linear_combination h), map_zero]

/-- Every $`\delta \nu^k` vanishes outside degrees $`1` and $`5`. -/
lemma δIter_eq_zero_of_ne (k : ℕ) {i : ZMod 8} (h1 : i ≠ 1) (h5 : i ≠ 5) : D.δIter k i = 0 :=
  D.δIter_eq_zero k <| by
    rintro rfl
    generalize (k : ZMod 8) = x at h1 h5
    revert x
    decide

/-- Every $`\nu^k \delta'(1)` vanishes outside degrees $`0` and $`4`. -/
lemma δ'Iter_eq_zero_of_ne (k : ℕ) {i : ZMod 8} (h0 : i ≠ 0) (h4 : i ≠ 4) : D.δ'Iter k i = 0 :=
  D.δ'Iter_eq_zero k fun h ↦ by
    obtain rfl : i = 4 - 4 * k := eq_sub_of_add_eq h
    generalize (k : ZMod 8) = x at h0 h4
    revert x
    decide

/-- $`\delta \nu^j \nu^k \delta'(1) = 0`: the element $`\nu^k \delta'(1)` lies in degree $`0` or
$`4`, where every $`\delta \nu^j` vanishes. -/
@[simp]
lemma δIter_δ'Iter (j k : ℕ) (i : ZMod 8) : D.δIter j i (D.δ'Iter k i) = 0 := by
  by_cases h : i = 0 ∨ i = 4
  · rw [D.δIter_eq_zero_of_ne j (by rcases h with rfl | rfl <;> decide)
      (by rcases h with rfl | rfl <;> decide), LinearMap.zero_apply]
  · rw [not_or] at h
    rw [D.δ'Iter_eq_zero_of_ne k h.1 h.2, map_zero]

@[simp]
lemma δIter_δ' (k : ℕ) (i : ZMod 8) : D.δIter k i (D.δ' i) = 0 :=
  D.δIter_δ'Iter k 0 i

/-- $`\delta \nu^k d = 0`. -/
@[simp]
lemma δIter_d (k : ℕ) (i j : ZMod 8) (x : C.X i) : D.δIter k j ((C.d i j).hom x) = 0 := by
  induction k generalizing i j x with
  | zero => exact LinearMap.congr_fun (D.δ_comp_d i j) x
  | succ k ih =>
    by_cases hij : j + 1 = i
    · subst hij
      rw [δIter_succ, LinearMap.comp_apply,
        D.ν_d_apply (m := j) (n := j - 4 + 1) (j := j - 4) rfl rfl x, map_add, map_smul, ih,
        δIter_δ', smul_zero, add_zero]
    · rw [C.shape i j (by simpa using hij), ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

/-- $`d \nu^k \delta'(1) = 0`: the elements $`\nu^k \delta'(1)` are cycles. -/
@[simp]
lemma d_δ'Iter (k : ℕ) (i j : ZMod 8) : (C.d i j).hom (D.δ'Iter k i) = 0 := by
  induction k generalizing i j with
  | zero => exact D.d_δ' i j
  | succ k ih =>
    by_cases hij : j + 1 = i
    · rw [D.δ'Iter_succ k rfl, D.d_ν_apply (m := i + 3) (by ring) hij, ih, map_zero,
        ← δIter_zero, δIter_δ'Iter, mul_zero, zero_smul, sub_zero]
    · rw [C.shape i j (by simpa using hij), ModuleCat.hom_zero, LinearMap.zero_apply]

/-! ### The square of the point map -/

/-- The square $`\nu^2` of the point map, the endomorphism $`C_i \to C_{i-4} \to C_i` of each degree
(the grading is modulo $`8`). -/
def νSq (i : ZMod 8) : Module.End R (C.X i) :=
  D.ν (i + 4) i ∘ₗ D.ν i (i + 4)

lemma νSq_apply (i : ZMod 8) (x : C.X i) : D.νSq i x = D.ν (i + 4) i (D.ν i (i + 4) x) := (rfl)

private lemma add_four_add_four (i : ZMod 8) : i + 4 + 4 = i := by
  rw [add_assoc, show (4 : ZMod 8) + 4 = 0 from rfl, add_zero]

/-- $`\delta \nu^{k+2} = \delta \nu^k \nu^2`. -/
lemma δIter_add_two (k : ℕ) (i : ZMod 8) : D.δIter (k + 2) i = D.δIter k i ∘ₗ D.νSq i := by
  rw [D.δIter_succ' (k + 1) (add_four_add_four i), D.δIter_succ' k rfl, νSq,
    LinearMap.comp_assoc]

/-- $`\nu^{k+2} \delta'(1) = \nu^2 \nu^k \delta'(1)`. -/
lemma δ'Iter_add_two (k : ℕ) (i : ZMod 8) : D.δ'Iter (k + 2) i = D.νSq i (D.δ'Iter k i) := by
  rw [D.δ'Iter_succ (k + 1) rfl, D.δ'Iter_succ k (add_four_add_four i), νSq_apply]

/-- $`\delta \nu^{k+2m} = \delta \nu^k (\nu^2)^m`. -/
lemma δIter_add_two_mul (k m : ℕ) (i : ZMod 8) :
    D.δIter (k + 2 * m) i = D.δIter k i ∘ₗ D.νSq i ^ m := by
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    simp [mul_add, ← add_assoc, δIter_add_two, ih, pow_succ, Module.End.mul_eq_comp,
      LinearMap.comp_assoc]

/-- $`\nu^{k+2m} \delta'(1) = (\nu^2)^m \nu^k \delta'(1)`. -/
lemma δ'Iter_add_two_mul (k m : ℕ) (i : ZMod 8) :
    D.δ'Iter (k + 2 * m) i = (D.νSq i ^ m) (D.δ'Iter k i) := by
  induction m with
  | zero => simp
  | succ m ih => simp [mul_add, ← add_assoc, δ'Iter_add_two, ih, pow_succ']

/-! ### The maps $`\delta_j` on homology and the classes $`\delta'_j` -/

/-- The map $`\delta_j = \delta \nu^j` on homology in degree {lean}`i`, vanishing unless
$`i = 1 + 4j`. -/
def homologyδ (k : ℕ) (i : ZMod 8) : C.homology i →ₗ[R] R :=
  (C.moduleCatKerHomologyClass (ChainComplex.next _ i)).liftOfSurjective
    (C.moduleCatKerHomologyClass_surjective _)
    ⟨D.δIter k i ∘ₗ Submodule.subtype _, fun z hz ↦ by
      obtain ⟨⟨_, y, rfl⟩, rfl⟩ := (C.exact_inclusion_moduleCatKerHomologyClass _
        (ChainComplex.prev _ i) z).1 hz
      exact D.δIter_d k _ _ y⟩

/-- $`\delta_j` evaluates $`\delta \nu^j` on a representing cycle. -/
@[simp]
lemma homologyδ_moduleCatKerHomologyClass (k : ℕ) (i : ZMod 8)
    (z : LinearMap.ker (C.d i (i - 1)).hom) :
    D.homologyδ k i (C.moduleCatKerHomologyClass (ChainComplex.next _ i) z) = D.δIter k i z :=
  LinearMap.equivOfSurjective_apply _ _

/-- The class $`\delta'_j` of the cycle $`\nu^j \delta'(1)` in degree {lean}`i`, vanishing unless
$`i = 4 - 4j`. -/
def homologyδ' (k : ℕ) (i : ZMod 8) : C.homology i :=
  C.moduleCatKerHomologyClass (ChainComplex.next _ i) ⟨D.δ'Iter k i, D.d_δ'Iter k i (i - 1)⟩

lemma homologyδ'_def (k : ℕ) (i : ZMod 8) :
    D.homologyδ' k i =
      C.moduleCatKerHomologyClass (ChainComplex.next _ i) ⟨D.δ'Iter k i, D.d_δ'Iter k i (i - 1)⟩ :=
  (rfl)

/-- $`\delta_j \delta'_k = 0`. -/
@[simp]
lemma homologyδ_homologyδ' (j k : ℕ) (i : ZMod 8) : D.homologyδ j i (D.homologyδ' k i) = 0 := by
  rw [homologyδ'_def, homologyδ_moduleCatKerHomologyClass, δIter_δ'Iter]

/-! ### The reduced subquotient -/

/-- Frøyshov's $`Z(I) = \bigcap_j \ker \delta_j` in degree {lean}`i`. -/
def reducedCycles (i : ZMod 8) : Submodule R (C.homology i) :=
  ⨅ k, LinearMap.ker (D.homologyδ k i)

/-- Frøyshov's $`B(I) = \Sigma_j R \delta'_j` in degree {lean}`i`. -/
def reducedBoundaries (i : ZMod 8) : Submodule R (C.homology i) :=
  Submodule.span R (Set.range fun k ↦ D.homologyδ' k i)

lemma reducedBoundaries_def (i : ZMod 8) :
    D.reducedBoundaries i = Submodule.span R (Set.range fun k ↦ D.homologyδ' k i) :=
  (rfl)

/-- $`B(I)` lies in a submodule exactly when every $`\delta'_j` does. -/
lemma reducedBoundaries_le_iff {i : ZMod 8} {N : Submodule R (C.homology i)} :
    D.reducedBoundaries i ≤ N ↔ ∀ k, D.homologyδ' k i ∈ N := by
  simp only [reducedBoundaries_def, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]

lemma mem_reducedCycles_iff {i : ZMod 8} {x : C.homology i} :
    x ∈ D.reducedCycles i ↔ ∀ k, D.homologyδ k i x = 0 := by
  simp [reducedCycles]

lemma homologyδ'_mem_reducedBoundaries (k : ℕ) (i : ZMod 8) :
    D.homologyδ' k i ∈ D.reducedBoundaries i :=
  Submodule.subset_span ⟨k, rfl⟩

/-- $`B(I) \subseteq Z(I)`. -/
theorem reducedBoundaries_le_reducedCycles (i : ZMod 8) :
    D.reducedBoundaries i ≤ D.reducedCycles i :=
  D.reducedBoundaries_le_iff.2 fun k ↦
    D.mem_reducedCycles_iff.2 fun j ↦ D.homologyδ_homologyδ' j k i

/-- The cycles whose classes lie in $`B(I)` are the sums of boundaries and of combinations of the
cycles $`\nu^j \delta'(1)`. -/
theorem comap_reducedBoundaries (i : ZMod 8) :
    (D.reducedBoundaries i).comap (C.moduleCatKerHomologyClass (ChainComplex.next _ i)) =
      Submodule.span R (Set.range fun k ↦ ⟨D.δ'Iter k i, D.d_δ'Iter k i (i - 1)⟩) ⊔
        LinearMap.range (Submodule.inclusion (C.range_d_le_ker_d i (i + 1) (i - 1))) := by
  simp_rw [reducedBoundaries_def, homologyδ'_def]
  rw [← LinearMap.exact_iff.1 (C.exact_inclusion_moduleCatKerHomologyClass _
    (ChainComplex.prev _ i)), ← Submodule.comap_map_eq, Submodule.map_span, ← Set.range_comp,
    Function.comp_def]

/-- The *reduced homology* $`\hat{I} = Z(I) / B(I)` in degree {lean}`i`. -/
abbrev reducedHomology (i : ZMod 8) : Type _ :=
  D.reducedCycles i ⧸ (D.reducedBoundaries i).comap (D.reducedCycles i).subtype

/-- $`Z(I)` is the whole homology outside degrees $`1` and $`5`. -/
theorem reducedCycles_eq_top {i : ZMod 8} (h1 : i ≠ 1) (h5 : i ≠ 5) : D.reducedCycles i = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ D.mem_reducedCycles_iff.2 fun k ↦ ?_
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  rw [homologyδ_moduleCatKerHomologyClass, D.δIter_eq_zero_of_ne k h1 h5, LinearMap.zero_apply]

/-- $`B(I)` vanishes outside degrees $`0` and $`4`. -/
theorem reducedBoundaries_eq_bot {i : ZMod 8} (h0 : i ≠ 0) (h4 : i ≠ 4) :
    D.reducedBoundaries i = ⊥ := by
  refine eq_bot_iff.2 (D.reducedBoundaries_le_iff.2 fun k ↦ ?_)
  have hk : (⟨D.δ'Iter k i, D.d_δ'Iter k i (i - 1)⟩ : LinearMap.ker (C.d i (i - 1)).hom) = 0 :=
    Subtype.ext (D.δ'Iter_eq_zero_of_ne k h0 h4)
  rw [homologyδ'_def, hk, map_zero]
  exact zero_mem _

/-! ### The descended point map -/

/-- On a cycle $`x` whose class lies in $`Z(I)`, $`\nu x` is a cycle:
$`d \nu x = \nu d x - 2 \delta(x) \delta'(1)` and $`\delta x = \delta_0 [x] = 0`. -/
lemma d_ν_eq_zero {i : ZMod 8} (z : LinearMap.ker (C.d i (i - 1)).hom)
    (hz : C.moduleCatKerHomologyClass (ChainComplex.next _ i) z ∈ D.reducedCycles i) :
    (C.d (i - 4) (i - 4 - 1)).hom (D.ν i (i - 4) z) = 0 := by
  have hδ : D.δ i z = 0 := by
    rw [← δIter_zero, ← homologyδ_moduleCatKerHomologyClass]
    exact D.mem_reducedCycles_iff.1 hz 0
  rw [D.d_ν_apply (sub_add_cancel i 1) (sub_add_cancel _ 1), LinearMap.mem_ker.1 z.property,
    map_zero, hδ, mul_zero, zero_smul, sub_zero]

/-- {name}`ν` maps cycles with classes in $`Z(I)` to cycles with classes in $`Z(I)`:
$`\delta_j [\nu x] = \delta_{j+1} [x]`. -/
lemma moduleCatKerHomologyClass_ν_mem_reducedCycles {i : ZMod 8}
    (z : LinearMap.ker (C.d i (i - 1)).hom)
    (hz : C.moduleCatKerHomologyClass (ChainComplex.next _ i) z ∈ D.reducedCycles i) :
    C.moduleCatKerHomologyClass (ChainComplex.next _ (i - 4))
      ⟨D.ν i (i - 4) z, D.d_ν_eq_zero z hz⟩ ∈ D.reducedCycles (i - 4) :=
  D.mem_reducedCycles_iff.2 fun k ↦ by
    have h := D.mem_reducedCycles_iff.1 hz (k + 1)
    rw [homologyδ_moduleCatKerHomologyClass, δIter_succ, LinearMap.comp_apply] at h
    rw [homologyδ_moduleCatKerHomologyClass]
    exact h

/-- {name}`ν` maps cycles with classes in $`B(I)` to elements represented by cycles with classes in
$`B(I)`: $`\nu (\nu^j \delta'(1)) = \nu^{j+1} \delta'(1)` and
$`\nu(d(y)) = d(\nu(y)) + 2 \delta(y) \delta'(1)`. -/
lemma exists_moduleCatKerHomologyClass_mem_reducedBoundaries {i : ZMod 8}
    (z : LinearMap.ker (C.d i (i - 1)).hom)
    (hz : C.moduleCatKerHomologyClass (ChainComplex.next _ i) z ∈ D.reducedBoundaries i) :
    ∃ w : LinearMap.ker (C.d (i - 4) (i - 4 - 1)).hom,
      C.moduleCatKerHomologyClass (ChainComplex.next _ (i - 4)) w ∈ D.reducedBoundaries (i - 4) ∧
        (w : C.X (i - 4)) = D.ν i (i - 4) z := by
  let B := ((D.reducedBoundaries (i - 4)).comap
    (C.moduleCatKerHomologyClass (ChainComplex.next _ (i - 4)))).map (Submodule.subtype _)
  suffices h : ((D.reducedBoundaries i).comap
      (C.moduleCatKerHomologyClass (ChainComplex.next _ i))).map
        (D.ν i (i - 4) ∘ₗ Submodule.subtype _) ≤ B by
    obtain ⟨w, hw, hwz⟩ := h (Submodule.mem_map_of_mem (f := D.ν i (i - 4) ∘ₗ Submodule.subtype _)
      (Submodule.mem_comap.2 hz))
    exact ⟨w, hw, hwz⟩
  have hδ' (k : ℕ) : D.δ'Iter k (i - 4) ∈ B :=
    ⟨⟨D.δ'Iter k (i - 4), D.d_δ'Iter k _ _⟩, D.homologyδ'_mem_reducedBoundaries k _, rfl⟩
  rw [comap_reducedBoundaries, Submodule.map_sup, Submodule.map_span, sup_le_iff,
    Submodule.span_le, ← Set.range_comp]
  refine ⟨Set.range_subset_iff.2 fun k ↦ ?_, ?_⟩
  · simpa [← D.δ'Iter_succ k (sub_add_cancel i 4)] using hδ' (k + 1)
  · rintro _ ⟨_, ⟨⟨_, y, rfl⟩, rfl⟩, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_inclusion,
      D.ν_d_apply (m := i) (n := i - 4 + 1) (j := i - 4) rfl rfl y]
    refine B.add_mem ⟨⟨_, LinearMap.mem_ker.2 (C.d_comp_d_apply _ _ _ _)⟩, ?_, rfl⟩
      (B.smul_mem _ (hδ' 0))
    have h0 : C.moduleCatKerHomologyClass (ChainComplex.next _ (i - 4))
        ⟨_, LinearMap.mem_ker.2 (C.d_comp_d_apply _ _ _ (D.ν (i + 1) (i - 4 + 1) y))⟩ = 0 :=
      (C.exact_inclusion_moduleCatKerHomologyClass _ (ChainComplex.prev _ (i - 4)) _).2
        ⟨⟨_, D.ν (i + 1) (i - 4 + 1) y, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, h0]
    exact zero_mem _

/-- The class map from the cycles whose classes lie in $`Z(I)` onto {forward_lean}`Î`. -/
private def toReducedHomology (i : ZMod 8) :
    (D.reducedCycles i).comap (C.moduleCatKerHomologyClass (ChainComplex.next _ i)) →ₗ[R]
      D.reducedHomology i :=
  ((D.reducedBoundaries i).comap (D.reducedCycles i).subtype).mkQ ∘ₗ
    (C.moduleCatKerHomologyClass (ChainComplex.next _ i)).restrict (q := D.reducedCycles i)
      fun _ h ↦ h

private lemma toReducedHomology_apply {i : ZMod 8}
    (z : (D.reducedCycles i).comap (C.moduleCatKerHomologyClass (ChainComplex.next _ i))) :
    D.toReducedHomology i z =
      Submodule.Quotient.mk ⟨C.moduleCatKerHomologyClass (ChainComplex.next _ i) z, z.property⟩ :=
  rfl

private lemma toReducedHomology_surjective (i : ZMod 8) :
    Function.Surjective (D.toReducedHomology i) := by
  intro x
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  exact ⟨⟨z, hx⟩, D.toReducedHomology_apply _⟩

/-- The map $`x \mapsto [\nu x]` from the cycles whose classes lie in $`Z(I)` to {forward_lean}`Î`
in degree $`i - 4`. -/
private def toReducedHomologyν (i : ZMod 8) :
    (D.reducedCycles i).comap (C.moduleCatKerHomologyClass (ChainComplex.next _ i)) →ₗ[R]
      D.reducedHomology (i - 4) :=
  D.toReducedHomology (i - 4) ∘ₗ LinearMap.codRestrict _
    (LinearMap.codRestrict _ (D.ν i (i - 4) ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _)
      fun z ↦ D.d_ν_eq_zero z.val z.property)
    fun z ↦ D.moduleCatKerHomologyClass_ν_mem_reducedCycles z.val z.property

private lemma toReducedHomologyν_apply {i : ZMod 8}
    (z : (D.reducedCycles i).comap (C.moduleCatKerHomologyClass (ChainComplex.next _ i))) :
    D.toReducedHomologyν i z =
      Submodule.Quotient.mk ⟨C.moduleCatKerHomologyClass (ChainComplex.next _ (i - 4))
        ⟨D.ν i (i - 4) z, D.d_ν_eq_zero z.val z.property⟩,
        D.moduleCatKerHomologyClass_ν_mem_reducedCycles z.val z.property⟩ :=
  rfl

private lemma ker_toReducedHomology_le (i : ZMod 8) :
    LinearMap.ker (D.toReducedHomology i) ≤ LinearMap.ker (D.toReducedHomologyν i) := by
  intro z hz
  rw [LinearMap.mem_ker, toReducedHomology_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap] at hz
  obtain ⟨w, hw, hwz⟩ := D.exists_moduleCatKerHomologyClass_mem_reducedBoundaries z.val hz
  rw [LinearMap.mem_ker, toReducedHomologyν_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply]
  have hw' : w = ⟨D.ν i (i - 4) z, LinearMap.mem_ker.2 (D.d_ν_eq_zero z.val z.property)⟩ :=
    Subtype.ext hwz
  rwa [hw'] at hw

/-- The *point map* $`u : \hat{I}_i \to \hat{I}_{i-4}` induced by {name}`ν` on the reduced homology.
-/
def reducedPointMap (i : ZMod 8) : D.reducedHomology i →ₗ[R] D.reducedHomology (i - 4) :=
  (D.toReducedHomology i).liftOfSurjective (D.toReducedHomology_surjective i)
    ⟨D.toReducedHomologyν i, D.ker_toReducedHomology_le i⟩

/-- $`u [x] = [\nu x]` for a cycle $`x` whose class lies in $`Z(I)`. -/
@[simp]
theorem reducedPointMap_mk {i : ZMod 8} (z : LinearMap.ker (C.d i (i - 1)).hom)
    (hz : C.moduleCatKerHomologyClass (ChainComplex.next _ i) z ∈ D.reducedCycles i) :
    D.reducedPointMap i
        (Submodule.Quotient.mk ⟨C.moduleCatKerHomologyClass (ChainComplex.next _ i) z, hz⟩) =
      Submodule.Quotient.mk ⟨C.moduleCatKerHomologyClass (ChainComplex.next _ (i - 4))
        ⟨D.ν i (i - 4) z, D.d_ν_eq_zero z hz⟩,
        D.moduleCatKerHomologyClass_ν_mem_reducedCycles z hz⟩ :=
  calc D.reducedPointMap i
        (Submodule.Quotient.mk ⟨C.moduleCatKerHomologyClass (ChainComplex.next _ i) z, hz⟩)
      _ = D.reducedPointMap i (D.toReducedHomology i ⟨z, hz⟩) := by rw [toReducedHomology_apply]
      _ = D.toReducedHomologyν i ⟨z, hz⟩ := LinearMap.equivOfSurjective_apply _ _
      _ = _ := D.toReducedHomologyν_apply _

end ReducibleMaps

end TauCeti.Instanton

/-! ### Finitely many conditions

Over a commutative ring, suppose the endomorphism $`\nu^2` of $`C_i` is a root of a monic polynomial
$`p` of degree $`n`, for instance its characteristic polynomial when $`C_i` is finite free
(Cayley–Hamilton) or its minimal polynomial when $`C_i` is finitely generated. Then the powers of
$`\nu^2` are combinations of those below $`n`. Since $`\delta \nu^{k+2} = \delta \nu^k \nu^2` and
$`\nu^{k+2} \delta'(1) = \nu^2 \nu^k \delta'(1)`, the iterates $`\delta_j` and $`\delta'_j` with
$`j < 2n` span all the others, and the infinite families of conditions defining $`Z(I)` and $`B(I)`
in degree $`i` reduce to finitely many. A flat change of coefficients, such as localization,
commutes with finite intersections of kernels but not with infinite ones, so this reduction is the
input for comparing the reduced group with its localization. A monic polynomial killing $`\nu^2`
maps to one killing the base-changed $`\nu^2`, of the same degree, so the same index set serves both
sides. -/

namespace TauCeti.Instanton.ReducibleMaps

open Polynomial

variable {R : Type*} [CommRing R] {C : ChainComplex (ModuleCat R) (ZMod 8)} (D : ReducibleMaps C)

variable {i : ZMod 8} {p : R[X]}

/-- A family {lean}`v` with $`v (k + 2 m) = \Phi_k ((\nu^2)^m)` for linear maps $`\Phi_k` is spanned
by its terms with index below $`2n`, when $`\nu^2` is a root of a monic polynomial {lean}`p` of
degree $`n`. -/
private lemma mem_span_of_add_two_mul {M : Type*} [AddCommGroup M] [Module R M] (hp : p.Monic)
    (hpν : aeval (D.νSq i) p = 0) (v : ℕ → M) (Φ : ℕ → Module.End R (C.X i) →ₗ[R] M)
    (hv : ∀ k m, v (k + 2 * m) = Φ k (D.νSq i ^ m)) (k : ℕ) :
    v k ∈ Submodule.span R (Set.range fun j : Fin (2 * p.natDegree) ↦ v j) := by
  have h := Submodule.mem_map_of_mem (f := Φ (k % 2))
    (hp.aeval_mem_span_pow hpν (Polynomial.X ^ (k / 2)))
  rw [aeval_X_pow, ← hv, Nat.mod_add_div, Submodule.map_span, ← Set.range_comp] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨l, rfl⟩
  exact ⟨⟨k % 2 + 2 * l, by omega⟩, by simp [hv]⟩

/-- *Finitely many $`\delta_j`.* If $`\nu^2` on $`C_i` is a root of a monic polynomial {lean}`p` of
degree $`n`, every $`\delta \nu^k : C_i \to R` is a combination of those with $`k < 2n`. -/
theorem δIter_mem_span (hp : p.Monic) (hpν : aeval (D.νSq i) p = 0) (k : ℕ) :
    D.δIter k i ∈ Submodule.span R
      (Set.range fun j : Fin (2 * p.natDegree) ↦ D.δIter j i) :=
  D.mem_span_of_add_two_mul hp hpν (D.δIter · i) (fun k ↦ LinearMap.compRight R (D.δIter k i))
    (D.δIter_add_two_mul · · i) k

/-- *Finitely many $`\delta'_j`.* If $`\nu^2` on $`C_i` is a root of a monic polynomial {lean}`p` of
degree $`n`, every $`\nu^k \delta'(1) \in C_i` is a combination of those with $`k < 2n`. -/
theorem δ'Iter_mem_span (hp : p.Monic) (hpν : aeval (D.νSq i) p = 0) (k : ℕ) :
    D.δ'Iter k i ∈ Submodule.span R
      (Set.range fun j : Fin (2 * p.natDegree) ↦ D.δ'Iter j i) :=
  D.mem_span_of_add_two_mul hp hpν (D.δ'Iter · i) (fun k ↦ LinearMap.applyₗ (D.δ'Iter k i))
    (D.δ'Iter_add_two_mul · · i) k

/-- *Finitely many $`\delta_j` on homology.* If $`\nu^2` on $`C_i` is a root of a monic polynomial
{lean}`p` of degree $`n`, every $`\delta_j` on $`H_i` is a combination of those with $`j < 2n`. -/
theorem homologyδ_mem_span (hp : p.Monic) (hpν : aeval (D.νSq i) p = 0) (k : ℕ) :
    D.homologyδ k i ∈ Submodule.span R
      (Set.range fun j : Fin (2 * p.natDegree) ↦ D.homologyδ j i) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (D.δIter_mem_span hp hpν k)
  refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨c, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := C.moduleCatKerHomologyClass_surjective (ChainComplex.next _ i) x
  simp [homologyδ_moduleCatKerHomologyClass, ← hc]

/-- *Finitely many $`\delta'_j` on homology.* If $`\nu^2` on $`C_i` is a root of a monic polynomial
{lean}`p` of degree $`n`, every class $`\delta'_j \in H_i` is a combination of those with $`j < 2n`.
-/
theorem homologyδ'_mem_span (hp : p.Monic) (hpν : aeval (D.νSq i) p = 0) (k : ℕ) :
    D.homologyδ' k i ∈ Submodule.span R
      (Set.range fun j : Fin (2 * p.natDegree) ↦ D.homologyδ' j i) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (D.δ'Iter_mem_span hp hpν k)
  refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨c, ?_⟩
  have hz : (⟨D.δ'Iter k i, D.d_δ'Iter k i (i - 1)⟩ : LinearMap.ker (C.d i (i - 1)).hom) =
      ∑ j, c j • ⟨D.δ'Iter j i, D.d_δ'Iter j i (i - 1)⟩ :=
    Subtype.ext (by simp [← hc])
  simp only [homologyδ'_def, hz, map_sum, map_smul]

/-- *$`Z(I)` by finitely many conditions.* If $`\nu^2` on $`C_i` is a root of a monic polynomial
{lean}`p` of degree $`n`, then $`Z(I) = \bigcap_{j < 2n} \ker \delta_j` in degree {lean}`i`. -/
theorem reducedCycles_eq_iInf_fin (hp : p.Monic) (hpν : aeval (D.νSq i) p = 0) :
    D.reducedCycles i = ⨅ j : Fin (2 * p.natDegree), LinearMap.ker (D.homologyδ j i) := by
  refine le_antisymm (le_iInf fun j x hx ↦ by simpa using D.mem_reducedCycles_iff.1 hx j)
    fun x hx ↦ D.mem_reducedCycles_iff.2 fun k ↦ ?_
  have hle : Submodule.span R (Set.range fun j : Fin (2 * p.natDegree) ↦ D.homologyδ j i) ≤
      LinearMap.ker (LinearMap.applyₗ (R := R) x) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    exact fun j ↦ by simpa using (Submodule.mem_iInf _).1 hx j
  simpa using hle (D.homologyδ_mem_span hp hpν k)

/-- *$`B(I)` by finitely many generators.* If $`\nu^2` on $`C_i` is a root of a monic polynomial
{lean}`p` of degree $`n`, then $`B(I)` is spanned by the $`\delta'_j` with $`j < 2n` in degree
{lean}`i`. -/
theorem reducedBoundaries_eq_span_fin (hp : p.Monic) (hpν : aeval (D.νSq i) p = 0) :
    D.reducedBoundaries i = Submodule.span R
      (Set.range fun j : Fin (2 * p.natDegree) ↦ D.homologyδ' j i) :=
  le_antisymm (D.reducedBoundaries_le_iff.2 fun k ↦ D.homologyδ'_mem_span hp hpν k)
    (Submodule.span_mono (Set.range_subset_iff.2 fun j ↦ ⟨j, rfl⟩))

section Finite

variable (i) [Module.Finite R (C.X i)]

/-- *$`Z(I)` by finitely many conditions, via the minimal polynomial.* If $`C_i` is finitely
generated and $`n` is the degree of the minimal polynomial of $`\nu^2` on $`C_i`, then
$`Z(I) = \bigcap_{j < 2n} \ker \delta_j` in degree {lean}`i`. -/
theorem reducedCycles_eq_iInf_fin_minpoly :
    D.reducedCycles i =
      ⨅ j : Fin (2 * (minpoly R (D.νSq i)).natDegree), LinearMap.ker (D.homologyδ j i) :=
  D.reducedCycles_eq_iInf_fin (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (minpoly.aeval _ _)

/-- *$`B(I)` by finitely many generators, via the minimal polynomial.* If $`C_i` is finitely
generated and $`n` is the degree of the minimal polynomial of $`\nu^2` on $`C_i`, then $`B(I)` is
spanned by the $`\delta'_j` with $`j < 2n` in degree {lean}`i`. -/
theorem reducedBoundaries_eq_span_fin_minpoly :
    D.reducedBoundaries i = Submodule.span R
      (Set.range fun j : Fin (2 * (minpoly R (D.νSq i)).natDegree) ↦ D.homologyδ' j i) :=
  D.reducedBoundaries_eq_span_fin (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (minpoly.aeval _ _)

variable [Module.Free R (C.X i)]

/-- *$`Z(I)` by finitely many conditions, via Cayley–Hamilton.* If $`C_i` is finite free and $`n` is
the degree of the characteristic polynomial of $`\nu^2` on $`C_i`, then
$`Z(I) = \bigcap_{j < 2n} \ker \delta_j` in degree {lean}`i`. -/
theorem reducedCycles_eq_iInf_fin_charpoly :
    D.reducedCycles i =
      ⨅ j : Fin (2 * (D.νSq i).charpoly.natDegree), LinearMap.ker (D.homologyδ j i) :=
  D.reducedCycles_eq_iInf_fin (LinearMap.charpoly_monic _) (LinearMap.aeval_self_charpoly _)

/-- *$`B(I)` by finitely many generators, via Cayley–Hamilton.* If $`C_i` is finite free and $`n` is
the degree of the characteristic polynomial of $`\nu^2` on $`C_i`, then $`B(I)` is spanned by the
$`\delta'_j` with $`j < 2n` in degree {lean}`i`. -/
theorem reducedBoundaries_eq_span_fin_charpoly :
    D.reducedBoundaries i = Submodule.span R
      (Set.range fun j : Fin (2 * (D.νSq i).charpoly.natDegree) ↦ D.homologyδ' j i) :=
  D.reducedBoundaries_eq_span_fin (LinearMap.charpoly_monic _) (LinearMap.aeval_self_charpoly _)

end Finite

end TauCeti.Instanton.ReducibleMaps
