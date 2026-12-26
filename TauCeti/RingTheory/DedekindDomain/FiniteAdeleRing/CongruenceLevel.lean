/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CongruenceSubgroup
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence levels over the integral finite adeles

For a Dedekind domain $`R` with fraction field $`K` (for instance the ring of integers of a number
field), write $`\hat{O} = \prod_v \mathcal{O}_v` for the integral finite adeles and $`N\hat{O}` for
the completion {name}`IsDedekindDomain.FiniteAdeleRing.completedIdeal` applied to $`K` and $`N` of
an integral ideal $`N`. This file defines the congruence levels of
$`\operatorname{GL}_n(\mathbb{A}_f)`:

* for a finite index type $`\iota` of size $`n`, the principal level
  $`K(N) \subseteq \operatorname{GL}_n(\mathbb{A}_f)`, the image under
  {name}`IsDedekindDomain.FiniteAdeleRing.integralGL` of the kernel of reduction
  $`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\hat{O} / N\hat{O})`, that is,
  $`\{g \in \operatorname{GL}_n(\hat{O}) : g \equiv 1 \bmod N\hat{O}\}`; for $`\operatorname{GL}_2`
  it is the image along {name}`TauCeti.GeneralLinear.pointsContinuousMulEquiv` and
  $`\hat{O} \subseteq \mathbb{A}_f` of Tau Ceti's congruence subgroup of level $`N\hat{O}` of the
  {forward_lean}`Ô`-points of $`\operatorname{GL}_2`
  ({forward}`IsDedekindDomain.FiniteAdeleRing.principalLevel_fin_two_eq_map_congruenceSubgroup`);
* $`K_0(N) = \{g \in \operatorname{GL}_2(\hat{O}) : c \in N\hat{O}\}` and
  $`K_1(N) = \{g \in \operatorname{GL}_2(\hat{O}) : c \in N\hat{O},\ d - 1 \in N\hat{O}\}`, where
  $`g = [[a, b], [c, d]]`, the images of the levels $`\operatorname{GL2K0}(N\hat{O})` and
  $`\operatorname{GL2K1}(N\hat{O})` of $`\operatorname{GL}_2(\hat{O})`.

No generator of $`N` is chosen, so nonprincipal ideals are allowed. Membership is expressed
entrywise: integral entries, integral inverse entries and the congruence conditions. The levels
satisfy $`K(N) \le K_1(N) \le K_0(N)`, are monotone in $`N`, are open for $`N \ne \bot`, and are
compact when the residue fields of $`R` are finite, as images of subgroups of
$`\operatorname{GL}_n(\hat{O})` (of $`\operatorname{GL}_2(\hat{O})` for $`K_0(N)` and $`K_1(N)`) cut
out by closed conditions on the entries ($`N\hat{O}` is closed in {forward_lean}`Ô`). In that case
every element of $`\operatorname{GL}_n(\mathbb{A}_f)` commensurates $`K(N)`.

## Main declarations

* {forward}`IsDedekindDomain.FiniteAdeleRing.principalLevel`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.level1)}`level1`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.level0)}`level0`: the levels $`K(N)` of
  $`\operatorname{GL}_n(\mathbb{A}_f)` and $`K_1(N)`, $`K_0(N)` of
  $`\operatorname{GL}_2(\mathbb{A}_f)`, images of subgroups of $`\operatorname{GL}_n(\hat{O})` under
  the inclusion {name}`IsDedekindDomain.FiniteAdeleRing.integralGL` of
  {module}`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL`, with entrywise membership
  criteria
  {forward (full := IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_iff)}`mem_principalLevel_iff`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.mem_level1_iff)}`mem_level1_iff` and
  {forward (full := IsDedekindDomain.FiniteAdeleRing.mem_level0_iff)}`mem_level0_iff`, all instances
  of
  {name (full := IsDedekindDomain.FiniteAdeleRing.mem_map_integralGL_iff)}`mem_map_integralGL_iff`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_iff_forall_places` and
  {forward (full := IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_iff_at_places)}`mem_principalLevel_iff_at_places`:
  local membership tests for the principal level, with the congruence test needed only at places
  where the inverse of the generating idele is not integral.
* {forward}`IsDedekindDomain.FiniteAdeleRing.principalLevel_le_level1`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.level1_le_level0)}`level1_le_level0` and the
  monotonicity lemmas
  {forward (full := IsDedekindDomain.FiniteAdeleRing.principalLevel_mono)}`principalLevel_mono`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.level1_mono)}`level1_mono`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.level0_mono)}`level0_mono`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.principalLevel_bot`: $`K(0) = \{1\}`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.inverseTranspose_mem_principalLevel_iff`: $`K(N)` is
  stable under the inverse transpose $`g \mapsto (g^T)^{-1}`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_principalLevel`: the image of a
  matrix of $`\operatorname{GL}_2(R)` congruent to $`1` modulo $`N` lies in $`K(N)`; for
  $`N \ne \bot`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_principalLevel_iff)}`map_algebraMap_mem_principalLevel_iff`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_level1_iff)}`map_algebraMap_mem_level1_iff`
  and
  {forward (full := IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_level0_iff)}`map_algebraMap_mem_level0_iff`
  give the congruence conditions on the entries for the three levels.
* {forward}`IsDedekindDomain.FiniteAdeleRing.upperRightHom_mem_level1`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.upperRightHom_mem_principalLevel_iff)}`upperRightHom_mem_principalLevel_iff`
  and
  {forward (full := IsDedekindDomain.FiniteAdeleRing.upperRightHom_algebraMap_mem_principalLevel_iff)}`upperRightHom_algebraMap_mem_principalLevel_iff`:
  the unipotent matrices $`[[1, b], [0, 1]]` in $`K_1(N)` and $`K(N)`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.isOpen_principalLevel` (for $`N \ne \bot`),
  {forward (full := IsDedekindDomain.FiniteAdeleRing.isCompact_principalLevel)}`isCompact_principalLevel`
  (for every $`N`) and their analogues for $`K_0(N)` and $`K_1(N)`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.commensurator_principalLevel_eq_top`: with finite
  residue fields, $`\operatorname{GL}_n(\mathbb{A}_f)` commensurates $`K(N)` for every $`N`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §4, p. 42.
* A. Borel, _Automorphic L-functions_, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.7, p. 8.
* The placewise criteria follow the source's membership criterion for the unitary level in
  [grh/src/New/Spanning/MainTerm/FillingLevel.lean][FillingLevel] of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).

[FillingLevel]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/FillingLevel.lean
-/

public section
noncomputable section

open Topology

namespace IsDedekindDomain.FiniteAdeleRing

open TauCeti TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-! ### The levels -/

/-- The *principal congruence level* $`K(N) \subseteq \operatorname{GL}_n(\mathbb{A}_f)` of a finite
index type {lean}`ι` of size $`n`: the image under {name}`integralGL` of the kernel of reduction
$`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\hat{O} / N\hat{O})`, that is,
$`\{g \in \operatorname{GL}_n(\hat{O}) : g - 1 \in M_n(N\hat{O})\}`. -/
def principalLevel (N : Ideal R) : Subgroup (GL ι 𝔸ᶠ[R, K]) :=
  (Matrix.GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (completedIdeal K N))).ker.map
    (integralGL K ι)

/-- The *level $`K_1(N)`* of $`\operatorname{GL}_2(\mathbb{A}_f)`: the matrices
$`[[a, b], [c, d]] \in \operatorname{GL}_2(\hat{O})` with $`c \in N\hat{O}` and
$`d - 1 \in N\hat{O}`. -/
def level1 (N : Ideal R) : Subgroup (GL (Fin 2) 𝔸ᶠ[R, K]) :=
  (GL2K1 (completedIdeal K N)).map (integralGL K (Fin 2))

/-- The *level $`K_0(N)`* of $`\operatorname{GL}_2(\mathbb{A}_f)`: the matrices
$`[[a, b], [c, d]] \in \operatorname{GL}_2(\hat{O})` with $`c \in N\hat{O}`. -/
def level0 (N : Ideal R) : Subgroup (GL (Fin 2) 𝔸ᶠ[R, K]) :=
  (GL2K0 (completedIdeal K N)).map (integralGL K (Fin 2))

/-- $`K(N)` is the image of the kernel of reduction
$`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\hat{O} / N\hat{O})`. -/
theorem principalLevel_eq_map_ker (N : Ideal R) :
    principalLevel K ι N =
      (Matrix.GeneralLinearGroup.map (n := ι)
        (Ideal.Quotient.mk (completedIdeal K N))).ker.map (integralGL K ι) :=
  (rfl)

/-- For $`\operatorname{GL}_2`, $`K(N)` is the image along
{name}`TauCeti.GeneralLinear.pointsContinuousMulEquiv` and $`\hat{O} \subseteq \mathbb{A}_f` of the
congruence subgroup of level $`N\hat{O}` of the {forward_lean}`Ô`-points of $`\operatorname{GL}_2`.
-/
theorem principalLevel_fin_two_eq_map_congruenceSubgroup (N : Ideal R) :
    principalLevel K (Fin 2) N =
      (HopfAlgebra.congruenceSubgroup R (coordinateHopfAlgebra R 2) (completedIdeal K N)).map
        ((integralGL K (Fin 2)).comp
          (pointsContinuousMulEquiv (k := R) (R := integralAdeles R K) 2 :
            WithConv (coordinateHopfAlgebra R 2 →ₐ[R] integralAdeles R K) ≃*
              GL (Fin 2) (integralAdeles R K)).toMonoidHom) := by
  rw [principalLevel_eq_map_ker, coe_pointsContinuousMulEquiv, ← Subgroup.map_map,
    ← map_congruenceSubgroup (R := R)]

/-- $`K_1(N)` is the image of $`K_1(N\hat{O}) \le \operatorname{GL}_2(\hat{O})`. -/
theorem level1_def (N : Ideal R) :
    level1 K N = (GL2K1 (completedIdeal K N)).map (integralGL K (Fin 2)) :=
  (rfl)

/-- $`K_0(N)` is the image of $`K_0(N\hat{O}) \le \operatorname{GL}_2(\hat{O})`. -/
theorem level0_def (N : Ideal R) :
    level0 K N = (GL2K0 (completedIdeal K N)).map (integralGL K (Fin 2)) :=
  (rfl)

variable {K ι}

/-- Entrywise membership in $`K(N)`: integral entries, integral inverse entries, and every entry of
$`g - 1` in $`N\hat{O}`. -/
theorem mem_principalLevel_iff {N : Ideal R} {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔
      ∃ (hg : ∀ i j, (g : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          ∀ i j, (⟨_, hg i j⟩ - (1 : Matrix ι ι (integralAdeles R K)) i j :
            integralAdeles R K) ∈ completedIdeal K N := by
  rw [principalLevel_eq_map_ker, mem_map_integralGL_iff ι
    (P := fun M ↦ ∀ i j, M i j - (1 : Matrix ι ι _) i j ∈ completedIdeal K N)
    fun _ ↦ Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff _]
  simp only [Matrix.of_apply]

/-- The principal level $`K(N)` is stable under the inverse transpose $`g \mapsto (g^T)^{-1}`. -/
@[simp]
theorem inverseTranspose_mem_principalLevel_iff {N : Ideal R} {g : GL ι 𝔸ᶠ[R, K]} :
    Matrix.GeneralLinearGroup.inverseTranspose g ∈ principalLevel K ι N ↔
      g ∈ principalLevel K ι N := by
  have key {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ principalLevel K ι N) :
      Matrix.GeneralLinearGroup.inverseTranspose g ∈ principalLevel K ι N := by
    rw [principalLevel_eq_map_ker, Subgroup.mem_map] at hg ⊢
    obtain ⟨h, hker, rfl⟩ := hg
    refine ⟨Matrix.GeneralLinearGroup.inverseTranspose h, ?_, ?_⟩
    · simp only [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.map_eq_unitsMap,
        Matrix.GeneralLinearGroup.map_inverseTranspose] at hker ⊢
      rw [hker, map_one]
    · simp [integralGL_def, Matrix.GeneralLinearGroup.map_eq_unitsMap]
  exact ⟨fun hg ↦ Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose g ▸ key hg, key⟩

section

open Matrix
open scoped nonZeroDivisors

/-- At every finite place, a matrix of the principal level and its inverse are integral, and
its difference from the identity is divisible by the component of a generating finite idele.
Conversely, these local conditions imply membership in the principal level. -/
theorem mem_principalLevel_iff_forall_places {N : Ideal R} {t : 𝔸ᶠ[R, K]ˣ}
    (ht : (toFractionalIdeal t : FractionalIdeal R⁰ K) = N) {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔ ∀ (v : HeightOneSpectrum R) (i j : ι),
      (g.val i j) v ∈ v.adicCompletionIntegers K ∧
      (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K ∧
      ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
        v.adicCompletionIntegers K := by
  have hN : N ≠ ⊥ := by
    intro h
    exact (toFractionalIdeal t).ne_zero (by simp [ht, h])
  have ht' : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩ :=
    Units.ext (by simpa only [FractionalIdeal.coe_mk0] using ht)
  have hentry (i j : ι) (h : g.val i j ∈ integralAdeles R K) :
      (⟨_, h⟩ - (1 : Matrix ι ι (integralAdeles R K)) i j : integralAdeles R K) ∈
        completedIdeal K N ↔ ∀ v : HeightOneSpectrum R,
        ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
          v.adicCompletionIntegers K := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN, mem_finiteAdelicIdeal_iff t ht',
      mem_integralAdeles]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, mul_apply]
  rw [mem_principalLevel_iff]
  constructor
  · rintro ⟨h, hinv, hcong⟩ v i j
    exact ⟨(mem_integralAdeles.mp (h i j)) v, (mem_integralAdeles.mp (hinv i j)) v,
      (hentry i j (h i j)).mp (hcong i j) v⟩
  · intro h
    refine ⟨fun i j ↦ mem_integralAdeles.mpr fun v ↦ (h v i j).1,
      fun i j ↦ mem_integralAdeles.mpr fun v ↦ (h v i j).2.1, fun i j ↦ ?_⟩
    exact (hentry i j _).mpr fun v ↦ (h v i j).2.2

/-- If $`t^{-1}` is integral outside {lean}`S`, membership in the principal level of the ideal
represented by {lean}`t` is equivalent to {lean}`g` and $`g^{-1}` being integral at every finite
place and $`g \equiv 1` modulo the local component of {lean}`t` at every place in {lean}`S`. -/
theorem mem_principalLevel_iff_at_places {N : Ideal R} {t : 𝔸ᶠ[R, K]ˣ}
    (ht : (toFractionalIdeal t : FractionalIdeal R⁰ K) = N) {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) ∈ v.adicCompletionIntegers K)
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔
      (∀ v ∉ S, ∀ i j : ι, (g.val i j) v ∈ v.adicCompletionIntegers K ∧
        (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K) ∧
      (∀ v ∈ S, ∀ i j : ι, (g.val i j) v ∈ v.adicCompletionIntegers K ∧
        (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K ∧
        ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
          v.adicCompletionIntegers K) := by
  rw [mem_principalLevel_iff_forall_places ht]
  constructor
  · exact fun h ↦ ⟨fun v _ i j ↦ ⟨(h v i j).1, (h v i j).2.1⟩, fun v _ ↦ h v⟩
  · rintro ⟨hoff, hon⟩ v i j
    by_cases hv : v ∈ S
    · exact hon v hv i j
    obtain ⟨hg, hginv⟩ := hoff v hv i j
    refine ⟨hg, hginv, mul_mem (hS v hv) ?_⟩
    rw [sub_apply]
    refine sub_mem hg ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end

/-- Entrywise membership in $`K_1(N)`: integral entries, integral inverse entries, $`c \in N\hat{O}`
and $`d - 1 \in N\hat{O}`. -/
theorem mem_level1_iff {N : Ideal R} {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ level1 K N ↔
      ∃ (hg : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          (⟨_, hg 1 0⟩ : integralAdeles R K) ∈ completedIdeal K N ∧
            (⟨_, hg 1 1⟩ - 1 : integralAdeles R K) ∈ completedIdeal K N := by
  rw [level1_def, mem_map_integralGL_iff (Fin 2)
    (P := fun M ↦ M 1 0 ∈ completedIdeal K N ∧ M 1 1 - 1 ∈ completedIdeal K N)
    fun _ ↦ GL2K1.mem_iff]
  simp only [Matrix.of_apply]

/-- Entrywise membership in $`K_0(N)`: integral entries, integral inverse entries and
$`c \in N\hat{O}`. -/
theorem mem_level0_iff {N : Ideal R} {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ level0 K N ↔
      ∃ (hg : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          (⟨_, hg 1 0⟩ : integralAdeles R K) ∈ completedIdeal K N := by
  rw [level0_def, mem_map_integralGL_iff (Fin 2) (P := fun M ↦ M 1 0 ∈ completedIdeal K N)
    fun _ ↦ GL2K0.mem_iff]
  simp only [Matrix.of_apply]

/-- The entries of the diagonal image in $`\operatorname{GL}_n(\mathbb{A}_f)` of a matrix of
$`\operatorname{GL}_n(R)` are integral. -/
private theorem map_algebraMap_apply_mem_integralAdeles (g : GL ι R) (i j : ι) :
    (Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g : Matrix ι ι 𝔸ᶠ[R, K])
      i j ∈ integralAdeles R K := by
  rw [Matrix.GeneralLinearGroup.map_apply]
  exact (integralAdeles R K).algebraMap_mem _

/-- The entries of the inverse of the diagonal image in $`\operatorname{GL}_n(\mathbb{A}_f)` of a
matrix of $`\operatorname{GL}_n(R)` are integral. -/
private theorem map_algebraMap_inv_apply_mem_integralAdeles (g : GL ι R) (i j : ι) :
    (↑(Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g)⁻¹ :
      Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K := by
  rw [← map_inv]
  exact map_algebraMap_apply_mem_integralAdeles (K := K) g⁻¹ i j

/-- The diagonal image in $`\operatorname{GL}_n(\mathbb{A}_f)` of a matrix of
$`\operatorname{GL}_n(R)` congruent to $`1` modulo {lean}`N` lies in the principal level $`K(N)`. -/
theorem map_algebraMap_mem_principalLevel {N : Ideal R} {g : GL ι R}
    (hg : ∀ i j, (g : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ N) :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ principalLevel K ι N := by
  rw [mem_principalLevel_iff]
  refine ⟨map_algebraMap_apply_mem_integralAdeles g, map_algebraMap_inv_apply_mem_integralAdeles g,
    fun i j ↦ ?_⟩
  convert algebraMap_mem_completedIdeal (K := K) (hg i j) using 1
  by_cases hij : i = j <;> ext <;> simp [Matrix.one_apply, hij]

/-- An entry of the diagonal image of a matrix of $`\operatorname{GL}_n(R)`, read in
{forward_lean}`Ô`, is the image of the entry. -/
private theorem mk_map_algebraMap_apply (g : GL ι R) (i j : ι) :
    (⟨_, map_algebraMap_apply_mem_integralAdeles (K := K) g i j⟩ : integralAdeles R K) =
      algebraMap R (integralAdeles R K) ((g : Matrix ι ι R) i j) :=
  Subtype.ext (by simp [Matrix.GeneralLinearGroup.map_apply])

/-- For $`N \ne \bot`, the diagonal image in $`\operatorname{GL}_n(\mathbb{A}_f)` of a matrix of
$`\operatorname{GL}_n(R)` lies in the principal level $`K(N)` exactly when the matrix is congruent
to $`1` modulo {lean}`N`. -/
theorem map_algebraMap_mem_principalLevel_iff {N : Ideal R} (hN : N ≠ ⊥) {g : GL ι R} :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ principalLevel K ι N ↔
      ∀ i j, (g : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ N := by
  refine ⟨fun hg i j ↦ ?_, map_algebraMap_mem_principalLevel⟩
  obtain ⟨_, _, h⟩ := mem_principalLevel_iff.mp hg
  rw [← algebraMap_mem_completedIdeal_iff (K := K) hN, map_sub]
  convert h i j using 2
  · exact (mk_map_algebraMap_apply (K := K) g i j).symm
  · rw [← Matrix.map_one (algebraMap R (integralAdeles R K)) (map_zero _) (map_one _),
      Matrix.map_apply]

/-- For $`N \ne \bot`, the diagonal image in $`\operatorname{GL}_2(\mathbb{A}_f)` of
$`[[a, b], [c, d]] \in \operatorname{GL}_2(R)` lies in $`K_1(N)` exactly when $`c \in N` and
$`d - 1 \in N`. -/
theorem map_algebraMap_mem_level1_iff {N : Ideal R} (hN : N ≠ ⊥) {g : GL (Fin 2) R} :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ level1 K N ↔
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ N ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 1 - 1 ∈ N := by
  rw [mem_level1_iff, ← algebraMap_mem_completedIdeal_iff (K := K) hN,
    ← algebraMap_mem_completedIdeal_iff (K := K) hN, map_sub, map_one]
  refine ⟨fun ⟨_, _, h₀, h₁⟩ ↦ ⟨h₀, h₁⟩, fun ⟨h₀, h₁⟩ ↦
    ⟨map_algebraMap_apply_mem_integralAdeles (K := K) g,
      map_algebraMap_inv_apply_mem_integralAdeles (K := K) g, ?_, ?_⟩⟩
  · rwa [mk_map_algebraMap_apply]
  · rwa [mk_map_algebraMap_apply]

/-- For $`N \ne \bot`, the diagonal image in $`\operatorname{GL}_2(\mathbb{A}_f)` of
$`[[a, b], [c, d]] \in \operatorname{GL}_2(R)` lies in $`K_0(N)` exactly when $`c \in N`. -/
theorem map_algebraMap_mem_level0_iff {N : Ideal R} (hN : N ≠ ⊥) {g : GL (Fin 2) R} :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ level0 K N ↔
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ N := by
  rw [mem_level0_iff, ← algebraMap_mem_completedIdeal_iff (K := K) hN]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨map_algebraMap_apply_mem_integralAdeles (K := K) g,
    map_algebraMap_inv_apply_mem_integralAdeles (K := K) g, ?_⟩⟩
  rwa [mk_map_algebraMap_apply]

variable (K ι)

/-- $`K(N) \le K_1(N)`. -/
theorem principalLevel_le_level1 (N : Ideal R) : principalLevel K (Fin 2) N ≤ level1 K N := by
  rw [principalLevel_eq_map_ker, level1]
  exact Subgroup.map_mono (GL2K1.ker_map_le _)

/-- $`K_1(N) \le K_0(N)`. -/
theorem level1_le_level0 (N : Ideal R) : level1 K N ≤ level0 K N :=
  Subgroup.map_mono (GL2K1.le_GL2K0 _)

/-- $`K(M) \le K(N)` whenever $`M \subseteq N`. -/
theorem principalLevel_mono : Monotone (principalLevel K ι (R := R)) :=
  fun _ _ h ↦ Subgroup.map_mono
    (Matrix.GeneralLinearGroup.ker_map_quotientMk_mono (completedIdeal_mono K h))

/-- $`K_1(M) \le K_1(N)` whenever $`M \subseteq N`. -/
theorem level1_mono : Monotone (level1 K (R := R)) :=
  fun _ _ h ↦ Subgroup.map_mono (GL2K1_mono (completedIdeal_mono K h))

/-- $`K_0(M) \le K_0(N)` whenever $`M \subseteq N`. -/
theorem level0_mono : Monotone (level0 K (R := R)) :=
  fun _ _ h ↦ Subgroup.map_mono (GL2K0_mono (completedIdeal_mono K h))

/-- For $`N = R`, $`K_0(N)` is $`\operatorname{GL}_2(\hat{O})`. -/
@[simp]
theorem level0_top : level0 K (⊤ : Ideal R) = (integralGL K (Fin 2)).range := by
  rw [level0, completedIdeal_top, GL2K0_top, ← MonoidHom.range_eq_map]

/-- For $`N = R`, $`K_1(N)` is $`\operatorname{GL}_2(\hat{O})`. -/
@[simp]
theorem level1_top : level1 K (⊤ : Ideal R) = (integralGL K (Fin 2)).range := by
  rw [level1, completedIdeal_top, GL2K1_top, ← MonoidHom.range_eq_map]

/-- For $`N = R`, $`K(N)` is $`\operatorname{GL}_n(\hat{O})`. -/
@[simp]
theorem principalLevel_top : principalLevel K ι (⊤ : Ideal R) = (integralGL K ι).range := by
  rw [principalLevel_eq_map_ker, MonoidHom.range_eq_map]
  refine congrArg _ (eq_top_iff.2 fun g _ ↦ ?_)
  rw [Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff, completedIdeal_top]
  exact fun _ _ ↦ Submodule.mem_top

/-- At the zero ideal the principal level is trivial: $`K(0) = \{1\}`. -/
@[simp]
theorem principalLevel_bot : principalLevel K ι (⊥ : Ideal R) = ⊥ := by
  rw [principalLevel_eq_map_ker, (MonoidHom.ker_eq_bot_iff _).mpr
    (Matrix.GeneralLinearGroup.map_injective ((RingHom.injective_iff_ker_eq_bot _).mpr
      (Ideal.mk_ker.trans (completedIdeal_bot K)))), Subgroup.map_bot]

variable {K ι}

open Matrix.GeneralLinearGroup in
/-- The unipotent matrix $`[[1, b], [0, 1]]` with integral {lean}`b` is the image of the unipotent
matrix of $`\operatorname{GL}_2(\hat{O})` with entry {lean}`b`: the case
$`\hat{O} \subseteq \mathbb{A}_f` of {name}`Matrix.GeneralLinearGroup.map_upperRightHom`. -/
theorem integralGL_upperRightHom (b : integralAdeles R K) :
    integralGL K (Fin 2) (upperRightHom b) = upperRightHom (b : 𝔸ᶠ[R, K]) := by
  rw [integralGL_def]
  exact map_upperRightHom _ b

open Matrix.GeneralLinearGroup in
/-- The unipotent matrix $`[[1, b], [0, 1]]` lies in $`K_1(N)` for every integral {lean}`b` and
every ideal {lean}`N`. -/
theorem upperRightHom_mem_level1 {b : 𝔸ᶠ[R, K]} (hb : b ∈ integralAdeles R K) (N : Ideal R) :
    upperRightHom b ∈ level1 K N := by
  rw [← integralGL_upperRightHom ⟨b, hb⟩]
  exact Subgroup.mem_map_of_mem _ (GL2K1.mem_iff.mpr (by simp))

open Matrix.GeneralLinearGroup in
/-- For integral {lean}`b`, the unipotent matrix $`[[1, b], [0, 1]]` lies in $`K(N)` exactly when
$`b \in N\hat{O}`. -/
theorem upperRightHom_mem_principalLevel_iff {b : 𝔸ᶠ[R, K]} (hb : b ∈ integralAdeles R K)
    {N : Ideal R} :
    upperRightHom b ∈ principalLevel K (Fin 2) N ↔
      (⟨b, hb⟩ : integralAdeles R K) ∈ completedIdeal K N := by
  rw [principalLevel_eq_map_ker, ← integralGL_upperRightHom ⟨b, hb⟩,
    Subgroup.mem_map_iff_mem (integralGL_injective K (Fin 2)), mem_ker_map_quotientMk_iff]
  refine ⟨fun h ↦ by simpa using h 0 1, fun h i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [h]

open Matrix.GeneralLinearGroup in
/-- For a nonzero ideal {lean}`N` and $`r \in R`, the unipotent matrix $`[[1, r], [0, 1]]` lies in
$`K(N)` exactly when $`r \in N`. -/
theorem upperRightHom_algebraMap_mem_principalLevel_iff {N : Ideal R} (hN₀ : N ≠ ⊥) {r : R} :
    upperRightHom (algebraMap R 𝔸ᶠ[R, K] r) ∈ principalLevel K (Fin 2) N ↔ r ∈ N := by
  rw [upperRightHom_mem_principalLevel_iff ((integralAdeles R K).algebraMap_mem r)]
  exact algebraMap_mem_completedIdeal_iff hN₀

variable (K ι)

/-! ### Topology -/

/-- For $`N \ne \bot`, $`K(N)` is open in $`\operatorname{GL}_n(\mathbb{A}_f)`: it is the image
under the open embedding {name}`integralGL` of the kernel of reduction modulo the open ideal
$`N\hat{O}`, a neighbourhood of $`1` in $`\operatorname{GL}_n(\hat{O})`. -/
theorem isOpen_principalLevel {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (principalLevel K ι N : Set (GL ι 𝔸ᶠ[R, K])) := by
  rw [principalLevel_eq_map_ker, Subgroup.coe_map]
  exact (isOpenEmbedding_integralGL K ι).isOpenMap _ (Subgroup.isOpen_of_mem_nhds _
    ((hasBasis_nhds_one_ker_map_quotientMk ι (hasBasis_nhds_zero_completedIdeal K)).mem_of_mem hN))

/-- For $`N \ne \bot`, $`K_1(N)` is open in $`\operatorname{GL}_2(\mathbb{A}_f)`. -/
theorem isOpen_level1 {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (level1 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) :=
  Subgroup.isOpen_mono (principalLevel_le_level1 K N) (isOpen_principalLevel K (Fin 2) hN)

/-- For $`N \ne \bot`, $`K_0(N)` is open in $`\operatorname{GL}_2(\mathbb{A}_f)`. -/
theorem isOpen_level0 {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (level0 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) :=
  Subgroup.isOpen_mono (level1_le_level0 K N) (isOpen_level1 K hN)

variable [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- With finite residue fields, $`K(N)` is compact: it is the image of the kernel of reduction
modulo $`N\hat{O}`, a closed subgroup of the compact group $`\operatorname{GL}_n(\hat{O})` as
$`N\hat{O}` is closed. -/
theorem isCompact_principalLevel (N : Ideal R) :
    IsCompact (principalLevel K ι N : Set (GL ι 𝔸ᶠ[R, K])) := by
  -- The kernel of reduction is cut out by the closed conditions `g i j - δ i j ∈ NÔ`.
  have h : ((Matrix.GeneralLinearGroup.map (n := ι)
      (Ideal.Quotient.mk (completedIdeal K N))).ker : Set (GL ι (integralAdeles R K))) =
        ⋂ (i) (j), {g : GL ι (integralAdeles R K) | (g : Matrix ι ι _) i j -
          (1 : Matrix ι ι (integralAdeles R K)) i j ∈ completedIdeal K N} := by
    ext g
    simp only [SetLike.mem_coe, Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [principalLevel_eq_map_ker, Subgroup.coe_map, h]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ (isClosed_completedIdeal K N).preimage
    ((Units.continuous_val.matrix_elem i j).sub continuous_const)).isCompact.image
      (continuous_integralGL K ι)

/-- With finite residue fields, $`K_1(N)` is compact: it is the image of the subgroup of
$`\operatorname{GL}_2(\hat{O})` cut out by the closed conditions $`c \in N\hat{O}` and
$`d - 1 \in N\hat{O}`. -/
theorem isCompact_level1 (N : Ideal R) :
    IsCompact (level1 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  have h : (GL2K1 (completedIdeal K N) : Set (GL (Fin 2) (integralAdeles R K))) =
      {g : GL (Fin 2) (integralAdeles R K) | (g : Matrix (Fin 2) (Fin 2) _) 1 0 ∈
          completedIdeal K N} ∩
        {g : GL (Fin 2) (integralAdeles R K) | (g : Matrix (Fin 2) (Fin 2) _) 1 1 - 1 ∈
          completedIdeal K N} :=
    Set.ext fun _ ↦ GL2K1.mem_iff
  rw [level1, Subgroup.coe_map, h]
  exact (((isClosed_completedIdeal K N).preimage (Units.continuous_val.matrix_elem 1 0)).inter
    ((isClosed_completedIdeal K N).preimage ((Units.continuous_val.matrix_elem 1 1).sub
      continuous_const))).isCompact.image (continuous_integralGL K (Fin 2))

/-- With finite residue fields, $`K_0(N)` is compact: it is the image of the subgroup of
$`\operatorname{GL}_2(\hat{O})` cut out by the closed condition $`c \in N\hat{O}`. -/
theorem isCompact_level0 (N : Ideal R) :
    IsCompact (level0 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  have h : (GL2K0 (completedIdeal K N) : Set (GL (Fin 2) (integralAdeles R K))) =
      {g : GL (Fin 2) (integralAdeles R K) | (g : Matrix (Fin 2) (Fin 2) _) 1 0 ∈
        completedIdeal K N} :=
    Set.ext fun _ ↦ GL2K0.mem_iff
  rw [level0, Subgroup.coe_map, h]
  exact ((isClosed_completedIdeal K N).preimage
    (Units.continuous_val.matrix_elem 1 0)).isCompact.image (continuous_integralGL K (Fin 2))

open Subgroup.Commensurable in
/-- *$`\operatorname{GL}_n(\mathbb{A}_f)` commensurates the principal level*: with finite residue
fields, every element of $`\operatorname{GL}_n(\mathbb{A}_f)` commensurates $`K(N)`, for every ideal
{lean}`N`. For $`N \ne \bot` the level is compact and open, and $`K(0)` is trivial. -/
@[simp]
theorem commensurator_principalLevel_eq_top (N : Ideal R) :
    commensurator (principalLevel K ι N) = ⊤ := by
  rcases eq_or_ne N ⊥ with rfl | hN
  · rw [principalLevel_bot]
    exact eq_top_iff.mpr fun g _ ↦ by
      simpa only [commensurator_mem_iff, Subgroup.smul_bot] using .refl ⊥
  · exact commensurator_eq_top_of_isCompact_of_isOpen (isCompact_principalLevel K ι N)
      (isOpen_principalLevel K ι hN)

end IsDedekindDomain.FiniteAdeleRing
