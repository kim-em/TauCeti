/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Khovanov.EulerCharacteristic
public import TauCeti.KnotTheory.PDCode.ChangeCrossing
public import TauCeti.KnotTheory.PDCode.Oriented.VertexResolution
import Mathlib.Algebra.EuclideanDomain.Int
import TauCeti.KnotTheory.Khovanov.EnhancedState.Evaluation
import TauCeti.KnotTheory.Khovanov.EnhancedState.Parity
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Planar
import scripts.DocRoles

set_option doc.verso true

/-!
# The enhanced-state Euler sum and nonvanishing of Khovanov homology

This file records invariance, smoothing recurrences, and evaluations for the normalized
enhanced-state Euler sum {name}`TauCeti.OrientedPDCode.enhancedStateEulerSum` (defined in
{module}`TauCeti.KnotTheory.Khovanov.EnhancedState.Basic` as the $`q = 1` specialization of
{name}`TauCeti.OrientedPDCode.enhancedStateSum`), together with the parity-qualified nonvanishing of
Khovanov homology:

$`E(D) = \sum_s (-1)^{|s| + n_-} 2^k(s)`,

where $`|s| = \#\{i \mid s(i) = \mathrm{false}\}` is the number of $`B`-smoothings selected by $`s`,
$`n_-` is the number of negative crossings of $`D`, and $`k(s)` is the number of resolved circles of
$`s`.

Without any planarity hypothesis, $`E(D)` is invariant under crossing changes: flipping the
smoothing bit at $`i` via {name}`TauCeti.bitFlip` preserves $`k(s)` on
{name}`TauCeti.OrientedPDCode.changeCrossing` of $`D` at $`i` while preserving the parity of
$`|s| + n_-` ({forward}`TauCeti.OrientedPDCode.enhancedStateEulerSum_changeCrossing`).

When $`D` is planar with $`c` link components, the quantum-grading parity theorem
{name}`TauCeti.OrientedPDCode.stateQuantumShift_add_stateLoopCount_mod_two` shows two things:

* $`E(D)` depends only on the underlying unoriented planar diagram, so reorienting any subset of
  components leaves $`E(D)` unchanged
  ({forward}`TauCeti.OrientedPDCode.enhancedStateEulerSum_congr_toPDCode`);
* resolving any crossing $`c_0` into planar oriented diagrams $`D_A` and $`D_B` (with any choice of
  component orientations on the two smoothings) satisfies the normalized parity recurrence
  $`E(D) = -(-1)^c \cdot ((-1)^c_A \cdot E(D_A) + (-1)^c_B \cdot E(D_B))`
  ({forward}`TauCeti.OrientedPDCode.enhancedStateEulerSum_eq_of_toPDCode_resolveCrossing`).

Over every Noetherian commutative ring $`R` satisfying rank-nullity—and in particular over
$`\mathbb{Z}` and $`\mathbb{Q}`—the graded Euler characteristic $`\chi_q \operatorname{Kh}(D; R)`
has a nonzero coefficient in some quantum degree $`j \equiv c(\operatorname{mod}(2))`
({name}`TauCeti.OrientedPDCode.exists_coeff_khovanovEulerChar_ne_zero` in
{module}`TauCeti.KnotTheory.Khovanov.EulerCharacteristic`), so $`\operatorname{Kh}^{i,j}(D; R)` is
nonzero in at least one parity-compatible bidegree $`(i, j)` with $`i \in [-n_-, n_+]` and
$`j \equiv c(\operatorname{mod}(2))` for every planar link diagram, including the empty diagram.

## Main results

* {forward}`TauCeti.OrientedPDCode.enhancedStateEulerSum_changeCrossing`: crossing-change invariance
  of $`E(D)`.
* {forward}`TauCeti.OrientedPDCode.enhancedStateEulerSum_congr_toPDCode`: reorientation invariance
  of $`E(D)` for planar diagrams.
* {forward}`TauCeti.OrientedPDCode.enhancedStateEulerSum_eq_of_toPDCode_resolveCrossing` and
  {forward}`TauCeti.OrientedPDCode.enhancedStateEulerSum_eq_resolveCrossingOriented`: the normalized
  parity recurrence across arbitrary oriented smoothings of a crossing.
* {forward}`TauCeti.OrientedPDCode.eval₂_neg_one_jonesPolynomial`: for a nonempty planar code,
  evaluating the Jones polynomial at $`t^{1/2} = -1` gives $`2^{c - 1}`.
* {forward}`TauCeti.OrientedPDCode.exists_finrank_khovanovHomology_pos` and
  {forward}`TauCeti.OrientedPDCode.exists_not_isZero_khovanovHomology` (with explicit
  specializations to $`\mathbb{Z}` and $`\mathbb{Q}`): Khovanov homology is nonzero in some
  parity-compatible bidegree $`(i, j)` with $`i \in [-n_-, n_+]` and
  $`j \equiv c(\operatorname{mod}(2))` for every planar oriented link diagram, including the empty
  diagram.

## References

* M. Khovanov, _A categorification of the Jones polynomial_, Duke Math. J. 101 (2000), 359–426.
* D. Bar-Natan, _On Khovanov's categorification of the Jones polynomial_, Algebr. Geom. Topol. 2
  (2002), 337–370.
* W. B. R. Lickorish, _An Introduction to Knot Theory_, Springer GTM 175 (1997), Chapter 3.
* V. F. R. Jones, _A polynomial invariant for knots via von Neumann algebras_, Bull. Amer. Math.
  Soc. 12 (1985), 103–111, Theorems 14–15 (p. 107).
-/

public section

open CategoryTheory CategoryTheory.Limits Finset LaurentPolynomial

namespace TauCeti.OrientedPDCode

universe u

variable {n : ℕ}

/-! ### Crossing-change invariance -/

/-- *Crossing-change invariance of $`E(D)`.* Switching crossing {lean}`i` between over and under
leaves $`E(D)` unchanged, without any planarity assumption. -/
@[simp] theorem enhancedStateEulerSum_changeCrossing (D : OrientedPDCode n) (i : Fin n) :
    (D.changeCrossing i).enhancedStateEulerSum = D.enhancedStateEulerSum := by
  rw [enhancedStateEulerSum_def, enhancedStateEulerSum_def,
    ← Equiv.sum_comp (bitFlip i)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmod := D.card_false_bitFlip_add_negativeCrossingCount_changeCrossing_mod_two i s
  rw [neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two, toPDCode_changeCrossing,
    D.toPDCode.stateLoopCount_changeCrossing_bitFlip i s]

/-! ### Planar parity, reorientation invariance, and the normalized recurrence -/

/-- *Reorientation invariance of $`E(D)` for planar diagrams.* Two oriented PD-codes sharing the
same underlying planar PD-code have the same enhanced-state Euler sum. -/
theorem enhancedStateEulerSum_congr_toPDCode {D₁ D₂ : OrientedPDCode n}
    (hD₁ : D₁.toPDCode.IsPlanar) (h : D₁.toPDCode = D₂.toPDCode) :
    D₁.enhancedStateEulerSum = D₂.enhancedStateEulerSum := by
  have hmod := negativeCrossingCount_mod_two_congr_toPDCode hD₁ h
  rw [enhancedStateEulerSum_def, enhancedStateEulerSum_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [h]
  congr 1
  exact neg_one_pow_congr (by simp only [Nat.even_iff]; omega)

/-- At a single smoothing branch {lean}`t : Bool` of crossing {lean}`c` of a planar diagram
{lean}`D`, the signed state sum over states sending $`c \mapsto t` equals
{lean}`-(-1) ^ D.componentCount * (-1) ^ E.componentCount * E.enhancedStateEulerSum` for *any*
orientation {lean}`E` of {lean}`D.toPDCode.resolveCrossing c t`. -/
private theorem sum_insertNth_eq_of_toPDCode_resolveCrossing
    (D : OrientedPDCode (n + 1)) (hD : D.toPDCode.IsPlanar) (c : Fin (n + 1)) (t : Bool)
    {E : OrientedPDCode n} (hE : E.toPDCode = D.toPDCode.resolveCrossing c t) :
    (∑ s : Fin n → Bool,
        (-1 : ℤ) ^ (#{j | Fin.insertNthEquiv (fun _ ↦ Bool) c (t, s) j = false} +
            D.negativeCrossingCount) *
          2 ^ D.toPDCode.stateLoopCount (Fin.insertNthEquiv (fun _ ↦ Bool) c (t, s))) =
      -(-1 : ℤ) ^ D.componentCount * ((-1 : ℤ) ^ E.componentCount * E.enhancedStateEulerSum) := by
  have hE_planar : E.toPDCode.IsPlanar := by
    rw [hE]
    exact PDCode.IsPlanar.resolveCrossing D.toPDCode c t hD
  rw [E.enhancedStateEulerSum_def, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpD := D.stateQuantumShift_add_stateLoopCount_mod_two hD
    (Fin.insertNthEquiv (fun _ ↦ Bool) c (t, s))
  have hpE := E.stateQuantumShift_add_stateLoopCount_mod_two hE_planar s
  have hcD := D.positiveCrossingCount_add_negativeCrossingCount
  have hcE := E.positiveCrossingCount_add_negativeCrossingCount
  have hloop : D.toPDCode.stateLoopCount (Fin.insertNthEquiv (fun _ ↦ Bool) c (t, s)) =
      E.toPDCode.stateLoopCount s := by
    rw [Fin.insertNthEquiv_apply, hE, D.toPDCode.stateLoopCount_insertNth c t s]
  rw [stateQuantumShift_def] at hpD hpE
  have hsign : (-1 : ℤ) ^ (#{j | Fin.insertNthEquiv (fun _ ↦ Bool) c (t, s) j = false} +
        D.negativeCrossingCount) =
      (-1 : ℤ) ^ (1 + D.toPDCode.componentCount + E.toPDCode.componentCount +
        (#{j | s j = false} + E.negativeCrossingCount)) :=
    neg_one_pow_congr (by simp only [Nat.even_iff]; omega)
  rw [hsign, hloop, pow_add, pow_add, pow_add, pow_one]
  ring

/-- *Normalized parity recurrence for $`E(D)` across arbitrary oriented smoothings.* For any planar
oriented diagram {lean}`D` with $`n + 1` crossings, any crossing {lean}`c`, and any oriented
diagrams {lean}`D_A` and {lean}`D_B` whose underlying unoriented codes are the $`A`- and
$`B`-resolutions of {lean}`c` (regardless of how their components are reoriented),
$`E(D) = -(-1)^{\operatorname{componentCount}(D)} \cdot ((-1)^{\operatorname{componentCount}(D_A)} \cdot E(D_A) +`
$`(-1)^{\operatorname{componentCount}(D_B)} \cdot E(D_B))`. -/
theorem enhancedStateEulerSum_eq_of_toPDCode_resolveCrossing
    (D : OrientedPDCode (n + 1)) (hD : D.toPDCode.IsPlanar) (c : Fin (n + 1))
    {D_A D_B : OrientedPDCode n}
    (hA : D_A.toPDCode = D.toPDCode.resolveCrossing c true)
    (hB : D_B.toPDCode = D.toPDCode.resolveCrossing c false) :
    D.enhancedStateEulerSum =
      -(-1 : ℤ) ^ D.componentCount *
        ((-1 : ℤ) ^ D_A.componentCount * D_A.enhancedStateEulerSum +
          (-1 : ℤ) ^ D_B.componentCount * D_B.enhancedStateEulerSum) := by
  rw [D.enhancedStateEulerSum_def, ← (Fin.insertNthEquiv (fun _ ↦ Bool) c).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool,
    D.sum_insertNth_eq_of_toPDCode_resolveCrossing hD c true hA,
    D.sum_insertNth_eq_of_toPDCode_resolveCrossing hD c false hB, mul_add]

/-- Specialization of
{name}`TauCeti.OrientedPDCode.enhancedStateEulerSum_eq_of_toPDCode_resolveCrossing` to
{name}`TauCeti.OrientedPDCode.resolveCrossingOriented`. -/
theorem enhancedStateEulerSum_eq_resolveCrossingOriented
    (D : OrientedPDCode (n + 1)) (hD : D.toPDCode.IsPlanar) (c : Fin (n + 1))
    (detachedA : Multiset Bool) (hA : detachedA.card = D.toPDCode.detachedCircleCount c true)
    (detachedB : Multiset Bool) (hB : detachedB.card = D.toPDCode.detachedCircleCount c false) :
    D.enhancedStateEulerSum =
      -(-1 : ℤ) ^ D.componentCount *
        ((-1 : ℤ) ^ (D.resolveCrossingOriented c true detachedA hA).componentCount *
            (D.resolveCrossingOriented c true detachedA hA).enhancedStateEulerSum +
          (-1 : ℤ) ^ (D.resolveCrossingOriented c false detachedB hB).componentCount *
            (D.resolveCrossingOriented c false detachedB hB).enhancedStateEulerSum) :=
  D.enhancedStateEulerSum_eq_of_toPDCode_resolveCrossing hD c
    (D.toPDCode_resolveCrossingOriented c true detachedA hA)
    (D.toPDCode_resolveCrossingOriented c false detachedB hB)

/-! ### Jones polynomial evaluation -/

/-- *Evaluating the Jones polynomial of a nonempty planar diagram at $`t^{1/2} = -1` gives
$`2^{c - 1}`* (Jones 1985, Theorems 14–15; Lickorish 1997, Chapter 3). -/
theorem eval₂_neg_one_jonesPolynomial (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
    (hpos : 0 < D.toPDCode.componentCount) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) D.jonesPolynomial = (2 : ℤ) ^ (D.componentCount - 1) := by
  have hsum := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
    (D.enhancedStateSum_eq_mul_eval₂_jonesPolynomial hpos)
  rw [D.eval₂_one_enhancedStateSum_eq_two_pow hD, map_mul, map_add, eval₂_T, eval₂_T,
    LaurentPolynomial.hom_eval₂] at hsum
  have hhom : (eval₂ (RingHom.id ℤ) (1 : ℤˣ)).comp (Int.castRingHom ℤ[T;T⁻¹]) =
      RingHom.id ℤ := Subsingleton.elim _ _
  have hunit : Units.map (eval₂ (RingHom.id ℤ) (1 : ℤˣ) : ℤ[T;T⁻¹] →* ℤ) (-genericUnit ℤ) =
      (-1 : ℤˣ) := by
    ext
    simp
  rw [hhom, hunit] at hsum
  obtain ⟨k, hk⟩ : ∃ k, D.toPDCode.componentCount = k + 1 := ⟨D.toPDCode.componentCount - 1, by
    omega⟩
  rw [hk, pow_succ'] at hsum
  rw [hk, Nat.add_sub_cancel]
  norm_num at hsum
  omega

/-! ### Nonvanishing of Khovanov homology -/

section Homology

variable (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
variable (R : Type u) [CommRing R] [IsNoetherianRing R] [HasRankNullity.{u} R]

/-- *Khovanov homology has positive rank in at least one parity-compatible bidegree $`(i, j)`* with
$`i \in [-n_-, n_+]` and $`j \equiv` {lean}`D.componentCount` $`\pmod{2}`, for every planar oriented
diagram (including the empty diagram) over any Noetherian commutative ring {lean}`R` satisfying
rank-nullity. -/
theorem exists_finrank_khovanovHomology_pos :
    ∃ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
      ∃ j : ℤ, j % 2 = (D.componentCount : ℤ) % 2 ∧
        0 < Module.finrank R (D.khovanovHomology hD R i j) := by
  obtain ⟨j, hj, hne⟩ := D.exists_coeff_khovanovEulerChar_ne_zero hD R
  rw [D.coeff_khovanovEulerChar_eq_sum hD R j] at hne
  obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨i, hi, j, hj, Nat.pos_of_ne_zero fun hz ↦ hi_ne ?_⟩
  simp [hz]

/-- *Nonvanishing of Khovanov homology*: for every planar oriented diagram (including the empty
diagram) over any Noetherian commutative ring {lean}`R` satisfying rank-nullity,
$`\operatorname{Kh}^{i,j}(D; R)` is nonzero in at least one parity-compatible bidegree $`(i, j)`
with $`i \in [-n_-, n_+]` and $`j \equiv` {lean}`D.componentCount` $`\pmod{2}`. -/
theorem exists_not_isZero_khovanovHomology :
    ∃ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
      ∃ j : ℤ, j % 2 = (D.componentCount : ℤ) % 2 ∧
        ¬IsZero (D.khovanovHomology hD R i j) := by
  obtain ⟨i, hi, j, hj, hpos⟩ := D.exists_finrank_khovanovHomology_pos hD R
  exact ⟨i, hi, j, hj, fun hz ↦ hpos.ne' (ModuleCat.finrank_eq_zero_of_isZero hz)⟩

end Homology

section IntAndRat

variable (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)

/-- *Integral Khovanov homology has positive free rank in some parity-compatible bidegree $`(i, j)`*
with $`i \in [-n_-, n_+]` and $`j \equiv` {lean}`D.componentCount` $`\pmod{2}`, for every planar
oriented diagram including the empty diagram. -/
theorem exists_finrank_khovanovHomology_int_pos :
    ∃ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
      ∃ j : ℤ, j % 2 = (D.componentCount : ℤ) % 2 ∧
        0 < Module.finrank ℤ (D.khovanovHomology hD ℤ i j) :=
  D.exists_finrank_khovanovHomology_pos hD ℤ

/-- *Integral Khovanov homology is nonzero* in some parity-compatible bidegree $`(i, j)` with
$`i \in [-n_-, n_+]` and $`j \equiv` {lean}`D.componentCount` $`\pmod{2}`, for every planar oriented
diagram including the empty diagram. -/
theorem exists_not_isZero_khovanovHomology_int :
    ∃ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
      ∃ j : ℤ, j % 2 = (D.componentCount : ℤ) % 2 ∧
        ¬IsZero (D.khovanovHomology hD ℤ i j) :=
  D.exists_not_isZero_khovanovHomology hD ℤ

/-- *Rational Khovanov homology has positive dimension in some parity-compatible bidegree $`(i, j)`*
with $`i \in [-n_-, n_+]` and $`j \equiv` {lean}`D.componentCount` $`\pmod{2}`, for every planar
oriented diagram including the empty diagram. -/
theorem exists_finrank_khovanovHomology_rat_pos :
    ∃ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
      ∃ j : ℤ, j % 2 = (D.componentCount : ℤ) % 2 ∧
        0 < Module.finrank ℚ (D.khovanovHomology hD ℚ i j) :=
  D.exists_finrank_khovanovHomology_pos hD ℚ

/-- *Rational Khovanov homology is nonzero* in some parity-compatible bidegree $`(i, j)` with
$`i \in [-n_-, n_+]` and $`j \equiv` {lean}`D.componentCount` $`\pmod{2}`, for every planar oriented
diagram including the empty diagram. -/
theorem exists_not_isZero_khovanovHomology_rat :
    ∃ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
      ∃ j : ℤ, j % 2 = (D.componentCount : ℤ) % 2 ∧
        ¬IsZero (D.khovanovHomology hD ℚ i j) :=
  D.exists_not_isZero_khovanovHomology hD ℚ

end IntAndRat

end TauCeti.OrientedPDCode
