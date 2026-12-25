/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung
public import TauCeti.LowDimTopology.Plumbing.String

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.DivMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotation types, Hirzebruch–Jung strings and local Chern cycles

A cyclic quotient surface singularity $`\mathbb{C}^2 / \langle(\zeta_q, \zeta_q^r)\rangle`, with
$`\zeta_q = \exp(2\pi i/q)` and {forward (full := TauCeti.RotationType.r)}`r` prime to
{forward (full := TauCeti.RotationType.q)}`q`, has *type* $`(q; 1, r)`. These are the singularities
of a Hilbert modular surface at its elliptic points. The minimal resolution of a singularity of type
$`(q; 1, r)` replaces it by a string of smooth rational curves $`C_1, \ldots, C_l` with
$`C_i^2 = -b_i`, where $`q / r = [[b_1, \ldots, b_l]]` is the Hirzebruch–Jung continued fraction.
The canonical class of the resolution differs from the pullback of the canonical class of the
singular surface by the *local Chern cycle* $`Z = \sum_i (x_i + y_i - 1) C_i`, where the points
$`P_i = (x_i, y_i)` are given by $`P_0 = (1, 0)`, $`P_1 = (r / q, 1 / q)`,
$`P_{i+1} = b_i P_i - P_{i-1}`. Its self-intersection $`c(q; 1, r) = Z \cdot Z` and the length
$`\ell(q; 1, r)` are the local contributions of an elliptic point of type $`(q; 1, r)` to
Hirzebruch's formulas for $`c_1^2` and $`c_2` of a Hilbert modular surface.

This file constructs these data from the arithmetic of the type alone. The key facts are that
$`P_{\mathcal{l}+1} = (0, 1)`, so that the coefficients of $`Z` vanish one step beyond both ends of
the string, and the adjunction equations $`Z \cdot C_j = b_j - 2`, which characterize $`Z` because
the string is negative definite. Swapping the two tangent directions replaces
{forward (full := TauCeti.RotationType.r)}`r` by its inverse modulo
{forward (full := TauCeti.RotationType.q)}`q`, reverses the string, and leaves $`c` and
$`\mathcal{l}` unchanged.

## Main definitions

* {forward}`TauCeti.RotationType`: a type $`(q; 1, r)` with $`q \ge 2`, $`r < q` and
  {forward (full := TauCeti.RotationType.r)}`r` prime to
  {forward (full := TauCeti.RotationType.q)}`q`.
* {forward}`TauCeti.RotationType.hjString`, {forward}`TauCeti.RotationType.resolutionLength`: the
  digits $`[b_1, \ldots, b_l]` of $`q / r` and their number $`\ell(q; 1, r)`.
* {forward}`TauCeti.RotationType.chernPoint`: the points $`P_i`.
* {forward}`TauCeti.RotationType.chernCoefficients`: the coefficients $`x_i + y_i - 1` of $`Z` on
  the curves of the string
  {forward_lean (ns := TauCeti)}`TauCeti.stringPlumbing (t : TauCeti.RotationType).hjString`.
* {forward}`TauCeti.RotationType.localChernSelfIntersection`: $`c(q; 1, r) = Z \cdot Z`.
* {forward}`TauCeti.RotationType.IsSwap`: $`(q; 1, r)` and $`(q; 1, r')` with
  $`r r' \equiv 1 \bmod q`, the same singularity with its tangent factors swapped.

## Main results

* {forward}`TauCeti.RotationType.isNegativeDefinite_stringPlumbing`: the resolution string is
  negative definite.
* {forward}`TauCeti.RotationType.chernPoint_length_add_one`: $`P_{\mathcal{l}+1} = (0, 1)`.
* {forward}`TauCeti.RotationType.intersectionMatrix_mulVec_chernCoefficients`: the adjunction
  equations $`Z \cdot C_j = b_j - 2`.
* {forward}`TauCeti.RotationType.intersectionMatrix_mulVec_eq_iff_eq_chernCoefficients`: they
  determine $`Z`.
* {forward}`TauCeti.RotationType.localChernSelfIntersection_eq_sum`:
  $`Z \cdot Z = \sum_j z_j (b_j - 2)`.
* {forward}`TauCeti.RotationType.IsSwap.hjString_eq`,
  {forward}`TauCeti.RotationType.IsSwap.resolutionLength_eq`,
  {forward}`TauCeti.RotationType.IsSwap.localChernSelfIntersection_eq`: a swap reverses the string
  and preserves $`\mathcal{l}` and $`c`.
* {forward}`TauCeti.RotationType.resolutionLength_of_r_eq_q_sub_one`,
  {forward}`TauCeti.RotationType.localChernSelfIntersection_of_r_eq_q_sub_one`:
  $`\ell(q; 1, q - 1) = q - 1` and $`c(q; 1, q - 1) = 0`, the $`A_{q-1}` singularity.
* {forward}`TauCeti.RotationType.hjString_of_r_eq_one`,
  {forward}`TauCeti.RotationType.localChernSelfIntersection_of_r_eq_one`: the string of $`(q; 1, 1)`
  is $`[q]`, so $`\mathcal{l} = 1`, and $`c(q; 1, 1) = -(q - 2)^2 / q`.
* {forward}`TauCeti.RotationType.localChernSelfIntersection_of_q_eq_five_of_r_eq_two`,
  {forward}`TauCeti.RotationType.localChernSelfIntersection_of_q_eq_five_of_r_eq_three`,
  {forward}`TauCeti.RotationType.localChernSelfIntersection_of_q_eq_twelve_of_r_eq_five`,
  {forward}`TauCeti.RotationType.localChernSelfIntersection_of_q_eq_twelve_of_r_eq_seven`: the
  values $`c(5; 1, 2) = c(5; 1, 3) = -2/5`, $`c(12; 1, 5) = -1` and $`c(12; 1, 7) = -4/3`.

## References

* E. Assaf, A. Babei, B. Breen, E. Costa, J. Duque-Rosero, A. Horawa, J. Kieffer, A. Kulkarni,
  G. Molnar, S. Schiavone, J. Voight, *A database of basic numerical invariants of Hilbert
  modular surfaces*, Contemp. Math. 796 (2024), §4.4, equation (4.4.1).
* G. van der Geer, _Hilbert Modular Surfaces_, Springer (1988), Chapter II, §6.
* F. Hirzebruch, _Hilbert modular surfaces_, L'Enseignement Mathématique 19 (1973), §3.
* W. Fulton, _Introduction to Toric Varieties_, Princeton Univ. Press (1993), §2.6.
-/

open scoped Matrix

public section

namespace TauCeti

open HirzebruchJung

/-- A *rotation type* $`(q; 1, r)`: the type of the cyclic quotient singularity
$`\mathbb{C}^2 / \langle(\zeta_q, \zeta_q^r)\rangle`, with $`q \ge 2` and $`0 < r < q` prime to
{forward (full := TauCeti.RotationType.q)}`q`. A generator of the cyclic group acts on the two
tangent directions by $`\zeta_q` and $`\zeta_q^r`; the order of the two directions is part of the
data. -/
@[ext]
structure RotationType where
  /-- The order of the cyclic group. -/
  q : ℕ
  /-- The exponent of the rotation factor on the second tangent direction. -/
  r : ℕ
  /-- The group is nontrivial. -/
  two_le_q : 2 ≤ q
  /-- The exponent is reduced modulo {name (full := TauCeti.RotationType.q)}`q`. -/
  r_lt_q : r < q
  /-- The rotation factor $`\zeta_q^r` is again a primitive
  {name (full := TauCeti.RotationType.q)}`q`-th root of unity. -/
  coprime : r.Coprime q

namespace RotationType

variable (t : RotationType)

theorem r_pos : 0 < t.r := by
  rcases Nat.eq_zero_or_pos t.r with h | h
  · have hc := t.coprime
    rw [h, Nat.coprime_zero_left] at hc
    have := t.two_le_q
    omega
  · exact h

/-- The order {name}`q` of the cyclic group is positive. -/
theorem q_pos : 0 < t.q :=
  lt_of_lt_of_le two_pos t.two_le_q

/-- The order {name}`q` is nonzero, so {lean}`ZMod t.q` is finite and {lean}`(t.q : ℚ) ≠ 0`. -/
instance : NeZero t.q :=
  ⟨t.q_pos.ne'⟩

/-! ### The Hirzebruch–Jung string -/

/-- The *Hirzebruch–Jung string* $`[b_1, \ldots, b_l]` of the type $`(q; 1, r)`: the minus continued
fraction digits of $`q / r`. The minimal resolution has a curve of self-intersection $`-b_i` for
each digit. -/
def hjString : List ℕ := hjExpansion t.q t.r

theorem hjString_def : t.hjString = hjExpansion t.q t.r := (rfl)

/-- The *resolution length* $`\ell(q; 1, r)`: the number of curves in the minimal resolution. -/
def resolutionLength : ℕ := hjLength t.q t.r

@[simp]
theorem resolutionLength_eq_length : t.resolutionLength = t.hjString.length :=
  hjLength_eq_length _ _

theorem two_le_of_mem_hjString {b : ℕ} (hb : b ∈ t.hjString) : 2 ≤ b :=
  two_le_of_mem_hjExpansion hb

theorem hjString_ne_nil : t.hjString ≠ [] :=
  hjExpansion_ne_nil t.r_pos t.r_lt_q

theorem resolutionLength_pos : 0 < t.resolutionLength :=
  hjLength_pos t.r_pos t.r_lt_q

/-- The resolution string of a rotation type is negative definite, as it must be for an
exceptional configuration. -/
theorem isNegativeDefinite_stringPlumbing : (stringPlumbing t.hjString).IsNegativeDefinite :=
  TauCeti.isNegativeDefinite_stringPlumbing fun _ => t.two_le_of_mem_hjString

/-! ### The points $`P_i` -/

/-- The points $`P_0 = (1, 0)`, $`P_1 = (r / q, 1 / q)`, $`P_{i+1} = b_i P_i - P_{i-1}` of the type
$`(q; 1, r)`, meaningful for $`0 \le i \le \mathcal{l} + 1` (past $`\mathcal{l} + 1` the sequence is
totalized). They are the lattice points of $`\mathbb{Z}^2 + \mathbb{Z} (r / q, 1 / q)` spanning the
rays of the toric resolution of the positive quadrant; the coordinates of $`P_{i+1}` give the
coefficient of the $`i`-th curve in the local Chern cycle. -/
def chernPoint : ℕ → ℚ × ℚ :=
  hjSeq t.hjString (1, 0) ((t.r : ℚ) / t.q, 1 / (t.q : ℚ))

theorem chernPoint_def :
    t.chernPoint = hjSeq t.hjString (1, 0) ((t.r : ℚ) / t.q, 1 / (t.q : ℚ)) := (rfl)

@[simp]
theorem chernPoint_zero : t.chernPoint 0 = (1, 0) :=
  hjSeq_zero _ _ _

@[simp]
theorem chernPoint_one : t.chernPoint 1 = ((t.r : ℚ) / t.q, 1 / (t.q : ℚ)) :=
  hjSeq_one _ _ _

theorem chernPoint_add_two {i : ℕ} (h : i < t.hjString.length) :
    t.chernPoint (i + 2) = t.hjString[i] • t.chernPoint (i + 1) - t.chernPoint i :=
  hjSeq_add_two h _ _

/-- The points have denominator {name}`q`: $`q P_i` is the integral solution $`(X_i, Y_i)` of the
recurrence with $`(X_0, Y_0) = (q, 0)` and $`(X_1, Y_1) = (r, 1)`. -/
theorem chernPoint_eq (i : ℕ) :
    t.chernPoint i = (((hjSeq t.hjString (t.q : ℤ) t.r i : ℤ) : ℚ) / t.q,
      ((hjSeq t.hjString (0 : ℤ) 1 i : ℤ) : ℚ) / t.q) := by
  have hq : (t.q : ℚ) ≠ 0 := NeZero.ne _
  -- Dividing by `q` is additive, so it commutes with the recurrence.
  let f : ℤ →+ ℚ := (AddMonoidHom.mulLeft ((t.q : ℚ)⁻¹)).comp (Int.castAddHom ℚ)
  have hf (n : ℤ) : f n = n / t.q := by simp [f, div_eq_inv_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [← hf, map_hjSeq]
  · refine (map_hjSeq (AddMonoidHom.fst ℚ ℚ) t.hjString _ _ i).trans ?_
    simp [f, hq, div_eq_inv_mul]
  · refine (map_hjSeq (AddMonoidHom.snd ℚ ℚ) t.hjString _ _ i).trans ?_
    simp [f, div_eq_inv_mul]

/-- *The last point.* One step after the end of the string the points reach
$`P_{\mathcal{l}+1} = (0, 1)`. -/
@[simp]
theorem chernPoint_length_add_one : t.chernPoint (t.hjString.length + 1) = (0, 1) := by
  -- The remainders of the Hirzebruch–Jung algorithm end at `gcd(q, r) = 1` and then `0`, and the
  -- determinant of two solutions of the recurrence is constant.
  have hq : (t.q : ℚ) ≠ 0 := NeZero.ne _
  have hX₁ := hjSeq_hjExpansion_length_add_one t.r_lt_q
  have hX₀ := hjSeq_hjExpansion_length t.r_lt_q
  have hdet := hjSeq_mul_sub_mul (le_refl (hjExpansion t.q t.r).length) (t.q : ℤ) t.r 0 1
  rw [hX₀, hX₁, Nat.Coprime.gcd_eq_one t.coprime.symm, Nat.cast_one] at hdet
  rw [chernPoint_eq, hjString_def, hX₁]
  have hY : hjSeq (hjExpansion t.q t.r) (0 : ℤ) 1 ((hjExpansion t.q t.r).length + 1) = t.q := by
    linear_combination hdet
  rw [hY]
  simp [hq]

/-! ### The local Chern cycle -/

/-- The coefficients $`z_i = x_i + y_i - 1` of the *local Chern cycle* $`Z = \sum_i z_i C_i` on the
curves of the resolution string, indexed from $`0`, so that the coefficient of the sphere $`i` is
read from the point $`P_{i+1}`. -/
def chernCoefficients : Fin t.hjString.length → ℚ := fun i =>
  (t.chernPoint (i + 1)).1 + (t.chernPoint (i + 1)).2 - 1

theorem chernCoefficients_apply (i : Fin t.hjString.length) :
    t.chernCoefficients i = (t.chernPoint (i + 1)).1 + (t.chernPoint (i + 1)).2 - 1 := (rfl)

/-- *The adjunction equations* $`Z \cdot C_j = b_j - 2 = -2 - C_j^2`. -/
theorem intersectionMatrix_mulVec_chernCoefficients :
    (stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
        t.chernCoefficients = fun j => ((t.hjString[j] : ℕ) : ℚ) - 2 := by
  set f : ℕ → ℚ := fun k => (t.chernPoint k).1 + (t.chernPoint k).2 - 1 with hf
  have h₀ : f 0 = 0 := by simp [hf]
  have hℓ : f (t.hjString.length + 1) = 0 := by simp [hf]
  ext j
  have hz : t.chernCoefficients = fun i : Fin t.hjString.length => f ((i : ℕ) + 1) := (rfl)
  rw [hz, stringPlumbing_mulVec_apply _ h₀ hℓ]
  have hrec := t.chernPoint_add_two j.isLt
  simp only [hf, hrec, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Fin.getElem_fin]
  simp only [nsmul_eq_mul]
  ring

/-- *The adjunction equations determine the local Chern cycle*: a rational cycle {lean}`z` on the
string satisfies $`z \cdot C_j = b_j - 2` for every $`j` exactly when it is $`Z`, since the string
is negative definite. -/
theorem intersectionMatrix_mulVec_eq_iff_eq_chernCoefficients (z : Fin t.hjString.length → ℚ) :
    (stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z =
        (fun j => ((t.hjString[j] : ℕ) : ℚ) - 2) ↔ z = t.chernCoefficients := by
  refine ⟨fun h => ?_, fun h => h ▸ t.intersectionMatrix_mulVec_chernCoefficients⟩
  exact t.isNegativeDefinite_stringPlumbing.mulVec_map_intCast_injective
    (h.trans t.intersectionMatrix_mulVec_chernCoefficients.symm)

/-- The *local Chern self-intersection* $`c(q; 1, r) = Z \cdot Z` of the type. -/
def localChernSelfIntersection : ℚ :=
  t.chernCoefficients ⬝ᵥ
    ((stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ t.chernCoefficients)

theorem localChernSelfIntersection_def :
    t.localChernSelfIntersection = t.chernCoefficients ⬝ᵥ
      ((stringPlumbing t.hjString).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
        t.chernCoefficients) := (rfl)

/-- By adjunction, $`Z \cdot Z = \sum_j z_j (b_j - 2)`. -/
theorem localChernSelfIntersection_eq_sum :
    t.localChernSelfIntersection =
      ∑ j, t.chernCoefficients j * (((t.hjString[j] : ℕ) : ℚ) - 2) := by
  rw [localChernSelfIntersection_def, intersectionMatrix_mulVec_chernCoefficients, dotProduct]

/-- $`Z \cdot Z` as a sum over $`j < \mathcal{l}` of the points and digits, the form in which it is
computed. -/
theorem localChernSelfIntersection_eq_sum_range :
    t.localChernSelfIntersection = ∑ j ∈ Finset.range t.hjString.length,
      ((t.chernPoint (j + 1)).1 + (t.chernPoint (j + 1)).2 - 1) *
        ((t.hjString.getD j 0 : ℚ) - 2) := by
  rw [localChernSelfIntersection_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chernCoefficients_apply, List.getD_eq_getElem _ _ j.isLt, Fin.getElem_fin]

/-! ### Swapping the tangent directions -/

/-- {lean}`t'` is the *swap* of {lean}`t`: the same singularity with its tangent factors
interchanged, $`(q; 1, r')` with $`r r' \equiv 1 \bmod q`. -/
def IsSwap (t t' : RotationType) : Prop :=
  t'.q = t.q ∧ t.r * t'.r ≡ 1 [MOD t.q]

variable {t}

theorem isSwap_iff {t' : RotationType} : t.IsSwap t' ↔ t'.q = t.q ∧ t.r * t'.r ≡ 1 [MOD t.q] :=
  Iff.rfl

theorem IsSwap.q_eq {t' : RotationType} (h : t.IsSwap t') : t'.q = t.q :=
  (isSwap_iff.mp h).1

theorem IsSwap.mul_modEq {t' : RotationType} (h : t.IsSwap t') : t.r * t'.r ≡ 1 [MOD t.q] :=
  (isSwap_iff.mp h).2

theorem IsSwap.symm {t' : RotationType} (h : t.IsSwap t') : t'.IsSwap t :=
  isSwap_iff.mpr ⟨h.q_eq.symm, by rw [h.q_eq, mul_comm]; exact h.mul_modEq⟩

variable (t) in
/-- Every rotation type has a swap, with $`r'` the inverse of {name}`r` modulo {name}`q`. -/
theorem exists_isSwap : ∃ t' : RotationType, t.IsSwap t' := by
  set u : (ZMod t.q)ˣ := (ZMod.unitOfCoprime t.r t.coprime)⁻¹
  refine ⟨⟨t.q, (u : ZMod t.q).val, t.two_le_q, ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩,
    isSwap_iff.mpr ⟨rfl, ?_⟩⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [u]

/-- A swap reverses the Hirzebruch–Jung string. -/
theorem IsSwap.hjString_eq {t' : RotationType} (h : t.IsSwap t') :
    t'.hjString = t.hjString.reverse := by
  have hr' : t'.r < t.q := h.q_eq ▸ t'.r_lt_q
  rw [hjString_def, hjString_def, h.q_eq]
  exact hjExpansion_reverse t.r_lt_q hr' h.mul_modEq

/-- A swap preserves the resolution length. -/
theorem IsSwap.resolutionLength_eq {t' : RotationType} (h : t.IsSwap t') :
    t'.resolutionLength = t.resolutionLength := by
  simp [h.hjString_eq]

/-- On a string and on its reverse, the sums $`\sum_j z_j (b_j - 2)` of the solutions of the
adjunction equations agree: the solution on the reverse is the reversed solution. -/
private theorem sum_mul_sub_two_eq_of_eq_reverse {L L' : List ℕ} (hLL : L' = L.reverse)
    (hL : ∀ b ∈ L, 2 ≤ b) {z : Fin L.length → ℚ} {z' : Fin L'.length → ℚ}
    (hz : (stringPlumbing L).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z =
      fun j => ((L[j] : ℕ) : ℚ) - 2)
    (hz' : (stringPlumbing L').intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ z' =
      fun j => ((L'[j] : ℕ) : ℚ) - 2) :
    ∑ j, z' j * (((L'[j] : ℕ) : ℚ) - 2) = ∑ j, z j * (((L[j] : ℕ) : ℚ) - 2) := by
  subst hLL
  rw [eq_comp_stringReverseEquiv_of_mulVec_eq hL hz (hz'.trans (funext fun j => by
    simp only [Function.comp_apply, getElem_reverse_stringReverseEquiv]))]
  exact Fintype.sum_equiv (stringReverseEquiv L) _ _ fun j => by
    simp only [Function.comp_apply, getElem_reverse_stringReverseEquiv]

/-- *A swap preserves the local Chern self-intersection*: $`c(q; 1, r') = c(q; 1, r)` for
$`r r' \equiv 1 \bmod q`. -/
theorem IsSwap.localChernSelfIntersection_eq {t' : RotationType} (h : t.IsSwap t') :
    t'.localChernSelfIntersection = t.localChernSelfIntersection := by
  rw [localChernSelfIntersection_eq_sum, localChernSelfIntersection_eq_sum]
  exact sum_mul_sub_two_eq_of_eq_reverse h.hjString_eq (fun _ => t.two_le_of_mem_hjString)
    t.intersectionMatrix_mulVec_chernCoefficients t'.intersectionMatrix_mulVec_chernCoefficients

/-! ### The families $`(q; 1, q - 1)` and $`(q; 1, 1)` -/

/-- The type $`(q; 1, q - 1)` is the $`A_{q-1}` singularity: its string is $`q - 1` digits $`2`. -/
theorem hjString_of_r_eq_q_sub_one (h : t.r = t.q - 1) :
    t.hjString = List.replicate (t.q - 1) 2 := by
  rw [hjString_def, h, hjExpansion_self_sub_one]

/-- The resolution of $`(q; 1, q - 1)` has $`q - 1` curves. -/
theorem resolutionLength_of_r_eq_q_sub_one (h : t.r = t.q - 1) :
    t.resolutionLength = t.q - 1 := by
  simp [hjString_of_r_eq_q_sub_one h]

/-- The local Chern cycle of an $`A_{q-1}` singularity vanishes: it is a canonical singularity. -/
theorem chernCoefficients_of_r_eq_q_sub_one (h : t.r = t.q - 1) : t.chernCoefficients = 0 := by
  refine ((t.intersectionMatrix_mulVec_eq_iff_eq_chernCoefficients 0).mp ?_).symm
  funext j
  have hj : t.hjString[(j : ℕ)] = 2 := List.eq_of_mem_replicate (by
    rw [← hjString_of_r_eq_q_sub_one h]
    exact List.getElem_mem _)
  simp [hj]

/-- $`c(q; 1, q - 1) = 0`: the local Chern cycle of the $`A_{q-1}` singularity vanishes. -/
theorem localChernSelfIntersection_of_r_eq_q_sub_one (h : t.r = t.q - 1) :
    t.localChernSelfIntersection = 0 := by
  simp [localChernSelfIntersection_def, chernCoefficients_of_r_eq_q_sub_one h]

/-- The type $`(q; 1, 1)` is resolved by a single curve of self-intersection $`-q`. -/
theorem hjString_of_r_eq_one (h : t.r = 1) : t.hjString = [t.q] := by
  rw [hjString_def, h, hjExpansion_one_right t.two_le_q]

/-- $`c(q; 1, 1) = -(q - 2)^2 / q`: the single coefficient is $`2 / q - 1`. -/
theorem localChernSelfIntersection_of_r_eq_one (h : t.r = 1) :
    t.localChernSelfIntersection = -((t.q : ℚ) - 2) ^ 2 / t.q := by
  have hq : (t.q : ℚ) ≠ 0 := NeZero.ne _
  rw [localChernSelfIntersection_eq_sum_range, hjString_of_r_eq_one h]
  simp only [List.length_singleton, Finset.sum_range_one, zero_add, chernPoint_one, h,
    Nat.cast_one, List.getD_cons_zero]
  field_simp
  ring

/-! ### The sporadic types of order five and twelve -/

/-- $`(5; 1, 2)` is resolved by the string $`[3, 2]`. -/
theorem hjString_of_q_eq_five_of_r_eq_two (hq : t.q = 5) (hr : t.r = 2) :
    t.hjString = [3, 2] := by
  rw [hjString_def, hq, hr]
  norm_num [hjExpansion_of_lt, Nat.ceilDiv_eq_add_pred_div]

/-- $`c(5; 1, 2) = -2/5`. -/
theorem localChernSelfIntersection_of_q_eq_five_of_r_eq_two (hq : t.q = 5) (hr : t.r = 2) :
    t.localChernSelfIntersection = -2 / 5 := by
  rw [localChernSelfIntersection_eq_sum_range, chernPoint_def,
    hjString_of_q_eq_five_of_r_eq_two hq hr, hq, hr]
  norm_num [Finset.sum_range_succ]

/-- $`(5; 1, 3)` is the swap of $`(5; 1, 2)`. -/
private theorem isSwap_of_q_eq_five_of_r_eq_three (hq : t.q = 5) (hr : t.r = 3) :
    (⟨5, 2, by norm_num, by norm_num, by norm_num⟩ : RotationType).IsSwap t :=
  isSwap_iff.mpr ⟨hq, by rw [hr]; decide⟩

/-- $`(5; 1, 3)` is the swap of $`(5; 1, 2)`, so its string is reversed. -/
theorem hjString_of_q_eq_five_of_r_eq_three (hq : t.q = 5) (hr : t.r = 3) :
    t.hjString = [2, 3] := by
  rw [(isSwap_of_q_eq_five_of_r_eq_three hq hr).hjString_eq,
    hjString_of_q_eq_five_of_r_eq_two rfl rfl]
  rfl

/-- $`c(5; 1, 3) = -2/5`, as for its swap $`(5; 1, 2)`. -/
theorem localChernSelfIntersection_of_q_eq_five_of_r_eq_three (hq : t.q = 5) (hr : t.r = 3) :
    t.localChernSelfIntersection = -2 / 5 := by
  rw [(isSwap_of_q_eq_five_of_r_eq_three hq hr).localChernSelfIntersection_eq,
    localChernSelfIntersection_of_q_eq_five_of_r_eq_two rfl rfl]

/-- $`(12; 1, 5)` is resolved by the string $`[3, 2, 3]`. -/
theorem hjString_of_q_eq_twelve_of_r_eq_five (hq : t.q = 12) (hr : t.r = 5) :
    t.hjString = [3, 2, 3] := by
  rw [hjString_def, hq, hr]
  norm_num [hjExpansion_of_lt, Nat.ceilDiv_eq_add_pred_div]

/-- $`c(12; 1, 5) = -1`. -/
theorem localChernSelfIntersection_of_q_eq_twelve_of_r_eq_five (hq : t.q = 12) (hr : t.r = 5) :
    t.localChernSelfIntersection = -1 := by
  rw [localChernSelfIntersection_eq_sum_range, chernPoint_def,
    hjString_of_q_eq_twelve_of_r_eq_five hq hr, hq, hr]
  norm_num [Finset.sum_range_succ]

/-- $`(12; 1, 7)` is resolved by the string $`[2, 4, 2]`. -/
theorem hjString_of_q_eq_twelve_of_r_eq_seven (hq : t.q = 12) (hr : t.r = 7) :
    t.hjString = [2, 4, 2] := by
  rw [hjString_def, hq, hr]
  norm_num [hjExpansion_of_lt, Nat.ceilDiv_eq_add_pred_div]

/-- $`c(12; 1, 7) = -4/3`. -/
theorem localChernSelfIntersection_of_q_eq_twelve_of_r_eq_seven (hq : t.q = 12) (hr : t.r = 7) :
    t.localChernSelfIntersection = -4 / 3 := by
  rw [localChernSelfIntersection_eq_sum_range, chernPoint_def,
    hjString_of_q_eq_twelve_of_r_eq_seven hq hr, hq, hr]
  norm_num [Finset.sum_range_succ]

end RotationType

end TauCeti
