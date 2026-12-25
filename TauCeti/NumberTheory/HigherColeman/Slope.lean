/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.NumberTheory.HigherColeman.Weight
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Dominance
import scripts.DocRoles

set_option doc.verso true

/-!
# Small-slope regions of higher Coleman theory

In higher Coleman theory the slope of a finite-slope eigenclass is the valuation $`\lambda` of its
torus eigencharacter, a vector in the real weight space, and slopes are compared in the order of the
cone of nonnegative combinations of the simple roots ({name}`RootPairing.rootConeLE`); comparable
slopes have the same central component. For a bundle weight $`\kappa` the classicality theorems of
Boxer and Pilloni require the slope to avoid an explicit region attached to each stratum
$`w \in {}^M W` that is _incompatible_ with $`\kappa`, that is, outside the set $`C_{\kappa}^{\pm}`
of {name}`TauCeti.plusCompatibleStrata` and {name}`TauCeti.minusCompatibleStrata`. For the $`+`
supports, with $`2\rho_{nc}` the sum of the unipotent roots of the parabolic:

* the *small-slope region* ({forward}`TauCeti.plusSmallSlopeRegion`) consists of the $`\lambda` with
  $`\lambda \ge A_w = w^{-1} w_0,M (\kappa + \rho) + \rho` false for every incompatible $`w`;
* the *strongly small-slope region* ({forward}`TauCeti.plusStronglySmallSlopeRegion`) consists of
  the $`\lambda` for which, for every incompatible $`w`, at least one of $`\lambda \ge a_w` and
  $`\lambda \ge a_w + w^{-1} 2\rho_{nc}` fails, where $`a_w = w^{-1} w_0,M \kappa`.

For the $`-` supports one uses $`B_w = w^{-1} (\kappa + \rho) - \rho` and $`b_w = w^{-1} \kappa` and
reverses the inequalities ({forward}`TauCeti.minusSmallSlopeRegion`,
{forward}`TauCeti.minusStronglySmallSlopeRegion`). Each region is a finite conjunction of negated
cone inequalities: the negation of $`\lambda \ge A_w` is logical negation, not a strict inequality
in coordinates, and the two lower bounds $`a_w` and $`a_w + w^{-1} 2\rho_{nc}` are kept separate
rather than replaced by a maximum.

The main results are:

* *The strongly small-slope region lies in the small-slope region*
  ({forward}`TauCeti.plusStronglySmallSlopeRegion_subset_plusSmallSlopeRegion`,
  {forward}`TauCeti.minusStronglySmallSlopeRegion_subset_minusSmallSlopeRegion`). This is a
  root-cone comparison: since $`w_0,M \rho = 2\rho_{nc} - \rho`,
  $`A_w - a_w = \rho + w^{-1} w_0,M \rho` and
  $`A_w - (a_w + w^{-1} 2\rho_{nc}) = \rho - w^{-1} \rho`, and $`\rho \pm u \rho` is a sum of
  positive roots for every $`u` in the Weyl group ({name}`TauCeti.rootLE_smul_weylVector`,
  {name}`TauCeti.rootLE_neg_smul_weylVector`). So $`\lambda \ge A_w` forces both $`\lambda \ge a_w`
  and $`\lambda \ge a_w + w^{-1} 2\rho_{nc}`.
* *Serre duality exchanges the two kinds of support up to the sign of the slope*: the $`+` regions
  of the Serre dual weight $`\kappa^\vee` are the negatives of the $`-` regions of $`\kappa`, and
  conversely ({forward}`TauCeti.plusSmallSlopeRegion_serreDualWeight`,
  {forward}`TauCeti.plusStronglySmallSlopeRegion_serreDualWeight` and their $`-` counterparts).
* The $`+` regions are closed downwards and the $`-` regions upwards in cone dominance
  ({forward}`TauCeti.mem_plusSmallSlopeRegion_of_rootConeLE` and its companions).

As for {name}`TauCeti.plusCompatibleStrata`, the regions are stated on the weight space $`M` of an
abstract root datum, with the parabolic encoded by its set $`J` of simple roots and $`w_0,M` given
as an element $`w_0` of the Weyl group; the theorems that need $`w_0` to be the longest element of
$`W_M` assume it explicitly.

## References

* G. Boxer and V. Pilloni, _Higher Coleman theory_, §5.9, Definitions 5.11.2 and 5.11.14.
-/

public section

namespace TauCeti

open RootPairing Pointwise

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)
  [Invertible (2 : R)] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic]
  [P.IsReduced] (J : Set b.support)

/-! ### The regions -/

/-- The *small-slope region* for cohomology with the $`+` supports: the slopes $`\lambda` such that
$`\lambda \ge A_w = w^{-1} w_0,M (\kappa + \rho) + \rho` fails in cone dominance for every stratum
$`w \in {}^M W` incompatible with {lean}`κ`, that is, not in $`C_{\kappa}^+`. Here $`{}^M W` is the
set of minimal representatives $`w` of the cosets $`W_M w` of the Weyl group of the Levi subgroup of
{lean}`J`. -/
def plusSmallSlopeRegion (w₀ : P.weylGroup) (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ plusCompatibleStrata P b J w₀ κ →
      ¬ P.rootConeLE b ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) s}

/-- The *strongly small-slope region* for cohomology with the $`+` supports: the slopes $`\lambda`
such that, for every stratum $`w \in {}^M W` incompatible with {lean}`κ`, at least one of the cone
inequalities $`\lambda \ge a_w` and $`\lambda \ge a_w + w^{-1} 2\rho_{nc}` fails, where
$`a_w = w^{-1} w_0,M \kappa`. -/
def plusStronglySmallSlopeRegion (w₀ : P.weylGroup) (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ plusCompatibleStrata P b J w₀ κ →
      ¬ (P.rootConeLE b ((w⁻¹ * w₀) • κ) s ∧
        P.rootConeLE b ((w⁻¹ * w₀) • κ + w⁻¹ • twoParabolicWeylVector P b J) s)}

/-- The *small-slope region* for cohomology with the $`-` supports: the slopes $`\lambda` such that
$`\lambda \le B_w = w^{-1} (\kappa + \rho) - \rho` fails in cone dominance for every stratum
$`w \in {}^M W` incompatible with {lean}`κ`, that is, not in $`C_{\kappa}^-`. -/
def minusSmallSlopeRegion (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ minusCompatibleStrata P b J κ →
      ¬ P.rootConeLE b s (w⁻¹ • (κ + weylVector P b) - weylVector P b)}

/-- The *strongly small-slope region* for cohomology with the $`-` supports: the slopes $`\lambda`
such that, for every stratum $`w \in {}^M W` incompatible with {lean}`κ`, at least one of the cone
inequalities $`\lambda \le b_w` and $`\lambda \le b_w + w^{-1} 2\rho_{nc}` fails, where
$`b_w = w^{-1} \kappa`. -/
def minusStronglySmallSlopeRegion (κ : M) : Set M :=
  {s | ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
    w ∉ minusCompatibleStrata P b J κ →
      ¬ (P.rootConeLE b s (w⁻¹ • κ) ∧
        P.rootConeLE b s (w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J))}

variable {P b J} {w₀ : P.weylGroup} {κ s t : M}

@[simp]
lemma mem_plusSmallSlopeRegion :
    s ∈ plusSmallSlopeRegion P b J w₀ κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ plusCompatibleStrata P b J w₀ κ →
          ¬ P.rootConeLE b ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) s :=
  Iff.rfl

@[simp]
lemma mem_plusStronglySmallSlopeRegion :
    s ∈ plusStronglySmallSlopeRegion P b J w₀ κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ plusCompatibleStrata P b J w₀ κ →
          ¬ (P.rootConeLE b ((w⁻¹ * w₀) • κ) s ∧
            P.rootConeLE b ((w⁻¹ * w₀) • κ + w⁻¹ • twoParabolicWeylVector P b J) s) :=
  Iff.rfl

@[simp]
lemma mem_minusSmallSlopeRegion :
    s ∈ minusSmallSlopeRegion P b J κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ minusCompatibleStrata P b J κ →
          ¬ P.rootConeLE b s (w⁻¹ • (κ + weylVector P b) - weylVector P b) :=
  Iff.rfl

@[simp]
lemma mem_minusStronglySmallSlopeRegion :
    s ∈ minusStronglySmallSlopeRegion P b J κ ↔
      ∀ w, (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ →
        w ∉ minusCompatibleStrata P b J κ →
          ¬ (P.rootConeLE b s (w⁻¹ • κ) ∧
            P.rootConeLE b s (w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J)) :=
  Iff.rfl

/-! ### Small slopes stay small -/

/-- A slope below a slope of the $`+` small-slope region lies in it. -/
theorem mem_plusSmallSlopeRegion_of_rootConeLE (hs : s ∈ plusSmallSlopeRegion P b J w₀ κ)
    (h : P.rootConeLE b t s) : t ∈ plusSmallSlopeRegion P b J w₀ κ :=
  fun w hw hwC hA ↦ hs w hw hwC (P.rootConeLE_trans b hA h)

/-- A slope below a slope of the $`+` strongly small-slope region lies in it. -/
theorem mem_plusStronglySmallSlopeRegion_of_rootConeLE
    (hs : s ∈ plusStronglySmallSlopeRegion P b J w₀ κ) (h : P.rootConeLE b t s) :
    t ∈ plusStronglySmallSlopeRegion P b J w₀ κ :=
  fun w hw hwC ha ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b ha.1 h, P.rootConeLE_trans b ha.2 h⟩

/-- A slope above a slope of the $`-` small-slope region lies in it. -/
theorem mem_minusSmallSlopeRegion_of_rootConeLE (hs : s ∈ minusSmallSlopeRegion P b J κ)
    (h : P.rootConeLE b s t) : t ∈ minusSmallSlopeRegion P b J κ :=
  fun w hw hwC hB ↦ hs w hw hwC (P.rootConeLE_trans b h hB)

/-- A slope above a slope of the $`-` strongly small-slope region lies in it. -/
theorem mem_minusStronglySmallSlopeRegion_of_rootConeLE
    (hs : s ∈ minusStronglySmallSlopeRegion P b J κ) (h : P.rootConeLE b s t) :
    t ∈ minusStronglySmallSlopeRegion P b J κ :=
  fun w hw hwC hb ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b h hb.1, P.rootConeLE_trans b h hb.2⟩

/-! ### The strongly small-slope regions lie in the small-slope regions -/

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

omit [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced] in
/-- $`a_w \le A_w`, since $`A_w - a_w = \rho + w^{-1} w_0,M \rho`. -/
private lemma rootLE_smul_add_weylVector (w : P.weylGroup) :
    P.rootLE b ((w⁻¹ * w₀) • κ) ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) := by
  convert (P.rootLE_add_left_iff b _ _ ((w⁻¹ * w₀) • (κ + weylVector P b))).mpr
    (rootLE_neg_smul_weylVector P b (w⁻¹ * w₀)) using 1
  rw [smul_add]
  abel

include hw₀ hmax in
/-- $`a_w + w^{-1} 2\rho_{nc} \le A_w`, since
$`A_w - (a_w + w^{-1} 2\rho_{nc}) = \rho - w^{-1} \rho`. -/
private lemma rootLE_smul_add_twoParabolicWeylVector (w : P.weylGroup) :
    P.rootLE b ((w⁻¹ * w₀) • κ + w⁻¹ • twoParabolicWeylVector P b J)
      ((w⁻¹ * w₀) • (κ + weylVector P b) + weylVector P b) := by
  convert (P.rootLE_add_left_iff b _ _ ((w⁻¹ * w₀) • (κ + weylVector P b))).mpr
    (rootLE_smul_weylVector P b w⁻¹) using 1
  rw [smul_add, mul_smul w⁻¹ w₀ (weylVector P b),
    smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax, smul_sub]
  abel

omit [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced] in
/-- $`B_w \le b_w`, since $`b_w - B_w = \rho - w^{-1} \rho`. -/
private lemma rootLE_smul_sub_weylVector (w : P.weylGroup) :
    P.rootLE b (w⁻¹ • (κ + weylVector P b) - weylVector P b) (w⁻¹ • κ) := by
  convert (P.rootLE_add_left_iff b _ _ (w⁻¹ • (κ + weylVector P b))).mpr
    ((P.rootLE_neg_iff b _ _).mpr (rootLE_smul_weylVector P b w⁻¹)) using 1 <;>
  · rw [smul_add]
    abel

include hw₀ hmax in
/-- $`B_w \le b_w + w^{-1} 2\rho_{nc}`, since
$`b_w + w^{-1} 2\rho_{nc} - B_w = \rho + w^{-1} w_0,M \rho`. -/
private lemma rootLE_smul_sub_weylVector_add (w : P.weylGroup) :
    P.rootLE b (w⁻¹ • (κ + weylVector P b) - weylVector P b)
      (w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J) := by
  have h : twoParabolicWeylVector P b J = w₀ • weylVector P b + weylVector P b := by
    rw [smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax, sub_add_cancel]
  convert (P.rootLE_add_left_iff b _ _ (w⁻¹ • (κ + weylVector P b))).mpr
    ((P.rootLE_neg_iff b _ _).mpr (rootLE_neg_smul_weylVector P b (w⁻¹ * w₀))) using 1 <;>
  · simp only [h, mul_smul, smul_add]
    abel

include hw₀ hmax in
/-- *The $`+` strongly small-slope region lies in the $`+` small-slope region*: $`\lambda \ge A_w`
forces both $`\lambda \ge a_w` and $`\lambda \ge a_w + w^{-1} 2\rho_{nc}`. -/
theorem plusStronglySmallSlopeRegion_subset_plusSmallSlopeRegion :
    plusStronglySmallSlopeRegion P b J w₀ κ ⊆ plusSmallSlopeRegion P b J w₀ κ :=
  fun _ hs w hw hwC hA ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b (P.rootConeLE_of_rootLE b (rootLE_smul_add_weylVector w)) hA,
      P.rootConeLE_trans b
        (P.rootConeLE_of_rootLE b (rootLE_smul_add_twoParabolicWeylVector hw₀ hmax w)) hA⟩

include hw₀ hmax in
/-- *The $`-` strongly small-slope region lies in the $`-` small-slope region*: $`\lambda \le B_w`
forces both $`\lambda \le b_w` and $`\lambda \le b_w + w^{-1} 2\rho_{nc}`. The statement does not
involve {lean}`w₀`: the hypotheses only ask that the Levi Weyl group $`W_M` have a longest element.
-/
theorem minusStronglySmallSlopeRegion_subset_minusSmallSlopeRegion :
    minusStronglySmallSlopeRegion P b J κ ⊆ minusSmallSlopeRegion P b J κ :=
  fun _ hs w hw hwC hB ↦ hs w hw hwC
    ⟨P.rootConeLE_trans b hB (P.rootConeLE_of_rootLE b (rootLE_smul_sub_weylVector w)),
      P.rootConeLE_trans b hB
        (P.rootConeLE_of_rootLE b (rootLE_smul_sub_weylVector_add hw₀ hmax w))⟩

/-! ### Serre duality -/

include hw₀ hmax in
/-- *Serre duality on the small-slope regions*: the $`+` small-slope region of $`\kappa^\vee` is the
negative of the $`-` small-slope region of {lean}`κ`, since $`A_w(\kappa^\vee) = -B_w(\kappa)`. -/
theorem plusSmallSlopeRegion_serreDualWeight (κ : M) :
    plusSmallSlopeRegion P b J w₀ (serreDualWeight P b J w₀ κ) =
      -minusSmallSlopeRegion P b J κ := by
  ext s
  simp only [mem_plusSmallSlopeRegion, plusCompatibleStrata_serreDualWeight hw₀ hmax,
    Set.mem_neg, mem_minusSmallSlopeRegion]
  refine forall₃_congr fun w _ _ ↦ not_congr ?_
  rw [serreDualWeight_add_weylVector hw₀ hmax, smul_neg, smul_smul,
    (weylCoxeterSystem P b).mul_mul_cancel_right_of_forall_length_le hw₀ hmax,
    ← P.rootConeLE_neg_iff b _ (-s), neg_neg, neg_sub, neg_add_eq_sub]

include hw₀ hmax in
/-- *Serre duality on the strongly small-slope regions*: the $`+` strongly small-slope region of
$`\kappa^\vee` is the negative of the $`-` strongly small-slope region of {lean}`κ`, since
$`a_w(\kappa^\vee) = -(b_w(\kappa) + w^{-1} 2\rho_{nc})` and
$`a_w(\kappa^\vee) + w^{-1} 2\rho_{nc} = -b_w(\kappa)`. -/
theorem plusStronglySmallSlopeRegion_serreDualWeight (κ : M) :
    plusStronglySmallSlopeRegion P b J w₀ (serreDualWeight P b J w₀ κ) =
      -minusStronglySmallSlopeRegion P b J κ := by
  ext s
  simp only [mem_plusStronglySmallSlopeRegion, plusCompatibleStrata_serreDualWeight hw₀ hmax,
    Set.mem_neg, mem_minusStronglySmallSlopeRegion]
  refine forall₃_congr fun w _ _ ↦ not_congr ?_
  have ha : (w⁻¹ * w₀) • serreDualWeight P b J w₀ κ =
      -(w⁻¹ • κ + w⁻¹ • twoParabolicWeylVector P b J) := by
    rw [serreDualWeight_def, smul_sub, smul_neg, smul_smul,
      (weylCoxeterSystem P b).mul_mul_cancel_right_of_forall_length_le hw₀ hmax, mul_smul,
      smul_twoParabolicWeylVector P b J hw₀]
    abel
  have ha' : (w⁻¹ * w₀) • serreDualWeight P b J w₀ κ + w⁻¹ • twoParabolicWeylVector P b J =
      -(w⁻¹ • κ) := by
    rw [ha]
    abel
  rw [ha', ha, ← P.rootConeLE_neg_iff b (w⁻¹ • κ) (-s),
    ← P.rootConeLE_neg_iff b _ (-s), neg_neg, and_comm]

include hw₀ hmax in
/-- *Serre duality on the small-slope regions*: the $`-` small-slope region of $`\kappa^\vee` is the
negative of the $`+` small-slope region of {lean}`κ`. -/
theorem minusSmallSlopeRegion_serreDualWeight (κ : M) :
    minusSmallSlopeRegion P b J (serreDualWeight P b J w₀ κ) =
      -plusSmallSlopeRegion P b J w₀ κ := by
  have h := plusSmallSlopeRegion_serreDualWeight hw₀ hmax (serreDualWeight P b J w₀ κ)
  rw [serreDualWeight_serreDualWeight_of_forall_length_le hw₀ hmax] at h
  rw [h, neg_neg]

include hw₀ hmax in
/-- *Serre duality on the strongly small-slope regions*: the $`-` strongly small-slope region of
$`\kappa^\vee` is the negative of the $`+` strongly small-slope region of {lean}`κ`. -/
theorem minusStronglySmallSlopeRegion_serreDualWeight (κ : M) :
    minusStronglySmallSlopeRegion P b J (serreDualWeight P b J w₀ κ) =
      -plusStronglySmallSlopeRegion P b J w₀ κ := by
  have h := plusStronglySmallSlopeRegion_serreDualWeight hw₀ hmax (serreDualWeight P b J w₀ κ)
  rw [serreDualWeight_serreDualWeight_of_forall_length_le hw₀ hmax] at h
  rw [h, neg_neg]

end TauCeti
