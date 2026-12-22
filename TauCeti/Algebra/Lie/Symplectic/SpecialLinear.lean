/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Killing
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Algebra.Lie.Symplectic.Killing
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic Lie algebra inside the special linear Lie algebra

Symplectic Lie matrices have trace zero, so the symplectic Lie algebra $`\operatorname{sp}(l, R)` of
$`2n \times 2n` matrices, $`n = \operatorname{card} l`, is a Lie subalgebra of the special linear
Lie algebra $`sl (l \oplus l) R` ({forward}`LieAlgebra.Symplectic.sp_le_sl`). In rank one,
$`\mathfrak{sp}(2, R) = \mathfrak{sl}(2, R)` ({forward}`LieAlgebra.Symplectic.sp_eq_sl`): a
$`2 \times 2` matrix $`[[a, b], [c, d]]` is skew-adjoint for $`J = [[0, -1], [1, 0]]` exactly when
$`a + d = 0`, over every commutative ring.

The two Killing forms are explicit: $`\kappa_{sp}(X, Y) = (2 n + 2) \operatorname{trace}(X Y)`
({name}`LieAlgebra.Symplectic.killingForm_apply`) and
$`\kappa_{sl}(X, Y) = 4 n \operatorname{trace}(X Y)`
({name}`LieAlgebra.SpecialLinear.killingForm_apply`), so the Killing form of $`sl (l \oplus l) K`
restricted to $`\operatorname{sp}(l, K)` is $`4 n \operatorname{trace}(X Y)`
({forward}`LieAlgebra.Symplectic.killingForm_sl_inclusion_apply`), the Killing form of
$`\operatorname{sp}(l, K)` times $`2 n / (n + 1)`
({forward}`LieAlgebra.Symplectic.card_add_one_mul_killingForm_sl_inclusion`). The Killing form of a
Lie ideal is the restriction of the ambient one ({name}`LieIdeal.killingForm_eq`), but
$`\operatorname{sp}(l, K)` is not an ideal of $`sl (l \oplus l) K`. Over a field of characteristic
zero the restriction is the Killing form of $`\operatorname{sp}(l, K)` exactly when $`n \le 1`
({forward}`LieAlgebra.Symplectic.killingForm_sl_compl₁₂_inclusion_eq_iff`). For $`n = 1` both are
$`4 \operatorname{trace}(X Y)`, the classical Killing form of $`\mathfrak{sl}(2)`. For $`n = 2` the
Killing form of $`\mathfrak{sp}(4)` is $`6 \operatorname{trace}(X Y)`, whereas $`\mathfrak{sl}(4)`
restricts to $`8 \operatorname{trace}(X Y)`.

## Main results

* {forward}`LieAlgebra.Symplectic.sp_le_sl`: $`\operatorname{sp}(l, R)` is a Lie subalgebra of
  $`sl (l \oplus l) R`.
* {forward}`LieAlgebra.Symplectic.sp_eq_sl`: in rank one they are equal.
* {forward}`LieAlgebra.Symplectic.killingForm_sl_inclusion_apply`: the Killing form of
  $`sl (l \oplus l) R` restricted to $`\operatorname{sp}(l, R)`.
* {forward}`LieAlgebra.Symplectic.card_add_one_mul_killingForm_sl_inclusion`: its comparison with
  the Killing form of $`\operatorname{sp}(l, K)`.
* {forward}`LieAlgebra.Symplectic.killingForm_sl_compl₁₂_inclusion_eq_iff`: the restriction is the
  Killing form of $`\operatorname{sp}(l, K)` exactly when $`\operatorname{card} l \le 1`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Graduate Texts in
  Mathematics 9, Springer, 1972, §1.2 (the classical Lie algebras) and §5.1 (the Killing form of
  an ideal is the restriction of the ambient Killing form).
-/

public section

open Matrix LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Symplectic

variable {l : Type*} [DecidableEq l] [Fintype l]

section CommRing

variable {R : Type*} [CommRing R]

/-- *$`\mathfrak{sp}(2n, R) \subseteq \mathfrak{sl}(2n, R)`*: symplectic Lie matrices have trace
zero. -/
theorem sp_le_sl : sp l R ≤ sl (l ⊕ l) R :=
  fun _ hA ↦ mem_sl_iff.mpr (trace_eq_zero_of_mem_sp hA)

/-- *$`\mathfrak{sp}(2, R) = \mathfrak{sl}(2, R)`*: in rank one, a $`2 \times 2` matrix is a
symplectic Lie matrix exactly when its trace is zero, over every commutative ring. -/
theorem sp_eq_sl [Unique l] : sp l R = sl (l ⊕ l) R := by
  refine le_antisymm sp_le_sl fun A hA ↦ ?_
  have htrace : A (.inl default) (.inl default) + A (.inr default) (.inr default) = 0 := by
    simpa [Matrix.trace, Fintype.sum_sum_type] using mem_sl_iff.mp hA
  -- In rank one the two off-diagonal conditions are trivial and the diagonal one is `a + d = 0`.
  refine (mem_symplecticLieAlgebra_iff A).mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [Subsingleton.elim i j]
  · rw [Subsingleton.elim i j]
  · rw [Unique.eq_default i, Unique.eq_default j]
    exact eq_neg_of_add_eq_zero_right htrace

/-- *The Killing form of $`\mathfrak{sl}(2n)` restricted to $`\mathfrak{sp}(2n)`*: for
$`n = \operatorname{card} l`, $`\kappa_{sl}(X, Y) = 4 n \operatorname{trace}(X Y)`, over every
commutative ring. -/
theorem killingForm_sl_inclusion_apply (X Y : sp l R) :
    killingForm R (sl (l ⊕ l) R) (LieSubalgebra.inclusion sp_le_sl X)
        (LieSubalgebra.inclusion sp_le_sl Y) =
      4 * Fintype.card l * ((X : Matrix (l ⊕ l) (l ⊕ l) R) * Y).trace := by
  rw [SpecialLinear.killingForm_apply, Fintype.card_sum]
  simp only [LieSubalgebra.coe_inclusion]
  push_cast
  ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- *The Killing forms of $`\mathfrak{sl}(2n)` and $`\mathfrak{sp}(2n)` on $`\mathfrak{sp}(2n)`*:
for $`n = \operatorname{card} l`, $`(n + 1) \kappa_{sl}(X, Y) = 2 n \kappa_{sp}(X, Y)`, both sides
being $`4 n (n + 1) \operatorname{trace}(X Y)`. -/
theorem card_add_one_mul_killingForm_sl_inclusion [NeZero (2 : K)] (X Y : sp l K) :
    (Fintype.card l + 1) *
        killingForm K (sl (l ⊕ l) K) (LieSubalgebra.inclusion sp_le_sl X)
          (LieSubalgebra.inclusion sp_le_sl Y) =
      2 * Fintype.card l * killingForm K (sp l K) X Y := by
  rw [killingForm_sl_inclusion_apply, Symplectic.killingForm_apply]
  ring

/-- *The Killing form of $`\mathfrak{sp}(2n)` is the restriction of that of $`\mathfrak{sl}(2n)`
only in rank at most one.* Over a field of characteristic zero, the Killing form of
{lean}`sl (l ⊕ l) K` restricted to {lean}`sp l K` is the Killing form of {lean}`sp l K` exactly when
$`\operatorname{card} l \le 1`. For $`\operatorname{card} l = 2` the two are
$`8 \operatorname{trace}(X Y)` and $`6 \operatorname{trace}(X Y)`. -/
theorem killingForm_sl_compl₁₂_inclusion_eq_iff [CharZero K] :
    (killingForm K (sl (l ⊕ l) K)).compl₁₂ (LieSubalgebra.inclusion sp_le_sl).toLinearMap
        (LieSubalgebra.inclusion sp_le_sl).toLinearMap = killingForm K (sp l K) ↔
      Fintype.card l ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext₂ fun X Y ↦ ?_⟩
  · rcases isEmpty_or_nonempty l with hl | ⟨⟨i⟩⟩
    · simp
    -- Test the equality on `H = E_(i, i) - E_(n + i, n + i)`, with `trace (H H) = 2`.
    let H : sp l K := ⟨_, single_inl_inl_sub_single_inr_inr_mem_sp (R := K) i i⟩
    have hH := LinearMap.congr_fun₂ h H H
    have htr : ((H : Matrix (l ⊕ l) (l ⊕ l) K) * H).trace = 2 := by
      simp [H, sub_mul, mul_sub, one_add_one_eq_two]
    rw [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, killingForm_sl_inclusion_apply,
      Symplectic.killingForm_apply, htr] at hH
    have hcard : (Fintype.card l : K) = 1 := by
      linear_combination hH / 4
    exact (Nat.cast_eq_one.mp hcard).le
  · rw [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, killingForm_sl_inclusion_apply,
      Symplectic.killingForm_apply]
    rcases isEmpty_or_nonempty l with hl | hl
    · simp [Matrix.trace]
    rw [le_antisymm h Fintype.card_pos]
    push_cast
    ring

end Field

end LieAlgebra.Symplectic
