/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal Cartan subalgebra of the symplectic Lie algebra

The diagonal matrices in the symplectic Lie algebra $`\mathfrak{sp}(2n, R)` =
{name}`LieAlgebra.Symplectic.sp` applied to $`l` and $`R` are the matrices
$`\operatorname{diag}(D, -D)`. They form an abelian Lie subalgebra $`\mathfrak{a}`
({forward}`LieAlgebra.Symplectic.diagonalSubalgebra`), the diagonal Cartan subalgebra of
$`\mathfrak{gl}` pulled back along the inclusion. For $`H \in \mathfrak{a}` the bracket $`[H, X]`
has $`(a, b)` entry $`(H(a, a) - H(b, b)) X(a, b)`, and once multiplication by $`2` is injective the
elements $`H_i = E_{i, i} - E_{n + i, n + i}` of $`\mathfrak{a}` separate the indices of
$`l \oplus l`. Hence $`\mathfrak{a}` is self-normalizing, and so a Cartan subalgebra of
$`\mathfrak{sp}(2n, R)`.

## Main results

* {forward}`LieAlgebra.Symplectic.diagonalSubalgebra`: the diagonal matrices in
  $`\operatorname{sp}(l, R)`.
* {forward}`LieAlgebra.Symplectic.lie_apply_of_mem_diagonalSubalgebra`: the entries of $`[H, X]`.
* {forward}`LieAlgebra.Symplectic.diagonalSubalgebraElement`: the elements $`H_i` of
  $`\mathfrak{a}`.
* {forward}`LieAlgebra.Symplectic.diagonalSubalgebra_normalizer_eq_self`: $`\mathfrak{a}` is
  self-normalizing.
* {forward}`LieAlgebra.Symplectic.instIsCartanSubalgebraDiagonalSubalgebra`: $`\mathfrak{a}` is a
  Cartan subalgebra.
-/

public section

open LieAlgebra Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Symplectic

variable {l : Type*} [Fintype l] [DecidableEq l]

section CommRing

variable (l) (R : Type*) [CommRing R]

/-- The diagonal matrices in the symplectic Lie algebra {lean}`sp l R`, that is, the matrices
$`\operatorname{diag}(D, -D)`: the diagonal matrices of $`\mathfrak{gl}`
({name}`TauCeti.diagonalCartan`) pulled back along the inclusion. They form an abelian Lie
subalgebra. -/
def diagonalSubalgebra : LieSubalgebra R (sp l R) :=
  (TauCeti.diagonalCartan R (l ⊕ l)).comap (sp l R).incl

variable {l R}

/-- Membership in {name}`LieAlgebra.Symplectic.diagonalSubalgebra`. -/
@[simp]
theorem mem_diagonalSubalgebra {X : sp l R} :
    X ∈ diagonalSubalgebra l R ↔ (X : Matrix (l ⊕ l) (l ⊕ l) R).IsDiag :=
  TauCeti.mem_diagonalCartan_iff_isDiag

/-- Diagonal symplectic Lie matrices commute. -/
theorem lie_eq_zero_of_mem_diagonalSubalgebra {X Y : sp l R} (hX : X ∈ diagonalSubalgebra l R)
    (hY : Y ∈ diagonalSubalgebra l R) : ⁅X, Y⁆ = 0 :=
  Subtype.ext <| by
    rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    exact TauCeti.lie_eq_zero_of_isDiag (mem_diagonalSubalgebra.mp hX)
      (mem_diagonalSubalgebra.mp hY)

instance : IsLieAbelian (diagonalSubalgebra l R) where
  trivial X Y := Subtype.ext (lie_eq_zero_of_mem_diagonalSubalgebra X.property Y.property)

/-- The entries of $`[H, X]` for a diagonal {lean}`H`:
$`[H, X](a, b) = (H(a, a) - H(b, b)) X(a, b)`. -/
theorem lie_apply_of_mem_diagonalSubalgebra {H : sp l R} (hH : H ∈ diagonalSubalgebra l R)
    (X : sp l R) (a b : l ⊕ l) :
    (⁅H, X⁆ : sp l R).val a b =
      ((H : Matrix (l ⊕ l) (l ⊕ l) R) a a - (H : Matrix (l ⊕ l) (l ⊕ l) R) b b) *
        (X : Matrix (l ⊕ l) (l ⊕ l) R) a b := by
  rw [LieSubalgebra.coe_bracket]
  exact TauCeti.lie_apply_of_mem_diagonalCartan
    (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (mem_diagonalSubalgebra.mp hH)) _ a b

/-- The element $`H_i = E_{i, i} - E_{n + i, n + i}` of $`\mathfrak{a}`. -/
def diagonalSubalgebraElement (i : l) : diagonalSubalgebra l R :=
  ⟨⟨single (.inl i) (.inl i) 1 - single (.inr i) (.inr i) 1,
    single_inl_inl_sub_single_inr_inr_mem_sp i i⟩, by
      simp only [mem_diagonalSubalgebra]
      intro a b hab
      simp only [Matrix.sub_apply, single_apply]
      grind⟩

/-- The matrix of $`H_i = E_{i, i} - E_{n + i, n + i}`. -/
@[simp]
theorem coe_diagonalSubalgebraElement (i : l) :
    ((diagonalSubalgebraElement (R := R) i : sp l R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      single (.inl i) (.inl i) 1 - single (.inr i) (.inr i) 1 :=
  (rfl)

/-- The diagonal entries of $`H_i = E_{i, i} - E_{n + i, n + i}`. -/
theorem diagonalSubalgebraElement_apply (i : l) (a : l ⊕ l) :
    (((diagonalSubalgebraElement (R := R) i : sp l R) : Matrix (l ⊕ l) (l ⊕ l) R) a a) =
      (if a = .inl i then 1 else 0) - if a = .inr i then 1 else 0 := by
  simp [diagonalSubalgebraElement, Matrix.sub_apply, single_apply, eq_comm]

/-- The elements $`H_i = E_{i, i} - E_{n + i, n + i}` of $`\mathfrak{a}` separate the indices of
$`l \oplus l` once multiplication by $`2` is injective: for $`a \ne b` some $`H_i a a - H_i b b`,
which is $`\pm1` or $`\pm2`, is a regular element. -/
theorem exists_isRegular_diagonalSubalgebraElement_apply_sub (h2 : IsRegular (2 : R))
    {a b : l ⊕ l} (hab : a ≠ b) :
    ∃ i : l, IsRegular
      (((diagonalSubalgebraElement (R := R) i : sp l R) : Matrix (l ⊕ l) (l ⊕ l) R) a a -
        ((diagonalSubalgebraElement (R := R) i : sp l R) : Matrix (l ⊕ l) (l ⊕ l) R) b b) := by
  have hneg {x : R} (hx : IsRegular x) : IsRegular (-x) := by
    simpa using isUnit_one.neg.isRegular.mul hx
  rcases a with i | i <;> refine ⟨i, ?_⟩ <;> rcases b with j | j
  · have hij : j ≠ i := by rintro rfl; exact hab rfl
    simpa [diagonalSubalgebraElement_apply, hij] using isRegular_one
  · by_cases hij : j = i
    · subst hij; simpa [diagonalSubalgebraElement_apply, one_add_one_eq_two] using h2
    · simpa [diagonalSubalgebraElement_apply, hij] using isRegular_one
  · by_cases hij : j = i
    · subst hij; simpa [diagonalSubalgebraElement_apply, ← neg_add', one_add_one_eq_two] using
        hneg h2
    · simpa [diagonalSubalgebraElement_apply, hij] using hneg isRegular_one
  · have hij : j ≠ i := by rintro rfl; exact hab rfl
    simpa [diagonalSubalgebraElement_apply, hij] using hneg isRegular_one

variable (l R)

/-- *The diagonal matrices are self-normalizing in $`\mathfrak{sp}(2n, R)`* once multiplication by
$`2` is injective: if $`[H_i, X]` is diagonal for every $`H_i`, then $`X` is diagonal. -/
@[simp]
theorem diagonalSubalgebra_normalizer_eq_self (h2 : IsRegular (2 : R)) :
    (diagonalSubalgebra l R).normalizer = diagonalSubalgebra l R := by
  refine le_antisymm (fun X hX ↦ ?_) (diagonalSubalgebra l R).le_normalizer
  rw [mem_diagonalSubalgebra]
  intro a b hab
  obtain ⟨i, hi⟩ := exists_isRegular_diagonalSubalgebraElement_apply_sub h2 hab
  have h : (⁅_, X⁆ : sp l R).val a b = 0 := mem_diagonalSubalgebra.mp
    (((diagonalSubalgebra l R).mem_normalizer_iff' X).mp hX _
      (diagonalSubalgebraElement i).property) hab
  rw [lie_apply_of_mem_diagonalSubalgebra (diagonalSubalgebraElement i).property] at h
  exact hi.left.mul_left_eq_zero_iff.mp h

/-- The diagonal matrices form a Cartan subalgebra of $`\mathfrak{sp}(2n, R)` when multiplication by
$`2` is injective: they are abelian and self-normalizing. -/
instance instIsCartanSubalgebraDiagonalSubalgebra [h2 : Fact (IsRegular (2 : R))] :
    (diagonalSubalgebra l R).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := diagonalSubalgebra_normalizer_eq_self l R h2.out

/-- Over a domain, nonvanishing of $`2` supplies the regularity needed by the Cartan instance. -/
instance (priority := low) instIsCartanSubalgebraDiagonalSubalgebraOfNoZeroDivisors
    [NoZeroDivisors R] [NeZero (2 : R)] : (diagonalSubalgebra l R).IsCartanSubalgebra := by
  let _ : Fact (IsRegular (2 : R)) := ⟨IsRegular.of_ne_zero' (NeZero.ne (2 : R))⟩
  infer_instance

end CommRing

end LieAlgebra.Symplectic
