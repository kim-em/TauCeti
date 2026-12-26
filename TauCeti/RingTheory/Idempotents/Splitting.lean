/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a principal left ideal along a contracting homotopy

Let $`A` be a semiring. Right multiplication by $`a \in A` maps the left ideal $`Ae` to $`Af` as
soon as $`a \in Af`. Suppose there are elements $`a_0 \in Ae_1`, $`b_0 \in Ae_0`, $`a_1 \in Ae_2`
and $`b_1 \in Ae_1` with

* $`a_0 b_0 = e_0`, $`b_1 a_1 = e_2` and $`b_0 a_0 + a_1 b_1 = e_1`,
* $`a_0 a_1 = 0` and $`b_1 b_0 = 0`.

Read as right multiplications, $`a_0 \colon Ae_0 \to Ae_1` and $`a_1 \colon Ae_1 \to Ae_2` form a
complex $`0 \to Ae_0 \to Ae_1 \to Ae_2 \to 0` and $`b_0`, $`b_1` a contracting homotopy of it. Then
$`e_0`, $`e_1`, $`e_2` are idempotent ({forward}`TauCeti.isIdempotentElem_of_splitting_left`,
{forward}`TauCeti.isIdempotentElem_of_splitting_middle` and
{forward}`TauCeti.isIdempotentElem_of_splitting_right`), and
{forward}`TauCeti.prodSpanSingletonLinearEquiv` identifies $`Ae_0 \times Ae_2` with $`Ae_1`, by
$`(x, z) \mapsto x a_0 + z b_1`, with inverse $`w \mapsto (w b_0, w a_1)`. Equivalently, $`e_1` is
the sum of the orthogonal idempotents $`b_0 a_0` and $`a_1 b_1`, which are equivalent to $`e_0` and
$`e_2`. The four elements are then also absorbed on the left, so $`a_0 \in e_0 A e_1`,
$`b_0 \in e_1 A e_0`, $`a_1 \in e_1 A e_2` and $`b_1 \in e_2 A e_1`
({forward}`TauCeti.mul_left_differential_of_splitting` and its three companions).

This is the shape of the Serre decomposition of projective modules over quiver Hecke algebras
(Khovanov–Lauda, Rouquier), where the elements are words in crossings and dots.

## References

* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  Proposition 2.13.
-/

public section

namespace TauCeti

variable {A : Type*} {e₀ e₁ e₂ a₀ b₀ a₁ b₁ : A}

section

variable [NonUnitalSemiring A]

variable (ha₀ : a₀ * e₁ = a₀) (hb₀ : b₀ * e₀ = b₀) (ha₁ : a₁ * e₂ = a₁) (hb₁ : b₁ * e₁ = b₁)
  (h₀ : a₀ * b₀ = e₀) (h₂ : b₁ * a₁ = e₂) (h₁ : b₀ * a₀ + a₁ * b₁ = e₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)

include ha₀ h₀ h₁ ha in
/-- The first idempotent of a split complex of principal left ideals: if $`a_0 e_1 = a_0`,
$`a_0 b_0 = e_0`, $`b_0 a_0 + a_1 b_1 = e_1` and $`a_0 a_1 = 0`, then {lean}`e₀` is idempotent. -/
theorem isIdempotentElem_of_splitting_left : IsIdempotentElem e₀ := by
  calc e₀ * e₀ = a₀ * (b₀ * a₀ + a₁ * b₁) * b₀ := by
        rw [mul_add, add_mul, ← mul_assoc a₀ a₁, ha, zero_mul, zero_mul, add_zero, ← h₀]
        simp only [mul_assoc]
    _ = e₀ := by rw [h₁, ha₀, h₀]

include hb₁ h₂ h₁ hb in
/-- The last idempotent of a split complex of principal left ideals: if $`b_1 e_1 = b_1`,
$`b_1 a_1 = e_2`, $`b_0 a_0 + a_1 b_1 = e_1` and $`b_1 b_0 = 0`, then {lean}`e₂` is idempotent. -/
theorem isIdempotentElem_of_splitting_right : IsIdempotentElem e₂ := by
  calc e₂ * e₂ = b₁ * (b₀ * a₀ + a₁ * b₁) * a₁ := by
        rw [mul_add, add_mul, ← mul_assoc b₁ b₀, hb, zero_mul, zero_mul, zero_add, ← h₂]
        simp only [mul_assoc]
    _ = e₂ := by rw [h₁, hb₁, h₂]

include ha₀ hb₁ h₁ in
/-- The middle idempotent of a split complex of principal left ideals: if $`a_0 e_1 = a_0`,
$`b_1 e_1 = b_1` and $`b_0 a_0 + a_1 b_1 = e_1`, then {lean}`e₁` is idempotent. -/
theorem isIdempotentElem_of_splitting_middle : IsIdempotentElem e₁ := by
  calc e₁ * e₁ = (b₀ * a₀ + a₁ * b₁) * e₁ := by rw [h₁]
    _ = e₁ := by rw [add_mul, mul_assoc, mul_assoc, ha₀, hb₁, h₁]

include ha₀ h₀ h₁ ha in
/-- In a split complex of principal left ideals the first differential satisfies
$`e_0 a_0 = a_0`, so $`a_0 \in e_0 A e_1`. -/
theorem mul_left_differential_of_splitting : e₀ * a₀ = a₀ := by
  calc e₀ * a₀ = a₀ * (b₀ * a₀ + a₁ * b₁) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, h₀, ha, zero_mul, add_zero]
    _ = a₀ := by rw [h₁, ha₀]

include hb₀ h₀ h₁ hb in
/-- In a split complex of principal left ideals the first homotopy satisfies $`e_1 b_0 = b_0`,
so $`b_0 \in e_1 A e_0`. -/
theorem mul_left_homotopy_of_splitting : e₁ * b₀ = b₀ := by
  rw [← h₁, add_mul, mul_assoc, mul_assoc, h₀, hb, mul_zero, add_zero, hb₀]

include ha₁ h₂ h₁ ha in
/-- In a split complex of principal left ideals the second differential satisfies
$`e_1 a_1 = a_1`, so $`a_1 \in e_1 A e_2`. -/
theorem mul_right_differential_of_splitting : e₁ * a₁ = a₁ :=
  mul_left_homotopy_of_splitting ha₁ h₂ ((add_comm _ _).trans h₁) ha

include hb₁ h₂ h₁ hb in
/-- In a split complex of principal left ideals the second homotopy satisfies $`e_2 b_1 = b_1`,
so $`b_1 \in e_2 A e_1`. -/
theorem mul_right_homotopy_of_splitting : e₂ * b₁ = b₁ :=
  mul_left_differential_of_splitting hb₁ h₂ ((add_comm _ _).trans h₁) hb

end

section

variable [Semiring A]

variable (ha₀ : a₀ * e₁ = a₀) (hb₀ : b₀ * e₀ = b₀) (ha₁ : a₁ * e₂ = a₁) (hb₁ : b₁ * e₁ = b₁)
  (h₀ : a₀ * b₀ = e₀) (h₂ : b₁ * a₁ = e₂) (h₁ : b₀ * a₀ + a₁ * b₁ = e₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)

/-- *Splitting $`Ae_1` as $`Ae_0 \oplus Ae_2`.* Given $`a_0 \in Ae_1`, $`b_0 \in Ae_0`,
$`a_1 \in Ae_2` and $`b_1 \in Ae_1` with $`a_0 b_0 = e_0`, $`b_1 a_1 = e_2`,
$`b_0 a_0 + a_1 b_1 = e_1`, $`a_0 a_1 = 0` and $`b_1 b_0 = 0`, the map
$`(x, z) \mapsto x a_0 + z b_1` is an isomorphism of left modules $`Ae_0 \times Ae_2 \simeq Ae_1`,
with inverse $`w \mapsto (w b_0, w a_1)`. -/
def prodSpanSingletonLinearEquiv :
    ((Ideal.span {e₀} : Ideal A) × (Ideal.span {e₂} : Ideal A)) ≃ₗ[A]
      (Ideal.span {e₁} : Ideal A) where
  toFun x := ⟨x.1 * a₀ + x.2 * b₁, Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨a₀, ha₀⟩))
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨b₁, hb₁⟩))⟩
  map_add' x x' := Subtype.ext (by simp [add_mul, add_add_add_comm])
  map_smul' c x := Subtype.ext (by simp [mul_add, mul_assoc])
  invFun w := (⟨w * b₀, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨b₀, hb₀⟩)⟩,
    ⟨w * a₁, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨a₁, ha₁⟩)⟩)
  left_inv x := by
    have hx₁ := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).1 x.1.property
    have hx₂ := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).1 x.2.property
    ext
    · simp [add_mul, mul_assoc, h₀, hb, hx₁]
    · simp [add_mul, mul_assoc, ha, h₂, hx₂]
  right_inv w := by
    have hw := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁)).1 w.property
    ext
    simp [mul_assoc, ← mul_add, h₁, hw]

@[simp]
theorem coe_prodSpanSingletonLinearEquiv_apply
    (x : (Ideal.span {e₀} : Ideal A) × (Ideal.span {e₂} : Ideal A)) :
    (prodSpanSingletonLinearEquiv ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb x : A) =
      (x.1 : A) * a₀ + (x.2 : A) * b₁ :=
  (rfl)

@[simp]
theorem coe_prodSpanSingletonLinearEquiv_symm_apply_fst (w : (Ideal.span {e₁} : Ideal A)) :
    ((prodSpanSingletonLinearEquiv ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb).symm w).1 = (w : A) * b₀ :=
  (rfl)

@[simp]
theorem coe_prodSpanSingletonLinearEquiv_symm_apply_snd (w : (Ideal.span {e₁} : Ideal A)) :
    ((prodSpanSingletonLinearEquiv ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb).symm w).2 = (w : A) * a₁ :=
  (rfl)

end

end TauCeti
