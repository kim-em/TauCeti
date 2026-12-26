/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RingTheory.Pseudocharacter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.RankTwoConjugacy
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix realizations of rank-two pseudocharacters

Let $`\tau : S \to A` be a $`2`-dimensional pseudocharacter on an algebra $`S` over a commutative
ring $`A`, and let $`e \in S` be an idempotent with $`\tau e = 1`. For a pseudocharacter with an odd
involution $`c` and $`2` invertible, $`e = (1 + c) / 2` is such an idempotent. Set

* $`a(u) = \tau(e u)` and $`d(u) = \tau((1 - e) u)`, the _trace coordinates_, and
* $`x(y, z) = \tau(e y (1 - e) z)`, the _off-diagonal pairing_.

The pairing has rank at most one: $`x(y, z) x(y_0, z_0) = x(y, z_0) x(y_0, z)`. If some value
$`x(y_0, z_0)` is a unit of $`A`, then
$`u \mapsto \begin{pmatrix} a(u) & x(u, z_0) / x(y_0, z_0) \\ x(y_0, u) & d(u) \end{pmatrix}` is an
algebra map $`S \to M_2(A)` with trace $`\tau` that sends $`e` to $`\operatorname{diag}(1, 0)`
({forward}`TauCeti.IsPseudocharacter.matrixModel`). It is the only such algebra map whose upper
right entry at $`y_0` is $`1`. Every algebra map with trace $`\tau` that sends $`e` to
$`\operatorname{diag}(1, 0)` is conjugate to it by a diagonal matrix $`\operatorname{diag}(1, t)`
with $`t` a unit
({forward}`TauCeti.IsPseudocharacter.exists_eq_diagonal_mul_matrixModel_mul_diagonal`). In such an
algebra map $`\rho`, the trace coordinates are the diagonal entries and $`x(y, z)` is the product
$`b(y) c(z)` of the upper right entry of $`\rho(y)` and the lower left entry of $`\rho(z)`.

So once a value of the off-diagonal pairing is inverted, the trace coordinates of $`\tau` recover
every entry of a matrix realization normalized by $`\rho(e) = \operatorname{diag}(1, 0)` and
$`b(y_0) = 1`. Over a local ring $`A` the pairing takes a unit value exactly when its values do not
all lie in the maximal ideal. For $`e = (1 + c) / 2` these values generate the reducibility ideal of
$`\tau`
({name (scope := "TauCeti.RingTheory.GeneralizedMatrixAlgebra.Pseudocharacter")}`TauCeti.IsPseudocharacter.reducibilityIdeal_oddGMAData`),
so this happens exactly when that ideal is the unit ideal. When the pairing vanishes identically,
the diagonal matrices $`\operatorname{diag}(a(u), d(u))` give an algebra map with trace $`\tau`
instead.

## Main definitions

* {forward}`TauCeti.IsPseudocharacter.matrixModel`: the algebra map
  $`u \mapsto \begin{pmatrix} a(u) & x(u, z_0) / x(y_0, z_0) \\ x(y_0, u) & d(u) \end{pmatrix}`,
  defined when $`x(y_0, z_0)` is a unit or the pairing vanishes identically.

## Main results

* {forward}`TauCeti.IsPseudocharacter.map_mul_mul`,
  {forward}`TauCeti.IsPseudocharacter.map_one_sub_mul_mul`,
  {forward}`TauCeti.IsPseudocharacter.map_mul_mul_mul_one_sub_mul`,
  {forward}`TauCeti.IsPseudocharacter.map_mul_mul_one_sub_mul_mul`: the product identities of the
  trace coordinates and the off-diagonal pairing, $`a(y z) = a(y) a(z) + x(y, z)` and its
  companions.
* {forward}`TauCeti.IsPseudocharacter.map_mul_mul_one_sub_mul_mul_map_mul_mul_one_sub_mul`: the
  off-diagonal pairing has rank at most one.
* {forward}`TauCeti.IsPseudocharacter.trace_matrixModel`,
  {forward}`TauCeti.IsPseudocharacter.matrixModel_apply_idempotent`: the model has trace $`\tau` and
  sends $`e` to $`\operatorname{diag}(1, 0)`.
* {forward}`TauCeti.IsPseudocharacter.eq_matrixModel`,
  {forward}`TauCeti.IsPseudocharacter.existsUnique_algHom_trace_eq`: if $`x(y_0, z_0)` is a unit,
  the model is the unique algebra map with trace $`\tau`, sending $`e` to
  $`\operatorname{diag}(1, 0)`, with upper right entry $`1` at $`y_0`.
* {forward}`TauCeti.IsPseudocharacter.exists_eq_diagonal_mul_matrixModel_mul_diagonal`: every
  algebra map with trace $`\tau` sending $`e` to $`\operatorname{diag}(1, 0)` is the model
  conjugated by $`\operatorname{diag}(1, t)`.

The entries of an algebra map $`\rho : S \to M_2(A)` with $`\rho(e) = \operatorname{diag}(1, 0)` are
read off its trace by {name}`Matrix.trace_apply_mul_of_apply_eq` and its companions in
{module}`TauCeti.LinearAlgebra.Matrix.Trace.FinTwo`.

## References

* L. Pan, _The Fontaine–Mazur conjecture in the residually reducible case_, J. Amer. Math. Soc. 35
  (2022), §§2.1.3–2.1.6.
* J. Bellaïche, G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque 324 (2009), §1.3.
-/

public section

open Matrix

namespace TauCeti

namespace IsPseudocharacter

variable {A S : Type*} [CommRing A] [Ring S] [Algebra A S] {τ : S →ₗ[A] A}

section

variable {d : ℕ} (hτ : IsPseudocharacter τ d)
include hτ

/-- Cyclic invariance of {lean}`τ`, with both sides given up to reassociation. -/
private lemma cyc (p q : S) {s r : S} (hs : s = p * q) (hr : q * p = r) : τ s = τ r := by
  rw [hs, hτ.map_mul_comm, hr]

/-- The off-diagonal pairing vanishes when its second argument is $`1`: $`x(y, 1) = 0`. -/
theorem map_mul_mul_one_sub_eq_zero {e : S} (he : IsIdempotentElem e) (y : S) :
    τ (e * y * (1 - e)) = 0 := by
  rw [hτ.cyc (e * y) (1 - e) (r := 0) (by noncomm_ring) (by
    rw [← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]), map_zero]

end

variable (hτ : IsPseudocharacter τ 2)
include hτ

variable {e : S} (he : IsIdempotentElem e) (he1 : τ e = 1)
include he he1

/-- {name}`map_mul_mul_mul_of_isIdempotentElem` for the complementary idempotent $`1 - e`: the trace
is multiplicative on the corner $`(1 - e) S (1 - e)`, $`\tau((1 - e) y (1 - e) w) = d(y) d(w)`. -/
theorem map_one_sub_mul_mul_one_sub_mul (y w : S) :
    τ ((1 - e) * y * (1 - e) * w) = τ ((1 - e) * y) * τ ((1 - e) * w) :=
  hτ.map_mul_mul_mul_of_isIdempotentElem he.one_sub (hτ.map_one_sub_eq_one he1) y w

/-- The trace coordinate $`a(u) = \tau(e u)` is multiplicative up to the off-diagonal pairing:
$`a(y z) = a(y) a(z) + x(y, z)`. -/
theorem map_mul_mul (y z : S) :
    τ (e * (y * z)) = τ (e * y) * τ (e * z) + τ (e * y * (1 - e) * z) := by
  rw [show e * (y * z) = e * y * e * z + e * y * (1 - e) * z by noncomm_ring, map_add,
    hτ.map_mul_mul_mul_of_isIdempotentElem he he1]

/-- The trace coordinate $`d(u) = \tau((1 - e) u)` is multiplicative up to the off-diagonal pairing:
$`d(y z) = x(z, y) + d(y) d(z)`. -/
theorem map_one_sub_mul_mul (y z : S) :
    τ ((1 - e) * (y * z)) = τ (e * z * (1 - e) * y) + τ ((1 - e) * y) * τ ((1 - e) * z) := by
  have h : τ ((1 - e) * y * e * z) = τ (e * z * (1 - e) * y) :=
    hτ.cyc ((1 - e) * y) (e * z) (by noncomm_ring) (by noncomm_ring)
  rw [show (1 - e) * (y * z) = (1 - e) * y * (1 - e) * z + (1 - e) * y * e * z by
      noncomm_ring, map_add, hτ.map_one_sub_mul_mul_one_sub_mul he he1, h]
  ring

/-- The off-diagonal pairing in its first argument, on a product:
$`x(y z, z_0) = a(y) x(z, z_0) + x(y, z_0) d(z)`. -/
theorem map_mul_mul_mul_one_sub_mul (y z z₀ : S) :
    τ (e * (y * z) * (1 - e) * z₀) =
      τ (e * y) * τ (e * z * (1 - e) * z₀) + τ (e * y * (1 - e) * z₀) * τ ((1 - e) * z) := by
  have h₁ :=
    hτ.map_mul_mul_mul_of_isIdempotentElem he he1 y (z * (1 - e) * z₀)
  have h₂ := hτ.map_one_sub_mul_mul_one_sub_mul he he1 z (z₀ * e * y)
  have h₃ : τ (e * y * (1 - e) * z * (1 - e) * z₀) =
      τ ((1 - e) * z * (1 - e) * (z₀ * e * y)) :=
    hτ.cyc (e * y) ((1 - e) * z * (1 - e) * z₀) (by noncomm_ring) (by noncomm_ring)
  have h₄ : τ ((1 - e) * (z₀ * e * y)) = τ (e * y * (1 - e) * z₀) :=
    hτ.cyc ((1 - e) * z₀) (e * y) (by noncomm_ring) (by noncomm_ring)
  have h₅ : e * (z * (1 - e) * z₀) = e * z * (1 - e) * z₀ := by noncomm_ring
  rw [show e * (y * z) * (1 - e) * z₀ = e * y * e * (z * (1 - e) * z₀) +
      e * y * (1 - e) * z * (1 - e) * z₀ by noncomm_ring, map_add, h₁, h₃, h₂, h₄, h₅]
  ring

/-- The off-diagonal pairing in its second argument, on a product:
$`x(y_0, y z) = x(y_0, y) a(z) + d(y) x(y_0, z)`. -/
theorem map_mul_mul_one_sub_mul_mul (y₀ y z : S) :
    τ (e * y₀ * (1 - e) * (y * z)) =
      τ (e * y₀ * (1 - e) * y) * τ (e * z) + τ ((1 - e) * y) * τ (e * y₀ * (1 - e) * z) := by
  have h₁ : τ (e * y₀ * (1 - e) * y * e * z) = τ (e * z * e * (y₀ * (1 - e) * y)) :=
    hτ.cyc (e * y₀ * (1 - e) * y) (e * z) (by noncomm_ring) (by noncomm_ring)
  have h₂ :=
    hτ.map_mul_mul_mul_of_isIdempotentElem he he1 z (y₀ * (1 - e) * y)
  have h₃ : τ (e * y₀ * (1 - e) * y * (1 - e) * z) =
      τ ((1 - e) * y * (1 - e) * (z * e * y₀)) :=
    hτ.cyc (e * y₀) ((1 - e) * y * (1 - e) * z) (by noncomm_ring) (by noncomm_ring)
  have h₄ := hτ.map_one_sub_mul_mul_one_sub_mul he he1 y (z * e * y₀)
  have h₅ : τ ((1 - e) * (z * e * y₀)) = τ (e * y₀ * (1 - e) * z) :=
    hτ.cyc ((1 - e) * z) (e * y₀) (by noncomm_ring) (by noncomm_ring)
  have h₆ : e * (y₀ * (1 - e) * y) = e * y₀ * (1 - e) * y := by noncomm_ring
  rw [show e * y₀ * (1 - e) * (y * z) = e * y₀ * (1 - e) * y * e * z +
      e * y₀ * (1 - e) * y * (1 - e) * z by noncomm_ring, map_add, h₁, h₂, h₃, h₄, h₅, h₆]
  ring

/-- *The off-diagonal pairing has rank at most one*: for an idempotent {lean}`e` of trace one, the
pairing $`x(y, z) = \tau(e y (1 - e) z)` satisfies $`x(y, z) x(y_0, z_0) = x(y, z_0) x(y_0, z)`. In
a matrix realization with $`e \mapsto \operatorname{diag}(1, 0)`, $`x(y, z)` is the product
$`b(y) c(z)` of an upper right and a lower left entry. -/
theorem map_mul_mul_one_sub_mul_mul_map_mul_mul_one_sub_mul (y z y₀ z₀ : S) :
    τ (e * y * (1 - e) * z) * τ (e * y₀ * (1 - e) * z₀) =
      τ (e * y * (1 - e) * z₀) * τ (e * y₀ * (1 - e) * z) := by
  have h₁ := hτ.map_mul_mul_mul_of_isIdempotentElem he he1
    (y * (1 - e) * z₀) (y₀ * (1 - e) * z)
  have h₂ := hτ.map_one_sub_mul_mul_one_sub_mul he he1 (z₀ * e * y₀) (z * e * y)
  have h₃ : τ ((1 - e) * (z₀ * e * y₀) * (1 - e) * (z * e * y)) =
      τ (e * (y * (1 - e) * z₀) * e * (y₀ * (1 - e) * z)) :=
    hτ.cyc ((1 - e) * (z₀ * e * y₀) * (1 - e) * z) (e * y) (by noncomm_ring) (by noncomm_ring)
  have h₄ : τ ((1 - e) * (z₀ * e * y₀)) = τ (e * y₀ * (1 - e) * z₀) :=
    hτ.cyc ((1 - e) * z₀) (e * y₀) (by noncomm_ring) (by noncomm_ring)
  have h₅ : τ ((1 - e) * (z * e * y)) = τ (e * y * (1 - e) * z) :=
    hτ.cyc ((1 - e) * z) (e * y) (by noncomm_ring) (by noncomm_ring)
  have h₆ : e * (y * (1 - e) * z₀) = e * y * (1 - e) * z₀ := by noncomm_ring
  have h₇ : e * (y₀ * (1 - e) * z) = e * y₀ * (1 - e) * z := by noncomm_ring
  rw [h₃, h₁, h₄, h₅, h₆, h₇] at h₂
  linear_combination -h₂

omit hτ he1 in
private lemma map_mul_one_sub_mul_left (z : S) : τ (e * (1 - e) * z) = 0 := by
  rw [mul_sub, mul_one, he.eq, sub_self, zero_mul, map_zero]

/-- The entries $`x(y, z_0) / x(y_0, z_0)` and $`x(y_0, z)` of the model multiply to $`x(y, z)`,
when either $`x(y_0, z_0)` is a unit or the pairing vanishes. -/
private lemma map_offDiag_mul_inverse_mul {y₀ z₀ : S}
    (hx : IsUnit (τ (e * y₀ * (1 - e) * z₀)) ∨ ∀ y z, τ (e * y * (1 - e) * z) = 0) (y z : S) :
    τ (e * y * (1 - e) * z₀) * Ring.inverse (τ (e * y₀ * (1 - e) * z₀)) *
        τ (e * y₀ * (1 - e) * z) =
      τ (e * y * (1 - e) * z) := by
  rcases hx with hx | hx
  · rw [mul_right_comm, ← hτ.map_mul_mul_one_sub_mul_mul_map_mul_mul_one_sub_mul he he1,
      Ring.mul_inverse_cancel_right _ _ hx]
  · simp [hx]

/-- *The matrix model of a rank-two pseudocharacter.* For an idempotent {lean}`e` with
{lean}`τ e = 1`, and $`y_0 z_0` such that $`x(y_0, z_0) = \tau(e y_0 (1 - e) z_0)` is a unit or the
pairing $`x(y, z) = \tau(e y (1 - e) z)` vanishes identically, the algebra map
$`u \mapsto \begin{pmatrix} \tau(e u) & x(u, z_0) / x(y_0, z_0) \\ x(y_0, u) & \tau((1 - e) u) \end{pmatrix}`.
Here $`/` is multiplication by {name}`Ring.inverse`, so the upper right entries vanish when the
pairing does. -/
noncomputable def matrixModel {y₀ z₀ : S}
    (hx : IsUnit (τ (e * y₀ * (1 - e) * z₀)) ∨ ∀ y z, τ (e * y * (1 - e) * z) = 0) :
    S →ₐ[A] Matrix (Fin 2) (Fin 2) A :=
  AlgHom.ofLinearMap
    { toFun u := !![τ (e * u),
        τ (e * u * (1 - e) * z₀) * Ring.inverse (τ (e * y₀ * (1 - e) * z₀));
        τ (e * y₀ * (1 - e) * u), τ ((1 - e) * u)]
      map_add' u v := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add, add_mul]
      map_smul' r u := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_assoc] }
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hτ.map_one_sub_eq_one he1, he1, map_mul_one_sub_mul_left he,
          hτ.map_mul_mul_one_sub_eq_zero he])
    (fun y z => by
      have h := hτ.map_offDiag_mul_inverse_mul he he1 hx
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hτ.map_mul_mul he he1,
          hτ.map_mul_mul_mul_one_sub_mul he he1, hτ.map_mul_mul_one_sub_mul_mul he he1,
          hτ.map_one_sub_mul_mul he he1, ← h y z, ← h z y] <;>
        ring)

variable {y₀ z₀ : S}
  (hx : IsUnit (τ (e * y₀ * (1 - e) * z₀)) ∨ ∀ y z, τ (e * y * (1 - e) * z) = 0)

theorem matrixModel_apply (u : S) :
    hτ.matrixModel he he1 hx u =
      !![τ (e * u), τ (e * u * (1 - e) * z₀) * Ring.inverse (τ (e * y₀ * (1 - e) * z₀));
        τ (e * y₀ * (1 - e) * u), τ ((1 - e) * u)] :=
  (rfl)

/-- The matrix model has trace {lean}`τ`. -/
@[simp]
theorem trace_matrixModel (u : S) : (hτ.matrixModel he he1 hx u).trace = τ u := by
  rw [matrixModel_apply, Matrix.trace_fin_two_of, sub_mul, one_mul, map_sub]
  ring

/-- The matrix model sends the idempotent {lean}`e` to $`\operatorname{diag}(1, 0)`. -/
@[simp]
theorem matrixModel_apply_idempotent : hτ.matrixModel he he1 hx e = !![1, 0; 0, 0] := by
  have h₁ : e * y₀ * (1 - e) * e = 0 := by
    rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have h₂ : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  rw [matrixModel_apply, he.eq, he1, map_mul_one_sub_mul_left he, h₁, h₂]
  simp

/-- When $`x(y_0, z_0)` is a unit, the upper right entry of the matrix model at {lean}`y₀` is $`1`.
-/
theorem matrixModel_apply_zero_one (hu : IsUnit (τ (e * y₀ * (1 - e) * z₀))) :
    hτ.matrixModel he he1 (.inl hu) y₀ 0 1 = 1 := by
  simp [matrixModel_apply, Ring.mul_inverse_cancel _ hu]

/-- The two off-diagonal entries of the matrix model vanish identically together. -/
theorem matrixModel_offDiag_iff :
    (∀ u, hτ.matrixModel he he1 hx u 0 1 = 0) ↔ ∀ u, hτ.matrixModel he he1 hx u 1 0 = 0 := by
  -- If `x(y₀, z₀)` is a unit and the entries vanish at `(y₀, z₀)`, then `A` is trivial.
  have hzero : τ (e * y₀ * (1 - e) * z₀) = 0 → ∀ y z, τ (e * y * (1 - e) * z) = 0 := by
    intro h y z
    rcases hx with hx | hx
    · have : Subsingleton A := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (h ▸ hx))
      exact Subsingleton.elim _ _
    · exact hx y z
  constructor
  · intro h u
    rcases hx with hu | hx'
    · have := h y₀
      rw [hτ.matrixModel_apply_zero_one he he1 hu] at this
      have : Subsingleton A := subsingleton_of_zero_eq_one this.symm
      exact Subsingleton.elim _ _
    · simp [matrixModel_apply, hx']
  · intro h u
    simp [matrixModel_apply, hzero (by simpa [matrixModel_apply] using h z₀)]

variable (hu : IsUnit (τ (e * y₀ * (1 - e) * z₀)))
include hu

/-- *Uniqueness of the normalized realization.* If $`x(y_0, z_0) = \tau(e y_0 (1 - e) z_0)` is a
unit, then an algebra map $`\rho : S \to M_2(A)` with trace {lean}`τ`, with
$`\rho(e) = \operatorname{diag}(1, 0)` and with upper right entry $`1` at {lean}`y₀` is the matrix
model: its entries are the trace coordinates
$`\begin{pmatrix} \tau(e u) & x(u, z_0) / x(y_0, z_0) \\ x(y_0, u) & \tau((1 - e) u) \end{pmatrix}`.
-/
theorem eq_matrixModel (ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A) (hρ : ∀ u, (ρ u).trace = τ u)
    (hρe : ρ e = !![1, 0; 0, 0]) (hρ₀ : ρ y₀ 0 1 = 1) : ρ = hτ.matrixModel he he1 (.inl hu) :=
  AlgHom.ext <| Matrix.apply_eq_of_trace_eq_of_apply_eq (hτ.matrixModel he he1 (.inl hu)) ρ
    (fun u => by rw [trace_matrixModel, hρ]) (hτ.matrixModel_apply_idempotent he he1 _) hρe
    (hτ.matrixModel_apply_zero_one he he1 hu) hρ₀ (z₀ := z₀) (by rwa [trace_matrixModel])

/-- *Existence and uniqueness of the normalized realization.* If
$`x(y_0, z_0) = \tau(e y_0 (1 - e) z_0)` is a unit, there is exactly one algebra map
$`\rho : S \to M_2(A)` with trace {lean}`τ`, with $`\rho(e) = \operatorname{diag}(1, 0)` and with
upper right entry $`1` at {lean}`y₀`. -/
theorem existsUnique_algHom_trace_eq :
    ∃! ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A,
      (∀ u, (ρ u).trace = τ u) ∧ ρ e = !![1, 0; 0, 0] ∧ ρ y₀ 0 1 = 1 :=
  ⟨hτ.matrixModel he he1 (.inl hu),
    ⟨hτ.trace_matrixModel he he1 _, hτ.matrixModel_apply_idempotent he he1 _,
      hτ.matrixModel_apply_zero_one he he1 hu⟩,
    fun ρ ⟨hρ, hρe, hρ₀⟩ => hτ.eq_matrixModel he he1 hu ρ hρ hρe hρ₀⟩

/-- *Realizations are conjugate.* If $`x(y_0, z_0) = \tau(e y_0 (1 - e) z_0)` is a unit, then every
algebra map $`\rho : S \to M_2(A)` with trace {lean}`τ` and $`\rho(e) = \operatorname{diag}(1, 0)`
is the matrix model conjugated by $`\operatorname{diag}(1, t)` for a unit $`t`, namely the inverse
of the upper right entry of $`\rho(y_0)`. -/
theorem exists_eq_diagonal_mul_matrixModel_mul_diagonal (ρ : S →ₐ[A] Matrix (Fin 2) (Fin 2) A)
    (hρ : ∀ u, (ρ u).trace = τ u) (hρe : ρ e = !![1, 0; 0, 0]) :
    ∃ t : Aˣ, ∀ u, ρ u = Matrix.diagonal ![1, (t : A)] * hτ.matrixModel he he1 (.inl hu) u *
      Matrix.diagonal ![1, ((t⁻¹ : Aˣ) : A)] := by
  have hx (y z : S) : τ (e * y * (1 - e) * z) = ρ y 0 1 * ρ z 1 0 := by
    rw [← hρ, Matrix.trace_apply_mul_mul_one_sub_mul_of_apply_eq ρ hρe]
  -- `b(y₀)` is a unit, since `b(y₀) c(z₀) = x(y₀, z₀)` is.
  obtain ⟨s, hs⟩ : IsUnit (ρ y₀ 0 1) := isUnit_of_mul_isUnit_left (hx y₀ z₀ ▸ hu)
  -- Conjugating `ρ` by `diag(1, b(y₀))` normalizes its upper right entry at `y₀` to `1`.
  let D : GL (Fin 2) A := GeneralLinearGroup.diagonal ![1, s]
  have hD : (D : Matrix (Fin 2) (Fin 2) A) = Matrix.diagonal ![1, (s : A)] := by
    simp only [D, diagGL_coe_fin_two, Units.val_one]
  have hD' : ((D⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      Matrix.diagonal ![1, ((s⁻¹ : Aˣ) : A)] := by
    simp [D, ← map_inv]
  let σ := (Matrix.GeneralLinearGroup.innerAut D).toAlgHom.comp ρ
  have hσ (u : S) : σ u = D * ρ u * (D⁻¹ : GL (Fin 2) A) := by simp [σ]
  have hσe : σ e = !![1, 0; 0, 0] := by
    rw [hσ, hρe, hD, hD']
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hσ₀ : σ y₀ 0 1 = 1 := by
    simp [hσ, hD, hD', Matrix.diagonal_mul, Matrix.mul_diagonal, ← hs]
  refine ⟨s⁻¹, fun u => ?_⟩
  rw [← hτ.eq_matrixModel he he1 hu σ (fun u => by rw [hσ, Matrix.trace_units_conj, hρ]) hσe hσ₀,
    hσ, inv_inv, ← hD, ← hD']
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

end IsPseudocharacter

end TauCeti
