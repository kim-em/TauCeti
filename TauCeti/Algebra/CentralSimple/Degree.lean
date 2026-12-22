/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CentralSimple.TensorProduct` is imported publicly: the scalar extension
-- `L ⊗[K] A` appears in the statements below, and it is the simplicity instance
-- `IsSimpleRing.tensorProduct_of_isCentral_right` proved there that makes those statements
-- provable. It also re-exports `Mathlib.RingTheory.TensorProduct.Basic` (hence the `⊗[K]`
-- notation and the algebra structure on `L ⊗[K] A`) and `Mathlib.Algebra.Central.Basic`, which is
-- why neither is imported again here.
public import TauCeti.Algebra.CentralSimple.TensorProduct
public import TauCeti.Algebra.CentralSimple.SeparablyClosed
-- Non-public: `Nat.sqrt` occurs only in the body of `TauCeti.Algebra.deg`, the dimension
-- calculations of `Mathlib.LinearAlgebra.Dimension.Constructions` only inside proofs,
-- `AlgebraicClosure` likewise, and the complex numbers and real quaternions only in the worked
-- examples at the end of the file
-- (`TauCeti.Algebra.Central.Quaternion` re-exports `Mathlib.Algebra.Quaternion`, hence the `ℍ[·]`
-- notation there).
import Mathlib.Data.Nat.Sqrt
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Central.BaseChange
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.Matrix.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a central simple algebra

A finite-dimensional central simple algebra has square dimension over its base field. This file
proves that, and defines the *degree* {forward}`TauCeti.Algebra.deg` of $`K` and $`A` as the square
root of $`\operatorname{finrank}(K, A)`.

The proof is the base-change one, and it needs no theory of maximal subfields. Let $`L / K` be a
field extension with $`L` separably closed. Then $`L \otimes_{K} A` is again central simple and is
finite-dimensional over $`L` of the same dimension as $`A` over $`K`
({name}`Module.finrank_baseChange`). The separably closed Artin--Wedderburn theorem
{name}`IsSimpleRing.exists_algEquiv_matrix_of_isSepClosed` writes it as
{forward_lean}`Matrix (Fin n) (Fin n) L`, whose dimension is $`n^2`.

Centrality of $`A` over $`K` is essential rather than decorative: $`\mathbb{C}` is a simple,
finite-dimensional $`\mathbb{R}`-algebra whose dimension $`2` is not a perfect square. That negative
control is checked at the end of the file, alongside the real quaternions as the positive one.

The same argument says that a separably closed extension *splits* $`A`, in
$`\operatorname{deg}(K, A)` rows and columns; that is recorded as
{forward}`IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed`.

## Main results

* {forward}`IsSimpleRing.isSquare_finrank`: *the dimension of a finite-dimensional central simple
  algebra is a perfect square* (stated without a finiteness hypothesis, since {name}`Module.finrank`
  is $`0` otherwise).
* {forward}`TauCeti.Algebra.deg`: the degree of a central simple algebra, with
  {forward}`TauCeti.Algebra.deg_sq` :
  {forward_lean (ns := TauCeti.Algebra)}`deg K A ^ 2 = Module.finrank K A`, its multiplicativity
  {forward}`TauCeti.Algebra.deg_tensorProduct` and {forward}`TauCeti.Algebra.deg_matrix`, the
  reading {forward}`TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix` off a Wedderburn
  presentation, and the splitting
  {forward}`IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed` restated with matrix
  size $`\operatorname{deg}(K, A)`.
* {forward}`TauCeti.Algebra.finrank_tensorProduct_mulOpposite` and
  {forward}`TauCeti.Algebra.deg_tensorProduct_mulOpposite`: the dimension
  $`(\operatorname{finrank}(K, A))^2` and the degree $`\operatorname{finrank}(K, A)` of
  $`A \otimes_{K} A^{mop}`, for an arbitrary $`K`-algebra $`A`. These are the counts behind
  {module -checked}`TauCeti.Algebra.CentralSimple.Opposite`.

## Implementation notes

{forward}`TauCeti.Algebra.deg` is defined for every $`K`-algebra, as
$`\operatorname{sqrt}(\operatorname{finrank}(K, A))`, the way {name}`Module.finrank` is defined for
every module. Its characteristic property is {forward}`TauCeti.Algebra.deg_eq_of_finrank_eq_sq`,
which needs no hypotheses on $`A` beyond the square dimension it is handed: the value is therefore
pinned down for every square-dimensional algebra, central simple or not, and {name}`Nat.sqrt` rounds
down elsewhere. What central simplicity buys is that the dimension _is_ a square
({forward}`TauCeti.Algebra.deg_sq`), and with it the reading of $`\operatorname{deg}(K, A)` as the
size of the matrix algebra $`A` becomes over a separably closed extension. Every lemma here that
computes a degree is derived from {forward}`TauCeti.Algebra.deg_eq_of_finrank_eq_sq`, so a
downstream proof need never unfold the definition. The two exceptions do not compute a degree and go
through {name}`Nat.sqrt` directly, because there is no square dimension to feed the characteristic
property: {forward}`TauCeti.Algebra.deg_eq_of_finrank_eq`, which only transports it along an
equality of dimensions (and from which {forward}`TauCeti.Algebra.deg_eq_of_algEquiv` is read off),
and {forward}`TauCeti.Algebra.deg_pos`, which only needs {name}`Module.finrank_pos`.

{forward}`IsSimpleRing.isSquare_finrank` covers every base field, finite ones included.
{module}`TauCeti.Algebra.CentralSimple.Wedderburn` has the matrix presentation
{name}`IsSimpleRing.exists_algEquiv_matrix_of_finite`, which is genuinely special to a finite base
field.

## References

See P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, Section 2.4, and
R. S. Pierce, _Associative Algebras_, GTM 88, Chapter 12.
-/

public section

open scoped TensorProduct

/-! ### Splitting by a separably closed extension -/

namespace IsSimpleRing

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (A : Type*) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- *A separably closed extension splits a central simple algebra.* If $`L / K` is a field extension
with {lean}`L` separably closed and {lean}`A` is a finite-dimensional central simple
{lean}`K`-algebra, then $`L \otimes_{K} A` is a full matrix algebra over {lean}`L`, and its size
$`n` records the dimension of {lean}`A` as $`\operatorname{finrank}(K, A) = n^2`.

Centrality of {lean}`A` over {lean}`K` is what makes the scalar extension simple; simplicity of
{lean}`A` alone does not suffice. The standard witness is $`A = \mathbb{C}` over $`K = \mathbb{R}`,
whose scalar extension $`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}` is a product of two copies of
$`\mathbb{C}`; the shadow of that failure which is checked in this file is that
{lean}`Module.finrank ℝ ℂ = 2` is not a perfect square.

This is the private engine of the two public statements it splits into: the matrix size is a perfect
square root of the dimension ({forward}`IsSimpleRing.isSquare_finrank`) and is therefore the degree,
so the splitting is stated downstream with the size named exactly, by
{forward}`IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed`, rather than
existentially quantified. -/
private theorem exists_algEquiv_matrix_baseChange_of_isSepClosed [IsSepClosed L] :
    ∃ (n : ℕ) (_ : NeZero n), Module.finrank K A = n ^ 2 ∧
      Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) := by
  obtain ⟨n, hn, -, ⟨e⟩⟩ := exists_algEquiv_matrix_of_isSepClosed L (L ⊗[K] A)
  exact ⟨n, hn, TauCeti.Algebra.finrank_eq_sq_of_algEquiv_matrix K A L e, ⟨e⟩⟩

omit [FiniteDimensional K A] in
/-- *The dimension of a finite-dimensional central simple algebra is a perfect square.*

No finiteness hypothesis is needed: for an infinite-dimensional algebra {name}`Module.finrank` is
the junk value $`0 = 0 \cdot 0`. For a finite-dimensional one, base change to an algebraic closure
of {lean}`K` splits {lean}`A`, and a full matrix algebra has square dimension. Centrality cannot be
dropped: {lean}`Module.finrank ℝ ℂ = 2`. -/
theorem isSquare_finrank : IsSquare (Module.finrank K A) := by
  by_cases h : FiniteDimensional K A
  · obtain ⟨n, -, hrank, -⟩ :=
      exists_algEquiv_matrix_baseChange_of_isSepClosed K (AlgebraicClosure K) A
    exact ⟨n, by rw [hrank, sq]⟩
  · exact ⟨0, by simp [Module.finrank_of_not_finite h]⟩

end IsSimpleRing

namespace TauCeti

/-! ### The degree -/

namespace Algebra

variable (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]

/-- The *degree* of a central simple {lean}`K`-algebra {lean}`A`: the square root of
{lean}`Module.finrank K A`, which is a perfect square by {name}`IsSimpleRing.isSquare_finrank`.
Equivalently, the size of the matrix algebra that {lean}`A` becomes over a separably closed
extension of {lean}`K` ({forward}`IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed`).

This is defined for an arbitrary {lean}`K`-algebra. The characteristic property
{forward}`TauCeti.Algebra.deg_eq_of_finrank_eq_sq` fixes the value whenever the dimension is a
square, with or without central simplicity; on an algebra whose dimension is not a square,
{name}`Nat.sqrt` rounds down and the value carries no meaning. -/
noncomputable def deg : ℕ := Nat.sqrt (Module.finrank K A)

variable {K A}

/-- The characteristic property of the degree: a {lean}`K`-algebra of dimension $`n^2` has degree
{lean}`n`. Every lemma below that computes a degree is derived from this one, rather than by
unfolding {name}`TauCeti.Algebra.deg`. -/
theorem deg_eq_of_finrank_eq_sq {n : ℕ} (h : Module.finrank K A = n ^ 2) : deg K A = n := by
  rw [deg, h, Nat.sqrt_eq']

/-- Algebras of the same dimension have the same degree, even over different base fields. The
degree being an integer square root, this needs no squareness: it transports the definition rather
than computing a degree from {name}`TauCeti.Algebra.deg_eq_of_finrank_eq_sq`. -/
theorem deg_eq_of_finrank_eq {L B : Type*} [Field L] [Ring B] [Algebra L B]
    (h : Module.finrank L B = Module.finrank K A) : deg L B = deg K A := by
  rw [deg, deg, h]

/-- Two isomorphic {lean}`K`-algebras have the same degree. -/
theorem deg_eq_of_algEquiv {B : Type*} [Ring B] [Algebra K B] (e : A ≃ₐ[K] B) :
    deg K A = deg K B :=
  deg_eq_of_finrank_eq e.toLinearEquiv.finrank_eq

variable (K A)

@[simp]
theorem deg_self : deg K K = 1 :=
  deg_eq_of_finrank_eq_sq (by simp)

/-- Passing to the opposite algebra does not change the dimension, so $`A \otimes_{K} A^{mop}` has
dimension {lean}`(Module.finrank K A) ^ 2`. This is the count that turns injectivity of the Azumaya
map into surjectivity in {module -checked}`TauCeti.Algebra.CentralSimple.Opposite`,
{lean}`Module.End K A` having the same dimension, and it is where the matrix size in
{name (scope := "TauCeti.Algebra.CentralSimple.Opposite")}`TauCeti.Algebra.tensorOpAlgEquivMatrix`
comes from: a dimension, not a degree.

No finiteness hypothesis is needed: if {lean}`A` is infinite-dimensional both sides are $`0`. -/
theorem finrank_tensorProduct_mulOpposite :
    Module.finrank K (A ⊗[K] Aᵐᵒᵖ) = Module.finrank K A ^ 2 := by
  rw [Module.finrank_tensorProduct, ← (MulOpposite.opLinearEquiv K (M := A)).finrank_eq, sq]

/-- The degree of $`A \otimes_{K} A^{mop}` is the dimension of {lean}`A`. For {lean}`A` central
simple this is the square of the degree of {lean}`A` ({forward}`TauCeti.Algebra.deg_sq`), and it is
the degree-level shadow of
{name (scope := "TauCeti.Algebra.CentralSimple.Opposite")}`TauCeti.Algebra.tensorOpAlgEquivMatrix`:
the reason the matrix size there is {lean}`Module.finrank K A` rather than
{lean}`TauCeti.Algebra.deg K A`.

As with the dimension count it rests on, no hypothesis on {lean}`A` is needed: the dimension of
$`A \otimes_{K} A^{mop}` is a square for every {lean}`K`-algebra, and that alone pins the degree.

Not a {tactic}`simp` lemma: as soon as {lean}`A` is central simple and finite-dimensional, so is
$`A^{mop}`, and then {forward}`TauCeti.Algebra.deg_tensorProduct` already rewrites the left-hand
side, to {lean}`TauCeti.Algebra.deg K A * TauCeti.Algebra.deg K Aᵐᵒᵖ`. Marking this one
{tactic}`simp` too would leave {tactic}`simp` with two different normal forms for the same term. -/
theorem deg_tensorProduct_mulOpposite : deg K (A ⊗[K] Aᵐᵒᵖ) = Module.finrank K A :=
  deg_eq_of_finrank_eq_sq (finrank_tensorProduct_mulOpposite K A)

section Nontrivial

variable [Nontrivial A] [FiniteDimensional K A]

/-- A nonzero finite-dimensional algebra has positive degree. Central simplicity is not needed:
positive dimension already forces a positive integer square root. -/
theorem deg_pos : 0 < deg K A :=
  Nat.sqrt_pos.mpr Module.finrank_pos

/-- A nonzero finite-dimensional algebra has nonzero degree. -/
@[simp]
theorem deg_ne_zero : deg K A ≠ 0 :=
  (deg_pos K A).ne'

end Nontrivial

section CentralSimple

variable [Algebra.IsCentral K A] [IsSimpleRing A]

/-- The dimension of a central simple algebra is the square of its degree. For an
infinite-dimensional algebra both sides are $`0`, so no finiteness hypothesis is needed. -/
@[simp]
theorem deg_sq : deg K A ^ 2 = Module.finrank K A := by
  obtain ⟨n, hn⟩ := IsSimpleRing.isSquare_finrank K A
  rw [deg_eq_of_finrank_eq_sq (n := n) (by rw [hn, sq]), hn, sq]

/-- The degree is multiplicative under tensor product: this is the degree-level shadow of the fact
that central simple {lean}`K`-algebras are closed under $`\otimes_{K}`. -/
@[simp]
theorem deg_tensorProduct (B : Type*) [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] :
    deg K (A ⊗[K] B) = deg K A * deg K B :=
  deg_eq_of_finrank_eq_sq <| by
    rw [Module.finrank_tensorProduct, ← deg_sq K A, ← deg_sq K B]; ring

/-- Passing to $`n \times n` matrices multiplies the degree by {lean}`n`. -/
@[simp]
theorem deg_matrix (n : ℕ) : deg K (Matrix (Fin n) (Fin n) A) = n * deg K A :=
  deg_eq_of_finrank_eq_sq <| by
    rw [Module.finrank_matrix, Fintype.card_fin, ← deg_sq K A]; ring

end CentralSimple

variable {K A}

/-- The degree read off a matrix presentation: if {lean}`A` is $`n \times n` matrices over a central
simple {lean}`K`-algebra {lean}`D` then {lean}`deg K A = n * deg K D`. Fed the central division
algebra {lean}`D` of {name}`IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing`, this is the
degree of a Wedderburn presentation; note that {lean}`A` itself carries no hypotheses here, since
they are inherited through the isomorphism. -/
theorem deg_eq_mul_deg_of_algEquiv_matrix {n : ℕ} {D : Type*} [Ring D] [Algebra K D]
    [Algebra.IsCentral K D] [IsSimpleRing D]
    (e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D) : deg K A = n * deg K D := by
  rw [deg_eq_of_algEquiv e, deg_matrix]

end Algebra

end TauCeti

namespace IsSimpleRing

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (A : Type*) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- A separably closed extension $`L / K` splits a finite-dimensional central simple
{lean}`K`-algebra {lean}`A` into matrices of size exactly {lean}`TauCeti.Algebra.deg K A`. -/
theorem nonempty_algEquiv_matrix_baseChange_of_isSepClosed [IsSepClosed L] :
    Nonempty (L ⊗[K] A ≃ₐ[L]
      Matrix (Fin (TauCeti.Algebra.deg K A)) (Fin (TauCeti.Algebra.deg K A)) L) := by
  obtain ⟨n, -, hrank, he⟩ := exists_algEquiv_matrix_baseChange_of_isSepClosed K L A
  rwa [TauCeti.Algebra.deg_eq_of_finrank_eq_sq hrank]

end IsSimpleRing

namespace TauCeti

/-! ### Worked examples -/

section Examples

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable (K : Type*) [Field K] (n : ℕ)

/-- A full matrix algebra has degree its size. -/
example : Algebra.deg K (Matrix (Fin n) (Fin n) K) = n := by
  rw [Algebra.deg_matrix, Algebra.deg_self, mul_one]

/-- The real quaternions are a central division algebra of degree `2`. -/
example : Algebra.deg ℝ ℍ[ℝ] = 2 :=
  Algebra.deg_eq_of_finrank_eq_sq (by rw [Quaternion.finrank_eq_four]; norm_num)

/-- The perfect-square theorem applies to the real quaternions: both `Algebra.IsCentral` and
`IsSimpleRing` are found by instance search. -/
example : IsSquare (Module.finrank ℝ ℍ[ℝ]) := IsSimpleRing.isSquare_finrank ℝ ℍ[ℝ]

/-- The negative control for `IsSimpleRing.isSquare_finrank`: `ℂ` is a simple,
finite-dimensional `ℝ`-algebra of dimension `2`, which is not a perfect square. So centrality is
doing real work in that theorem; `ℂ` is exactly the `ℝ`-algebra it excludes. -/
example : ¬ IsSquare (Module.finrank ℝ ℂ) := by
  rw [Complex.finrank_real_complex]
  exact Nat.prime_two.prime.not_isSquare

end Examples

end TauCeti
