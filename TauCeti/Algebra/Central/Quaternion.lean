/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Matrix.Basic
import TauCeti.Algebra.Quaternion.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The centre of the Hamilton quaternions

The Hamilton quaternions $`\mathbb{H}[R]` over a commutative ring $`R` are the free $`R`-module on
$`1, i, j, k` with $`i^2 = j^2 = k^2 = -1`. This file computes their centre, and deduces that
$`\mathbb{H}[R]` is a _central_ $`R`-algebra whenever $`2` is a regular element of $`R`. Over
$`\mathbb{R}` this makes $`\mathbb{H}[\mathbb{R}]` a central simple $`\mathbb{R}`-algebra, since a
division ring is a simple ring; the file closes by showing that this central simple algebra is not
split, that is, not isomorphic to a matrix algebra over $`R`.

The computation runs through {forward}`TauCeti.Quaternion.commute_iff`, which says that two
quaternions commute exactly when $`2` annihilates the three coordinates of the cross product of
their imaginary parts. That criterion holds over an arbitrary commutative ring, with no regularity
assumption: in characteristic two $`\mathbb{H}[R]` really is commutative, and the criterion records
that degeneration rather than excluding it.

## Main results

* {forward}`TauCeti.Quaternion.commute_iff`: two quaternions commute iff $`2` annihilates the cross
  product of their imaginary parts, and {forward}`TauCeti.Quaternion.commute_iff'`, its classical
  form for $`2` regular: two quaternions commute iff the cross product of their imaginary parts
  vanishes, that is, iff the three $`2 \times 2` minors of the pair of imaginary parts all vanish.
  Over a field that is the statement that the imaginary parts are parallel; over a general
  commutative ring vanishing minors are weaker than one imaginary part being a scalar multiple of
  the other.
* {forward}`TauCeti.Quaternion.mem_center_iff`: a quaternion is central iff $`2` annihilates each of
  its three imaginary coordinates.
* {forward}`TauCeti.Quaternion.center_eq_bot`: if $`2` is left regular in $`R`, the centre of
  $`\mathbb{H}[R]` is the image of $`R`; {forward}`TauCeti.Quaternion.mem_center_iff_im_eq_zero`
  says equivalently that the central quaternions are those with vanishing imaginary part, and
  {forward}`TauCeti.Quaternion.forall_mul_comm_iff_im_eq_zero` restates this as commuting with every
  quaternion.
* {forward}`TauCeti.Quaternion.forall_sub_mul_eq_zero_iff` and
  {forward}`TauCeti.Quaternion.forall_mul_sub_eq_zero_iff`: when $`\mathbb{H}[R]` has no zero
  divisors (for instance over a linearly ordered commutative ring), a commutator with $`x`
  multiplied by a fixed $`c` vanishes identically iff $`c = 0` or $`x` is real.
* {forward}`TauCeti.Quaternion.im_inv_eq_zero_iff`: over a linearly ordered field, $`x^{-1}` is real
  iff $`x` is.
* {forward}`TauCeti.Quaternion.instIsCentral`: $`\mathbb{H}[R]` is a central $`R`-algebra when $`R`
  has no zero divisors and $`2 \ne 0` in $`R`; in particular $`\mathbb{H}[\mathbb{R}]` is a central
  $`\mathbb{R}`-algebra.
* {forward}`TauCeti.Quaternion.isEmpty_algEquiv_matrix`: when $`R` is nontrivial and
  $`\mathbb{H}[R]` has no zero divisors, $`\mathbb{H}[R]` is not isomorphic to a matrix algebra of
  any size, so over a field for which $`\mathbb{H}[R]` is a division ring its Brauer class is
  nontrivial.

## Implementation notes

The Hamilton computation here is for $`\operatorname{Quaternion}(R) = \mathbb{H}[R]`, with
$`i^2 = j^2 = k^2 = -1`. The centre genuinely depends on the structure constants, and the general
algebra need not be central even over $`\mathbb{R}`. For instance in
$`\mathbb{H}[\mathbb{R}, 0, 0, 0]` the products of $`k` with each imaginary unit all vanish
($`i \cdot k = k \cdot i = 0`, $`j \cdot k = k \cdot j = 0` and $`k \cdot k = 0`), so $`k` is a
central element outside the image of $`\mathbb{R}`; the other products of imaginary units are not
all zero there, since $`i \cdot j = k` and $`j \cdot i = -k`.

The regularity hypothesis of {forward (full := TauCeti.Quaternion.center_eq_bot)}`center_eq_bot` is
carried as {name}`IsLeftRegular` for $`2` in $`R`, which is exactly what the proof consumes.
{forward (full := TauCeti.Quaternion.instIsCentral)}`instIsCentral` restates it with the typeclass
assumptions {name}`NoZeroDivisors` for $`R` and {name}`NeZero` for $`2` in $`R` so that instance
search can discharge it, as it does for $`R = \mathbb{R}`. Conversely, if $`\mathbb{H}[R]` itself
has no zero divisors then $`2` is automatically left regular in $`R`, since $`(r + r i)^2 = 2 r^2 i`
({name}`Quaternion.isLeftRegular_two`); the results stated with a
{name}`NoZeroDivisors` instance on $`\mathbb{H}[R]` use this.

## References

The centrality of $`\mathbb{H}` and the nonsplitting statement are the two halves of the classical
computation of the Brauer group of $`\mathbb{R}`; see for instance P. Gille and T. Szamuely,
_Central Simple Algebras and Galois Cohomology_, CUP (2006), §1.1 and §2.1.
-/

public section

open scoped Quaternion

namespace TauCeti

namespace Quaternion

section CommRing

variable {R : Type*} [CommRing R] {x y : ℍ[R]}

/-- *Two quaternions commute exactly when $`2` annihilates the cross product of their imaginary
parts.* The real part of a commutator always vanishes, and its three imaginary coordinates are
twice the coordinates of the cross product $`\operatorname{Im} x \times \operatorname{Im} y`.

No regularity assumption on $`2` is made, so the statement also covers characteristic two, where
$`\mathbb{H}[R]` is commutative and all three conditions hold vacuously. -/
theorem commute_iff :
    Commute x y ↔
      2 * (x.imJ * y.imK - x.imK * y.imJ) = 0 ∧
        2 * (x.imK * y.imI - x.imI * y.imK) = 0 ∧
        2 * (x.imI * y.imJ - x.imJ * y.imI) = 0 := by
  simp only [_root_.commute_iff_eq, _root_.Quaternion.ext_iff, _root_.Quaternion.re_mul,
    _root_.Quaternion.imI_mul, _root_.Quaternion.imJ_mul, _root_.Quaternion.imK_mul]
  constructor
  · rintro ⟨-, hI, hJ, hK⟩
    exact ⟨by linear_combination hI, by linear_combination hJ, by linear_combination hK⟩
  · rintro ⟨hI, hJ, hK⟩
    exact ⟨by ring, by linear_combination hI, by linear_combination hJ, by linear_combination hK⟩

/-- *Two quaternions commute exactly when the cross product of their imaginary parts vanishes*, once
$`2` is a left regular element of {lean}`R`. This is the classical form of
{name}`TauCeti.Quaternion.commute_iff`: two quaternions commute precisely when the three
$`2 \times 2` minors of their imaginary parts vanish. Over a field that says the imaginary parts are
parallel, but over a general commutative ring vanishing minors do not force one imaginary part to be
a scalar multiple of the other. -/
theorem commute_iff' (h2 : IsLeftRegular (2 : R)) :
    Commute x y ↔
      x.imJ * y.imK = x.imK * y.imJ ∧
        x.imK * y.imI = x.imI * y.imK ∧
        x.imI * y.imJ = x.imJ * y.imI := by
  have key : ∀ a c : R, 2 * (a - c) = 0 ↔ a = c := fun a c ↦
    ⟨fun h ↦ sub_eq_zero.mp (h2 (by simpa using h)), fun h ↦ by simp [h]⟩
  rw [commute_iff, key, key, key]

/-- *A quaternion is central exactly when $`2` annihilates each of its imaginary coordinates.*
Commuting with $`i` and with $`j` already forces all three conditions, and conversely those
conditions make the cross product criterion of {name}`TauCeti.Quaternion.commute_iff` hold against
every quaternion. -/
@[simp]
theorem mem_center_iff :
    x ∈ Subalgebra.center R ℍ[R] ↔ 2 * x.imI = 0 ∧ 2 * x.imJ = 0 ∧ 2 * x.imK = 0 := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h
    -- Test `x` against `i` and against `j`.
    have hi : Commute x (⟨0, 1, 0, 0⟩ : ℍ[R]) := (h ⟨0, 1, 0, 0⟩).symm
    have hj : Commute x (⟨0, 0, 1, 0⟩ : ℍ[R]) := (h ⟨0, 0, 1, 0⟩).symm
    obtain ⟨-, hi₂, hi₃⟩ := commute_iff.mp hi
    obtain ⟨-, -, hj₃⟩ := commute_iff.mp hj
    -- Reduce the coordinates of the two literal quaternions `i` and `j`.
    dsimp only at hi₂ hi₃ hj₃
    refine ⟨by linear_combination hj₃, by linear_combination -hi₃, by linear_combination hi₂⟩
  · rintro ⟨hI, hJ, hK⟩ z
    refine (commute_iff.mpr ⟨?_, ?_, ?_⟩).symm.eq
    · linear_combination z.imK * hJ - z.imJ * hK
    · linear_combination z.imI * hK - z.imK * hI
    · linear_combination z.imJ * hI - z.imI * hJ

/-- *The centre of $`\mathbb{H}[R]` is the image of {lean}`R`* as soon as $`2` is a left regular
element of {lean}`R`. -/
theorem center_eq_bot (h2 : IsLeftRegular (2 : R)) :
    Subalgebra.center R ℍ[R] = ⊥ := by
  refine le_antisymm (fun x hx ↦ Algebra.mem_bot.mpr ⟨x.re, ?_⟩) bot_le
  obtain ⟨hI, hJ, hK⟩ := mem_center_iff.mp hx
  ext <;> simp [h2.mul_left_eq_zero_iff.mp hI, h2.mul_left_eq_zero_iff.mp hJ,
    h2.mul_left_eq_zero_iff.mp hK]

/-- *A quaternion is central exactly when its imaginary part vanishes*, as soon as $`2` is a left
regular element of {lean}`R`. -/
theorem mem_center_iff_im_eq_zero (h2 : IsLeftRegular (2 : R)) :
    x ∈ Subalgebra.center R ℍ[R] ↔ x.im = 0 := by
  rw [center_eq_bot h2, Algebra.mem_bot]
  refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ _root_.Quaternion.im_coe r, fun h ↦ ⟨x.re, ?_⟩⟩
  simpa [h] using _root_.Quaternion.re_add_im x

/-- *A quaternion commutes with every quaternion exactly when its imaginary part vanishes*, as
soon as $`2` is a left regular element of {lean}`R`. -/
theorem forall_mul_comm_iff_im_eq_zero (h2 : IsLeftRegular (2 : R)) :
    (∀ y, x * y = y * x) ↔ x.im = 0 := by
  rw [← mem_center_iff_im_eq_zero h2, Subalgebra.mem_center_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- *The Hamilton quaternions are a central algebra.* Over a commutative ring with no zero divisors
in which $`2 \ne 0`, the centre of $`\mathbb{H}[R]` is exactly the image of {lean}`R`. Specialized
to $`R = \mathbb{R}` this is the centrality half of the statement that $`\mathbb{H}[\mathbb{R}]` is
a central simple $`\mathbb{R}`-algebra. -/
instance instIsCentral [NoZeroDivisors R] [NeZero (2 : R)] : Algebra.IsCentral R ℍ[R] :=
  ⟨(center_eq_bot fun _ _ h ↦ mul_left_cancel₀ (NeZero.ne (2 : R)) h).le⟩

end CommRing

section NoZeroDivisors

variable {R : Type*} [CommRing R] [NoZeroDivisors ℍ[R]]

variable {x c : ℍ[R]}

/-- The commutator with {lean}`x` followed by right multiplication by {lean}`c` vanishes identically
exactly when $`c = 0` or {lean}`x` is real. -/
theorem forall_sub_mul_eq_zero_iff : (∀ y, (x * y - y * x) * c = 0) ↔ c = 0 ∨ x.im = 0 := by
  rw [← forall_mul_comm_iff_im_eq_zero _root_.Quaternion.isLeftRegular_two]
  simp only [mul_eq_zero, sub_eq_zero, forall_or_right, or_comm]

/-- Left multiplication by {lean}`c` of the commutator with {lean}`x` vanishes identically exactly
when $`c = 0` or {lean}`x` is real. -/
theorem forall_mul_sub_eq_zero_iff : (∀ y, c * (y * x - x * y) = 0) ↔ c = 0 ∨ x.im = 0 := by
  rw [← forall_mul_comm_iff_im_eq_zero _root_.Quaternion.isLeftRegular_two]
  simp only [mul_eq_zero, sub_eq_zero, forall_or_left, eq_comm]

variable (R) [Nontrivial R]

/-- *The Hamilton quaternions are not split once they have no zero divisors*: $`\mathbb{H}[R]` is
then not isomorphic, as an {lean}`R`-algebra, to any matrix algebra {lean}`Matrix n n R`. For
{lean}`n` with at least two elements such a matrix algebra has nonzero zero divisors; for {lean}`n`
with at most one element it is commutative, whereas a commutative $`\mathbb{H}[R]` forces $`2 = 0`
in {lean}`R` and then $`(1 + i)^2 = 0`. This applies in particular over a linearly ordered
commutative ring.

Together with {name}`TauCeti.Quaternion.instIsCentral` and the simplicity of a division ring this
says, for a field {lean}`R` over which $`\mathbb{H}[R]` is a division ring, that the Brauer class of
$`\mathbb{H}[R]` is nontrivial; over $`\mathbb{R}` it is the nonidentity element of the Brauer
group. -/
theorem isEmpty_algEquiv_matrix (n : Type*) [Fintype n] :
    IsEmpty (ℍ[R] ≃ₐ[R] Matrix n n R) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  rcases subsingleton_or_nontrivial n with hn | hn
  · -- At most one index: the matrix algebra, hence `ℍ[R]`, is commutative.
    have hcomm (a b : Matrix n n R) : a * b = b * a := by
      ext i j
      obtain rfl := Subsingleton.elim i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ i,
        Fintype.sum_subsingleton _ i, mul_comm]
    have hH (x y : ℍ[R]) : x * y = y * x := f.injective (by rw [map_mul, map_mul, hcomm])
    have := congrArg QuaternionAlgebra.imI
      ((forall_mul_comm_iff_im_eq_zero _root_.Quaternion.isLeftRegular_two).mp
        (hH ⟨0, 1, 0, 0⟩))
    simp at this
  · -- Two distinct diagonal matrix units are nonzero with vanishing product; pulling them back
    -- along `f` contradicts the absence of zero divisors in `ℍ[R]`.
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    have h : f.symm (Matrix.single i i 1) * f.symm (Matrix.single j j 1) = 0 := by
      rw [← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij, map_zero]
    rcases mul_eq_zero.mp h with h | h
    · simpa using congr_fun₂ ((map_eq_zero_iff _ f.symm.injective).mp h) i i
    · simpa using congr_fun₂ ((map_eq_zero_iff _ f.symm.injective).mp h) j j

end NoZeroDivisors

section LinearOrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {x : ℍ[R]}

/-- A quaternion is real exactly when its inverse is. -/
@[simp]
theorem im_inv_eq_zero_iff : x⁻¹.im = 0 ↔ x.im = 0 := by
  simp_rw [← forall_mul_comm_iff_im_eq_zero _root_.Quaternion.isLeftRegular_two, ← commute_iff_eq]
  exact ⟨fun H y ↦ by simpa using (H y).inv_left₀, fun H y ↦ (H y).inv_left₀⟩

end LinearOrderedField

end Quaternion

end TauCeti
