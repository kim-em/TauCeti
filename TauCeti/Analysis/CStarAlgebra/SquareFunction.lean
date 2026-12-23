/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.CauchySchwarz
import scripts.DocRoles

set_option doc.verso true

/-!
# Column and row square functions in C⋆-algebras

For a finite family $`a : \iota \to A` in a non-unital C⋆-algebra $`A` with its
{name}`StarOrderedRing` order,
$`\operatorname{columnSquare}(a) = \left(\sum_k \operatorname{star}(a(k)) \, a(k)\right)^{1/2}` and
$`\operatorname{rowSquare}(a) = \left(\sum_k a(k) \, \operatorname{star}(a(k))\right)^{1/2}`. This
file develops their positivity, uniqueness, star duality, algebraic symmetries, C⋆-norm formulas,
and operator Cauchy–Schwarz inequality.

## Main declarations

* {forward}`TauCeti.columnSquare`, {forward}`TauCeti.rowSquare`: column and row square functions.
* {forward}`TauCeti.columnSquare_eq_of_mul_self`, {forward}`TauCeti.rowSquare_eq_of_mul_self`:
  uniqueness from square.
* {forward}`TauCeti.columnSquare_extend_zero`, {forward}`TauCeti.rowSquare_extend_zero`,
  {forward}`TauCeti.columnSquare_single`, {forward}`TauCeti.rowSquare_single`: zero-extension and
  singleton laws.
* {forward}`TauCeti.norm_columnSquare`, {forward}`TauCeti.norm_rowSquare`: C⋆-norm formulas.
* {forward}`TauCeti.norm_sum_mul_le_norm_rowSquare_mul_norm_columnSquare`: operator Cauchy–Schwarz.

## References

* E. C. Lance, _Hilbert C⋆-Modules: A Toolkit for Operator Algebraists_, CUP, 1995, Ch. 1.
* G. Pisier and Q. Xu, _Non-commutative $`L^p`-spaces_, _Handbook of the Geometry of Banach Spaces_,
  Vol. 2, North-Holland, 2003, §2.
-/

public section

noncomputable section

open scoped BigOperators ComplexStarModule

namespace TauCeti

variable {ι A : Type*} [Fintype ι] [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The column square function $`\left(\sum_k \operatorname{star}(a(k)) \, a(k)\right)^{1/2}` of a
finite family. -/
def columnSquare (a : ι → A) : A := CFC.sqrt (∑ k, star (a k) * a k)

/-- Unfolding definition of {name}`columnSquare`. -/
theorem columnSquare_def (a : ι → A) : columnSquare a = CFC.sqrt (∑ k, star (a k) * a k) := (rfl)

/-- The row square function $`\left(\sum_k a(k) \, \operatorname{star}(a(k))\right)^{1/2}` of a
finite family. -/
def rowSquare (a : ι → A) : A := CFC.sqrt (∑ k, a k * star (a k))

/-- Unfolding definition of {name}`rowSquare`. -/
theorem rowSquare_def (a : ι → A) : rowSquare a = CFC.sqrt (∑ k, a k * star (a k)) := (rfl)

/-- {lean}`columnSquare a` is nonnegative in the C⋆-algebra order. -/
theorem columnSquare_nonneg (a : ι → A) : 0 ≤ columnSquare a := CFC.sqrt_nonneg _

grind_pattern columnSquare_nonneg => columnSquare a

/-- {lean}`rowSquare a` is nonnegative in the C⋆-algebra order. -/
theorem rowSquare_nonneg (a : ι → A) : 0 ≤ rowSquare a := CFC.sqrt_nonneg _

grind_pattern rowSquare_nonneg => rowSquare a

/-- {lean}`columnSquare a` is self-adjoint. -/
theorem isSelfAdjoint_columnSquare (a : ι → A) : IsSelfAdjoint (columnSquare a) :=
  (columnSquare_nonneg a).isSelfAdjoint

/-- {lean}`rowSquare a` is self-adjoint. -/
theorem isSelfAdjoint_rowSquare (a : ι → A) : IsSelfAdjoint (rowSquare a) :=
  (rowSquare_nonneg a).isSelfAdjoint

/-- The adjoint of {lean}`columnSquare a` is {lean}`columnSquare a`. -/
@[simp] theorem star_columnSquare (a : ι → A) : star (columnSquare a) = columnSquare a :=
  (isSelfAdjoint_columnSquare a).star_eq

/-- The adjoint of {lean}`rowSquare a` is {lean}`rowSquare a`. -/
@[simp] theorem star_rowSquare (a : ι → A) : star (rowSquare a) = rowSquare a :=
  (isSelfAdjoint_rowSquare a).star_eq

/-- Squaring {lean}`columnSquare a` recovers {lean}`∑ k, star (a k) * a k`. -/
@[simp] theorem columnSquare_mul_self (a : ι → A) :
    columnSquare a * columnSquare a = ∑ k, star (a k) * a k :=
  CFC.sqrt_mul_sqrt_self _ (Finset.sum_nonneg fun k _ => star_mul_self_nonneg (a k))

/-- Squaring {lean}`rowSquare a` recovers {lean}`∑ k, a k * star (a k)`. -/
@[simp] theorem rowSquare_mul_self (a : ι → A) :
    rowSquare a * rowSquare a = ∑ k, a k * star (a k) :=
  CFC.sqrt_mul_sqrt_self _ (Finset.sum_nonneg fun k _ => mul_star_self_nonneg (a k))

/-- Uniqueness of {name}`columnSquare`: any nonnegative square root of {lean}`∑ k, star (a k) * a k`
equals {lean}`columnSquare a`. -/
theorem columnSquare_eq_of_mul_self {a : ι → A} {b : A}
    (hsq : b * b = ∑ k, star (a k) * a k) (hb : 0 ≤ b) : columnSquare a = b :=
  CFC.sqrt_unique hsq hb

/-- Uniqueness of {name}`rowSquare`: any nonnegative square root of {lean}`∑ k, a k * star (a k)`
equals {lean}`rowSquare a`. -/
theorem rowSquare_eq_of_mul_self {a : ι → A} {b : A}
    (hsq : b * b = ∑ k, a k * star (a k)) (hb : 0 ≤ b) : rowSquare a = b :=
  CFC.sqrt_unique hsq hb

/-- The row square function of {lean}`a` is the column square function of
{lean}`fun k => star (a k)`. -/
theorem rowSquare_eq_columnSquare_star (a : ι → A) :
    rowSquare a = columnSquare (fun k => star (a k)) := by simp [rowSquare_def, columnSquare_def]

/-- The column square function of {lean}`a` is the row square function of
{lean}`fun k => star (a k)`. -/
theorem columnSquare_eq_rowSquare_star (a : ι → A) :
    columnSquare a = rowSquare (fun k => star (a k)) := by simp [rowSquare_def, columnSquare_def]

/-- At $`0`, {name}`columnSquare` vanishes. -/
@[simp] theorem columnSquare_zero : columnSquare (0 : ι → A) = 0 := by simp [columnSquare_def]

/-- At $`0`, {name}`rowSquare` vanishes. -/
@[simp] theorem rowSquare_zero : rowSquare (0 : ι → A) = 0 := by simp [rowSquare_def]

/-- On an empty index type, {name}`columnSquare` vanishes. -/
@[simp] theorem columnSquare_of_isEmpty [IsEmpty ι] (a : ι → A) : columnSquare a = 0 := by
  simp [columnSquare_def]

/-- On an empty index type, {name}`rowSquare` vanishes. -/
@[simp] theorem rowSquare_of_isEmpty [IsEmpty ι] (a : ι → A) : rowSquare a = 0 := by
  simp [rowSquare_def]

/-- {name}`columnSquare` is invariant under negation. -/
@[simp] theorem columnSquare_neg (a : ι → A) : columnSquare (-a) = columnSquare a := by
  simp [columnSquare_def]

/-- {name}`rowSquare` is invariant under negation. -/
@[simp] theorem rowSquare_neg (a : ι → A) : rowSquare (-a) = rowSquare a := by simp [rowSquare_def]

/-- {name}`columnSquare` is absolutely homogeneous under complex scalar multiplication. -/
theorem columnSquare_smul (c : ℂ) (a : ι → A) : columnSquare (c • a) = ‖c‖ • columnSquare a := by
  refine columnSquare_eq_of_mul_self ?_ (smul_nonneg (norm_nonneg c) (columnSquare_nonneg a))
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, columnSquare_mul_self, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Pi.smul_apply, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.coe_smul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- {name}`rowSquare` is absolutely homogeneous under complex scalar multiplication. -/
theorem rowSquare_smul (c : ℂ) (a : ι → A) : rowSquare (c • a) = ‖c‖ • rowSquare a := by
  rw [rowSquare_eq_columnSquare_star, rowSquare_eq_columnSquare_star, ← Pi.star_def, star_smul,
    Pi.star_def, columnSquare_smul, norm_star]

/-- Reindexing a family along an equivalence preserves {name}`columnSquare`. -/
theorem columnSquare_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (a : ι → A) :
    columnSquare (a ∘ e) = columnSquare a := by
  simp only [columnSquare_def, Function.comp_apply]
  rw [Fintype.sum_equiv e _ (fun i => star (a i) * a i) fun _ => rfl]

/-- Reindexing a family along an equivalence preserves {name}`rowSquare`. -/
theorem rowSquare_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (a : ι → A) :
    rowSquare (a ∘ e) = rowSquare a := by
  simp only [rowSquare_def, Function.comp_apply]
  rw [Fintype.sum_equiv e _ (fun i => a i * star (a i)) fun _ => rfl]

/-- Extending a family by zero along an injection preserves {name}`columnSquare`. -/
theorem columnSquare_extend_zero {κ : Type*} [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (a : κ → A) :
    columnSquare (Function.extend f a 0) = columnSquare a := by
  classical
  simp only [columnSquare_def]
  congr 1
  refine (Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) fun k => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]
    simp
  · rw [hf.extend_apply]

/-- Extending a family by zero along an injection preserves {name}`rowSquare`. -/
theorem rowSquare_extend_zero {κ : Type*} [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (a : κ → A) :
    rowSquare (Function.extend f a 0) = rowSquare a := by
  have hstar : (fun i => star (Function.extend f a 0 i)) =
      Function.extend f (fun k => star (a k)) 0 :=
    funext fun i => by
      simpa [Function.comp_def, ← Pi.zero_def] using Function.apply_extend star (g := a) f 0 i
  rw [rowSquare_eq_columnSquare_star, hstar, columnSquare_extend_zero hf,
    ← rowSquare_eq_columnSquare_star]

/-- Padding a family with zeros preserves {name}`columnSquare`. -/
@[simp] theorem columnSquare_sumElim_zero {κ : Type*} [Fintype κ] (a : ι → A) :
    columnSquare (Sum.elim a (0 : κ → A)) = columnSquare a := by
  simp [columnSquare_def, Fintype.sum_sum_type]

/-- Padding a family with zeros preserves {name}`rowSquare`. -/
@[simp] theorem rowSquare_sumElim_zero {κ : Type*} [Fintype κ] (a : ι → A) :
    rowSquare (Sum.elim a (0 : κ → A)) = rowSquare a := by
  simp [rowSquare_def, Fintype.sum_sum_type]

/-- On a single-element index type, {lean}`columnSquare a` equals
{lean}`CFC.sqrt (star (a default) * a default)`. -/
@[simp] theorem columnSquare_unique [Unique ι] (a : ι → A) :
    columnSquare a = CFC.sqrt (star (a default) * a default) := by
  simp [columnSquare_def]

/-- On a single-element index type, {lean}`rowSquare a` equals
{lean}`CFC.sqrt (a default * star (a default))`. -/
@[simp] theorem rowSquare_unique [Unique ι] (a : ι → A) :
    rowSquare a = CFC.sqrt (a default * star (a default)) := by
  simp [rowSquare_def]

/-- The {name}`columnSquare` of a single-entry family {name}`Pi.single` at $`i` with value $`x` is
{lean}`CFC.sqrt (star x * x)`. -/
@[simp] theorem columnSquare_single [DecidableEq ι] (i : ι) (x : A) :
    columnSquare (Pi.single i x) = CFC.sqrt (star x * x) := by
  simp [columnSquare_def, Pi.single_apply]

/-- The {name}`rowSquare` of a single-entry family {name}`Pi.single` at $`i` with value $`x` is
{lean}`CFC.sqrt (x * star x)`.
-/
@[simp] theorem rowSquare_single [DecidableEq ι] (i : ι) (x : A) :
    rowSquare (Pi.single i x) = CFC.sqrt (x * star x) := by
  simp [rowSquare_def, Pi.single_apply]

/-- Flipping signs by $`\delta : \iota \to \mathbb{Z}^x` preserves {name}`columnSquare`. -/
@[simp] theorem columnSquare_units_smul (δ : ι → ℤˣ) (a : ι → A) :
    columnSquare (fun k => δ k • a k) = columnSquare a := by
  simp only [columnSquare_def]; congr 1
  exact Finset.sum_congr rfl fun k _ => by rcases Int.units_eq_one_or (δ k) with h | h <;> simp [h]

/-- Flipping signs by $`\delta : \iota \to \mathbb{Z}^x` preserves {name}`rowSquare`. -/
@[simp] theorem rowSquare_units_smul (δ : ι → ℤˣ) (a : ι → A) :
    rowSquare (fun k => δ k • a k) = rowSquare a := by
  simp only [rowSquare_def]; congr 1
  exact Finset.sum_congr rfl fun k _ => by rcases Int.units_eq_one_or (δ k) with h | h <;> simp [h]

/-- The norm of {lean}`columnSquare a` is {lean}`√‖∑ k, star (a k) * a k‖`. -/
theorem norm_columnSquare (a : ι → A) : ‖columnSquare a‖ = √‖∑ k, star (a k) * a k‖ :=
  CFC.norm_sqrt _ (Finset.sum_nonneg fun k _ => star_mul_self_nonneg (a k))

/-- The norm of {lean}`rowSquare a` is {lean}`√‖∑ k, a k * star (a k)‖`. -/
theorem norm_rowSquare (a : ι → A) : ‖rowSquare a‖ = √‖∑ k, a k * star (a k)‖ :=
  CFC.norm_sqrt _ (Finset.sum_nonneg fun k _ => mul_star_self_nonneg (a k))

/-- Squaring {lean}`‖columnSquare a‖` gives {lean}`‖∑ k, star (a k) * a k‖`. -/
theorem norm_columnSquare_sq (a : ι → A) : ‖columnSquare a‖ ^ 2 = ‖∑ k, star (a k) * a k‖ := by
  rw [norm_columnSquare, Real.sq_sqrt (norm_nonneg _)]

/-- Squaring {lean}`‖rowSquare a‖` gives {lean}`‖∑ k, a k * star (a k)‖`. -/
theorem norm_rowSquare_sq (a : ι → A) : ‖rowSquare a‖ ^ 2 = ‖∑ k, a k * star (a k)‖ := by
  rw [norm_rowSquare, Real.sq_sqrt (norm_nonneg _)]

/-- Each entry of {lean}`a` is bounded in norm by {lean}`‖columnSquare a‖`. -/
theorem norm_apply_le_norm_columnSquare (a : ι → A) (i : ι) : ‖a i‖ ≤ ‖columnSquare a‖ := by
  rw [norm_columnSquare, ← Real.sqrt_sq (norm_nonneg (a i)), sq, ← CStarRing.norm_star_mul_self]
  exact Real.sqrt_le_sqrt <| CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (Finset.single_le_sum (fun k _ => star_mul_self_nonneg (a k)) (Finset.mem_univ i))
    (star_mul_self_nonneg (a i))

/-- Each entry of {lean}`a` is bounded in norm by {lean}`‖rowSquare a‖`. -/
theorem norm_apply_le_norm_rowSquare (a : ι → A) (i : ι) : ‖a i‖ ≤ ‖rowSquare a‖ := by
  simpa only [rowSquare_eq_columnSquare_star, norm_star] using
    norm_apply_le_norm_columnSquare (fun k => star (a k)) i

/-- {lean}`columnSquare a = 0` if and only if $`a = 0`. -/
@[simp] theorem columnSquare_eq_zero_iff {a : ι → A} : columnSquare a = 0 ↔ a = 0 :=
  ⟨fun h => funext fun i => norm_le_zero_iff.mp <|
    (norm_apply_le_norm_columnSquare a i).trans_eq (by rw [h, norm_zero]),
   fun h => h ▸ columnSquare_zero⟩

/-- {lean}`rowSquare a = 0` if and only if $`a = 0`. -/
@[simp] theorem rowSquare_eq_zero_iff {a : ι → A} : rowSquare a = 0 ↔ a = 0 :=
  ⟨fun h => funext fun i => norm_le_zero_iff.mp <|
    (norm_apply_le_norm_rowSquare a i).trans_eq (by rw [h, norm_zero]),
   fun h => h ▸ rowSquare_zero⟩

/-- *Operator Cauchy–Schwarz inequality* in a non-unital C⋆-algebra:
{lean}`‖∑ k, a k * b k‖ ≤ ‖rowSquare a‖ * ‖columnSquare b‖`. -/
theorem norm_sum_mul_le_norm_rowSquare_mul_norm_columnSquare (a b : ι → A) :
    ‖∑ k, a k * b k‖ ≤ ‖rowSquare a‖ * ‖columnSquare b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, norm_rowSquare_sq, norm_columnSquare_sq]
  exact Finset.norm_sum_mul_sq_le Finset.univ a b

end TauCeti
