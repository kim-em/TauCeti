/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
import TauCeti.LinearAlgebra.Span.Primitive
import scripts.DocRoles

set_option doc.verso true

/-!
# The content and primitive part of a Weil divisor

The *content* of a Weil divisor $`D = \Sigma_i n_i x_i` is the nonnegative greatest common divisor
$`m = \gcd(n_i)` of its coefficients, and its *primitive part* is the divisor
$`D_{\mathrm{ind}} = \Sigma_i (n_i / m) x_i`, so that $`D = m \cdot D_{\mathrm{ind}}`. The
terminology follows Mathlib's
{name (scope := "Mathlib.RingTheory.Polynomial.Content")}`Polynomial.content` and
{name (scope := "Mathlib.RingTheory.Polynomial.Content")}`Polynomial.primPart` for the coefficients
of a polynomial.

For a divisor of fiber type on a surface, written $`F = \Sigma_i n_i C_i`, the content is the
multiplicity of the fiber and the primitive part is the indecomposable fiber $`F_{\mathrm{ind}}`: a
fiber of a genus-one fibration is a multiple fiber exactly when its content exceeds one. The
primitive part is different from the reduced divisor $`\Sigma_i x_i` with coefficient one on the
support, which is
{name (scope := "TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum")}`TauCeti.AlgebraicGeometry.WeilDivisor.ofFinset`
applied to the support of $`D`: the primitive part of a Kodaira fiber of type $`I_0^*` has content
one, but its central component has coefficient two.

## Main declarations

* {forward_lean (ns := TauCeti.AlgebraicGeometry.WeilDivisor)}`WeilDivisor.content D`: the
  nonnegative gcd of the coefficients, zero exactly for $`D = 0`
  ({forward (full := TauCeti.AlgebraicGeometry.WeilDivisor.content_eq_zero_iff)}`WeilDivisor.content_eq_zero_iff`).
* {forward_lean (ns := TauCeti.AlgebraicGeometry.WeilDivisor)}`WeilDivisor.primPart D`: the
  coefficients divided by the content, so that
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`(D : WeilDivisor X).content • D.primPart = D`
  ({forward (full := TauCeti.AlgebraicGeometry.WeilDivisor.content_smul_primPart)}`WeilDivisor.content_smul_primPart`).
  The primitive part has the same support as $`D` and has content one when $`D` is nonzero
  ({forward (full := TauCeti.AlgebraicGeometry.WeilDivisor.content_primPart)}`WeilDivisor.content_primPart`).
* {forward (full := TauCeti.AlgebraicGeometry.WeilDivisor.primPart_zsmul)}`WeilDivisor.primPart_zsmul`:
  positive multiples have the same primitive part.
* {forward (full := TauCeti.AlgebraicGeometry.WeilDivisor.exists_eq_zsmul_primPart)}`WeilDivisor.exists_eq_zsmul_primPart`:
  a divisor whose coefficients are proportional to those of a nonzero divisor $`D` is an integer
  multiple of {forward_lean (ns := TauCeti.AlgebraicGeometry)}`(D : WeilDivisor X).primPart`.

## References

* M. Schröer, _There is no Enriques surface over the integers_, Ann. of Math. 197 (2023), §3:
  the multiplicity and the indecomposable divisor of a divisor of fiber type.
-/

public section

namespace TauCeti.AlgebraicGeometry.WeilDivisor

variable {X : Type*}

noncomputable section

/-- The *content* of a Weil divisor: the nonnegative greatest common divisor of its
coefficients. For a divisor of fiber type on a surface it is the multiplicity of the fiber. -/
def content (D : WeilDivisor X) : ℤ :=
  D.support.gcd D

/-- The content of a Weil divisor is the gcd of its coefficients on its support. -/
theorem content_def (D : WeilDivisor X) : D.content = D.support.gcd D :=
  (rfl)

/-- Indexing the coefficients by the support subtype gives the same gcd as the content. -/
theorem univ_gcd_support_eq_content (D : WeilDivisor X) :
    Finset.univ.gcd (fun x : D.support ↦ D x) = D.content := by
  rw [content_def, Finset.univ_eq_attach]
  conv_rhs => rw [← Finset.attach_map_val (s := D.support)]
  rw [Finset.gcd, Finset.gcd, Finset.fold_map]
  rfl

/-- The content of a Weil divisor is nonnegative. -/
theorem content_nonneg (D : WeilDivisor X) : 0 ≤ D.content :=
  Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

/-- An integer divides the content of a Weil divisor exactly when it divides every
coefficient. -/
theorem dvd_content_iff {D : WeilDivisor X} {n : ℤ} : n ∣ D.content ↔ ∀ x, n ∣ D x := by
  refine Finset.dvd_gcd_iff.trans ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x ∈ D.support
  · exact h x hx
  · simp [Finsupp.notMem_support_iff.mp hx]

/-- The content of a Weil divisor divides each of its coefficients. -/
theorem content_dvd (D : WeilDivisor X) (x : X) : D.content ∣ D x :=
  dvd_content_iff.mp dvd_rfl x

/-- The natural gcd of the absolute values of the coefficients of a Weil divisor, indexed by the
support subtype, is its content. -/
theorem natCast_univ_gcd_natAbs_support_eq_content (D : WeilDivisor X) :
    ((Finset.univ.gcd fun x : D.support ↦ (D x).natAbs : ℕ) : ℤ) = D.content := by
  refine Int.dvd_antisymm (Int.natCast_nonneg _) (content_nonneg D)
    (dvd_content_iff.mpr fun x ↦ ?_) (Int.dvd_natCast.mpr (Finset.dvd_gcd fun x _ ↦
      Int.natAbs_dvd_natAbs.mpr (content_dvd D x)))
  by_cases hx : x ∈ D.support
  · exact Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun x : D.support ↦ (D x).natAbs)
      (Finset.mem_univ ⟨x, hx⟩))
  · simp [Finsupp.notMem_support_iff.mp hx]

/-- The content of a Weil divisor vanishes exactly for the zero divisor. -/
@[simp]
theorem content_eq_zero_iff {D : WeilDivisor X} : D.content = 0 ↔ D = 0 := by
  rw [content_def, Finset.gcd_eq_zero_iff]
  exact ⟨fun h ↦ Finsupp.ext fun x ↦ by_contra fun hx ↦ (Finsupp.mem_support_iff.mp
    (Finsupp.mem_support_iff.mpr hx)) (h x (Finsupp.mem_support_iff.mpr hx)),
    fun h x _ ↦ by simp [h]⟩

/-- The content of the zero divisor is zero. -/
@[simp]
theorem content_zero : (0 : WeilDivisor X).content = 0 :=
  content_eq_zero_iff.mpr rfl

/-- A nonzero Weil divisor has positive content. -/
theorem content_pos {D : WeilDivisor X} (hD : D ≠ 0) : 0 < D.content :=
  (content_nonneg D).lt_of_ne' (mt content_eq_zero_iff.mp hD)

/-- The content of an integer multiple $`n \cdot D` is $`|n|` times the content of {lean}`D`. -/
@[simp]
theorem content_zsmul (n : ℤ) (D : WeilDivisor X) : (n • D).content = |n| * D.content := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [content_def, content_def, Finsupp.support_smul_eq hn, Int.abs_eq_normalize,
    ← Finset.gcd_mul_left]
  exact Finset.gcd_congr rfl fun x _ ↦ by simp

/-- The *primitive part* of a Weil divisor: its coefficients divided by its content. For a
divisor of fiber type on a surface it is the indecomposable fiber. The primitive part of the zero
divisor is zero. -/
def primPart (D : WeilDivisor X) : WeilDivisor X :=
  Finsupp.mapRange (· / D.content) (Int.zero_ediv _) D

/-- The coefficients of the primitive part are those of {lean}`D` divided by its content. -/
@[simp]
theorem primPart_apply (D : WeilDivisor X) (x : X) : D.primPart x = D x / D.content :=
  (rfl)

/-- A Weil divisor is its content times its primitive part. -/
@[simp]
theorem content_smul_primPart (D : WeilDivisor X) : D.content • D.primPart = D :=
  Finsupp.ext fun x ↦ by simp [Int.mul_ediv_cancel' (content_dvd D x)]

/-- The primitive part of the zero divisor is zero. -/
@[simp]
theorem primPart_zero : (0 : WeilDivisor X).primPart = 0 :=
  Finsupp.ext fun x ↦ by simp

/-- The primitive part of a Weil divisor with content one is the divisor itself. -/
theorem primPart_eq_self_of_content_eq_one {D : WeilDivisor X} (hD : D.content = 1) :
    D.primPart = D :=
  Finsupp.ext fun x ↦ by simp [hD]

/-- A Weil divisor and its primitive part have the same support. -/
@[simp]
theorem support_primPart (D : WeilDivisor X) : D.primPart.support = D.support := by
  rcases eq_or_ne D 0 with rfl | hD
  · rw [primPart_zero]
  conv_rhs => rw [← content_smul_primPart D]
  exact (Finsupp.support_smul_eq (content_pos hD).ne').symm

/-- The primitive part of a Weil divisor vanishes exactly for the zero divisor. -/
@[simp]
theorem primPart_eq_zero_iff {D : WeilDivisor X} : D.primPart = 0 ↔ D = 0 := by
  rw [← Finsupp.support_eq_empty, support_primPart, Finsupp.support_eq_empty]

/-- The primitive part of a nonzero Weil divisor has content one. -/
@[simp]
theorem content_primPart {D : WeilDivisor X} (hD : D ≠ 0) : D.primPart.content = 1 := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hD
  rw [content_def, support_primPart]
  exact Finset.gcd_div_eq_one hx (Finsupp.mem_support_iff.mp hx)

/-- The primitive part of an effective Weil divisor is effective. -/
theorem primPart_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) : 0 ≤ D.primPart :=
  fun x ↦ Int.ediv_nonneg (hD x) (content_nonneg D)

/-- A positive multiple of a Weil divisor has the same primitive part. -/
@[simp]
theorem primPart_zsmul {n : ℤ} (hn : 0 < n) (D : WeilDivisor X) : (n • D).primPart = D.primPart :=
  Finsupp.ext fun x ↦ by
    simp only [primPart_apply, smul_apply, smul_eq_mul, content_zsmul, abs_of_pos hn]
    exact Int.mul_ediv_mul_of_pos _ _ hn

/-- *Uniqueness of the content and the primitive part.* A Weil divisor {lean}`D` is a positive
multiple $`m \cdot E` of a divisor {lean}`E` with content one exactly when {lean}`m` is the content
of {lean}`D` and {lean}`E` is its primitive part. -/
theorem eq_zsmul_iff_eq_content_and_eq_primPart {D E : WeilDivisor X} {m : ℤ} (hm : 0 < m)
    (hE : E.content = 1) : D = m • E ↔ m = D.content ∧ E = D.primPart := by
  refine ⟨?_, fun ⟨hmD, hED⟩ ↦ by rw [hmD, hED, content_smul_primPart]⟩
  rintro rfl
  rw [content_zsmul, abs_of_pos hm, hE, mul_one, primPart_zsmul hm,
    primPart_eq_self_of_content_eq_one hE]
  exact ⟨rfl, rfl⟩

/-- *Vectors proportional to a nonzero divisor.* A vector {lean}`c` on the support of a nonzero
divisor {lean}`D` is proportional to the coefficients of {lean}`D`, that is
$`D(y) \cdot c(x) = D(x) \cdot c(y)` for all $`x` and $`y`, exactly when it is an integer multiple
of the restriction of the primitive part of {lean}`D`. -/
theorem forall_mul_eq_iff_mem_span_primPart {D : WeilDivisor X} (hD : D ≠ 0)
    (c : D.support → ℤ) :
    (∀ x y : D.support, D y * c x = D x * c y) ↔
      c ∈ ℤ ∙ fun x : D.support ↦ D.primPart x := by
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr hD
  simpa only [primPart_apply, univ_gcd_support_eq_content] using
    forall_mul_eq_iff_mem_span_div_gcd (fun x : D.support ↦ D x)
      ⟨⟨x₀, hx₀⟩, Finsupp.mem_support_iff.mp hx₀⟩ c

/-- *Divisors proportional to a nonzero divisor.* If the coefficients of {lean}`E` are proportional
to those of a nonzero divisor {lean}`D`, that is $`D(y) \cdot E(x) = D(x) \cdot E(y)` for all $`x`
and $`y`, then {lean}`E` is an integer multiple of the primitive part of {lean}`D`. -/
theorem exists_eq_zsmul_primPart {D E : WeilDivisor X} (hD : D ≠ 0)
    (h : ∀ x y, D y * E x = D x * E y) : ∃ t : ℤ, E = t • D.primPart := by
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr hD
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    ((forall_mul_eq_iff_mem_span_primPart hD fun x ↦ E x).mp fun x y ↦ h x y)
  refine ⟨t, Finsupp.ext fun x ↦ ?_⟩
  by_cases hx : x ∈ D.support
  · simpa only [Pi.smul_apply, smul_apply, primPart_apply] using
      (congrFun ht ⟨x, hx⟩).symm
  · have hxD := Finsupp.notMem_support_iff.mp hx
    have hxE : E x = 0 := (mul_eq_zero.mp (by simpa [hxD] using h x x₀)).resolve_left
      (Finsupp.mem_support_iff.mp hx₀)
    simp [smul_apply, hxD, hxE]

end

end TauCeti.AlgebraicGeometry.WeilDivisor
