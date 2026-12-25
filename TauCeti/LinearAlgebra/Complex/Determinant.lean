/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.LinearAlgebra.Complex.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Real determinants of complex and real-linear maps

The real determinant of a real-linear endomorphism of the complex plane is the two-by-two
determinant of its values at $`1` and $`I` in the basis $`(1,I)`.

The real determinant of a complex-linear endomorphism of a complex module is the squared modulus
of its complex determinant ({forward}`LinearMap.det_restrictScalars_eq_normSq`). In particular it is
nonnegative, and positive for complex-linear automorphisms; this is why complex-linear maps
preserve real orientations. On a finite-dimensional complex vector space it is positive exactly
for the injective complex-linear endomorphisms
({forward}`LinearMap.det_restrictScalars_pos_iff_injective`).

Two complex numbers $`\omega_1`, $`\omega_2` are linearly independent over $`\mathbb{R}` exactly
when their real determinant, the oriented area
$`\operatorname{Im}(\operatorname{conj}(\omega_1, \omega_2))` of the parallelogram they span, is
nonzero ({forward}`TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero`). Passing to the real
combinations $`a \omega_1 + b \omega_2`, $`c \omega_1 + d \omega_2` multiplies this oriented area by
the determinant $`a d - b c` ({forward}`TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add`), so a
change of basis with nonzero determinant keeps the pair independent
({forward}`TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add_ne_zero`). Oriented areas also give the
coordinates of any $`x` in the frame $`u, v` ({forward}`TauCeti.im_mul_conj_mul`).

For a real-linear map $`L : E \to \mathbb{C}` on a complex module, the oriented area
$`\operatorname{Im}(\operatorname{conj}(L(\xi), L, I \cdot \xi))` is the real determinant of
$`w \mapsto L (w \cdot \xi)`, the restriction of $`L` to the complex line through $`\xi`. If $`L` is
onto and its kernel is not a complex subspace, this area is negative for some $`\xi`
({forward}`TauCeti.exists_im_conj_mul_apply_I_smul_neg`). For a real-linear map $`L` of
$`\mathbb{C}` itself, the oriented area of the images of $`c` and $`I c` is $`\det L` times $`|c|^2`
({forward}`LinearMap.im_conj_apply_mul_apply_I_mul`). Consequently, if $`E` is split into two copies
of $`\mathbb{C}` by $`\mathit{Du}` and $`W` intertwining $`I` with some $`J_0`, a real-linear
$`L : E \to \mathbb{C}` vanishing on the line $`\mathit{Du}` whose oriented area at some vector is
positive has positive determinant on the normal line $`W`
({forward}`TauCeti.det_comp_pos_of_im_conj_mul_pos`).

## Provenance

{forward}`TauCeti.im_mul_conj_mul` is adapted from the source's lemma on the Riemann form of a
period pair (file [src/Lib/CM/Sigma/Basic.lean][Basic]) in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). There it is stated for the Riemann form of a period pair; here it is the underlying
identity for arbitrary $`u, v, x \in \mathbb{C}`.

{forward}`TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero` specialises Mathlib's
basis-determinant criterion {name}`Module.Basis.is_basis_iff_det` to {name}`Complex.basisOneI`,
identifying that determinant with Mathlib's oriented area {name}`Complex.areaForm`.

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace LinearMap

/-- The real determinant of a map on the complex plane, expressed in the basis $`(1,I)`. -/
theorem det_complex (L : ℂ →ₗ[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- The real determinant of a complex-linear endomorphism is the squared modulus of its complex
determinant. -/
theorem det_restrictScalars_eq_normSq (f : E →ₗ[ℂ] E) :
    (f.restrictScalars ℝ).det = Complex.normSq f.det := by
  rw [det_restrictScalars, Algebra.norm_complex_apply]

/-- The real determinant of a complex-linear endomorphism is nonnegative. -/
theorem det_restrictScalars_nonneg (f : E →ₗ[ℂ] E) : 0 ≤ (f.restrictScalars ℝ).det := by
  rw [det_restrictScalars_eq_normSq]
  exact Complex.normSq_nonneg _

/-- A complex-linear endomorphism with nonzero complex determinant has positive real
determinant. -/
theorem det_restrictScalars_pos {f : E →ₗ[ℂ] E} (hf : f.det ≠ 0) :
    0 < (f.restrictScalars ℝ).det := by
  rw [det_restrictScalars_eq_normSq]
  exact Complex.normSq_pos.mpr hf

/-- A complex-linear endomorphism of a finite-dimensional complex vector space has positive real
determinant exactly when it is injective. -/
theorem det_restrictScalars_pos_iff_injective [Module.Finite ℂ E] {f : E →ₗ[ℂ] E} :
    0 < (f.restrictScalars ℝ).det ↔ Function.Injective f := by
  rw [det_restrictScalars_eq_normSq, Complex.normSq_pos, ne_eq, det_eq_zero_iff_ker_ne_bot,
    not_not, ker_eq_bot]

/-- Negating a real-linear endomorphism of a complex module does not change its real
determinant, because the real dimension is even. -/
theorem det_neg_of_complex (f : E →ₗ[ℝ] E) : (-f).det = f.det := by
  rw [← neg_one_smul ℝ f, det_smul, TauCeti.finrank_real_eq_two_mul_finrank_complex,
    (even_two_mul _).neg_one_pow, one_mul]

end LinearMap

namespace LinearEquiv

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- A complex-linear automorphism has positive real determinant. -/
theorem det_restrictScalars_pos (f : E ≃ₗ[ℂ] E) :
    0 < LinearMap.det (f.restrictScalars ℝ : E →ₗ[ℝ] E) :=
  LinearMap.det_restrictScalars_pos (f := (f : E →ₗ[ℂ] E)) f.isUnit_det'.ne_zero

end LinearEquiv

namespace TauCeti

open Complex ComplexConjugate

attribute [local instance] Complex.finrank_real_complex_fact

/-- Two complex numbers {lean}`ω₁`, {lean}`ω₂` are linearly independent over $`\mathbb{R}` exactly
when the oriented area $`\operatorname{Im}(\operatorname{conj}(\omega_1, \omega_2))` of the
parallelogram they span is nonzero. -/
theorem linearIndependent_pair_iff_im_conj_mul_ne_zero {ω₁ ω₂ : ℂ} :
    LinearIndependent ℝ ![ω₁, ω₂] ↔ (conj ω₁ * ω₂).im ≠ 0 := by
  -- The basis-determinant criterion `Module.Basis.is_basis_iff_det` for `Complex.basisOneI`,
  -- whose determinant is the oriented area by `Complex.areaForm`; spanning follows from
  -- independence by `LinearIndependent.span_eq_top_of_card_eq_finrank`.
  have hD : basisOneI.det ![ω₁, ω₂] = (conj ω₁ * ω₂).im := by
    rw [← Complex.areaForm, Complex.orientation.areaForm_to_volumeForm,
      Complex.orientation.volumeForm_robust orthonormalBasisOneI rfl, toBasis_orthonormalBasisOneI]
  rw [← hD, ← isUnit_iff_ne_zero, ← Module.Basis.is_basis_iff_det, and_iff_left_of_imp]
  exact fun h ↦ h.span_eq_top_of_card_eq_finrank (by simp)

/-- Swapping which factor is conjugated negates the imaginary part:
$`\operatorname{Im}(u \operatorname{conj}(v)) = -\operatorname{Im}(\operatorname{conj}(u) v)`. -/
theorem im_mul_conj_eq_neg_im_conj_mul (u v : ℂ) : (u * conj v).im = -(conj u * v).im := by
  rw [← conj_im, map_mul, conj_conj]

/-- *Coordinates by oriented areas.* For $`u, v, x \in \mathbb{C}`:
$`\operatorname{Im}(u \operatorname{conj}(v)) x = \operatorname{Im}(x \operatorname{conj}(v)) u - \operatorname{Im}(x \operatorname{conj}(u)) v`.
-/
theorem im_mul_conj_mul (u v x : ℂ) :
    ((u * conj v).im : ℂ) * x = (x * conj v).im * u - (x * conj u).im * v := by
  apply Complex.ext <;> simp <;> ring

/-- *The orientation of a change of basis.* For real numbers $`a, b, c, d`,
$`\operatorname{Im}(\operatorname{conj}(a \omega_1 + b \omega_2) (c \omega_1 + d \omega_2)) = (a d - b c) \operatorname{Im}(\operatorname{conj}(\omega_1) \omega_2)`.
-/
theorem im_conj_ofReal_mul_add_mul_ofReal_mul_add {ω₁ ω₂ : ℂ} (a b c d : ℝ) :
    (conj (a * ω₁ + b * ω₂) * (c * ω₁ + d * ω₂)).im = (a * d - b * c) * (conj ω₁ * ω₂).im := by
  simp only [← real_smul]
  rw [← Complex.areaForm, ← Complex.areaForm]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Orientation.areaForm_apply_self]
  rw [Complex.orientation.areaForm_swap ω₂ ω₁]
  ring

/-- *A change of basis keeps a basis linearly independent.* If $`\omega_1, \omega_2` are linearly
independent over $`\mathbb{R}` and the real numbers $`a, b, c, d` satisfy $`a d - b c \ne 0`, then
$`a \omega_1 + b \omega_2` and $`c \omega_1 + d \omega_2` are linearly independent over
$`\mathbb{R}`. -/
theorem im_conj_ofReal_mul_add_mul_ofReal_mul_add_ne_zero {ω₁ ω₂ : ℂ}
    (hω : (conj ω₁ * ω₂).im ≠ 0) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (conj (a * ω₁ + b * ω₂) * (c * ω₁ + d * ω₂)).im ≠ 0 := by
  rw [im_conj_ofReal_mul_add_mul_ofReal_mul_add]
  exact mul_ne_zero hdet hω

section RealLinear

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

/-- *A real-linear map onto $`\mathbb{C}` whose kernel is not a complex subspace reverses a complex
line.* Let $`L : E \to \mathbb{C}` be real-linear and onto, and let {lean}`k` be a vector of its
kernel with {lean}`L (I • k) ≠ 0`. Then some $`\xi` has negative oriented area
$`\operatorname{Im}(\operatorname{conj}(L(\xi), L, I \cdot \xi)) < 0`: the restriction of {lean}`L`
to the complex line through $`\xi`, the map $`w \mapsto L (w \cdot \xi)`, reverses the orientation
of $`\mathbb{C}`. -/
theorem exists_im_conj_mul_apply_I_smul_neg {L : E →ₗ[ℝ] ℂ} (hL : Function.Surjective L) {k : E}
    (hk : L k = 0) (hIk : L (I • k) ≠ 0) : ∃ ξ, (conj (L ξ) * L (I • ξ)).im < 0 := by
  -- Along `ξ = k + t η`, with `L η = I L (I • k)`, the oriented area is
  -- `-t |L (I • k)|² + O(t²)`, which is negative for small `t > 0`.
  set w := L (I • k)
  obtain ⟨η, hη⟩ := hL (I * w)
  set s := L (I • η)
  set n := w.re ^ 2 + w.im ^ 2
  set c := w.re * s.re + w.im * s.im
  have hn : 0 < n := by
    have : w.re ≠ 0 ∨ w.im ≠ 0 := by
      by_contra! h
      exact hIk (Complex.ext h.1 h.2)
    rcases this with h | h <;> positivity
  -- The step `t = n / (|c| + 1)` makes the quadratic term smaller than the linear one.
  set t := n / (|c| + 1)
  have ht : 0 < t := by positivity
  have htc : t * |c| < n := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  refine ⟨k + t • η, ?_⟩
  have h1 : L (k + t • η) = (t : ℂ) * (I * w) := by
    rw [map_add, L.map_smul t η, hk, hη, zero_add, Complex.real_smul]
  have h2 : L (I • (k + t • η)) = w + (t : ℂ) * s := by
    rw [smul_add, smul_comm I t η, map_add, L.map_smul t (I • η), Complex.real_smul]
  rw [h1, h2]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [neg_abs_le c, mul_pos ht ht,
    mul_le_mul_of_nonneg_left (neg_abs_le c) (mul_pos ht ht).le]

end RealLinear

end TauCeti

namespace LinearMap

open Complex ComplexConjugate

/-- *The oriented area of the image of a complex line.* For a real-linear map {lean}`L` of the
complex plane and $`c \in \mathbb{C}`, the oriented area
$`\operatorname{Im}(\operatorname{conj}(L(c), L, I(c)))` of the images of {lean}`c` and $`I c` is
$`\det L` times $`|c|^2`. -/
theorem im_conj_apply_mul_apply_I_mul (L : ℂ →ₗ[ℝ] ℂ) (c : ℂ) :
    (conj (L c) * L (I * c)).im = L.det * normSq c := by
  -- Write `c` and `I c` in the basis `(1, I)` and change the basis of the pair `(L 1, L I)`.
  have h₁ : L c = c.re * L 1 + c.im * L I := by
    simp only [← real_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h₂ : L (I * c) = ((-c.im : ℝ) : ℂ) * L 1 + c.re * L I := by
    simp only [← real_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h₁, h₂, TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add, det_complex, normSq_apply]
  simp only [mul_im, conj_re, conj_im]
  ring

end LinearMap

namespace TauCeti

open Complex ComplexConjugate

/-- *The orientation of the normal part of a map vanishing on a line.* Let
$`\mathit{Du}, W : \mathbb{C} \to E` be real-linear with {lean}`fun ((s, c) : ℂ × ℂ) => Du s + W c`
onto and carrying multiplication by {name}`I` to {lean}`J₀`. If a real-linear
$`L : E \to \mathbb{C}` vanishes on the line {lean}`Du` and carries {lean}`n` and {lean}`J₀ n` to a
positive basis of $`\mathbb{C}`, $`\operatorname{Im}(\operatorname{conj}(L(n), L, J_0(n))) > 0`, for
some {lean}`n` (necessarily off that line), then its normal part $`L \circ W` preserves orientation.
-/
theorem det_comp_pos_of_im_conj_mul_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Du W : ℂ →ₗ[ℝ] E} {J₀ : E →ₗ[ℝ] E} (hDuW : Function.Surjective (Du.coprod W))
    (hJ : ∀ p : ℂ × ℂ, Du.coprod W (I • p) = J₀ (Du.coprod W p)) {L : E →ₗ[ℝ] ℂ}
    (hL : L ∘ₗ Du = 0) {n : E} (hLn : 0 < (conj (L n) * L (J₀ n)).im) : 0 < (L ∘ₗ W).det := by
  obtain ⟨⟨s, c⟩, rfl⟩ := hDuW n
  have hLDu (t : ℂ) : L (Du t) = 0 := by simpa using LinearMap.congr_fun hL t
  rw [← hJ] at hLn
  simp only [LinearMap.coprod_apply, map_add, hLDu, zero_add, Prod.smul_snd, smul_eq_mul] at hLn
  have h := (L ∘ₗ W).im_conj_apply_mul_apply_I_mul c
  simp only [LinearMap.comp_apply] at h
  rw [h] at hLn
  exact pos_of_mul_pos_left hLn (Complex.normSq_nonneg c)

end TauCeti
