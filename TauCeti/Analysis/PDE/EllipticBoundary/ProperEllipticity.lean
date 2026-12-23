/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Analysis.Polynomial.UpperRootCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Triple
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Topology.Algebra.MvPolynomial.DirectionalOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Proper ellipticity of scalar symbols

Let $`P` be a complex homogeneous polynomial of degree $`k` in the variables $`\sigma`, the
principal symbol of a scalar linear differential operator with constant coefficients written with
$`D = -i\partial`. It is _elliptic_ when $`P(\xi) \ne 0` for every real $`\xi \ne 0`. For linearly
independent real vectors $`\xi` and $`\zeta`, the one-variable polynomial
$`\tau \mapsto P(\xi + \tau\zeta)` then has degree $`k`, with leading coefficient $`P(\zeta)`, and
no real root, since $`\xi + \tau\zeta \ne 0` ({forward}`TauCeti.eval_aeval_C_add_C_mul_X_ne_zero`).
The operator is _properly elliptic_ when, for all such $`\xi` and $`\zeta`, exactly half of these
$`k` roots lie in the upper half-plane. The number of roots in the upper half-plane is the number of
boundary conditions an elliptic boundary problem for the operator takes, which is why it must not
depend on the pair $`(\xi, \zeta)`.

This file proves that proper ellipticity is automatic in two cases.

* *Real coefficients* ({forward}`TauCeti.two_mul_upperRootCount_of_im_coeff_eq_zero`): the roots of
  $`P(\xi + \tau\zeta)` come in conjugate pairs.
* *Dimension three and higher* ({forward}`TauCeti.two_mul_upperRootCount_of_three_le`): when
  $`\sigma` has at least three elements, $`(\xi, \zeta)` and $`(\xi, -\zeta)` are joined by a path
  of linearly independent pairs, rotating $`\zeta` to $`-\zeta` through a third independent
  direction. Along it no root crosses the real axis, so the number of roots in the upper half-plane
  is constant ({name}`Polynomial.upperRootCount_eq_of_isPreconnected`). Replacing $`\zeta` by
  $`-\zeta` replaces $`\tau` by $`-\tau` and exchanges the two half-planes, so each holds half of
  the roots.

In the plane both cases are sharp. Bitsadze's operator $`\partial_{\bar z}^2 = -(D_x + iD_y)^2 / 4`
on $`\mathbb{C} = \mathbb{R}^2` has the symbol $`-(\xi_0 + i\xi_1)^2 / 4`
({forward}`TauCeti.bitsadzeSymbol`), with complex coefficients. It is elliptic
({forward}`TauCeti.eval_bitsadzeSymbol_ne_zero`), but for linearly independent $`\xi, \zeta` the
double root of $`P(\xi + \tau\zeta)` lies in the upper or the lower half-plane according to the
orientation of the pair $`(\xi, \zeta)` ({forward}`TauCeti.upperRootCount_aeval_bitsadzeSymbol`), so
it is not properly elliptic. On the line through $`(\xi, 0)` in the direction $`(0, 1)`, normal to
the boundary $`y = 0`, the restriction is {forward}`TauCeti.bitsadzeNormalSymbol` at $`\xi`, namely
$`(\tau - i\xi)^2 / 4`, with the double root $`i\xi`
({forward}`TauCeti.upperRootCount_bitsadzeNormalSymbol`).

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
* A. V. Bitsadze, *On the uniqueness of solutions of the Dirichlet problem for elliptic partial
  differential equations*, Uspekhi Mat. Nauk 3 (1948), 211–212.
* J. Wloka, B. Rowley, B. Lawruk, _Boundary value problems for elliptic systems_, Cambridge
  University Press (1995), Chapter 9.
-/

public section

open Polynomial Topology

namespace TauCeti

variable {σ : Type*}

/-- *No real roots.* If the symbol {lean}`P` is elliptic and $`\xi, \zeta` are linearly independent,
then $`\tau \mapsto P(\xi + \tau\zeta)` has no real root. -/
theorem eval_aeval_C_add_C_mul_X_ne_zero {P : MvPolynomial σ ℂ}
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) (τ : ℝ) :
    (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).eval (τ : ℂ) ≠ 0 := by
  rw [MvPolynomial.eval_aeval_C_add_C_mul_X]
  have hne : ξ + τ • ζ ≠ 0 := fun h ↦
    one_ne_zero (LinearIndependent.pair_iff.1 hξζ 1 τ (by rwa [one_smul])).1
  have hpt : ((fun i ↦ (ξ i : ℂ)) + (τ : ℂ) • fun i ↦ (ζ i : ℂ)) = fun i ↦ ((ξ + τ • ζ) i : ℂ) := by
    ext i
    simp
  rw [hpt]
  exact hell _ hne

/-- If the symbol {lean}`P` is elliptic and $`\xi, \zeta` are linearly independent, then
$`P(\zeta) \ne 0`: the leading coefficient of $`\tau \mapsto P(\xi + \tau\zeta)` is nonzero. -/
theorem eval_ne_zero_of_linearIndependent {P : MvPolynomial σ ℂ}
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    MvPolynomial.eval (fun i ↦ (ζ i : ℂ)) P ≠ 0 :=
  hell ζ (by simpa using hξζ.ne_zero 1)

/-- *Real coefficients.* If the elliptic symbol {lean}`P`, homogeneous of degree {lean}`k`, has real
coefficients, then for linearly independent $`\xi, \zeta` exactly $`k / 2` roots of
$`\tau \mapsto P(\xi + \tau\zeta)` lie in the upper half-plane; in particular {lean}`k` is even. -/
theorem two_mul_upperRootCount_of_im_coeff_eq_zero {k : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous k) (hcoeff : ∀ γ, (P.coeff γ).im = 0)
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    2 * (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).upperRootCount = k := by
  rw [two_mul_upperRootCount_of_map_conj_eq ?_ (eval_aeval_C_add_C_mul_X_ne_zero hell hξζ),
    MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP _
      (eval_ne_zero_of_linearIndependent hell hξζ)]
  -- conjugating the coefficients fixes `P` and the real points `ξ, ζ`
  have hPconj : MvPolynomial.map (starRingEnd ℂ) P = P := by
    ext γ
    rw [MvPolynomial.coeff_map]
    exact Complex.conj_eq_iff_im.2 (hcoeff γ)
  rw [MvPolynomial.map_aeval_C_add_C_mul_X, hPconj]
  simp

/-- *Dimension three and higher.* If the elliptic symbol {lean}`P`, homogeneous of degree {lean}`k`,
is a polynomial in at least three variables, then for linearly independent $`\xi, \zeta` exactly
$`k / 2` roots of $`\tau \mapsto P(\xi + \tau\zeta)` lie in the upper half-plane; in particular
{lean}`k` is even. -/
theorem two_mul_upperRootCount_of_three_le [Fintype σ] (hd : 3 ≤ Fintype.card σ) {k : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous k)
    (hell : ∀ ξ : σ → ℝ, ξ ≠ 0 → MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P ≠ 0)
    {ξ ζ : σ → ℝ} (hξζ : LinearIndependent ℝ ![ξ, ζ]) :
    2 * (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P).upperRootCount = k := by
  -- a third direction `w` independent of `ξ` and `ζ`
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_lt (Submodule.lt_top_of_finrank_lt_finrank
    (s := Submodule.span ℝ (Set.range ![ξ, ζ])) <| by
      rw [finrank_span_eq_card hξζ, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega)
  have htriple : LinearIndependent ℝ ![ξ, ζ, w] := by
    convert linearIndependent_finSnoc.2 ⟨hξζ, hw⟩ using 1
    ext i
    fin_cases i <;> simp
  -- rotating `ζ` to `-ζ` in the plane of `ζ` and `w` keeps the pair independent
  set ζs : ℝ → σ → ℝ := fun s ↦ Real.cos s • ζ + Real.sin s • w with hζs
  have hind (s : ℝ) : LinearIndependent ℝ ![ξ, ζs s] :=
    htriple.pair_smul_add_smul <| by
      by_contra! h
      simpa [h.1, h.2] using Real.sin_sq_add_cos_sq s
  have hell' (s : ℝ) : MvPolynomial.eval (fun i ↦ (ζs s i : ℂ)) P ≠ 0 :=
    eval_ne_zero_of_linearIndependent hell (hind s)
  -- the number of roots in the upper half-plane is constant along the rotation
  have hconst := upperRootCount_eq_of_isPreconnected (S := Set.univ) (n := k)
    (F := fun s ↦ MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζs s i : ℂ) * X) P)
    isPreconnected_univ
    (fun _ _ i _ ↦ ((MvPolynomial.continuous_coeff_aeval_C_add_C_mul_X P i).comp
      (f := fun s ↦ ((fun j ↦ (ξ j : ℂ)), fun j ↦ (ζs s j : ℂ))) <| by
        simp only [hζs]
        fun_prop).continuousAt)
    (fun s _ ↦ Filter.Eventually.of_forall fun s ↦ by
      rw [degree_eq_natDegree (MvPolynomial.aeval_C_add_C_mul_X_ne_zero_of_isHomogeneous hP _
        (hell' s)), MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP _ (hell' s)])
    (fun s _ ↦ eval_aeval_C_add_C_mul_X_ne_zero hell (hind s))
    (Set.mem_univ 0) (Set.mem_univ Real.pi)
  -- at the ends of the rotation the polynomials are `p(τ)` and `p(-τ)`
  set p := MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) P
  have hcomp : p.comp (-X) =
      MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζs Real.pi i : ℂ) * X) P := by
    rw [MvPolynomial.aeval_C_add_C_mul_X_comp_neg_X]
    simp [hζs]
  simp only [hζs, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at hconst
  rw [← hcomp, upperRootCount_comp_neg_X] at hconst
  rw [two_mul, ← MvPolynomial.natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hP
    (fun i ↦ (ξ i : ℂ)) (eval_ne_zero_of_linearIndependent hell hξζ),
    ← upperRootCount_add_lowerRootCount (eval_aeval_C_add_C_mul_X_ne_zero hell hξζ)]
  exact congrArg (p.upperRootCount + ·) hconst

/-! ### Bitsadze's operator -/

/-- The principal symbol $`-(\xi_0 + i\xi_1)^2 / 4` of Bitsadze's operator
$`\partial_{\bar z}^2 = -(D_x + iD_y)^2 / 4` on $`\mathbb{C} = \mathbb{R}^2`, with
$`D = -i\partial`. -/
noncomputable def bitsadzeSymbol : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (-1 / 4) * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ 2

/-- Unfolding {name}`TauCeti.bitsadzeSymbol`. -/
theorem bitsadzeSymbol_def : bitsadzeSymbol = MvPolynomial.C (-1 / 4) *
    (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ 2 :=
  (rfl)

/-- The value of Bitsadze's symbol at a point {lean}`ξ` of $`\mathbb{C}^2`. -/
@[simp]
theorem eval_bitsadzeSymbol (ξ : Fin 2 → ℂ) :
    MvPolynomial.eval ξ bitsadzeSymbol = -(ξ 0 + Complex.I * ξ 1) ^ 2 / 4 := by
  simp only [bitsadzeSymbol_def, map_mul, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  ring

/-- Bitsadze's symbol is homogeneous of degree $`2`, the order of $`\partial_{\bar z}^2`. -/
theorem isHomogeneous_bitsadzeSymbol : bitsadzeSymbol.IsHomogeneous 2 := by
  have h := ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).add
    ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).C_mul Complex.I)).pow 2
  simpa [bitsadzeSymbol_def] using (MvPolynomial.isHomogeneous_C (Fin 2) (-1 / 4 : ℂ)).mul h

/-- Bitsadze's operator is elliptic: its symbol vanishes at no real $`\xi \ne 0`. -/
theorem eval_bitsadzeSymbol_ne_zero {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) :
    MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) bitsadzeSymbol ≠ 0 := by
  rw [eval_bitsadzeSymbol]
  refine div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 fun h ↦ hξ ?_)) (by norm_num)
  have h0 : ξ 0 = 0 := by simpa using congrArg Complex.re h
  have h1 : ξ 1 = 0 := by simpa using congrArg Complex.im h
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Bitsadze's operator is not properly elliptic: the double root $`\tau` of $`P(\xi + \tau\zeta)`
lies in the upper half-plane when the pair $`(\xi, \zeta)` is positively oriented and in the lower
one when it is negatively oriented. When $`\xi, \zeta` are linearly dependent the root is real, or
there is none if $`\zeta = 0`; in all cases but the first the count is $`0`. -/
theorem upperRootCount_aeval_bitsadzeSymbol (ξ ζ : Fin 2 → ℝ) :
    (MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) bitsadzeSymbol).upperRootCount =
      if 0 < ξ 0 * ζ 1 - ξ 1 * ζ 0 then 2 else 0 := by
  set a : ℂ := ξ 0 + Complex.I * ξ 1
  set b : ℂ := ζ 0 + Complex.I * ζ 1
  have hP : MvPolynomial.aeval (fun i ↦ C (ξ i : ℂ) + C (ζ i : ℂ) * X) bitsadzeSymbol =
      C (-1 / 4) * (C a + C b * X) ^ 2 := by
    simp only [bitsadzeSymbol_def, map_mul, map_pow, map_add, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      a, b]
    ring
  rw [hP]
  by_cases hb : b = 0
  · have h0 : ζ 0 = 0 := by simpa [b] using congrArg Complex.re hb
    have h1 : ζ 1 = 0 := by simpa [b] using congrArg Complex.im hb
    rw [hb, map_zero, zero_mul, add_zero, ← C_pow, ← C_mul, upperRootCount_C]
    simp [h0, h1]
  · have hlin : C a + C b * X = C b * (X - C (-a / b)) := by
      have hba : b * (-a / b) = -a := by field_simp
      rw [mul_sub, ← C_mul, hba, C_neg]
      ring
    have hnorm : 0 < Complex.normSq b := Complex.normSq_pos.2 hb
    have him : (-a / b).im = (ξ 0 * ζ 1 - ξ 1 * ζ 0) / Complex.normSq b := by
      simp only [Complex.div_im, Complex.neg_im, Complex.neg_re, Complex.add_im, Complex.add_re,
        Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, a, b]
      ring
    rw [hlin, mul_pow, ← mul_assoc, ← C_pow, ← C_mul,
      upperRootCount_C_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)), upperRootCount_pow,
      upperRootCount_X_sub_C]
    simp only [him, div_pos_iff_of_pos_right hnorm]
    split_ifs <;> rfl

/-- Bitsadze's symbol on the line normal to the boundary $`y = 0`: the polynomial
$`(\tau - i\xi)^2 / 4` in $`\tau`, for the tangential frequency {lean}`ξ`. It is the restriction of
{name}`TauCeti.bitsadzeSymbol` to the line through $`(\xi, 0)` in the direction $`(0, 1)`
({forward}`TauCeti.aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol`). -/
noncomputable def bitsadzeNormalSymbol (ξ : ℝ) : ℂ[X] :=
  C (1 / 4 : ℂ) * (X - C (Complex.I * ξ)) ^ 2

/-- Unfolding {name}`TauCeti.bitsadzeNormalSymbol`. -/
theorem bitsadzeNormalSymbol_def (ξ : ℝ) :
    bitsadzeNormalSymbol ξ = C (1 / 4 : ℂ) * (X - C (Complex.I * ξ)) ^ 2 :=
  (rfl)

/-- The value of Bitsadze's normal symbol at {lean}`z` is $`(z - i\xi)^2 / 4`. -/
@[simp]
theorem eval_bitsadzeNormalSymbol (ξ : ℝ) (z : ℂ) :
    (bitsadzeNormalSymbol ξ).eval z = (z - Complex.I * ξ) ^ 2 / 4 := by
  simp [bitsadzeNormalSymbol_def, div_eq_inv_mul]

/-- Restricting Bitsadze's symbol to the line through $`(\xi, 0)` in the direction $`(0, 1)` gives
$`(\tau - i\xi)^2 / 4 = -(\xi + i\tau)^2 / 4`. -/
theorem aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol (ξ : ℝ) :
    MvPolynomial.aeval (fun i ↦ C ((![ξ, 0] : Fin 2 → ℝ) i : ℂ) +
      C ((![0, 1] : Fin 2 → ℝ) i : ℂ) * X) bitsadzeSymbol = bitsadzeNormalSymbol ξ := by
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq, C_neg, C_1]
  simp only [bitsadzeSymbol_def, bitsadzeNormalSymbol_def, map_mul, map_pow, map_add,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
    C_0, C_1, zero_mul, add_zero, one_mul, neg_div, C_neg]
  linear_combination (-C (1 / 4 : ℂ) * (C (ξ : ℂ) ^ 2 + X ^ 2)) * hI

/-- Bitsadze's normal symbol vanishes at no real {lean}`τ` unless $`\xi = \tau = 0`. -/
theorem eval_bitsadzeNormalSymbol_ne_zero {ξ τ : ℝ} (h : ξ ≠ 0 ∨ τ ≠ 0) :
    (bitsadzeNormalSymbol ξ).eval (τ : ℂ) ≠ 0 := by
  rw [← aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol, MvPolynomial.eval_aeval_C_add_C_mul_X]
  have hpt : ((fun i ↦ ((![ξ, 0] : Fin 2 → ℝ) i : ℂ)) +
      (τ : ℂ) • fun i ↦ ((![0, 1] : Fin 2 → ℝ) i : ℂ)) = fun i ↦ ((![ξ, τ] : Fin 2 → ℝ) i : ℂ) := by
    ext i
    fin_cases i <;> simp
  rw [hpt]
  refine eval_bitsadzeSymbol_ne_zero fun hz ↦ ?_
  rcases h with h | h
  · exact h (by simpa using congrFun hz 0)
  · exact h (by simpa using congrFun hz 1)

/-- The double root $`i\xi` of Bitsadze's normal symbol lies in the upper half-plane for $`\xi > 0`
and in the lower one for $`\xi < 0`, so the number of roots in the upper half-plane is $`2` or $`0`.
-/
theorem upperRootCount_bitsadzeNormalSymbol (ξ : ℝ) :
    (bitsadzeNormalSymbol ξ).upperRootCount = if 0 < ξ then 2 else 0 := by
  rw [← aeval_bitsadzeSymbol_eq_bitsadzeNormalSymbol, upperRootCount_aeval_bitsadzeSymbol]
  simp

end TauCeti
