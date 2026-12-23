/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
import TauCeti.Algebra.Field.LinearFractional
import scripts.DocRoles

set_option doc.verso true

/-!
# The Möbius-action conjugation at a positive determinant

Mathlib's {name}`UpperHalfPlane.σ` sends a matrix $`g : \operatorname{GL}(2, \mathbb{R})` to the
automorphism of $`\mathbb{C}` which is the identity when $`\det g` is positive and complex
conjugation otherwise. It is the twist that makes the Möbius action of a negative-determinant matrix
antiholomorphic, and it is carried through the weight-$`k` slash action of a general real matrix.

Positive determinant is the case everything in this project works in — congruence subgroups, the
semigroups $`\Delta_0(N)` of the Hecke theory, and the scaling matrices $`\operatorname{diag}(d, 1)`
all consist of matrices of positive determinant — so the conjugation is invariably trivial and every
computation begins by discharging it. This file names that branch, so $`\sigma` need never be
unfolded by hand.

## Main results

* {forward}`UpperHalfPlane.σ_eq_refl_of_det_pos`:
  {forward_lean (ns := UpperHalfPlane)}`σ g = ContinuousAlgEquiv.refl ℝ ℂ` for $`0 < \det g`.
* {forward}`UpperHalfPlane.smul_eq_smul_of_coe_eq_smul`: matrices in
  $`\operatorname{GL}(2, \mathbb{R})` differing by a nonzero scalar act identically on
  $`\mathbb{H}`.
* {forward}`UpperHalfPlane.ofReal_mul_add_eq_zero_iff`: $`m z + n = 0` for real $`m`, $`n` and
  $`z \in \mathbb{H}` only when $`m = n = 0`, the iff form of Mathlib's
  {name}`UpperHalfPlane.linear_ne_zero`.
* {forward}`UpperHalfPlane.num_sub_smul_mul_denom`: the difference formula
  $`g \cdot z - g \cdot \tau = \det g \cdot (z - \tau) / ((c z + d)(c \tau + d))` for $`\det g > 0`,
  with the denominator of $`g \cdot z` cleared.
* {forward}`UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero`: an upper triangular element
  $`\begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix}` of $`\operatorname{SL}(2, \mathbb{R})` acts
  on $`\mathbb{H}` by $`\tau \mapsto a^2 \cdot \tau + a \cdot b`.
* {forward}`UpperHalfPlane.J_smul_re`, {forward}`UpperHalfPlane.J_smul_im`,
  {forward}`UpperHalfPlane.J_smul_J_smul`: the involution $`J : z \mapsto -\operatorname{conj}(z)`
  negates the real part, preserves the imaginary part, and is an involution of $`\mathbb{H}`.
* {forward}`Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J`,
  {forward}`Matrix.SpecialLinearGroup.J_mul_mapGL`: conjugation by $`J` realizes
  {name (full := Matrix.SpecialLinearGroup.conjJ)}`conjJ` on the image of $`\operatorname{SL}(2, R)`
  in $`\operatorname{GL}(2, \mathbb{R})`.
* {forward}`ModularGroup.sl_smul_set`: the $`\operatorname{SL}(2, \mathbb{Z})`-action on subsets of
  $`\mathbb{H}` is the $`\operatorname{GL}(2, \mathbb{R})`-action along the coercion, the
  pointwise-image counterpart of Mathlib's {name}`ModularGroup.sl_moeb`.
* {forward}`ModularGroup.smul_eq_smul_of_eq_or_eq_neg`: elements of
  $`\operatorname{SL}(2, \mathbb{Z})` that agree up to sign act alike on $`\mathbb{H}`.
* {forward}`Matrix.SpecialLinearGroup.toGL_smul`, {forward}`Matrix.SpecialLinearGroup.mapGL_smul`:
  the $`\operatorname{SL}(2, \mathbb{R})`- and $`\operatorname{SL}(2, R)`-actions on $`\mathbb{H}`
  agree with the $`\operatorname{GL}(2, \mathbb{R})`-action of the underlying matrix, generalizing
  Mathlib's {name}`ModularGroup.sl_moeb`.
* {forward}`Matrix.SpecialLinearGroup.map_intCastRingHom_smul`: an integral matrix acts on
  $`\mathbb{H}` as its image in $`\operatorname{SL}(2, \mathbb{R})`.
* {forward}`UpperHalfPlane.coe_specialLinearGroup_int_apply`: an integral matrix
  {forward_lean}`!![a, b; c, d]` acts on $`\mathbb{H} \subseteq \mathbb{C}` by
  $`\tau \mapsto (a \tau + b) / (c \tau + d)`, its entries cast from $`\mathbb{Z}`.
* {forward}`UpperHalfPlane.num_mul`, {forward}`UpperHalfPlane.moebius_mul`: off the real line, the
  numerator of a raw Möbius transformation is a cocycle like {name}`UpperHalfPlane.denom_cocycle`,
  so raw Möbius transformations compose like their matrices;
  {forward}`UpperHalfPlane.moebius_im_ne_zero`: they keep the imaginary part nonzero.
* {forward}`UpperHalfPlane.σ_apply_of_det_pos`, {forward}`UpperHalfPlane.σ_apply_of_det_neg`: the
  automorphism {forward_lean}`UpperHalfPlane.σ g` is the identity or complex conjugation according
  to the sign of $`\det g`.
* {forward}`Matrix.SpecialLinearGroup.denom_mapGL_mul`: the automorphy factor is a cocycle for the
  $`\operatorname{SL}(2, R)`-action.
* {forward}`ModularGroup.denom_mapGL`: the automorphy factor of
  $`\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})` is
  $`c z + d`.
* {forward}`TauCeti.UpperHalfPlane.transformationLawSubgroup`: by that cocycle law, the elements of
  $`\operatorname{SL}(2, \mathbb{R})` for which a function satisfies the weight-$`k` transformation
  law on all of $`\mathbb{H}` form a subgroup, so that the law need only be checked on generators.
* {forward}`TauCeti.sub_ofReal_ne_zero_of_mem_upperHalfPlaneSet`: a point of the upper half-plane
  differs from every real number.
* {forward}`TauCeti.bijOn_sub_div_sub_upperHalfPlaneSet`: an ordered pair of real prevertices gives
  a fractional-linear bijection of the upper half-plane.
* {forward}`TauCeti.im_neg_one_div_pos`: the inversion $`S : \tau \mapsto -1/\tau` maps a complex
  number with positive imaginary part to one with positive imaginary part.
* {forward}`ModularGroup.re_S_smul`, {forward}`ModularGroup.S_smul_S_smul`: the inversion $`S`
  negates the real part up to a {name}`Complex.normSq` factor, and is an involution of
  $`\mathbb{H}`.
* {forward}`ModularGroup.coe_S_smul`, {forward}`ModularGroup.coe_T_smul`: $`S` and $`T` act on
  $`\mathbb{H} \subseteq \mathbb{C}` by $`\tau \mapsto -1 / \tau` and $`\tau \mapsto \tau + 1`.
* {forward}`ModularGroup.sq_smul_smul_eq_vadd_S_smul_vadd`: for
  $`g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})` with
  $`c \ne 0`, $`c^2 (g \cdot \tau) = a c - 1 / (\tau + d / c)`.

## Provenance

The statement and its role follow AINTLIB's lemma that $`\sigma` is the identity for positive
determinant in the LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean](https://github.com/CBirkbeck/AINTLIB), commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck), where it
discharges the $`\sigma` branch for the Hecke slash action. The proof is written against the current
pin — {name}`if_pos` is deprecated here in favour of {name}`ite_eq_left`.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open UpperHalfPlane

open scoped MatrixGroups Pointwise ComplexConjugate

namespace UpperHalfPlane

/-- The Möbius-action conjugation {name}`σ` is the identity on matrices of positive determinant:
that is the branch its definition picks. On the other branch {name}`σ` is complex conjugation, which
is where the antiholomorphic behaviour of a negative-determinant Möbius transformation comes
from.

The hypothesis is stated with {name}`Matrix.det` of the underlying matrix rather than with the
$`\mathbb{R}^x`-valued {name (full := Matrix.GeneralLinearGroup.det)}`GeneralLinearGroup.det`: the
two agree by {name}`Matrix.GeneralLinearGroup.val_det_apply`, which is {tactic}`simp`, so only this
form is in simp-normal form and only this form makes the lemma usable as a conditional
{tactic}`simp` rule. -/
@[simp]
lemma σ_eq_refl_of_det_pos {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) : σ g = ContinuousAlgEquiv.refl ℝ ℂ :=
  ite_eq_left (by rwa [Matrix.GeneralLinearGroup.val_det_apply])

/-- The $`\operatorname{SL}(2, \mathbb{R})`-action on $`\mathbb{H}` is the
$`\operatorname{GL}(2, \mathbb{R})`-action of the underlying matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.toGL_smul (g : SL(2, ℝ)) (τ : ℍ) :
    Matrix.SpecialLinearGroup.toGL g • τ = g • τ := by
  -- the action is `MulAction.compHom` along `mapGL ℝ`, and `algebraMap ℝ ℝ` is the identity
  have h : Matrix.SpecialLinearGroup.mapGL ℝ g = Matrix.SpecialLinearGroup.toGL g := by
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [MulAction.compHom_smul_def, h]

/-- The $`\operatorname{SL}(2, R)`-action on $`\mathbb{H}` is the
$`\operatorname{GL}(2, \mathbb{R})`-action of its image under
{name}`Matrix.SpecialLinearGroup.mapGL`. -/
theorem _root_.Matrix.SpecialLinearGroup.mapGL_smul {R : Type*} [CommRing R] [Algebra R ℝ]
    (g : SL(2, R)) (τ : ℍ) :
    Matrix.SpecialLinearGroup.mapGL ℝ g • τ = g • τ :=
  (MulAction.compHom_smul_def _ _ _).symm

/-- An integral matrix acts on $`\mathbb{H}` as its image in $`\operatorname{SL}(2, \mathbb{R})`. -/
theorem _root_.Matrix.SpecialLinearGroup.map_intCastRingHom_smul (g : SL(2, ℤ)) (τ : ℍ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g • τ = g • τ := by
  ext1
  simp [coe_specialLinearGroup_apply]

/-- An integral matrix {forward_lean}`!![a, b; c, d]` acts on $`\mathbb{H} \subseteq \mathbb{C}` by
$`\tau \mapsto (a \tau + b) / (c \tau + d)`, its entries cast from $`\mathbb{Z}`:
{name}`coe_specialLinearGroup_apply` at $`R = \mathbb{Z}`. -/
theorem coe_specialLinearGroup_int_apply (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  simp [coe_specialLinearGroup_apply]

/-- The automorphy factor is a cocycle for the $`\operatorname{SL}(2, R)`-action on $`\mathbb{H}`:
$`\operatorname{denom}(a \cdot b, \tau) = \operatorname{denom}(a, b \cdot \tau) \cdot \operatorname{denom}(b, \tau)`.
-/
theorem _root_.Matrix.SpecialLinearGroup.denom_mapGL_mul {R : Type*} [CommRing R] [Algebra R ℝ]
    (a b : SL(2, R)) (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (a * b)) τ =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ a) ((b • τ : ℍ) : ℂ) *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ b) τ := by
  rw [map_mul, denom_cocycle_σ,
    σ_eq_refl_of_det_pos (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp),
    ContinuousAlgEquiv.refl_apply, Matrix.SpecialLinearGroup.mapGL_smul]

/-- At a fixed point {lean}`τ` of {lean}`g`, the automorphy factor of $`g^n` is the {lean}`n`-th
power of that of {lean}`g`, by the cocycle relation
{name}`Matrix.SpecialLinearGroup.denom_mapGL_mul`. -/
theorem _root_.Matrix.SpecialLinearGroup.denom_mapGL_pow_of_smul_eq_self {R : Type*} [CommRing R]
    [Algebra R ℝ] {g : SL(2, R)} {τ : ℍ} (hgτ : g • τ = τ) (n : ℕ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (g ^ n)) τ =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.SpecialLinearGroup.denom_mapGL_mul, hgτ, ih, pow_succ]

/-- The orientation-reversing involution $`J : z \mapsto -\operatorname{conj}(z)` negates the real
part. -/
@[simp]
theorem J_smul_re (τ : ℍ) : (J • τ).re = -τ.re := by
  rw [← coe_re, coe_J_smul, Complex.neg_re, Complex.conj_re, coe_re]

/-- The orientation-reversing involution $`J : z \mapsto -\operatorname{conj}(z)` preserves the
imaginary part. -/
@[simp]
theorem J_smul_im (τ : ℍ) : (J • τ).im = τ.im := by
  rw [← coe_im, coe_J_smul, Complex.neg_im, Complex.conj_im, neg_neg, coe_im]

/-- The map $`J : z \mapsto -\operatorname{conj}(z)` is an involution of $`\mathbb{H}`, as
$`J^2 = 1`. -/
@[simp]
theorem J_smul_J_smul (τ : ℍ) : J • J • τ = τ := by
  rw [← mul_smul, ← sq, J_sq, one_smul]

/-- Conjugation by {name}`J` realizes {name (full := Matrix.SpecialLinearGroup.conjJ)}`conjJ` on the
image of $`\operatorname{SL}(2, R)` in $`\operatorname{GL}(2, \mathbb{R})`. -/
theorem _root_.Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J {R : Type*} [CommRing R]
    [Algebra R ℝ] (γ : SL(2, R)) :
    J * Matrix.SpecialLinearGroup.mapGL ℝ γ * J =
      Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.conjJ γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct]

/-- {name}`J` intertwines the image of $`\gamma \in \operatorname{SL}(2, R)` in
$`\operatorname{GL}(2, \mathbb{R})` with that of $`\operatorname{conjJ}(\gamma)`. -/
theorem _root_.Matrix.SpecialLinearGroup.J_mul_mapGL {R : Type*} [CommRing R] [Algebra R ℝ]
    (γ : SL(2, R)) :
    J * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.conjJ γ) * J := by
  rw [← Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J, mul_assoc, ← sq, J_sq, mul_one]

/-- A real linear combination $`m z + n` of a point {lean}`z` of the upper half-plane and $`1`
vanishes only when both coefficients do, as {lean}`z` is not real: the iff form of
{name}`UpperHalfPlane.linear_ne_zero`. -/
theorem ofReal_mul_add_eq_zero_iff (z : ℍ) {m n : ℝ} : (m : ℂ) * z + n = 0 ↔ m = 0 ∧ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  -- the imaginary part `m (im z)` of `m z + n` vanishes only for `m = 0`
  obtain rfl : m = 0 := by simpa [z.im_ne_zero] using congrArg Complex.im h
  simpa using h

/-- For {forward_lean}`g = !![a, b; c, d]` of positive determinant,
$`(a z + b) - (g \cdot \tau)(c z + d) = \det g \cdot (z - \tau) / (c \tau + d)`: dividing by
$`c z + d` gives the difference formula
$`g \cdot z - g \cdot \tau = \det g \cdot (z - \tau) / ((c z + d)(c \tau + d))`, in the form that
clears the denominator of $`g \cdot z`. -/
theorem num_sub_smul_mul_denom {g : GL (Fin 2) ℝ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (τ z : ℍ) :
    num g z - (g • τ : ℍ) * denom g z =
      ((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) * ((z : ℂ) - τ) / denom g τ := by
  rw [coe_smul_of_det_pos (by rwa [Matrix.GeneralLinearGroup.val_det_apply]),
    eq_div_iff (denom_ne_zero g τ)]
  field_simp [denom_ne_zero g τ]
  simp only [num, denom, Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- *The displacement between two images under a matrix of positive determinant*: the
displacement of $`g \cdot \tau` from $`g \cdot z` is that of {lean}`τ` from {lean}`z` scaled by
$`\det g / (\operatorname{denom}(g, \tau) \cdot \operatorname{denom}(g, z))`. -/
theorem coe_smul_sub_coe_smul {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) (z τ : ℍ) :
    ((g • τ : ℍ) : ℂ) - (g • z : ℍ) = g.det.val * ((τ : ℂ) - z) / (denom g τ * denom g z) := by
  rw [coe_smul_of_det_pos hdet τ, div_sub' (denom_ne_zero g τ), mul_comm (denom g τ),
    num_sub_smul_mul_denom (by rwa [← Matrix.GeneralLinearGroup.val_det_apply]) z τ, div_div,
    mul_comm (denom g z), Matrix.GeneralLinearGroup.val_det_apply]

/-- *The displacement from $`\operatorname{conj}(g \cdot z)` under a matrix of positive
determinant*: the displacement of $`g \cdot \tau` from $`\operatorname{conj}(g \cdot z)` is that of
{lean}`τ` from $`\operatorname{conj}(z)` scaled by
$`\det g / (\operatorname{denom}(g, \tau) \cdot \operatorname{conj}(\operatorname{denom}(g, z)))`.
Since {lean}`g` has real entries, its Möbius transformation carries $`\operatorname{conj}(z)` to
$`\operatorname{conj}(g \cdot z)`, and this is the difference formula at $`\operatorname{conj}(z)`.
-/
theorem coe_smul_sub_conj_smul {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) (z τ : ℍ) :
    ((g • τ : ℍ) : ℂ) - conj ((g • z : ℍ) : ℂ) =
      g.det.val * ((τ : ℂ) - conj (z : ℂ)) / (denom g τ * conj (denom g z)) := by
  have hj : conj (denom g z) ≠ 0 := (map_ne_zero _).mpr (denom_ne_zero g z)
  have hjτ := denom_ne_zero g τ
  rw [coe_smul_of_det_pos hdet, coe_smul_of_det_pos hdet, map_div₀]
  simp only [num, denom, map_add, map_mul, Complex.conj_ofReal] at hj hjτ ⊢
  rw [TauCeti.moebius_sub_moebius hj hjτ]
  simp [Matrix.det_fin_two]

/-- *An upper triangular element of $`\operatorname{SL}(2, \mathbb{R})` acts on $`\mathbb{H}` by a
real affine map*: if $`g = \begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix}`, then
$`g \cdot \tau = a^2 \cdot \tau + a \cdot b`. This is the explicit form of Mathlib's
{name}`UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_eq_zero`. -/
theorem coe_smul_of_apply_zero_one_eq_zero {g : SL(2, ℝ)} (hg : g 1 0 = 0) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) ^ 2 * τ + g 0 0 * g 0 1 := by
  have hdet : (g 0 0 : ℂ) * g 1 1 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h
    exact_mod_cast h
  have h11 : (g 1 1 : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  rw [coe_specialLinearGroup_apply, hg]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero, zero_mul, zero_add]
  field_simp
  linear_combination (-((g 0 0 : ℂ) * τ + g 0 1)) * hdet

/-- Scalar action invariance for {lean}`GL (Fin 2) ℝ`: a matrix that is a scalar multiple of another
acts identically on $`\mathbb{H}`, through Mathlib's scalar-matrix action {name}`glScalar_smul`. The
scalar is necessarily nonzero, since an invertible matrix is not zero. -/
lemma smul_eq_smul_of_coe_eq_smul {g h : GL (Fin 2) ℝ} {c : ℝ}
    (h_eq : ((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      c • ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
    (τ : ℍ) :
    h • τ = g • τ := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h_eq
    exact h.ne_zero h_eq
  have h_mul : h = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc) * g := by
    refine Units.ext ?_
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, h_eq]
    ext i j
    simp [Matrix.scalar, Matrix.diagonal_mul]
  rw [h_mul, mul_smul, glScalar_smul]

/-- A raw Möbius transformation $`z \mapsto (a z + b) / (c z + d)` of
$`\operatorname{GL}(2, \mathbb{R})` keeps the imaginary part of a non-real complex number nonzero.
-/
theorem moebius_im_ne_zero (g : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (num g z / denom g z).im ≠ 0 := by
  rw [moebius_im]
  exact div_ne_zero (mul_ne_zero g.det.ne_zero hz) (normSq_denom_ne_zero g hz)

/-- The numerator of a raw Möbius transformation transforms like the denominator: this is
the companion of {name}`UpperHalfPlane.denom_cocycle`. -/
theorem num_mul (g h : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    num (g * h) z = num g (num h z / denom h z) * denom h z := by
  have hd := denom_ne_zero_of_im h hz
  simp only [num, denom, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add,
    Complex.ofReal_mul] at hd ⊢
  field_simp
  ring

/-- Raw Möbius transformations $`z \mapsto (a z + b) / (c z + d)` of
$`\operatorname{GL}(2, \mathbb{R})` compose on non-real complex numbers like the matrices. -/
theorem moebius_mul (g h : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    num (g * h) z / denom (g * h) z =
      num g (num h z / denom h z) / denom g (num h z / denom h z) := by
  rw [num_mul g h hz, denom_cocycle g h hz,
    mul_div_mul_right _ _ (denom_ne_zero_of_im h hz)]

/-- For positive determinant, the automorphism {lean}`UpperHalfPlane.σ g` of $`\mathbb{C}` is the
identity. -/
theorem σ_apply_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : ℂ) : σ g z = z := by
  rw [σ, ite_eq_left hg, ContinuousAlgEquiv.refl_apply]

/-- For negative determinant, the automorphism {lean}`UpperHalfPlane.σ g` of $`\mathbb{C}` is
complex conjugation. -/
theorem σ_apply_of_det_neg {g : GL (Fin 2) ℝ} (hg : g.det.val < 0) (z : ℂ) :
    σ g z = conj z := by
  rw [σ, ite_eq_right hg.not_gt, Complex.conjCAE_apply]

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- *The subgroup of the transformation law.* The elements $`g \in \operatorname{SL}(2, \mathbb{R})`
for which {lean}`f` satisfies the weight-{lean}`k` transformation law
$`f(g \cdot \tau) = \operatorname{denom}(g, \tau)^k \cdot f(\tau)` on all of $`\mathbb{H}` form a
subgroup, by the cocycle law of the automorphy factor
({name}`Matrix.SpecialLinearGroup.denom_mapGL_mul`). -/
def transformationLawSubgroup (k : ℤ) (f : ℍ → ℂ) : Subgroup SL(2, ℝ) where
  carrier := {g | ∀ τ : ℍ, f (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ k * f τ}
  mul_mem' {a b} ha hb τ := by
    rw [mul_smul, ha, hb, ← mul_assoc, ← mul_zpow, ← Matrix.SpecialLinearGroup.denom_mapGL_mul]
  one_mem' τ := by simp
  inv_mem' {a} ha τ := by
    have h := ha (a⁻¹ • τ)
    have hd := Matrix.SpecialLinearGroup.denom_mapGL_mul a a⁻¹ τ
    rw [smul_inv_smul] at h
    rw [mul_inv_cancel, map_one, denom_one] at hd
    rw [h, ← mul_assoc, ← mul_zpow, mul_comm (denom (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹) τ),
      ← hd, one_zpow, one_mul]

@[simp]
theorem mem_transformationLawSubgroup {k : ℤ} {f : ℍ → ℂ} {g : SL(2, ℝ)} :
    g ∈ transformationLawSubgroup k f ↔
      ∀ τ : ℍ, f (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ k * f τ :=
  Iff.rfl

end TauCeti.UpperHalfPlane

namespace ModularGroup

/-- *The $`\operatorname{SL}(2, \mathbb{Z})`-action on subsets of $`\mathbb{H}` is the
$`\operatorname{GL}(2, \mathbb{R})`-action along the coercion*, the pointwise-image counterpart of
{name}`ModularGroup.sl_moeb`. This is useful as a rewrite even though the two actions are
definitionally equal. -/
@[simp]
theorem sl_smul_set (γ : SL(2, ℤ)) (S : Set ℍ) : γ • S = (γ : GL (Fin 2) ℝ) • S := (rfl)

/-- The automorphy factor of the image of
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})` in
$`\operatorname{GL}(2, \mathbb{R})` under {name}`Matrix.SpecialLinearGroup.mapGL` is $`c z + d`, the
{name (full := Matrix.SpecialLinearGroup.mapGL)}`mapGL` counterpart of Mathlib's
{name}`ModularGroup.denom_apply`. -/
theorem denom_mapGL (γ : SL(2, ℤ)) (z : ℂ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z = (γ 1 0 : ℂ) * z + γ 1 1 := by
  simp only [denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
    Matrix.SpecialLinearGroup.map_apply_coe, Int.coe_castRingHom, Matrix.map_apply,
    Complex.ofReal_intCast]

/-- Elements of $`\operatorname{SL}(2, \mathbb{Z})` that agree up to sign act alike on
$`\mathbb{H}`, since $`-1` acts trivially ({name}`ModularGroup.SL_neg_smul`). This absorbs the sign
ambiguity $`g = k \lor g = -k` in the cases of Mathlib's classification
{name (scope := "Mathlib.NumberTheory.Modular")}`ModularGroup.cases_of_mem_fd_smul_mem_fd`. -/
theorem smul_eq_smul_of_eq_or_eq_neg {g k : SL(2, ℤ)} {z : ℍ} (hg : g = k ∨ g = -k) :
    g • z = k • z :=
  hg.elim (· ▸ rfl) (· ▸ SL_neg_smul _ _)

-- Not `@[simp]`: the simpNF linter rewrites the stated LHS through the unconditional simp lemma
-- `ModularGroup.sl_moeb` to the `GL (Fin 2) ℝ`-lifted action, which is not how call sites state
-- the `S`-action.
/-- The inversion {name}`S` negates the real part of every point and divides by its norm-square. -/
lemma re_S_smul (p : ℍ) : (S • p).re = -p.re / Complex.normSq (p : ℂ) := by
  rw [modular_S_smul]
  simp [Complex.inv_re]
  ring

-- Not `@[simp]`: the simpNF linter rewrites the stated LHS through the unconditional simp
-- lemma `ModularGroup.sl_moeb` to the `GL (Fin 2) ℝ`-lifted double action, the same reason
-- `re_S_smul` above is not tagged.
/-- The inversion {name}`S` is an involution of $`\mathbb{H}`. -/
lemma S_smul_S_smul (p : ℍ) : S • (S • p) = p := by
  rw [← SL_neg_smul, ← S_inv, inv_smul_smul]

-- Not `@[simp]`, for the same reason as `re_S_smul` above.
/-- The inversion {name}`S` acts on $`\mathbb{H} \subseteq \mathbb{C}` by $`\tau \mapsto -1 / \tau`.
-/
lemma coe_S_smul (τ : ℍ) : ((S • τ : ℍ) : ℂ) = -1 / τ := by
  rw [modular_S_smul, coe_mk, neg_div, one_div, inv_neg]

-- Not `@[simp]`, for the same reason as `re_S_smul` above.
/-- The translation {name}`T` acts on $`\mathbb{H} \subseteq \mathbb{C}` by
$`\tau \mapsto \tau + 1`. -/
lemma coe_T_smul (τ : ℍ) : ((T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [modular_T_smul, coe_vadd, add_comm, Complex.ofReal_one]

/-- For $`g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`
with $`c \ne 0`, scaling $`g \cdot \tau` by $`c^2` gives $`a c - 1 / (\tau + d / c)`: in terms of
the actions on $`\mathbb{H}`, $`c^2 \cdot (g \cdot \tau) = a c +_{v} S \cdot (d / c +_{v} \tau)`.
This is an explicit form of Mathlib's
{name}`UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_ne_zero`, adapted to reading
$`g \cdot \tau` near the cusp $`a / c` at the scale $`c^2`. -/
theorem sq_smul_smul_eq_vadd_S_smul_vadd (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) (τ : ℍ) :
    (⟨(g 1 0 : ℝ) ^ 2, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hc)⟩ : {r : ℝ // 0 < r}) •
        (g • τ) =
      ((g 0 0 * g 1 0 : ℤ) : ℝ) +ᵥ S • (((g 1 1 : ℝ) / g 1 0) +ᵥ τ) := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hc' : (g 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hden : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    simpa [denom_apply] using denom_ne_zero g τ
  have hS : ((S • (((g 1 1 : ℝ) / g 1 0) +ᵥ τ) : ℍ) : ℂ) = -((τ : ℂ) + (g 1 1 : ℂ) / g 1 0)⁻¹ := by
    rw [modular_S_smul, coe_mk, coe_vadd, inv_neg]
    push_cast
    ring
  rw [UpperHalfPlane.ext_iff, coe_pos_real_smul, coe_vadd, coe_specialLinearGroup_apply, hS]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Complex.real_smul,
    Complex.ofReal_pow]
  push_cast
  field_simp
  linear_combination -hdet

open Matrix.SpecialLinearGroup in
/-- The bottom row of $`(S \cdot T \cdot S^{-1})^r` in $`\operatorname{SL}_2(\mathbb{Z})` has
entries $`-r` and $`1`, so its automorphy factor at {lean}`z` is $`-r z + 1`. -/
theorem denom_mapGL_STS_inv_pow (r : ℕ) (z : ℍ) :
    denom (mapGL ℝ ((S * T * S⁻¹ : SL(2, ℤ)) ^ r)) z = -(r : ℂ) * z + 1 := by
  let g : SL(2, ℤ) := (S * T * S⁻¹ : SL(2, ℤ)) ^ r
  have hg : (S * T * S⁻¹ : SL(2, ℤ)) ^ r = g := rfl
  have hp : g = S * T ^ r * S⁻¹ := by simp [g, conj_pow]
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -(r : ℤ) := by
    rw [hp, ← zpow_natCast]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_inv,
      Matrix.SpecialLinearGroup.coe_neg, coe_S, coe_T_zpow]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    rw [hp, ← zpow_natCast]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_inv,
      Matrix.SpecialLinearGroup.coe_neg, coe_S, coe_T_zpow]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hg, denom, mapGL_coe_matrix, map_apply_coe]
  simp only [Matrix.map_apply, h10, h11]
  simp [algebraMap_int_eq]

open Matrix.SpecialLinearGroup in
/-- The denominators of $`(S T S^{-1})^{n \cdot m}` at a point {lean}`z` are pairwise distinct as
$`m` varies, for $`n > 0`. -/
theorem denom_mapGL_STS_inv_pow_injective {n : ℕ} (hn : 0 < n) (z : ℍ) :
    Function.Injective fun m : ℕ ↦ denom (mapGL ℝ ((S * T * S⁻¹ : SL(2, ℤ)) ^ (n * m))) z :=
  fun m₁ m₂ hm ↦ by
    have him := congrArg Complex.im hm
    simp only [denom_mapGL_STS_inv_pow, Complex.add_im, Complex.one_im, add_zero,
      Complex.neg_im, Complex.mul_im, Complex.natCast_im] at him
    have hmul : ((n * m₁ : ℕ) : ℝ) = ((n * m₂ : ℕ) : ℝ) :=
      mul_right_cancel₀ z.im_ne_zero (by simpa using him)
    exact Nat.eq_of_mul_eq_mul_left hn (Nat.cast_injective hmul)

end ModularGroup

namespace TauCeti

open Complex Function Set

/-- A point of the upper half-plane differs from every real number: the {name}`upperHalfPlaneSet`
form of Mathlib's {name}`UpperHalfPlane.ne_ofReal`. -/
theorem sub_ofReal_ne_zero_of_mem_upperHalfPlaneSet {w : ℂ} (hw : w ∈ upperHalfPlaneSet)
    (p : ℝ) : w - p ≠ 0 :=
  sub_ne_zero.mpr (UpperHalfPlane.ne_ofReal ⟨w, hw⟩ p)

/-- For $`p < q`, the real fractional-linear transformation sending {lean}`p` to infinity
and {lean}`q` to zero preserves the upper half-plane bijectively. -/
theorem bijOn_sub_div_sub_upperHalfPlaneSet {p q : ℝ} (hpq : p < q) :
    BijOn (fun z : ℂ => (z - (q : ℂ)) / (z - (p : ℂ)))
      upperHalfPlaneSet upperHalfPlaneSet := by
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, -q; 1, -p] (by simpa [Matrix.det_fin_two, sub_eq_add_neg, add_comm] using
      (sub_pos.mpr hpq).ne')
  have hg : 0 < g.det.val := by
    simpa [g, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using sub_pos.mpr hpq
  have hsemi : Semiconj ((↑) : ℍ → ℂ) (fun z => g • z)
      (fun z : ℂ => (z - (q : ℂ)) / (z - (p : ℂ))) := by
    intro z
    rw [UpperHalfPlane.coe_smul_of_det_pos hg]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, sub_eq_add_neg]
  simpa only [UpperHalfPlane.range_coe] using
    hsemi.bijOn_range (MulAction.toPerm g).bijective UpperHalfPlane.coe_injective

/-- $`S : \tau \mapsto -1/\tau` preserves the upper half-plane: {lean}`0 < (-1/τ).im` whenever
{lean}`0 < τ.im`. -/
theorem im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩

end TauCeti
