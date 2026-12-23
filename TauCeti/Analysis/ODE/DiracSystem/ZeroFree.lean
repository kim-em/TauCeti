/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HermiteBiehler
public import TauCeti.Analysis.ODE.DiracSystem.ChristoffelDarboux
public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Basic
public import TauCeti.Analysis.ODE.DiracSystem.Symmetry
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermite–Biehler property of the Dirac system

For a potential $`q` and the fundamental matrix $`M_q(t, z) = [[A, B], [C, D]]` of the Dirac system
$`\Omega X' = z X - Q_q X` ({name}`TauCeti.diracFundamentalMatrix`), write $`X = (X_0, X_1)` for its
$`j`-th column: the Neumann solution $`\Theta = (A, C)` for $`j = 0` and the Dirichlet solution
$`\Phi = (B, D)` for $`j = 1`. The functions $`X_0 - i X_1`, that is $`E = A - iC` and $`F = B - iD`
(the latter is often written with a tilde over $`E`), are the Hermite–Biehler functions of the
system, from which its scattering data and de Branges spaces are built.

* {forward}`TauCeti.norm_sub_I_mul_sq_sub_norm_add_I_mul_sq_diracFundamentalMatrix`:
  $`|X_0 - iX_1|^2 - |X_0 + iX_1|^2 = 4 \operatorname{Im} z \int_0^t |X(s, z)|^2 \, ds`, from the
  kernel identity on the diagonal ({name}`TauCeti.im_conj_mul_diracFundamentalMatrix`) and
  $`|u - iv|^2 - |u + iv|^2 = 4 \operatorname{Im} (\overline{u} v)`.
* {forward}`TauCeti.conj_diracFundamentalMatrix_sub_I_mul_conj`: since $`A, B, C, D` are real entire
  functions ({name}`TauCeti.diracFundamentalMatrix_conj`), $`X_0 + iX_1` is the reflection
  $`z \mapsto \overline{(X_0 - iX_1)(\overline{z})}`; for $`j = 0` this is $`E^{\#} = A + iC`. In
  this form the identity above reads
  $`|E|^2 - |E^{\#}|^2 = 4 \operatorname{Im} z \int_0^t |\Theta(s, z)|^2 \, ds`
  ({forward}`TauCeti.norm_sub_I_mul_sq_sub_norm_conj_sq_diracFundamentalMatrix`).
* {forward}`TauCeti.isHermiteBiehler_diracFundamentalMatrix`: for $`t > 0`, $`E(t, \cdot)` and
  $`F(t, \cdot)` are Hermite–Biehler functions ({name}`TauCeti.IsHermiteBiehler`), because the
  integral $`\int_0^t |X(s, z)|^2 \, ds` is positive
  ({name}`TauCeti.integral_norm_sq_diracFundamentalMatrix_pos`).
* {forward}`TauCeti.diracFundamentalMatrix_sub_I_mul_ne_zero`: for $`t \ge 0`, $`E(t, \cdot)` and
  $`F(t, \cdot)` have no zeros in the closed upper half-plane. In the open half-plane this is the
  Hermite–Biehler property; on the real axis $`X_0` and $`X_1` are real and do not vanish together.
  In terms of {name}`TauCeti.diracHermiteBiehler` and {name}`TauCeti.diracHermiteBiehlerDirichlet`
  this is {forward}`TauCeti.diracHermiteBiehler_ne_zero` and
  {forward}`TauCeti.diracHermiteBiehlerDirichlet_ne_zero`.

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, _On pointwise convergence of the non-linear Fourier transform_, arXiv:2210.12286,
  Lemma 13.
* R. Romanov, _Canonical systems and de Branges spaces_, arXiv:1408.6022, Proposition 4.
-/

public section

open MeasureTheory Set Matrix Complex ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ}

/-- If {lean}`q` is integrable on $`[0, t]` (or $`[t, 0]`), the {lean}`j`-th column
$`X = (X_0, X_1)` of the fundamental matrix satisfies
$`|X_0 - iX_1|^2 - |X_0 + iX_1|^2 = 4 \operatorname{Im} z \int_0^t |X(s, z)|^2 \, ds`. For $`j = 0`
this is $`|E(t, z)|^2 - |E^{\#}(t, z)|^2 = 4 \operatorname{Im} z \int_0^t |\Theta(s, z)|^2 \, ds`
with $`E = A - iC`, and for $`j = 1` the same identity for $`F = B - iD` and $`\Phi`. -/
theorem norm_sub_I_mul_sq_sub_norm_add_I_mul_sq_diracFundamentalMatrix
    (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ) (j : Fin 2) :
    ‖diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j‖ ^ 2 -
        ‖diracFundamentalMatrix q t z 0 j + I * diracFundamentalMatrix q t z 1 j‖ ^ 2 =
      4 * z.im * ∫ s in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q s z 0 j‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 j‖ ^ 2) := by
  rw [mul_assoc, ← im_conj_mul_diracFundamentalMatrix hq]
  -- `|u - iv|² - |u + iv|² = 4 Im (conj u v)`.
  generalize diracFundamentalMatrix q t z 0 j = u
  generalize diracFundamentalMatrix q t z 1 j = v
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, add_re, sub_im, add_im, mul_re, mul_im,
    I_re, I_im, conj_re, conj_im]
  ring

/-- *The reflection of $`X_0 - iX_1` is $`X_0 + iX_1`.* For a potential {lean}`q` integrable on
$`[0, t]` with $`t \ge 0`, the entries of the fundamental matrix are real entire functions
({name}`TauCeti.diracFundamentalMatrix_conj`), so the {lean}`j`-th column $`X` satisfies
$`\overline{X_0(t, \overline{z}) - iX_1(t, \overline{z})} = X_0(t, z) + iX_1(t, z)`. For $`j = 0`
this is $`E^{\#}(t, z) = A(t, z) + iC(t, z)`, and for $`j = 1` the same for $`F = B - iD`. -/
theorem conj_diracFundamentalMatrix_sub_I_mul_conj (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (z : ℂ) (j : Fin 2) :
    conj (diracFundamentalMatrix q t (conj z) 0 j - I * diracFundamentalMatrix q t (conj z) 1 j) =
      diracFundamentalMatrix q t z 0 j + I * diracFundamentalMatrix q t z 1 j := by
  simp [diracFundamentalMatrix_conj hq ht]

/-- The identity
$`|E(t, z)|^2 - |E^{\#}(t, z)|^2 = 4 \operatorname{Im} z \int_0^t |X(s, z)|^2 \, ds` in reflection
form: for a potential {lean}`q` integrable on $`[0, t]`, $`t \ge 0` and the {lean}`j`-th column $`X`
of the fundamental matrix, with $`E(t, z) = X_0(t, z) - iX_1(t, z)` and
$`E^{\#}(t, z) = \overline{E(t, \overline{z})}`. -/
theorem norm_sub_I_mul_sq_sub_norm_conj_sq_diracFundamentalMatrix
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) (j : Fin 2) :
    ‖diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j‖ ^ 2 -
        ‖conj (diracFundamentalMatrix q t (conj z) 0 j -
          I * diracFundamentalMatrix q t (conj z) 1 j)‖ ^ 2 =
      4 * z.im * ∫ s in (0 : ℝ)..t,
        (‖diracFundamentalMatrix q s z 0 j‖ ^ 2 + ‖diracFundamentalMatrix q s z 1 j‖ ^ 2) := by
  rw [conj_diracFundamentalMatrix_sub_I_mul_conj hq ht]
  exact norm_sub_I_mul_sq_sub_norm_add_I_mul_sq_diracFundamentalMatrix
    (uIcc_of_le ht ▸ hq) z j

/-- *The Hermite–Biehler property of the Dirac system.* For a potential {lean}`q` integrable on
$`[0, t]` with $`t > 0`, the function $`z \mapsto X_0(t, z) - i X_1(t, z)` built from the
{lean}`j`-th column of the fundamental matrix is Hermite–Biehler: for $`j = 0` this is
$`E(t, \cdot) = A(t, \cdot) - \operatorname{iC}(t, \cdot)`, and for $`j = 1` it is
$`F(t, \cdot) = B(t, \cdot) - \operatorname{iD}(t, \cdot)`. -/
theorem isHermiteBiehler_diracFundamentalMatrix (hq : IntegrableOn q (Icc 0 t)) (ht : 0 < t)
    (j : Fin 2) :
    IsHermiteBiehler fun z ↦
      diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j := by
  have hqt' : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht.le ▸ hq
  refine isHermiteBiehler_iff.2 ⟨(differentiable_diracFundamentalMatrix_apply hqt' 0 j).sub
    ((differentiable_diracFundamentalMatrix_apply hqt' 1 j).const_mul I), fun z hz ↦ ?_⟩
  have key := norm_sub_I_mul_sq_sub_norm_conj_sq_diracFundamentalMatrix hq ht.le z j
  rw [RCLike.norm_conj] at key
  have hpos := mul_pos (mul_pos four_pos hz)
    (integral_norm_sq_diracFundamentalMatrix_pos hq ht z j)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- *The Hermite–Biehler functions have no zeros in the closed upper half-plane.* For a potential
{lean}`q` integrable on $`[0, t]`, $`t \ge 0` and $`\operatorname{Im} z \ge 0`, the {lean}`j`-th
column $`X` of the fundamental matrix satisfies $`X_0(t, z) - i X_1(t, z) \ne 0`: neither
$`E(t, \cdot)` nor $`F(t, \cdot)` vanishes in the closed upper half-plane. -/
theorem diracFundamentalMatrix_sub_I_mul_ne_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 ≤ z.im) (j : Fin 2) :
    diracFundamentalMatrix q t z 0 j - I * diracFundamentalMatrix q t z 1 j ≠ 0 := by
  rcases hz.lt_or_eq with hz | hz
  · rcases ht.lt_or_eq with ht | rfl
    · exact (isHermiteBiehler_diracFundamentalMatrix hq ht j).ne_zero hz
    · fin_cases j <;> simp
  -- On the real axis `X₀` and `X₁` are real, so `X₀ - iX₁ = 0` forces `X₀ = X₁ = 0`.
  have hx : z = (z.re : ℂ) := ext rfl (by simp [hz])
  have hreal (i : Fin 2) : (diracFundamentalMatrix q t z i j).im = 0 := by
    rw [hx, ← conj_eq_iff_im]
    exact conj_diracFundamentalMatrix_ofReal hq ht z.re i j
  intro h
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, zero_re, zero_im, hreal] at hre him
  have := norm_sq_add_norm_sq_diracFundamentalMatrix_pos (uIcc_of_le ht ▸ hq) z j
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, hreal, hreal] at this
  nlinarith

/-- $`E(t, z)` does not vanish in the closed upper half-plane $`0 \le \operatorname{Im} z`. -/
theorem diracHermiteBiehler_ne_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) {z : ℂ}
    (hz : 0 ≤ z.im) : diracHermiteBiehler q t z ≠ 0 := by
  rw [diracHermiteBiehler_def]
  exact diracFundamentalMatrix_sub_I_mul_ne_zero hq ht hz 0

/-- $`\tilde{E}(t, z)` does not vanish in the closed upper half-plane $`0 \le \operatorname{Im} z`.
-/
theorem diracHermiteBiehlerDirichlet_ne_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 ≤ z.im) : diracHermiteBiehlerDirichlet q t z ≠ 0 := by
  rw [diracHermiteBiehlerDirichlet_def]
  exact diracFundamentalMatrix_sub_I_mul_ne_zero hq ht hz 1

end TauCeti
