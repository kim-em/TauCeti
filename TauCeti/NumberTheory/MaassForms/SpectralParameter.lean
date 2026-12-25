/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral parameter of a Laplace eigenvalue

A Maass form is an eigenfunction $`\Delta f = \lambda f` of the nonnegative hyperbolic Laplacian
$`\Delta = -y^2 (\partial_x^2 + \partial_y^2)`, and its Fourier modes satisfy the modified Bessel
equation of order $`\nu` with $`\nu^2 = 1/4 - \lambda`. Writing $`\lambda = s(1 - s)` with
$`s = 1/2 + \nu`, the eigenvalue is recorded through one of two real parameters:

* for $`\lambda \ge 1/4`, the *spectral parameter* $`r = \sqrt{\lambda - 1/4} \ge 0`, so that
  $`\lambda = 1/4 + r^2`, $`\nu = i r` and $`s = 1/2 + i r` lies on the critical line;
* for $`\lambda < 1/4`, an *exceptional* eigenvalue, the parameter $`t = \sqrt{1/4 - \lambda} > 0`,
  so that $`\lambda = 1/4 - t^2`, $`\nu = t` and $`s = 1/2 + t` is real. For $`0 < \lambda < 1/4` it
  lies in $`(1/2, 1)`, and $`\lambda = 0` (the constants) gives $`t = 1/2` and $`s = 1`.

The Bessel order $`\operatorname{besselOrder}(\lambda)` is $`i r` in the first case and $`t` in the
second. In both cases its real part is $`t` and its imaginary part is $`r` (each parameter is $`0`
outside its own range), its square is $`1/4 - \lambda`, and $`s(1 - s) = \lambda` for
$`s = 1/2 + \operatorname{besselOrder}(\lambda)`. Since the Bessel kernel $`K_{\nu}` is even in
$`\nu`, any order whose square is $`1/4 - \lambda` gives the same kernel as
$`\operatorname{besselOrder}(\lambda)`: the sign of $`r` or $`t` plays no role in a
Fourier–Whittaker expansion.

The LMFDB's column {lit}`spectral_parameter` of a Maass form is the real $`R = r` of the
non-exceptional case, so that the eigenvalue is $`1/4 + R^2`;
{forward (full := TauCeti.MaassForms.spectralParameter_one_quarter_add_sq)}`spectralParameter_one_quarter_add_sq`
and {forward (full := TauCeti.MaassForms.spectralParameter_eq_iff)}`spectralParameter_eq_iff`
express this dictionary. Below the threshold the imaginary parameter $`i t` takes its place
({forward (full := TauCeti.MaassForms.one_quarter_add_I_mul_exceptionalParameter_sq)}`one_quarter_add_I_mul_exceptionalParameter_sq`),
and
{forward (full := TauCeti.MaassForms.spectralParameter_mem_Ioo_of_mem_Icc)}`spectralParameter_mem_Ioo_of_mem_Icc`
checks the dictionary against the first Maass cusp form for $`\operatorname{SL}(2, \mathbb{Z})`, of
eigenvalue $`91.1413453\ldots` and spectral parameter $`R = 9.53369526\ldots`.

## Main definitions

* $`\operatorname{spectralParameter}(\lambda)`: $`r = \sqrt{\lambda - 1/4}`.
* $`\operatorname{exceptionalParameter}(\lambda)`: $`t = \sqrt{1/4 - \lambda}`.
* $`\operatorname{IsExceptional}(\lambda)`: the eigenvalue lies below $`1/4`.
* $`\operatorname{besselOrder}(\lambda)`: the Bessel order, $`i r` for $`\lambda \ge 1/4` and $`t`
  otherwise.

## Main results

* {forward}`TauCeti.MaassForms.sq_spectralParameter`,
  {forward}`TauCeti.MaassForms.sq_exceptionalParameter`: $`\lambda = 1/4 + r^2` for
  $`\lambda \ge 1/4` and $`\lambda = 1/4 - t^2` for $`\lambda \le 1/4`.
* {forward}`TauCeti.MaassForms.spectralParameter_eq_iff`,
  {forward}`TauCeti.MaassForms.one_quarter_add_I_mul_exceptionalParameter_sq`: the LMFDB dictionary,
  $`R = r` exactly when $`\lambda = 1/4 + R^2`, and $`\lambda = 1/4 + (i t)^2` below the threshold.
* {forward}`TauCeti.MaassForms.injOn_one_quarter_add_sq`: $`r \mapsto 1/4 + r^2` is injective on
  $`r \ge 0`.
* {forward}`TauCeti.MaassForms.exceptionalParameter_lt_one_half_iff`: $`t < 1/2` exactly when
  $`\lambda > 0`.
* {forward}`TauCeti.MaassForms.re_besselOrder`, {forward}`TauCeti.MaassForms.im_besselOrder`,
  {forward}`TauCeti.MaassForms.besselOrder_sq`: $`\operatorname{besselOrder}(\lambda) = t + r i` and
  $`\operatorname{besselOrder}(\lambda)^2 = 1/4 - \lambda`.
* {forward}`TauCeti.MaassForms.one_half_add_besselOrder_mul_one_sub`: $`\lambda = s(1 - s)` for
  $`s = 1/2 + \operatorname{besselOrder}(\lambda)`.
* {forward}`TauCeti.MaassForms.positiveAxisBesselK_besselOrder_of_sq_eq`: the kernel $`K_{\nu}` of
  every order $`\nu` with $`\nu^2 = 1/4 - \lambda` is $`K_{\operatorname{besselOrder}(\lambda)}`.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, second edition, American Mathematical
  Society, 2002, Chapters 1 and 3 (the parametrization $`\lambda = s(1 - s)`, $`s = 1/2 + i r`, and
  the Bessel factor of the Fourier expansion).
* The LMFDB Collaboration, _The L-functions and modular forms database_, knowl
  {lit}`mf.maass.mwf.eigenvalue` and the column {lit}`spectral_parameter` of the table
  {lit}`maass_rigor`, {url}`https://www.lmfdb.org`.
-/

public section

noncomputable section

open Complex

namespace TauCeti.MaassForms

variable {lam r t : ℝ}

/-! ### The real and exceptional parameters -/

/-- The *spectral parameter* $`r = \sqrt{\lambda - 1/4}` of a Laplace eigenvalue $`\lambda`. For
$`\lambda \ge 1/4` it is the nonnegative real with $`\lambda = 1/4 + r^2`, the LMFDB's
{lit}`spectral_parameter` $`R`; for $`\lambda < 1/4` its value is $`0`. -/
def spectralParameter (lam : ℝ) : ℝ := √(lam - 1 / 4)

/-- The *exceptional parameter* $`t = \sqrt{1/4 - \lambda}` of a Laplace eigenvalue $`\lambda`. For
$`\lambda \le 1/4` it is the nonnegative real with $`\lambda = 1/4 - t^2`; for $`\lambda > 1/4` its
value is $`0`. -/
def exceptionalParameter (lam : ℝ) : ℝ := √(1 / 4 - lam)

/-- A Laplace eigenvalue $`\lambda` is *exceptional* when $`\lambda < 1/4`: its Bessel order is then
the real $`t = \sqrt{1/4 - \lambda} > 0` instead of the imaginary $`i r`. -/
def IsExceptional (lam : ℝ) : Prop := lam < 1 / 4

theorem spectralParameter_def (lam : ℝ) : spectralParameter lam = √(lam - 1 / 4) := (rfl)

theorem exceptionalParameter_def (lam : ℝ) : exceptionalParameter lam = √(1 / 4 - lam) := (rfl)

theorem isExceptional_iff : IsExceptional lam ↔ lam < 1 / 4 := Iff.rfl

theorem not_isExceptional_iff : ¬IsExceptional lam ↔ 1 / 4 ≤ lam := not_lt

theorem spectralParameter_nonneg (lam : ℝ) : 0 ≤ spectralParameter lam := Real.sqrt_nonneg _

theorem exceptionalParameter_nonneg (lam : ℝ) : 0 ≤ exceptionalParameter lam :=
  Real.sqrt_nonneg _

/-- *The eigenvalue from the spectral parameter*: $`\lambda = 1/4 + r^2` for $`\lambda \ge 1/4`,
stated as $`r^2 = \lambda - 1/4`. -/
theorem sq_spectralParameter (h : 1 / 4 ≤ lam) : spectralParameter lam ^ 2 = lam - 1 / 4 :=
  Real.sq_sqrt (sub_nonneg.2 h)

/-- *The eigenvalue from the exceptional parameter*: $`\lambda = 1/4 - t^2` for $`\lambda \le 1/4`,
stated as $`t^2 = 1/4 - \lambda`. -/
theorem sq_exceptionalParameter (h : lam ≤ 1 / 4) : exceptionalParameter lam ^ 2 = 1 / 4 - lam :=
  Real.sq_sqrt (sub_nonneg.2 h)

/-- The spectral parameter of the eigenvalue $`1/4 + r^2` is {lean}`r`, for $`r \ge 0`. -/
theorem spectralParameter_one_quarter_add_sq (hr : 0 ≤ r) :
    spectralParameter (1 / 4 + r ^ 2) = r := by
  rw [spectralParameter_def, add_sub_cancel_left, Real.sqrt_sq hr]

/-- The exceptional parameter of the eigenvalue $`1/4 - t^2` is {lean}`t`, for $`t \ge 0`. -/
theorem exceptionalParameter_one_quarter_sub_sq (ht : 0 ≤ t) :
    exceptionalParameter (1 / 4 - t ^ 2) = t := by
  rw [exceptionalParameter_def, sub_sub_cancel, Real.sqrt_sq ht]

/-- *The LMFDB dictionary*: for $`\lambda \ge 1/4` and $`R \ge 0`, $`R` is the spectral parameter of
$`\lambda` exactly when $`\lambda = 1/4 + R^2`. -/
theorem spectralParameter_eq_iff (hlam : 1 / 4 ≤ lam) (hr : 0 ≤ r) :
    spectralParameter lam = r ↔ lam = 1 / 4 + r ^ 2 := by
  rw [spectralParameter_def, Real.sqrt_eq_iff_eq_sq (sub_nonneg.2 hlam) hr]
  constructor <;> intro h <;> linarith

/-- For $`\lambda \le 1/4` and $`t \ge 0`, {lean}`t` is the exceptional parameter of $`\lambda`
exactly when $`\lambda = 1/4 - t^2`. -/
theorem exceptionalParameter_eq_iff (hlam : lam ≤ 1 / 4) (ht : 0 ≤ t) :
    exceptionalParameter lam = t ↔ lam = 1 / 4 - t ^ 2 := by
  rw [exceptionalParameter_def, Real.sqrt_eq_iff_eq_sq (sub_nonneg.2 hlam) ht]
  constructor <;> intro h <;> linarith

/-- *The LMFDB dictionary below the threshold*: for $`\lambda \le 1/4` the imaginary parameter
$`r = i t`, with $`t = \sqrt{1/4 - \lambda}`, still satisfies $`\lambda = 1/4 + r^2`. -/
theorem one_quarter_add_I_mul_exceptionalParameter_sq (h : lam ≤ 1 / 4) :
    (1 / 4 : ℂ) + (I * exceptionalParameter lam) ^ 2 = lam := by
  rw [mul_pow, I_sq, ← ofReal_pow, sq_exceptionalParameter h]
  push_cast
  ring

/-- The map $`r \mapsto 1/4 + r^2` from spectral parameters to eigenvalues is injective on
$`r \ge 0`. -/
theorem injOn_one_quarter_add_sq : Set.InjOn (fun r : ℝ ↦ 1 / 4 + r ^ 2) (Set.Ici 0) := by
  intro r hr s hs h
  rw [← spectralParameter_one_quarter_add_sq (Set.mem_Ici.1 hr),
    ← spectralParameter_one_quarter_add_sq (Set.mem_Ici.1 hs)]
  exact congrArg spectralParameter h

/-- The spectral parameter is monotone in the eigenvalue. -/
theorem monotone_spectralParameter : Monotone spectralParameter :=
  fun _ _ h ↦ Real.sqrt_le_sqrt (by linarith)

/-- The exceptional parameter is antitone in the eigenvalue. -/
theorem antitone_exceptionalParameter : Antitone exceptionalParameter :=
  fun _ _ h ↦ Real.sqrt_le_sqrt (by linarith)

theorem spectralParameter_eq_zero_iff : spectralParameter lam = 0 ↔ lam ≤ 1 / 4 := by
  rw [spectralParameter_def, Real.sqrt_eq_zero', sub_nonpos]

theorem spectralParameter_pos_iff : 0 < spectralParameter lam ↔ 1 / 4 < lam := by
  rw [spectralParameter_def, Real.sqrt_pos, sub_pos]

theorem exceptionalParameter_eq_zero_iff : exceptionalParameter lam = 0 ↔ 1 / 4 ≤ lam := by
  rw [exceptionalParameter_def, Real.sqrt_eq_zero', sub_nonpos]

/-- The exceptional parameter is positive exactly for an exceptional eigenvalue. -/
theorem exceptionalParameter_pos_iff : 0 < exceptionalParameter lam ↔ IsExceptional lam := by
  rw [exceptionalParameter_def, Real.sqrt_pos, sub_pos, isExceptional_iff]

/-- The exceptional parameter is below $`1/2` exactly for a positive eigenvalue: for
$`0 < \lambda < 1/4` the exponent $`s = 1/2 + t` lies in $`(1/2, 1)`. -/
theorem exceptionalParameter_lt_one_half_iff : exceptionalParameter lam < 1 / 2 ↔ 0 < lam := by
  rw [exceptionalParameter_def, Real.sqrt_lt' (by norm_num)]
  constructor <;> intro h <;> linarith

/-- The exceptional parameter is at most $`1/2` exactly for a nonnegative eigenvalue. -/
theorem exceptionalParameter_le_one_half_iff : exceptionalParameter lam ≤ 1 / 2 ↔ 0 ≤ lam := by
  rw [exceptionalParameter_def, Real.sqrt_le_left (by norm_num)]
  constructor <;> intro h <;> linarith

theorem spectralParameter_one_quarter : spectralParameter (1 / 4) = 0 :=
  spectralParameter_eq_zero_iff.2 le_rfl

theorem exceptionalParameter_one_quarter : exceptionalParameter (1 / 4) = 0 :=
  exceptionalParameter_eq_zero_iff.2 le_rfl

/-- The eigenvalue $`0` of the constants has exceptional parameter $`1/2`, so $`s = 1`. -/
@[simp]
theorem exceptionalParameter_zero : exceptionalParameter 0 = 1 / 2 := by
  rw [exceptionalParameter_def, sub_zero, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

/-- *The LMFDB title line of the first Maass cusp form for $`\operatorname{SL}(2, \mathbb{Z})`.*
Every eigenvalue $`\lambda \in [91.1413453, 91.1413454]` has spectral parameter in
$`(9.533695255, 9.533695265)`, which rounds to the displayed $`R = 9.53369526`. -/
theorem spectralParameter_mem_Ioo_of_mem_Icc
    (h : lam ∈ Set.Icc 91.1413453 91.1413454) :
    spectralParameter lam ∈ Set.Ioo 9.533695255 9.533695265 := by
  obtain ⟨h₁, h₂⟩ := h
  rw [spectralParameter_def]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num at h₁ ⊢
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num at h₂ ⊢
    linarith

/-! ### The Bessel order -/

/-- The *Bessel order* of a Laplace eigenvalue $`\lambda`: $`i r` with $`r = \sqrt{\lambda - 1/4}`
for $`\lambda \ge 1/4`, and the real $`t = \sqrt{1/4 - \lambda}` for exceptional $`\lambda < 1/4`.
Its square is $`1/4 - \lambda` ({forward}`besselOrder_sq`), and it is the order of the $`K`-Bessel
kernel in the Fourier–Whittaker expansion of a Maass form of eigenvalue $`\lambda`. -/
def besselOrder (lam : ℝ) : ℂ :=
  if 1 / 4 ≤ lam then I * spectralParameter lam else (exceptionalParameter lam : ℂ)

theorem besselOrder_of_one_quarter_le (h : 1 / 4 ≤ lam) :
    besselOrder lam = I * spectralParameter lam :=
  ite_eq_left h

theorem besselOrder_of_isExceptional (h : IsExceptional lam) :
    besselOrder lam = exceptionalParameter lam :=
  ite_eq_right (not_le.2 h)

/-- The real part of the Bessel order is the exceptional parameter $`t`, which is $`0` for
$`\lambda \ge 1/4`. -/
@[simp]
theorem re_besselOrder (lam : ℝ) : (besselOrder lam).re = exceptionalParameter lam := by
  by_cases h : 1 / 4 ≤ lam
  · simp [besselOrder_of_one_quarter_le h, exceptionalParameter_eq_zero_iff.2 h]
  · simp [besselOrder_of_isExceptional (not_le.1 h)]

/-- The imaginary part of the Bessel order is the spectral parameter $`r`, which is $`0` for
$`\lambda \le 1/4`. -/
@[simp]
theorem im_besselOrder (lam : ℝ) : (besselOrder lam).im = spectralParameter lam := by
  by_cases h : 1 / 4 ≤ lam
  · simp [besselOrder_of_one_quarter_le h]
  · simp [besselOrder_of_isExceptional (not_le.1 h),
      spectralParameter_eq_zero_iff.2 (not_le.1 h).le]

/-- The Bessel order is $`t + r i`, with no case distinction. -/
theorem besselOrder_eq_add (lam : ℝ) :
    besselOrder lam = exceptionalParameter lam + spectralParameter lam * I :=
  Complex.ext (by simp) (by simp)

/-- *The square of the Bessel order* is $`1/4 - \lambda`, in both branches. -/
@[simp]
theorem besselOrder_sq (lam : ℝ) : besselOrder lam ^ 2 = 1 / 4 - lam := by
  by_cases h : 1 / 4 ≤ lam
  · rw [besselOrder_of_one_quarter_le h, mul_pow, I_sq, ← ofReal_pow, sq_spectralParameter h]
    push_cast
    ring
  · rw [besselOrder_of_isExceptional (not_le.1 h), ← ofReal_pow,
      sq_exceptionalParameter (not_le.1 h).le]
    push_cast
    ring

/-- The Bessel order determines the eigenvalue. -/
theorem besselOrder_injective : Function.Injective besselOrder := by
  intro lam mu h
  have h₂ : besselOrder lam ^ 2 = besselOrder mu ^ 2 := by rw [h]
  rwa [besselOrder_sq, besselOrder_sq, sub_right_inj, ofReal_inj] at h₂

/-- *The eigenvalue as $`s(1 - s)`*: for $`s = 1/2 + \operatorname{besselOrder}(\lambda)`,
$`s(1 - s) = \lambda`. Above the threshold $`s = 1/2 + i r` lies on the critical line; for
exceptional $`\lambda` it is the real $`1/2 + t`. -/
theorem one_half_add_besselOrder_mul_one_sub (lam : ℝ) :
    (1 / 2 + besselOrder lam) * (1 - (1 / 2 + besselOrder lam)) = lam := by
  linear_combination -besselOrder_sq lam

theorem besselOrder_one_quarter : besselOrder (1 / 4) = 0 := by
  rw [besselOrder_of_one_quarter_le le_rfl, spectralParameter_one_quarter, ofReal_zero, mul_zero]

/-- The eigenvalue $`0` of the constants has Bessel order $`1/2`, so $`s = 1`. -/
@[simp]
theorem besselOrder_zero : besselOrder 0 = 1 / 2 := by
  rw [besselOrder_of_isExceptional (by norm_num [isExceptional_iff]), exceptionalParameter_zero]
  norm_num

/-- *The sign of the order is immaterial*: the $`K`-Bessel kernel of every order {lean}`ν` with
$`\nu^2 = 1/4 - \lambda`, in particular of $`-\operatorname{besselOrder}(\lambda)` or of $`-i r`, is
the kernel of $`\operatorname{besselOrder}(\lambda)`. -/
theorem positiveAxisBesselK_besselOrder_of_sq_eq {ν : ℂ} (h : ν ^ 2 = 1 / 4 - lam) (c : ℝ) :
    positiveAxisBesselK (besselOrder lam) c = positiveAxisBesselK ν c :=
  positiveAxisBesselK_eq_of_sq_eq ((besselOrder_sq lam).trans h.symm) c

end TauCeti.MaassForms
