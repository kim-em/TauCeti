/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.SpecialFunctions.Mathieu.Translations
import scripts.DocRoles

set_option doc.verso true

/-!
# Floquet's theorem and the characteristic exponents of Mathieu's equation

The coefficient $`a - 2q \cos 2z` of Mathieu's equation has period $`\pi`, so the translate by
$`\pi` of a solution is a solution. A solution $`w` with $`w(z + \pi) = e^{i\pi\nu} w(z)` for some
$`\nu \in \mathbb{C}` is a _Floquet solution_ with respect to $`\nu` (DLMF 28.2.14). The translation
by $`\pi` acts on the Cauchy data $`(w(0), w'(0))` of the solutions through the matrix

  $`M = \begin{pmatrix} w_I(\pi) & w_{II}(\pi) \\ w_I'(\pi) & w_{II}'(\pi) \end{pmatrix}`

of DLMF 28.2.15 ({forward}`TauCeti.mathieuMonodromy`), whose determinant is the Wronskian $`1` of
the basic solutions and whose trace is $`w_I(\pi) + w_{II}'(\pi) = 2 w_I(\pi)` (DLMF 28.2.9). So the
Floquet solutions with respect to $`\nu` are governed by the characteristic equation
$`\cos \pi\nu = w_I(\pi; a, q)` (DLMF 28.2.16), whose solutions $`\nu` are the _characteristic
exponents_.

## Main results

* {forward}`TauCeti.det_mathieuMonodromy`, {forward}`TauCeti.trace_mathieuMonodromy`,
  {forward}`TauCeti.charpoly_mathieuMonodromy`,
  {forward}`TauCeti.mem_spectrum_mathieuMonodromy_iff`: $`\det M = 1` and $`tr M = 2 w_I(\pi)`, so
  the eigenvalues of $`M` are the roots of $`\rho^2 - 2 w_I(\pi) \rho + 1`.
* {forward}`TauCeti.IsMathieuSolution.mathieuMonodromy_mulVec`: $`M` maps the Cauchy data of a
  solution at $`0` to those at $`\pi`;
  {forward}`TauCeti.IsMathieuSolution.forall_add_pi_eq_mul_iff_mulVec`: a solution has
  $`w(z + \pi) = \rho w(z)` iff its Cauchy data at $`0` satisfy the eigenvector equation of $`M` for
  $`\rho`; {forward}`TauCeti.IsMathieuSolution.eq_zero_iff`: a solution vanishes iff its Cauchy data
  at $`0` do.
* {forward}`TauCeti.exists_mathieuSolution_forall_add_pi_eq_mul_iff`: a nontrivial solution with
  $`w(z + \pi) = \rho w(z)` exists iff $`\rho^2 - 2 w_I(\pi) \rho + 1 = 0`.
* {forward}`TauCeti.exists_mathieuFloquet_iff` (DLMF 28.2.14–28.2.16): a nontrivial solution with
  $`w(z + \pi) = e^{i\pi\nu} w(z)` exists iff $`\cos \pi\nu = w_I(\pi; a, q)`, and
  {forward}`TauCeti.exists_mathieuFloquet_iff_mem_spectrum`: iff $`e^{i\pi\nu}` is an eigenvalue of
  $`M`.
* {forward}`TauCeti.exists_re_mem_Icc_forall_cos_pi_mul_eq_mathieuWI_pi_iff`: the characteristic
  exponents are the numbers $`\pm\nu_0 + 2n`, $`n \in \mathbb{Z}`, for some $`\nu_0` with
  $`0 \le \operatorname{Re} \nu_0 \le 1`, and
  {forward}`TauCeti.analyticOrderAt_cos_pi_mul_sub_mathieuWI_pi_eq_two_iff`: a characteristic
  exponent $`\nu` is a double root of the characteristic equation iff $`\nu \in \mathbb{Z}`
  (otherwise it is a simple root, by {name}`Complex.analyticOrderAt_cos_pi_mul_sub_of_forall_ne`).
* {forward}`TauCeti.IsMathieuSolution.add_pi_add_sub_pi` (DLMF 28.2.17): every solution satisfies
  $`w(z + \pi) + w(z - \pi) = 2 w_I(\pi) w(z)`, that is $`2 \cos(\pi\nu) w(z)` for a characteristic
  exponent $`\nu`; {forward}`TauCeti.IsMathieuSolution.floquet_or`: for a characteristic exponent
  $`\nu`, every solution $`w` is a Floquet solution with respect to $`\nu`, or
  $`w(z + \pi) - e^{i\pi\nu} w(z)` is a nontrivial Floquet solution with respect to $`-\nu`.

## References

* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, §§19.4, 19.41, pp. 412–414.
* _NIST Digital Library of Mathematical Functions_, equations 28.2.14–28.2.17,
  {url}`https://dlmf.nist.gov/28.2`.

The Floquet theorem, the characteristic equation, the connection formula and the dichotomy are
adapted from B. Braams, [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`), the file DLMF/Mathieu/Basic/Floquet.lean (the
source's Floquet theorem, its characteristic-exponent form,
{forward (full := TauCeti.IsMathieuSolution.add_pi_add_sub_pi)}`IsMathieuSolution.add_pi_add_sub_pi`,
the source's Floquet dichotomy), and the description of the characteristic exponents from the file
DLMF/Mathieu/Properties/FloquetExponents.lean (its description of the characteristic exponents
through the principal exponent, its bound on the real part of the principal exponent, its criterion
for double exponents) of the same project.
-/

public section

open Complex Matrix Polynomial
open scoped Real

namespace TauCeti

variable {a q : ℂ} {w : ℂ → ℂ}

/-! ### The matrix of the translation by $`\pi` -/

section Monodromy

/-- The matrix
$`M = \begin{pmatrix} w_I(\pi) & w_{II}(\pi) \\ w_I'(\pi) & w_{II}'(\pi) \end{pmatrix}` of Mathieu's
equation (DLMF 28.2.15). It maps the Cauchy data at $`0` of a solution to its Cauchy data at $`\pi`
({forward}`TauCeti.IsMathieuSolution.mathieuMonodromy_mulVec`). -/
noncomputable def mathieuMonodromy (a q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![mathieuWI a q π, mathieuWII a q π; deriv (mathieuWI a q) π, deriv (mathieuWII a q) π]

variable (a q) in
/-- Definition of {name}`TauCeti.mathieuMonodromy`. -/
theorem mathieuMonodromy_def :
    mathieuMonodromy a q =
      !![mathieuWI a q π, mathieuWII a q π; deriv (mathieuWI a q) π, deriv (mathieuWII a q) π] :=
  (rfl)

variable (a q) in
/-- The trace of the matrix 28.2.15 is $`w_I(\pi) + w_{II}'(\pi) = 2 w_I(\pi)`. -/
@[simp]
theorem trace_mathieuMonodromy : (mathieuMonodromy a q).trace = 2 * mathieuWI a q π := by
  rw [mathieuMonodromy_def, trace_fin_two_of, ← mathieuWI_pi_eq_deriv_mathieuWII_pi, two_mul]

variable (a q) in
/-- $`\det(M - \mu(I)) = \mu^2 - 2 w_I(\pi) \mu + 1` for the matrix 28.2.15. -/
theorem det_mathieuMonodromy_sub_smul (μ : ℂ) :
    (mathieuMonodromy a q - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      μ ^ 2 - 2 * mathieuWI a q π * μ + 1 := by
  have hM : mathieuMonodromy a q - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![mathieuWI a q π - μ, mathieuWII a q π;
        deriv (mathieuWI a q) π, deriv (mathieuWII a q) π - μ] := by
    rw [mathieuMonodromy_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, det_fin_two_of]
  linear_combination wronskian_mathieuWI_mathieuWII a q π +
    μ * mathieuWI_pi_eq_deriv_mathieuWII_pi a q

variable (a q) in
/-- The determinant of the matrix 28.2.15 is the Wronskian $`1` of the basic solutions. -/
@[simp]
theorem det_mathieuMonodromy : (mathieuMonodromy a q).det = 1 := by
  simpa using det_mathieuMonodromy_sub_smul a q 0

variable (a q) in
/-- The characteristic polynomial of the matrix 28.2.15 is $`X^2 - 2 w_I(\pi) X + 1`. -/
theorem charpoly_mathieuMonodromy :
    (mathieuMonodromy a q).charpoly = X ^ 2 - C (2 * mathieuWI a q π) * X + 1 := by
  rw [charpoly_fin_two, trace_mathieuMonodromy, det_mathieuMonodromy, map_one]

variable (a q) in
/-- The eigenvalues of the matrix 28.2.15 are the roots of $`\rho^2 - 2 w_I(\pi) \rho + 1`. -/
theorem mem_spectrum_mathieuMonodromy_iff {ρ : ℂ} :
    ρ ∈ spectrum ℂ (mathieuMonodromy a q) ↔ ρ ^ 2 - 2 * mathieuWI a q π * ρ + 1 = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_mathieuMonodromy, IsRoot.def]
  simp

/-- The matrix 28.2.15 maps the Cauchy data $`(w(0), w'(0))` of a solution of Mathieu's equation
to its Cauchy data $`(w(\pi), w'(\pi))`. -/
theorem IsMathieuSolution.mathieuMonodromy_mulVec (hw : IsMathieuSolution a q w) :
    mathieuMonodromy a q *ᵥ ![w 0, deriv w 0] = ![w π, deriv w π] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, mathieuMonodromy_def, Fin.sum_univ_two, hw.eq_add π,
      hw.deriv_eq_add π] <;> ring

end Monodromy

/-! ### Floquet's theorem -/

section Floquet

/-- A solution of Mathieu's equation is zero iff its Cauchy data at $`0` vanish. -/
theorem IsMathieuSolution.eq_zero_iff (hw : IsMathieuSolution a q w) :
    w = 0 ↔ ![w 0, deriv w 0] = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ funext fun z ↦ ?_⟩
  have h0 : w 0 = 0 := by simpa using congrFun h 0
  have h1 : deriv w 0 = 0 := by simpa using congrFun h 1
  simp [hw.eq_add z, h0, h1]

/-- A solution of Mathieu's equation satisfies $`w(z + \pi) = \rho w(z)` for all $`z` iff its Cauchy
data at $`0` satisfy the eigenvector equation of the matrix 28.2.15 for {lean}`ρ`. -/
theorem IsMathieuSolution.forall_add_pi_eq_mul_iff_mulVec (hw : IsMathieuSolution a q w)
    (ρ : ℂ) :
    (∀ z, w (z + π) = ρ * w z) ↔
      mathieuMonodromy a q *ᵥ ![w 0, deriv w 0] = ρ • ![w 0, deriv w 0] := by
  rw [hw.mathieuMonodromy_mulVec]
  constructor
  · intro h
    have hd : deriv w π = ρ * deriv w 0 := by
      have := congrArg (fun f ↦ deriv f 0) (funext h)
      simpa only [deriv_comp_add_const, zero_add,
        deriv_const_mul_field] using this
    simp [Matrix.smul_cons, hd, ← h 0]
  · intro h
    have h0 : w π = ρ * w 0 := by simpa using congrFun h 0
    have h1 : deriv w π = ρ * deriv w 0 := by simpa using congrFun h 1
    intro z
    have key := hw.comp_add_pi.eq_of_eq_of_deriv_eq (z₀ := 0) (hw.smul ρ)
      (by simpa using h0)
      (by rw [deriv_comp_add_const, zero_add, deriv_const_smul _ (hw.differentiable 0)]
          simpa using h1)
    simpa using congrFun key z

/-- *Multipliers of Mathieu's equation.* There is a nontrivial solution with
$`w(z + \pi) = \rho w(z)` iff $`\rho^2 - 2 w_I(\pi) \rho + 1 = 0`. -/
theorem exists_mathieuSolution_forall_add_pi_eq_mul_iff (a q ρ : ℂ) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = ρ * w z) ↔
      ρ ^ 2 - 2 * mathieuWI a q π * ρ + 1 = 0 := by
  rw [← det_mathieuMonodromy_sub_smul, ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, hw0, hm⟩
    refine ⟨![w 0, deriv w 0], fun h ↦ hw0 (hw.eq_zero_iff.2 h), ?_⟩
    rw [sub_mulVec, (hw.forall_add_pi_eq_mul_iff_mulVec ρ).1 hm, smul_mulVec, one_mulVec,
      sub_self]
  · rintro ⟨d, hd0, hd⟩
    obtain ⟨u, ⟨hu, hu0, hu1⟩, -⟩ := existsUnique_isMathieuSolution a q 0 (d 0) (d 1)
    have hdata : ![u 0, deriv u 0] = d := by
      ext i
      fin_cases i <;> simp [hu0, hu1]
    refine ⟨u, hu, fun h ↦ hd0 ?_, (hu.forall_add_pi_eq_mul_iff_mulVec ρ).2 ?_⟩
    · rw [← hdata, h]
      simp
    · rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hd
      rwa [hdata]

/-- *Floquet's theorem for Mathieu's equation* (DLMF 28.2.14–28.2.16). For $`\nu \in \mathbb{C}`
there is a nontrivial solution with $`w(z + \pi) = e^{i\pi\nu} w(z)` iff
$`\cos \pi\nu = w_I(\pi; a, q)`. -/
theorem exists_mathieuFloquet_iff (a q ν : ℂ) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = cexp (π * I * ν) * w z) ↔
      Complex.cos (π * ν) = mathieuWI a q π := by
  rw [exists_mathieuSolution_forall_add_pi_eq_mul_iff]
  simpa only [mul_right_comm _ I] using
    (Complex.cos_eq_iff_quadratic (z := π * ν) (w := mathieuWI a q π)).symm

/-- *Floquet's theorem, matrix form* (DLMF 28.2.14–28.2.15). For $`\nu \in \mathbb{C}` there is a
nontrivial solution with $`w(z + \pi) = e^{i\pi\nu} w(z)` iff $`e^{i\pi\nu}` is an eigenvalue of the
matrix 28.2.15. -/
theorem exists_mathieuFloquet_iff_mem_spectrum (a q ν : ℂ) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = cexp (π * I * ν) * w z) ↔
      cexp (π * I * ν) ∈ spectrum ℂ (mathieuMonodromy a q) := by
  rw [mem_spectrum_mathieuMonodromy_iff, exists_mathieuSolution_forall_add_pi_eq_mul_iff]

end Floquet

/-! ### The characteristic exponents -/

section Exponents

variable (a q) in
/-- *The characteristic exponents* (DLMF §28.2(iii)). There is $`\nu_0` with
$`0 \le \operatorname{Re} \nu_0 \le 1` such that the solutions of the characteristic equation
$`\cos \pi\nu = w_I(\pi; a, q)` are exactly the numbers $`\nu_0 + 2n` and $`-\nu_0 + 2n` with
$`n \in \mathbb{Z}`. -/
theorem exists_re_mem_Icc_forall_cos_pi_mul_eq_mathieuWI_pi_iff :
    ∃ ν₀ : ℂ, ν₀.re ∈ Set.Icc 0 1 ∧ ∀ ν : ℂ,
      Complex.cos (π * ν) = mathieuWI a q π ↔ ∃ n : ℤ, ν = ν₀ + 2 * n ∨ ν = -ν₀ + 2 * n :=
  Complex.exists_re_mem_Icc_forall_cos_pi_mul_eq_iff _

/-- *Double characteristic exponents* (DLMF §28.2(iii)). A solution {lean}`ν` of the characteristic
equation $`\cos \pi\nu = w_I(\pi; a, q)` is a double root, a zero of order $`2` of
$`\nu \mapsto \cos \pi\nu - w_I(\pi; a, q)`, iff {lean}`ν` is an integer; otherwise it is a simple
root ({name}`Complex.analyticOrderAt_cos_pi_mul_sub_of_forall_ne`). -/
theorem analyticOrderAt_cos_pi_mul_sub_mathieuWI_pi_eq_two_iff {ν : ℂ}
    (hν : Complex.cos (π * ν) = mathieuWI a q π) :
    analyticOrderAt (fun z : ℂ ↦ Complex.cos (π * z) - mathieuWI a q π) ν = 2 ↔
      ∃ n : ℤ, ν = n :=
  Complex.analyticOrderAt_cos_pi_mul_sub_eq_two_iff hν

end Exponents

/-! ### The connection formula and the Floquet dichotomy -/

section Connection

/-- *The connection formula* (DLMF 28.2.17). Every solution of Mathieu's equation satisfies
$`w(z + \pi) + w(z - \pi) = 2 w_I(\pi) w(z)`; for a characteristic exponent $`\nu` the factor
$`2 w_I(\pi)` is $`2 \cos \pi\nu`. -/
theorem IsMathieuSolution.add_pi_add_sub_pi (hw : IsMathieuSolution a q w) (z : ℂ) :
    w (z + π) + w (z - π) = 2 * mathieuWI a q π * w z := by
  rw [hw.eq_add (z + π), hw.eq_add (z - π), hw.eq_add z, mathieuWI_add_pi, mathieuWI_sub_pi,
    mathieuWII_add_pi, mathieuWII_sub_pi, ← mathieuWI_pi_eq_deriv_mathieuWII_pi]
  ring

/-- *The Floquet dichotomy* (DLMF §28.2(iv), after 28.2.17). If {lean}`ν` is a characteristic
exponent, $`\cos \pi\nu = w_I(\pi; a, q)`, then every solution {lean}`w` of Mathieu's equation
either satisfies $`w(z + \pi) = e^{i\pi\nu} w(z)`, or $`v(z) = w(z + \pi) - e^{i\pi\nu} w(z)` is a
nontrivial solution with $`v(z + \pi) = e^{-i\pi\nu} v(z)`. -/
theorem IsMathieuSolution.floquet_or {ν : ℂ} (hc : Complex.cos (π * ν) = mathieuWI a q π)
    (hw : IsMathieuSolution a q w) :
    (∀ z, w (z + π) = cexp (π * I * ν) * w z) ∨
      (IsMathieuSolution a q (fun z ↦ w (z + π) - cexp (π * I * ν) * w z) ∧
        (fun z ↦ w (z + π) - cexp (π * I * ν) * w z) ≠ 0 ∧
        ∀ z, w (z + π + π) - cexp (π * I * ν) * w (z + π) =
          cexp (π * I * -ν) * (w (z + π) - cexp (π * I * ν) * w z)) := by
  by_cases hv : ∀ z, w (z + π) - cexp (π * I * ν) * w z = 0
  · exact Or.inl fun z ↦ sub_eq_zero.1 (hv z)
  have hs : IsMathieuSolution a q (fun z ↦ w (z + π) - cexp (π * I * ν) * w z) := by
    convert hw.comp_add_pi.add (hw.smul (-cexp (π * I * ν))) using 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine Or.inr ⟨hs, fun h ↦ hv fun z ↦ congrFun h z, fun z ↦ ?_⟩
  have hchar := Complex.cos_eq_iff_quadratic.1 hc
  rw [mul_right_comm _ ν I] at hchar
  have h2 := hw.add_pi_add_sub_pi (z + π)
  rw [add_sub_cancel_right] at h2
  rw [mul_neg, Complex.exp_neg]
  apply mul_left_cancel₀ (Complex.exp_ne_zero (π * I * ν))
  field_simp
  linear_combination cexp (π * I * ν) * h2 - w (z + π) * hchar

end Connection

end TauCeti
