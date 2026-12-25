/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.HahnSeries.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Weakly holomorphic level-one modular functions are polynomials in $`j`

A _weakly holomorphic modular function_ of level one is a holomorphic function $`f` on the upper
half-plane, invariant under $`\operatorname{SL}_2(\mathbb{Z})`, that is meromorphic at $`i\infty`:
its cusp function, the function of $`q = e^{2\pi i\tau}` attached to $`f`, is meromorphic at
$`q = 0`, so $`f` has a Laurent $`q`-expansion $`\sum_n a_n q^n` with finitely many negative powers
of $`q`. This file proves that these functions are exactly the polynomials in the modular invariant
$`j`, and that the polynomial has coefficients in a subring as soon as the _principal part and
constant term_ $`a_n`, $`n \le 0`, of $`f` do.

More precisely, for a commutative ring $`R` with $`\operatorname{Algebra}(R, \mathbb{C})`, a
holomorphic $`\operatorname{SL}_2(\mathbb{Z})`-invariant function $`f` meromorphic at $`i\infty`
whose coefficients $`a_n`, $`n \le 0`, lie in the image of $`R` is $`P(j)` for a polynomial $`P`
over $`R`, of degree at most the order of the pole of $`f` at $`i\infty`. Conversely every $`P(j)`
is such a function, and all of its Laurent $`q`-coefficients lie in the image of $`R`, because the
Laurent $`q`-expansion of $`j = q^{-1} + 744 + 196884 q + \cdots` has integer coefficients. When
$`R \to \mathbb{C}` is injective the polynomial is unique, since $`j` takes infinitely many values
({name}`TauCeti.ModularForm.infinite_range_j`). In particular, the Laurent $`q`-expansion of a
weakly holomorphic modular function is integral as soon as its principal part and constant term are:
this is the integral $`q`-expansion principle in level one. It is the form in which symmetric
functions of the values of $`j` along finite orbits, such as the coefficients of modular
polynomials, are recognised as integral polynomials in $`j`.

The proof is by induction on the order $`N` of the pole at $`i\infty`. If $`N = 0` the cusp function
is analytic at $`0`, so $`f` has a limit at $`i\infty` and is constant
({name}`TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty`). Otherwise, with $`c = a_{-N}` the
leading coefficient of $`f`, the function $`f - c j^N` is again a weakly holomorphic modular
function, with a pole of order less than $`N`, because $`j^N` has Laurent expansion
$`q^{-N} + \cdots`; its principal part and constant term stay in the image of $`R` because those of
$`j^N` are integers.

## Main results

* {forward}`Polynomial.laurentQExpansion_aeval_j`: the Laurent $`q`-expansion of $`P(j)` is $`P`
  evaluated at the Laurent $`q`-expansion of $`j`.
* {forward}`Polynomial.laurentQExpansion_aeval_j_coeff_mem`: the Laurent $`q`-coefficients of
  $`P(j)` lie in the image of $`R`.
* {forward}`TauCeti.ModularForm.exists_natDegree_le_and_aeval_j_eq`: a weakly holomorphic modular
  function with a pole of order at most $`N` at $`i\infty` and principal part and constant term in
  the image of $`R` is $`P(j)` for some $`P \in R[X]` of degree at most $`N`.
* {forward}`TauCeti.ModularForm.exists_aeval_j_eq_iff`: a function on the upper half-plane is a
  polynomial in $`j` over $`R` exactly when it is a weakly holomorphic modular function whose
  principal part and constant term lie in the image of $`R`.
* {forward}`TauCeti.ModularForm.laurentQExpansion_coeff_mem_of_coeff_mem`: the integral
  $`q`-expansion principle.
* {forward}`TauCeti.ModularForm.aeval_j_injective`: the polynomial is unique when
  $`R \to \mathbb{C}` is injective.

## References

* J.-P. Serre, _A Course in Arithmetic_, Graduate Texts in Mathematics 7, Springer, 1973,
  §VII.3.3 (the modular invariant and the modular functions of weight zero).
* D. A. Cox, _Primes of the Form x² + ny²_, 2nd ed., Wiley, 2013, §11.A (holomorphic modular
  functions as polynomials in $`j`) and §11.C (the integral version, for the modular equation).
-/

public section

open Polynomial UpperHalfPlane Filter Topology
open scoped Manifold MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

variable {R : Type*} [CommRing R] [Algebra R ℂ]

namespace TauCeti.ModularForm

private theorem aeval_j_add (p q : R[X]) :
    (fun τ : ℍ ↦ aeval (j τ) (p + q)) = (fun τ ↦ aeval (j τ) p) + fun τ ↦ aeval (j τ) q := by
  ext τ
  simp

private theorem aeval_j_monomial (n : ℕ) (a : R) :
    (fun τ : ℍ ↦ aeval (j τ) (monomial n a)) = (fun _ ↦ algebraMap R ℂ a) * j ^ n := by
  ext τ
  simp [aeval_monomial]

/-- The Laurent $`q`-coefficients of the powers of {name}`j` are integers. -/
private theorem exists_laurentQExpansion_j_pow_coeff_eq_intCast (k : ℕ) (n : ℤ) :
    ∃ m : ℤ, (UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n = m := by
  obtain ⟨m, hm⟩ := HahnSeries.mem_map_rangeS.mp
    (pow_mem (laurentQExpansion_j_mem_map_rangeS (Int.castRingHom ℂ)) k) n
  exact ⟨m, hm.symm⟩

end TauCeti.ModularForm

/-! ### Polynomials in $`j` -/

namespace Polynomial

open TauCeti TauCeti.ModularForm

/-- A polynomial in {name}`j` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_aeval_j (P : R[X]) : MDiff fun τ : ℍ ↦ aeval (j τ) P :=
  P.differentiable_aeval.mdifferentiable.comp j_mdifferentiable

/-- The cusp function of a polynomial in {name}`j` is meromorphic at $`q = 0`. -/
theorem meromorphicAt_cuspFunction_aeval_j (P : R[X]) :
    MeromorphicAt (cuspFunction 1 fun τ : ℍ ↦ aeval (j τ) P) 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [aeval_j_add]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_add hp hq
  | monomial n a =>
    rw [aeval_j_monomial]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_const _)
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow meromorphicAt_cuspFunction_j n)

/-- *The Laurent $`q`-expansion of a polynomial in {name}`j`* is the polynomial evaluated at the
Laurent $`q`-expansion of {name}`j`, its coefficients being mapped to constant Laurent series. -/
theorem laurentQExpansion_aeval_j (P : R[X]) :
    UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) P) =
      eval₂ (HahnSeries.C.comp (algebraMap R ℂ)) (UpperHalfPlane.laurentQExpansion 1 j) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [aeval_j_add, UpperHalfPlane.laurentQExpansion_add
      (meromorphicAt_cuspFunction_aeval_j p) (meromorphicAt_cuspFunction_aeval_j q)]
    simp [hp, hq]
  | monomial n a =>
    rw [aeval_j_monomial, UpperHalfPlane.laurentQExpansion_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_const _)
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow meromorphicAt_cuspFunction_j n),
      UpperHalfPlane.laurentQExpansion_pow meromorphicAt_cuspFunction_j]
    simp [UpperHalfPlane.laurentQExpansion_const]

/-- *The Laurent $`q`-coefficients of a polynomial in {name}`j` over {lean}`R` lie in the image of
{lean}`R`*, as those of {name}`j` are integers. -/
theorem laurentQExpansion_aeval_j_coeff_mem (P : R[X]) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (j τ) P)).coeff n ∈
      (algebraMap R ℂ).range := by
  rw [laurentQExpansion_aeval_j]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, HahnSeries.coeff_add]
    exact add_mem hp hq
  | monomial k a =>
    obtain ⟨m, hm⟩ := exists_laurentQExpansion_j_pow_coeff_eq_intCast k n
    refine ⟨a * m, ?_⟩
    simp [← C_mul_X_pow_eq_monomial, Algebra.smul_def, hm]

end Polynomial

namespace TauCeti.ModularForm

/-! ### The leading term of $`j^N` -/

/-- The Laurent $`q`-expansion of $`j^N` is $`q^{-N}` times a power series with constant term $`1`.
-/
private theorem laurentQExpansion_j_pow_coeff (N : ℕ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ N).coeff n =
      if n + N < 0 then 0
      else ((qExpansion 1 fun τ : ℍ ↦ 𝕢 1 τ * j τ) ^ N).coeff (n + N).natAbs := by
  simp [laurentQExpansion_j, mul_pow, HahnSeries.single_pow, HahnSeries.coeff_single_mul,
    ← map_pow, PowerSeries.coeff_coe, sub_eq_add_neg]

/-- The Laurent $`q`-expansion of $`j^N` vanishes below $`q^{-N}`. -/
private theorem laurentQExpansion_j_pow_coeff_of_lt (N : ℕ) {n : ℤ} (hn : n < -N) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ N).coeff n = 0 := by
  simp [laurentQExpansion_j_pow_coeff, show n + N < 0 by omega]

/-- The leading Laurent $`q`-coefficient of $`j^N` is $`1`, the coefficient of $`q^{-N}`. -/
private theorem laurentQExpansion_j_pow_coeff_neg (N : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ N).coeff (-N) = 1 := by
  have h := qExpansion_qParam_mul_j_coeff_zero
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  simp [laurentQExpansion_j_pow_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, h]

/-! ### Weakly holomorphic modular functions -/

/-- A weakly holomorphic modular function without a pole at $`i\infty` is constant: its cusp
function is analytic at $`0`, so it has a limit at $`i\infty`. -/
private theorem eq_laurentQExpansion_coeff_zero {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (h0 : 0 ≤ meromorphicOrderAt (cuspFunction 1 f) 0) (τ : ℍ) :
    f τ = (UpperHalfPlane.laurentQExpansion 1 f).coeff 0 := by
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 := by
    simpa using UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer (k := 0)
      (by simpa using h0)
  have hper : Function.Periodic (f ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [← modular_T_smul]
      exact hinv _ τ
  rw [UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt han]
  exact levelOne_eq_of_tendsto_atImInfty hf hinv
    ((han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
      fun τ ↦ eq_cuspFunction τ one_ne_zero hper) τ

/-- *A weakly holomorphic modular function is a polynomial in {name}`j`.* Let {lean}`f` be a
holomorphic $`\operatorname{SL}_2(\mathbb{Z})`-invariant function on the upper half-plane whose cusp
function is meromorphic at $`0` with a pole of order at most {lean}`N`, and whose Laurent
$`q`-coefficients $`a_n`, $`n \le 0`, lie in the image of {lean}`R`. Then $`f = P(j)` for a
polynomial $`P` over {lean}`R` of degree at most {lean}`N`. -/
theorem exists_natDegree_le_and_aeval_j_eq {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0) {N : ℕ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0)
    (hR : ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range) :
    ∃ P : R[X], P.natDegree ≤ N ∧ ∀ τ, aeval (j τ) P = f τ := by
  induction N generalizing f with
  | zero =>
    obtain ⟨c, hc⟩ := hR 0 le_rfl
    refine ⟨C c, by simp, fun τ ↦ ?_⟩
    rw [aeval_C, hc, eq_laurentQExpansion_coeff_zero hf hinv hmer (by simpa using hN)]
  | succ N ih =>
    -- subtract `c jᴺ⁺¹`, where `c` is the coefficient of `q⁻ᴺ⁻¹` in `f`
    obtain ⟨c, hc⟩ := hR (-(N + 1 : ℕ)) (by omega)
    set Q : R[X] := C c * X ^ (N + 1)
    set g : ℍ → ℂ := f - fun τ ↦ aeval (j τ) Q
    have hgmer : MeromorphicAt (cuspFunction 1 g) 0 :=
      UpperHalfPlane.meromorphicAt_cuspFunction_sub hmer (meromorphicAt_cuspFunction_aeval_j Q)
    have hcoeff (n : ℤ) : (UpperHalfPlane.laurentQExpansion 1 g).coeff n =
        (UpperHalfPlane.laurentQExpansion 1 f).coeff n -
          algebraMap R ℂ c * (UpperHalfPlane.laurentQExpansion 1 j ^ (N + 1)).coeff n := by
      rw [UpperHalfPlane.laurentQExpansion_sub hmer (meromorphicAt_cuspFunction_aeval_j Q),
        laurentQExpansion_aeval_j, HahnSeries.coeff_sub]
      simp [Q, Algebra.smul_def]
    have hfN := (HahnSeries.le_orderTop_iff_forall.mp
      ((UpperHalfPlane.orderTop_laurentQExpansion hmer).symm ▸ hN))
    have hgN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 g) 0 := by
      rw [← UpperHalfPlane.orderTop_laurentQExpansion hgmer,
        HahnSeries.le_orderTop_iff_forall]
      intro n hn
      rw [hcoeff]
      have hn : n < -N := WithTop.coe_lt_coe.mp hn
      rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with hn | rfl
      · rw [hfN n (WithTop.coe_lt_coe.mpr hn), laurentQExpansion_j_pow_coeff_of_lt _ hn, mul_zero,
          sub_zero]
      · rw [laurentQExpansion_j_pow_coeff_neg, mul_one, hc, sub_self]
    obtain ⟨P, hPdeg, hP⟩ := ih (hf.sub (mdifferentiable_aeval_j Q))
      (fun γ τ ↦ by simp only [Pi.sub_apply, hinv, j_smul_SL2Z]) hgmer hgN fun n hn ↦ by
        obtain ⟨m, hm⟩ := exists_laurentQExpansion_j_pow_coeff_eq_intCast (N + 1) n
        rw [hcoeff, hm]
        exact sub_mem (hR n hn) (mul_mem ⟨c, rfl⟩ ⟨m, map_intCast _ m⟩)
    refine ⟨P + Q, natDegree_add_le_of_degree_le (hPdeg.trans (Nat.le_succ N))
      (natDegree_C_mul_X_pow_le c (N + 1)), fun τ ↦ ?_⟩
    rw [map_add, hP]
    simp

/-- *A weakly holomorphic modular function is a polynomial in {name}`j`.* A holomorphic
$`\operatorname{SL}_2(\mathbb{Z})`-invariant function on the upper half-plane whose cusp function is
meromorphic at $`0`, and whose Laurent $`q`-coefficients $`a_n`, $`n \le 0`, lie in the image of
{lean}`R`, is $`P(j)` for a polynomial $`P` over {lean}`R`. -/
theorem exists_aeval_j_eq {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hR : ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range) :
    ∃ P : R[X], ∀ τ, aeval (j τ) P = f τ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
    cases meromorphicOrderAt (cuspFunction 1 f) 0 using WithTop.recTopCoe with
    | top => exact ⟨0, le_top⟩
    | coe m => exact ⟨(-m).toNat, WithTop.coe_le_coe.mpr (by omega)⟩
  obtain ⟨P, -, hP⟩ := exists_natDegree_le_and_aeval_j_eq hf hinv hmer hN hR
  exact ⟨P, hP⟩

/-- *Polynomials in {name}`j` are the weakly holomorphic modular functions.* A function on the upper
half-plane is a polynomial in {name}`j` over {lean}`R` exactly when it is holomorphic, invariant
under $`\operatorname{SL}_2(\mathbb{Z})` and meromorphic at $`i\infty`, with principal part and
constant term in the image of {lean}`R`. -/
theorem exists_aeval_j_eq_iff {f : ℍ → ℂ} :
    (∃ P : R[X], ∀ τ, aeval (j τ) P = f τ) ↔
      MDiff f ∧ (∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) ∧
        MeromorphicAt (cuspFunction 1 f) 0 ∧
          ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range := by
  refine ⟨?_, fun ⟨hf, hinv, hmer, hR⟩ ↦ exists_aeval_j_eq hf hinv hmer hR⟩
  rintro ⟨P, hP⟩
  obtain rfl : (fun τ ↦ aeval (j τ) P) = f := funext hP
  exact ⟨mdifferentiable_aeval_j P, fun γ τ ↦ by simp only [j_smul_SL2Z],
    meromorphicAt_cuspFunction_aeval_j P, fun n _ ↦ laurentQExpansion_aeval_j_coeff_mem P n⟩

/-- *The integral $`q`-expansion principle in level one.* If the principal part and the constant
term of the Laurent $`q`-expansion of a weakly holomorphic modular function lie in the image of
{lean}`R`, then so does every Laurent $`q`-coefficient. -/
theorem laurentQExpansion_coeff_mem_of_coeff_mem {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hR : ∀ n ≤ 0, (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range)
    (n : ℤ) : (UpperHalfPlane.laurentQExpansion 1 f).coeff n ∈ (algebraMap R ℂ).range := by
  obtain ⟨P, hP⟩ := exists_aeval_j_eq hf hinv hmer hR
  obtain rfl : (fun τ ↦ aeval (j τ) P) = f := funext hP
  exact laurentQExpansion_aeval_j_coeff_mem P n

/-! ### Uniqueness -/

/-- *Uniqueness of the polynomial in {name}`j`.* When $`R \to \mathbb{C}` is injective, two
polynomials over {lean}`R` that agree after evaluation at {name}`j` on the upper half-plane are
equal. -/
theorem aeval_j_injective (hR : Function.Injective (algebraMap R ℂ)) :
    Function.Injective fun (P : R[X]) (τ : ℍ) ↦ aeval (j τ) P := by
  intro P Q hPQ
  refine map_injective _ hR (sub_eq_zero.mp (eq_zero_of_infinite_isRoot _
    (infinite_range_j.mono ?_)))
  rintro _ ⟨τ, rfl⟩
  simpa [IsRoot, eval_map_algebraMap, sub_eq_zero] using congrFun hPQ τ

end TauCeti.ModularForm
