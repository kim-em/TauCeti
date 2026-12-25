/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.QuadraticOrder.NormOne
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphs of a binary quadratic form and norm-one units

The stabilizer of an integral binary quadratic form $`f = (a, b, c)` in
$`\operatorname{SL}(2, \mathbb{Z})` is its group of proper automorphs. For primitive $`f` of
discriminant $`D = b^2 - 4ac` it is isomorphic to the group of norm-one units of the quadratic order
$`\mathcal{O}_D = \mathbb{Z}[(D + \sqrt{D})/2]` of discriminant $`D`. The unit $`x + y\sqrt{D}`
corresponds to the automorph
```
!![x - b y, -2 c y; 2 a y, x + b y],
```
classically written
{forward_lean (ns := TauCeti.BinaryQuadraticForm)}`!![(t - b u)/2, -c u; a u, (t + b u)/2]` with
$`t^2 - D u^2 = 4`. The assignment is the regular representation of the order on $`\mathbb{Z}^2`:
the generator $`(D + \sqrt{D})/2` acts by the integral matrix
{forward_lean}`M = !![(D - b)/2, -c; a, (D + b)/2]` of trace $`D`, which satisfies
$`M^2 = (D - D^2)/4 + D M` and whose form $`Q_M` ({name}`TauCeti.BinaryQuadraticForm.ofMatrix`) is
$`f`. The determinant of the representation is the norm. Matrices commuting with $`M` fix
$`Q_M = f`; conversely an automorph of $`f` commutes with $`M`, because $`Q_M` and the trace
determine $`M`, and primitivity of $`f` makes its coordinates against $`M` integral.

The same argument works with coefficients in any commutative ring $`R` in which $`2` is not a zero
divisor, such as $`\mathbb{Z}_p`, $`\mathbb{Q}_p`, $`\mathbb{R}` or $`\mathbb{Q}`, for every form
whose coefficients $`a`, $`b`, $`c` generate the unit ideal of $`R`. This holds for every primitive
form, over a field of characteristic zero for every nonzero form (such as the non-primitive
$`2 x^2 + 2 y^2` over $`\mathbb{Q}`), and over $`\mathbb{Z}_p` for every form whose content is prime
to $`p`; over $`\mathbb{Z}` it is primitivity. Reading $`f` over $`R`, its automorphs in
$`\operatorname{SL}(2, R)` are the norm-one elements of $`R \otimes \mathcal{O}_D`, in the integral
model $`R[\omega]/(\omega^2 - D \omega + (D^2 - D)/4)` of $`\mathcal{O}_D` with coefficients in
$`R`. This is the group of $`R`-points of the norm-one group scheme of $`\mathcal{O}_D`. This group
scheme is a torus over $`R` only when $`D` is invertible in $`R`: for $`f = x^2`, of discriminant
$`0`, it is $`\mu_2 \times \mathbb{G}_a` over $`\mathbb{Q}`. The identification is natural in $`R`:
a ring homomorphism $`R \to S` maps automorphs entrywise exactly as it maps the coordinates of
norm-one elements. The hypothesis on $`2` cannot be dropped: over $`\mathbb{F}_2` the coordinate
swap is an automorph of $`x y` of determinant one, but $`x y` corresponds to the order
$`\mathbb{F}_2 \times \mathbb{F}_2`, whose only norm-one element is $`1`.

The isomorphism holds for all such forms, including those of square or zero discriminant. The
discriminant is a parameter $`D` with a proof of $`\operatorname{discrim}(f) = D`, so that the
target needs no transport along an equality of discriminants.

## Main results

* {forward}`TauCeti.BinaryQuadraticForm.stabilizerEquivUnitary`: for $`f` of discriminant $`D` whose
  coefficients generate the unit ideal of $`R`, and $`R` without $`2`-torsion, the automorphs of
  $`f` over $`R` are the norm-one elements of the order of discriminant $`D` with coefficients in
  $`R`.
* {forward}`TauCeti.BinaryQuadraticForm.coe_stabilizerEquivUnitary_symm_apply`: the automorph
  attached to a norm-one element $`x + y \omega`.
* {forward}`TauCeti.BinaryQuadraticForm.map_stabilizerEquivUnitary_symm_apply`: naturality in the
  coefficient ring.
* {forward}`TauCeti.BinaryQuadraticForm.forall_coe_stabilizerEquivUnitary_symm_apply_mem_iff`: for
  primitive $`f`, the automorph of a norm-one element has entries in a subring exactly when its
  coordinates do.
* {forward}`TauCeti.BinaryQuadraticForm.stabilizerEquivNormOneUnits`: over $`\mathbb{Z}`, the
  automorphs of $`f` are the norm-one units of the order of discriminant $`D`.
* {forward}`TauCeti.BinaryQuadraticForm.map_stabilizerEquivNormOneUnits_symm_apply`: the automorph
  attached to the unit $`x + y\sqrt{D}`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §2 and §7.
* L. E. Dickson, _Introduction to the Theory of Numbers_, Chapter VII.
-/

public section

open Matrix MulAction QuadraticAlgebra
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

variable {R : Type*} [CommRing R] (f : BinaryQuadraticForm ℤ) {D : ℤ}

/-! ### The integral generator matrix -/

/-- {lean}`f` has discriminant $`D^2 - 4 n` for the norm $`n = -(D - D^2)/4` of $`(D + \sqrt{D})/2`.
-/
private theorem discrim_eq_sq_sub_four_mul (hfD : f.discrim = D) :
    f.discrim = D ^ 2 - 4 * -((D - D ^ 2) / 4) := by
  have h := QuadraticOrder.parameter_discr D (hfD ▸ f.discrim_emod_four_eq_zero_or_one)
  rw [QuadraticAlgebra.discr_def] at h
  linear_combination hfD - h

/-- The integral matrix of trace {lean}`D` and determinant $`-(D - D^2)/4` whose form $`Q_M` is
{lean}`f`. The generator $`(D + \sqrt{D})/2` of the order acts on $`\mathbb{Z}^2` by this matrix. -/
private def generatorMatrix (hfD : f.discrim = D) : Matrix (Fin 2) (Fin 2) ℤ :=
  (ofMatrixEquiv D (-((D - D ^ 2) / 4))).symm ⟨f, discrim_eq_sq_sub_four_mul f hfD⟩

private theorem generatorMatrix_eq (hfD : f.discrim = D) :
    generatorMatrix f hfD = !![(D - f.b) / 2, -f.c; f.a, D - (D - f.b) / 2] :=
  coe_ofMatrixEquiv_symm_apply _

private theorem det_generatorMatrix (hfD : f.discrim = D) :
    (generatorMatrix f hfD).det = -((D - D ^ 2) / 4) :=
  ((ofMatrixEquiv _ _).symm _).property.2

/-! ### The regular representation over a coefficient ring -/

variable (R) in
/-- The generator matrix with its entries read in {lean}`R`. -/
private def castGeneratorMatrix (hfD : f.discrim = D) : Matrix (Fin 2) (Fin 2) R :=
  (generatorMatrix f hfD).map (Int.cast : ℤ → R)

private theorem castGeneratorMatrix_eq (hfD : f.discrim = D) :
    castGeneratorMatrix R f hfD = !![(((D - f.b) / 2 : ℤ) : R), -(f.c : R); (f.a : R),
      ((D - (D - f.b) / 2 : ℤ) : R)] := by
  rw [castGeneratorMatrix, generatorMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The form $`Q_M` of the generator matrix over {lean}`R` is {lean}`f` read over {lean}`R`. -/
private theorem ofMatrix_castGeneratorMatrix (hfD : f.discrim = D) :
    ofMatrix (castGeneratorMatrix R f hfD) = f.map (Int.castRingHom R) := by
  have he := two_mul_ediv_two_of_discrim_eq (discrim_eq_sq_sub_four_mul f hfD)
  rw [castGeneratorMatrix_eq]
  ext
  · simp [ofMatrix_a]
  · simp only [ofMatrix_b, of_apply, cons_val', cons_val_one, cons_val_zero, empty_val',
      cons_val_fin_one, map_b, eq_intCast]
    have h := congrArg (Int.cast : ℤ → R)
      (by linear_combination -he : D - (D - f.b) / 2 - (D - f.b) / 2 = f.b)
    push_cast at h ⊢
    exact h
  · simp [ofMatrix_c]

private theorem trace_castGeneratorMatrix (hfD : f.discrim = D) :
    (castGeneratorMatrix R f hfD).trace = D := by
  rw [castGeneratorMatrix_eq, trace_fin_two_of]
  push_cast
  ring

private theorem det_castGeneratorMatrix (hfD : f.discrim = D) :
    (castGeneratorMatrix R f hfD).det = -(((D - D ^ 2) / 4 : ℤ) : R) := by
  rw [castGeneratorMatrix, ← Int.cast_det, det_generatorMatrix, Int.cast_neg]

private theorem castGeneratorMatrix_mul_self (hfD : f.discrim = D) :
    castGeneratorMatrix R f hfD * castGeneratorMatrix R f hfD =
      (((D - D ^ 2) / 4 : ℤ) : R) • 1 + (D : R) • castGeneratorMatrix R f hfD := by
  rw [← sq, sq_eq_trace_smul_sub_det_smul_one_fin_two, trace_castGeneratorMatrix,
    det_castGeneratorMatrix, neg_smul, sub_neg_eq_add, add_comm]

variable (R) in
/-- The regular representation of the order of discriminant {lean}`D`, with coefficients in
{lean}`R`, in the coordinates of {lean}`f`. -/
private def regularRep (hfD : f.discrim = D) :
    QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  QuadraticAlgebra.lift ⟨castGeneratorMatrix R f hfD, castGeneratorMatrix_mul_self f hfD⟩

private theorem regularRep_apply (hfD : f.discrim = D)
    (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D) :
    regularRep R f hfD z = z.re • 1 + z.im • castGeneratorMatrix R f hfD :=
  lift_apply_apply _ z

private theorem regularRep_eq (hfD : f.discrim = D)
    (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D) :
    regularRep R f hfD z = !![z.re + z.im * (((D - f.b) / 2 : ℤ) : R), -f.c * z.im;
      f.a * z.im, z.re + z.im * ((D - (D - f.b) / 2 : ℤ) : R)] := by
  rw [regularRep_apply, castGeneratorMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The determinant of the regular representation is the norm. -/
private theorem det_regularRep (hfD : f.discrim = D)
    (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D) :
    (regularRep R f hfD z).det = z.norm := by
  have hW := det_castGeneratorMatrix (R := R) f hfD
  rw [castGeneratorMatrix_eq, det_fin_two_of] at hW
  rw [regularRep_eq, det_fin_two_of, norm_def]
  push_cast at hW ⊢
  linear_combination z.im ^ 2 * hW

/-- An element of the order acts by a matrix commuting with the generator matrix, hence by an
automorph of $`f = Q_M` for the generator matrix $`M`. -/
private theorem regularRep_smul_eq (hfD : f.discrim = D)
    {z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D} {γ : SL(2, R)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) R) = regularRep R f hfD z) :
    γ • f.map (Int.castRingHom R) = f.map (Int.castRingHom R) := by
  have hω : regularRep R f hfD ω = castGeneratorMatrix R f hfD := by simp [regularRep_apply]
  rw [← ofMatrix_castGeneratorMatrix f hfD, ← hω]
  exact smul_ofMatrix_eq_self_of_commute (hγ ▸ (Commute.all z ω).map (regularRep R f hfD))

/-- The norm-one elements of the order act on $`R^2` by automorphs of {lean}`f`. -/
private def unitaryToStabilizer (hfD : f.discrim = D) :
    unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D) →*
      stabilizer SL(2, R) (f.map (Int.castRingHom R)) where
  toFun z := ⟨⟨regularRep R f hfD z, by
      rw [det_regularRep, norm_eq_one_iff_mem_unitary]
      exact z.prop⟩, mem_stabilizer_iff.mpr <| regularRep_smul_eq f hfD (z := z) rfl⟩
  map_one' := Subtype.ext <| Subtype.ext <| map_one (regularRep R f hfD)
  map_mul' z w := Subtype.ext <| Subtype.ext <| map_mul (regularRep R f hfD) z.val w.val

private theorem coe_unitaryToStabilizer (hfD : f.discrim = D)
    (z : unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D)) :
    ((unitaryToStabilizer f hfD z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      regularRep R f hfD z := (rfl)

/-- When the coefficients of {lean}`f` generate the unit ideal of {lean}`R`, distinct elements of
the order act differently on $`R^2`: the off-diagonal entries and the difference of the diagonal
entries of the action of $`z` are {name}`QuadraticAlgebra.im` $`z` times the coefficients {name}`a`,
$`-c` and {name}`b` of {lean}`f`. -/
private theorem regularRep_injective (hfD : f.discrim = D)
    (hf : Ideal.span {(f.a : R), (f.b : R), (f.c : R)} = ⊤) :
    Function.Injective (regularRep R f hfD) := by
  intro z w h
  obtain ⟨u, v, t, h1⟩ := Submodule.mem_span_triple.mp ((Ideal.eq_top_iff_one _).mp hf)
  simp only [smul_eq_mul] at h1
  have he := two_mul_ediv_two_of_discrim_eq (discrim_eq_sq_sub_four_mul f hfD)
  have he' := congrArg (Int.cast : ℤ → R) he
  rw [regularRep_eq, regularRep_eq] at h
  have h₀₀ := congrFun₂ h 0 0
  have h₀₁ := congrFun₂ h 0 1
  have h₁₀ := congrFun₂ h 1 0
  have h₁₁ := congrFun₂ h 1 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    at h₀₀ h₀₁ h₁₀ h₁₁
  push_cast at h₀₀ h₀₁ h₁₀ h₁₁ he'
  -- `a`, `b` and `c` times `z.im - w.im` vanish, and `a`, `b`, `c` generate the unit ideal
  have him : z.im = w.im := by
    linear_combination -(z.im - w.im) * h1 + u * h₁₀ - t * h₀₁ + v * (h₁₁ - h₀₀) +
      v * (z.im - w.im) * he'
  ext
  · linear_combination h₀₀ - (((D - f.b) / 2 : ℤ) : R) * him
  · exact him

/-- When $`2` is not a zero divisor and the coefficients of {lean}`f` generate the unit ideal of
{lean}`R`, every automorph of {lean}`f` over {lean}`R` is the image of a norm-one element of the
order. -/
private theorem unitaryToStabilizer_surjective (hfD : f.discrim = D)
    (hf : Ideal.span {(f.a : R), (f.b : R), (f.c : R)} = ⊤) (h2 : IsLeftRegular (2 : R)) :
    Function.Surjective (unitaryToStabilizer (R := R) f hfD) := by
  rintro ⟨γ, hγ⟩
  -- An automorph of `f = Q_M` commutes with the generator matrix `M`.
  have hcomm : (γ : Matrix (Fin 2) (Fin 2) R) * castGeneratorMatrix R f hfD =
      castGeneratorMatrix R f hfD * γ := by
    rw [← commute_iff_eq, ← mem_stabilizer_ofMatrix_iff_commute h2, ofMatrix_castGeneratorMatrix]
    exact hγ
  have he := two_mul_ediv_two_of_discrim_eq (discrim_eq_sq_sub_four_mul f hfD)
  have he' := congrArg (Int.cast : ℤ → R) he
  rw [castGeneratorMatrix_eq] at hcomm
  have h₀₀ := congrFun₂ hcomm 0 0
  have h₀₁ := congrFun₂ hcomm 0 1
  have h₁₀ := congrFun₂ hcomm 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at h₀₀ h₀₁ h₁₀
  push_cast at h₀₀ h₀₁ h₁₀ he'
  set p := γ 0 0
  set q := γ 0 1
  set r := γ 1 0
  set s := γ 1 1
  -- Commuting with the generator matrix: three linear relations in the entries.
  have hT₁ : (f.a : R) * q + f.c * r = 0 := by linear_combination h₀₀
  have hT₂ : (f.b : R) * q + f.c * (s - p) = 0 := by linear_combination h₀₁ + q * he'
  have hT₃ : (f.b : R) * r - f.a * (s - p) = 0 := by linear_combination -h₁₀ + r * he'
  -- A Bézout relation for `a`, `b` and `c` in `R` turns proportionality to `(c, a, b)` into a
  -- multiple with coefficient in `R`.
  obtain ⟨u, v, w, h1⟩ := Submodule.mem_span_triple.mp ((Ideal.eq_top_iff_one _).mp hf)
  simp only [smul_eq_mul] at h1
  set n := (u : R) * r + v * (s - p) - w * q
  have hr : r = f.a * n := by linear_combination v * hT₃ + w * hT₁ - r * h1
  have hq : q = -f.c * n := by linear_combination u * hT₁ + v * hT₂ - q * h1
  have hs : s = p + f.b * n := by linear_combination (-u) * hT₃ + w * hT₂ - (s - p) * h1
  set z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D :=
    ⟨p - n * (((D - f.b) / 2 : ℤ) : R), n⟩
  have hz : regularRep R f hfD z = γ := by
    refine Eq.trans ?_ (eta_fin_two (γ : Matrix (Fin 2) (Fin 2) R)).symm
    rw [regularRep_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z, p, q, r, s, hq, hr, hs]
    linear_combination -n * he'
  have hzu : z ∈ unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D) := by
    rw [← norm_eq_one_iff_mem_unitary, ← det_regularRep f hfD, hz, SpecialLinearGroup.det_coe]
  refine ⟨⟨z, hzu⟩, ?_⟩
  ext : 2
  rw [coe_unitaryToStabilizer, hz]

/-- When the coefficients of {lean}`f` generate the unit ideal of {lean}`R`, the norm-one elements
of the order with coefficients in {lean}`R` are the automorphs of {lean}`f` over {lean}`R`. -/
private noncomputable def unitaryEquivStabilizer (hfD : f.discrim = D)
    (hf : Ideal.span {(f.a : R), (f.b : R), (f.c : R)} = ⊤) (h2 : IsLeftRegular (2 : R)) :
    unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D) ≃*
      stabilizer SL(2, R) (f.map (Int.castRingHom R)) :=
  MulEquiv.ofBijective (unitaryToStabilizer f hfD)
    ⟨fun z w h ↦ Subtype.ext <| regularRep_injective f hfD hf <| by
      simpa only [coe_unitaryToStabilizer] using
        congrArg (fun γ : stabilizer SL(2, R) (f.map (Int.castRingHom R)) ↦
          ((γ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) h,
      unitaryToStabilizer_surjective f hfD hf h2⟩

private theorem unitaryEquivStabilizer_apply (hfD : f.discrim = D)
    (hf : Ideal.span {(f.a : R), (f.b : R), (f.c : R)} = ⊤) (h2 : IsLeftRegular (2 : R))
    (z : unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D)) :
    unitaryEquivStabilizer f hfD hf h2 z = unitaryToStabilizer f hfD z :=
  MulEquiv.ofBijective_apply _ _ _

/-! ### Automorphs and norm-one elements over a coefficient ring -/

variable {f}

/-- *Automorphs are norm-one elements of the order.* Let {lean}`f` be an integral binary quadratic
form of discriminant {lean}`D`, and let {lean}`R` be a commutative ring in which $`2` is not a zero
divisor and the coefficients {name}`a`, {name}`b`, {name}`c` of {lean}`f` generate the unit ideal,
for instance any {lean}`R` when {lean}`f` is primitive ({name}`IsPrimitive.span_intCast_eq_top`).
The proper automorphs of {lean}`f` with coefficients in {lean}`R` form a group isomorphic to the
norm-one elements of $`R[\omega]/(\omega^2 - D \omega + (D^2 - D)/4)`, the quadratic order
$`\mathbb{Z}[(D + \sqrt{D})/2]` of discriminant {lean}`D` with coefficients in {lean}`R`. The
inverse is described by {forward}`coe_stabilizerEquivUnitary_symm_apply`. -/
noncomputable def stabilizerEquivUnitary (hf : Ideal.span {(f.a : R), (f.b : R), (f.c : R)} = ⊤)
    (hfD : f.discrim = D) (h2 : IsLeftRegular (2 : R)) :
    stabilizer SL(2, R) (f.map (Int.castRingHom R)) ≃*
      unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D) :=
  (unitaryEquivStabilizer f hfD hf h2).symm

/-- The automorph attached to the norm-one element $`x + y \omega`, where $`\omega` is the image of
$`(D + \sqrt{D})/2`, is
$`\begin{pmatrix} x + y (D - b)/2 & -c y \\ a y & x + y (D + b)/2 \end{pmatrix}`. -/
theorem coe_stabilizerEquivUnitary_symm_apply
    (hf : Ideal.span {(f.a : R), (f.b : R), (f.c : R)} = ⊤) (hfD : f.discrim = D)
    (h2 : IsLeftRegular (2 : R))
    (z : unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D)) :
    (((stabilizerEquivUnitary hf hfD h2).symm z : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      let x := (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).re
      let y := (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).im
      !![x + y * (((D - f.b) / 2 : ℤ) : R), -f.c * y;
        f.a * y, x + y * (((D + f.b) / 2 : ℤ) : R)] := by
  have he := two_mul_ediv_two_of_discrim_eq (discrim_eq_sq_sub_four_mul f hfD)
  have hD : D - (D - f.b) / 2 = (D + f.b) / 2 := by omega
  rw [stabilizerEquivUnitary, MulEquiv.symm_symm, unitaryEquivStabilizer_apply,
    coe_unitaryToStabilizer, regularRep_eq, hD]

/-- *Naturality in the coefficient ring.* A ring homomorphism {lean}`φ : R →+* S` maps the automorph
attached to a norm-one element {lean}`z` over {lean}`R` entrywise to the automorph attached to the
norm-one element over {lean}`S` whose coordinates are the images of those of {lean}`z`. -/
theorem map_stabilizerEquivUnitary_symm_apply {S : Type*} [CommRing S] (φ : R →+* S)
    (hf : Ideal.span {(f.a : R), (f.b : R), (f.c : R)} = ⊤) (hfD : f.discrim = D)
    (hR : IsLeftRegular (2 : R)) (hS : IsLeftRegular (2 : S))
    (z : unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D))
    (w : unitary (QuadraticAlgebra S (((D - D ^ 2) / 4 : ℤ) : S) D))
    (hre : (w : QuadraticAlgebra S (((D - D ^ 2) / 4 : ℤ) : S) D).re =
      φ (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).re)
    (him : (w : QuadraticAlgebra S (((D - D ^ 2) / 4 : ℤ) : S) D).im =
      φ (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).im) :
    SpecialLinearGroup.map φ ((stabilizerEquivUnitary hf hfD hR).symm z : SL(2, R)) =
      ((stabilizerEquivUnitary (by
          simpa [Ideal.map_span, Ideal.map_top, Set.image_insert_eq] using
            congrArg (Ideal.map φ) hf) hfD hS).symm w : SL(2, S)) := by
  ext i j
  rw [SpecialLinearGroup.map_apply_coe,
    coe_stabilizerEquivUnitary_symm_apply, coe_stabilizerEquivUnitary_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [hre, him]

/-- *Integral automorphs are integral norm-one elements.* For a primitive form {lean}`f`, the
automorph attached to a norm-one element {lean}`z` has all its entries in a subring {lean}`S` of
{lean}`R` exactly when both coordinates of {lean}`z` lie in {lean}`S`. The entries
{forward_lean}`a y`, {forward_lean}`b y` and {forward_lean}`c y` recover $`y` through a Bézout
relation among the coefficients, which is where primitivity enters. For instance, over
$`R = \mathbb{Q}_p` and $`S = \mathbb{Z}_p`, the automorphs in $`\operatorname{SL}(2, \mathbb{Z}_p)`
are the norm-one elements of the order with coefficients in $`\mathbb{Z}_p`. -/
theorem forall_coe_stabilizerEquivUnitary_symm_apply_mem_iff (hf : f.IsPrimitive)
    (hfD : f.discrim = D) (h2 : IsLeftRegular (2 : R)) (S : Subring R)
    (z : unitary (QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D)) :
    (∀ i j, (((stabilizerEquivUnitary hf.span_intCast_eq_top hfD h2).symm z : SL(2, R)) :
        Matrix (Fin 2) (Fin 2) R) i j ∈ S) ↔
      (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).re ∈ S ∧
        (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).im ∈ S := by
  set x := (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).re
  set y := (z : QuadraticAlgebra R (((D - D ^ 2) / 4 : ℤ) : R) D).im
  have hb : (D + f.b) / 2 - (D - f.b) / 2 = f.b := by
    have := two_mul_ediv_two_of_discrim_eq (discrim_eq_sq_sub_four_mul f hfD)
    omega
  rw [coe_stabilizerEquivUnitary_symm_apply]
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at h00 h01 h10 h11
    -- The entries give `a y`, `b y` and `c y` in `S`, hence `y` by the Bézout relation.
    have hcy : (f.c : R) * y ∈ S := by simpa only [neg_mul, neg_mem_iff] using h01
    have hby : (f.b : R) * y ∈ S := by
      have := S.sub_mem h11 h00
      rwa [add_sub_add_left_eq_sub, ← mul_sub, ← Int.cast_sub, hb, mul_comm] at this
    obtain ⟨u, v, w, huvw⟩ := hf.exists_linearCombination_eq_one
    have hy : y ∈ S := by
      have hsum := S.add_mem (S.add_mem (S.mul_mem (intCast_mem S u) h10)
        (S.mul_mem (intCast_mem S v) hby)) (S.mul_mem (intCast_mem S w) hcy)
      have hy' : (u : R) * ((f.a : R) * y) + (v : R) * ((f.b : R) * y) + (w : R) * ((f.c : R) * y)
          = y := by
        have := congrArg (Int.cast : ℤ → R) huvw
        push_cast at this
        linear_combination y * this
      rwa [hy'] at hsum
    refine ⟨?_, hy⟩
    have := S.sub_mem h00 (S.mul_mem hy (intCast_mem S ((D - f.b) / 2)))
    rwa [add_sub_cancel_right] at this
  · rintro ⟨hx, hy⟩ i j
    fin_cases i <;> fin_cases j <;>
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact S.add_mem hx (S.mul_mem hy (intCast_mem S _))
    · exact S.mul_mem (S.neg_mem (intCast_mem S _)) hy
    · exact S.mul_mem (intCast_mem S _) hy
    · exact S.add_mem hx (S.mul_mem hy (intCast_mem S _))

/-! ### Integral automorphs and norm-one units -/

/-- *Automorphs are norm-one units.* For a primitive integral binary quadratic form {lean}`f` of
discriminant {lean}`D`, the proper automorphs of {lean}`f` form a group isomorphic to the norm-one
units of the quadratic order $`\mathbb{Z}[(D + \sqrt{D})/2]` of discriminant {lean}`D`. This is the
case $`R = \mathbb{Z}` of {name}`stabilizerEquivUnitary`, read in the embedded order. The inverse is
described by {forward}`map_stabilizerEquivNormOneUnits_symm_apply`. -/
noncomputable def stabilizerEquivNormOneUnits (hf : f.IsPrimitive) (hfD : f.discrim = D) :
    stabilizer SL(2, ℤ) f ≃*
      QuadraticOrder.normOneUnits D (hfD ▸ f.discrim_emod_four_eq_zero_or_one) :=
  -- `Int.cast : ℤ → ℤ` is the identity by definition (`Int.cast_id` is `rfl`), so the
  -- parameters of the integral model read over `ℤ` are those of `normOneUnitsEquivUnitary`.
  (MulEquiv.subgroupCongr (by rw [Int.castRingHom_int, map_id])).trans <|
    (stabilizerEquivUnitary hf.span_intCast_eq_top hfD
      (IsRegular.of_ne_zero two_ne_zero).left).trans
        (QuadraticOrder.normOneUnitsEquivUnitary D _).symm

/-- The automorph attached to the norm-one unit $`x + y\sqrt{D}` of the order is
$`\begin{pmatrix} x - b y & -2 c y \\ 2 a y & x + b y \end{pmatrix}`, read over $`\mathbb{Q}`. -/
theorem map_stabilizerEquivNormOneUnits_symm_apply (hf : f.IsPrimitive) (hfD : f.discrim = D)
    (u : QuadraticOrder.normOneUnits D (hfD ▸ f.discrim_emod_four_eq_zero_or_one)) :
    (((stabilizerEquivNormOneUnits hf hfD).symm u : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) =
      let O := QuadraticOrder.toSubalgebra D (hfD ▸ f.discrim_emod_four_eq_zero_or_one)
      let x := ((u : Oˣ) : QuadraticAlgebra ℚ (D : ℚ) 0).re
      let y := ((u : Oˣ) : QuadraticAlgebra ℚ (D : ℚ) 0).im
      !![x - f.b * y, -2 * f.c * y; 2 * f.a * y, x + f.b * y] := by
  have hD : D % 4 = 0 ∨ D % 4 = 1 := hfD ▸ f.discrim_emod_four_eq_zero_or_one
  set z := QuadraticOrder.normOneUnitsEquivUnitary D hD u
  have hu : ((u : (QuadraticOrder.toSubalgebra D hD)ˣ) : QuadraticAlgebra ℚ (D : ℚ) 0) =
      QuadraticOrder.lift D hD z := by
    rw [← QuadraticOrder.coe_equivToSubalgebra_apply,
      QuadraticOrder.coe_normOneUnitsEquivUnitary_apply, AlgEquiv.apply_symm_apply]
  have hsymm : ((stabilizerEquivNormOneUnits hf hfD).symm u : SL(2, ℤ)) =
      ((stabilizerEquivUnitary hf.span_intCast_eq_top hfD
        (IsRegular.of_ne_zero two_ne_zero).left).symm z : SL(2, ℤ)) := by
    rw [stabilizerEquivNormOneUnits, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
      MulEquiv.symm_symm, MulEquiv.subgroupCongr_symm_apply]
  have heZ := two_mul_ediv_two_of_discrim_eq (discrim_eq_sq_sub_four_mul f hfD)
  have he : (2 : ℚ) * (((D - f.b) / 2 : ℤ) : ℚ) = D - f.b := by exact_mod_cast heZ
  have he' : (2 : ℚ) * (((D + f.b) / 2 : ℤ) : ℚ) = D + f.b := by
    exact_mod_cast (by omega : 2 * ((D + f.b) / 2) = D + f.b)
  rw [hsymm, coe_stabilizerEquivUnitary_symm_apply, hu, QuadraticOrder.lift_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (z.val.im : ℚ) / 2 * he
  · ring
  · ring
  · linear_combination (z.val.im : ℚ) / 2 * he'

end TauCeti.BinaryQuadraticForm
