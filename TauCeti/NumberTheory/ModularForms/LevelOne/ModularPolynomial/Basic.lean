/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Bivariate.Basic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.NumberTheory.ModularForms.LevelOne.IsogenyQExpansion
import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# The classical modular polynomial

For a positive integer $`n`, the polynomial $`\operatorname{cyclicIsogenyPolynomial}(n, j, \tau)` of
{module}`TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial` is the monic polynomial

  $`\prod_{\left(\begin{smallmatrix} a & b \\ 0 & d \end{smallmatrix}\right)} \left(Y - j\left(\frac{a \tau + b}{d}\right)\right)`

over the primitive upper-triangular integral matrices
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}` of determinant $`n` with $`0 \le b < d`
({forward_lean}`FixedDetMatrices.primitiveReps n`). Its coefficients are holomorphic and
$`\operatorname{SL}(2, \mathbb{Z})`-invariant on the upper half-plane. This file proves that each
coefficient is a polynomial in $`j(\tau)` with *integer* coefficients and assembles the classical
*modular polynomial* $`\Phi_n(X, Y) : \mathbb{Z}[X][Y]`
({forward}`TauCeti.ModularForm.modularPolynomial`).

The integrality of the coefficients of $`\Phi_n` is proved from the $`q`-expansions of the factors
at width $`n`. Writing $`q_n = e^{2\pi i \tau / n}` and $`\zeta_n = e^{2\pi i / n}`, the local
parameter at $`(a \tau + b) / d` (with $`a d = n`) is $`\zeta_n^{a b} q_n^{a^2}`, so the width-$`n`
Laurent $`q`-expansion of $`j((a \tau + b) / d)`
({name}`TauCeti.ModularForm.laurentQExpansion_j_toGLReal_smul`) is obtained from the integral
Laurent $`q`-expansion of $`j` ({name}`TauCeti.ModularForm.laurentQExpansion_j_mem_map_rangeS`) by
rescaling by $`\zeta_n^{a b}` and substituting $`X \mapsto X^{a^2}`. Its coefficients lie in the
ring of integers of the cyclotomic field $`\mathbb{Q}(\zeta_n)`. Every automorphism
$`\sigma \in \operatorname{Gal}(\mathbb{Q}(\zeta_n) / \mathbb{Q})` sends
$`\zeta_n \mapsto \zeta_n^k` for a unit $`k` modulo $`n`, and
{forward_lean}`FixedDetMatrices.scaleRep k` ($`(a, b, d) \mapsto (a, k b \bmod d, d)`) permutes
{forward_lean}`FixedDetMatrices.primitiveReps n`, so $`\sigma` fixes all Laurent $`q`-coefficients
of the symmetric functions of the $`j((a \tau + b) / d)`. Being both rational and integral over
$`\mathbb{Z}`, those coefficients are integers, and {name}`TauCeti.ModularForm.exists_aeval_j_eq`
expresses each coefficient as a unique polynomial in $`j` over $`\mathbb{Z}`.

## Main definitions

* {forward}`TauCeti.ModularForm.modularPolynomial` $`n`: the classical modular polynomial
  $`\Phi_n \in \mathbb{Z}[X][Y]`, characterized by
  $`\Phi_n(j(\tau), Y) = \operatorname{cyclicIsogenyPolynomial}(n, j, \tau)`.

## Main results

* {forward}`TauCeti.ModularForm.modularPolynomial_one`: $`\Phi_1(X, Y) = Y - X`.
* {forward}`TauCeti.ModularForm.aevalAeval_j_modularPolynomial`: evaluating $`\Phi_n(X, Y)` at
  $`(j(\tau), w)` gives $`\operatorname{cyclicIsogenyPolynomial}(n, j, \tau)(w)`.
* {forward}`TauCeti.ModularForm.aevalAeval_j_modularPolynomial_eq_zero_iff`:
  $`\Phi_n(j(\tau), j(\tau')) = 0` holds exactly when $`\tau' = A \cdot \tau` for some primitive
  integral matrix $`A` of determinant $`n`.

## Provenance

The integral construction and its cyclotomic descent are adapted from
[Tau Ceti #41736](https://github.com/TauCetiProject/TauCeti/pull/41736).

## References

* D. A. Cox, _Primes of the Form x² + ny²_, 2nd ed., Wiley, 2013, §11.C (the modular equation and
  its integer coefficients).
* S. Lang, _Elliptic Functions_, 2nd ed., Graduate Texts in Mathematics 112, Springer, 1987,
  Chapter 5, §2 (the modular equation).
-/

public noncomputable section

open Complex Function Matrix Polynomial
open UpperHalfPlane hiding I
open scoped MatrixGroups Polynomial.Bivariate Real

namespace TauCeti.ModularForm

open FixedDetMatrices

/-! ### Meromorphy at $`i\infty` and width-$`n` expansion of
$`\operatorname{cyclicIsogenyPolynomial}(n, j)` -/

section CyclicExpansion

variable {n : ℕ} [NeZero n]

/-- The coefficients of the cyclic isogeny polynomial in {name}`j` are periodic of period one. -/
private theorem periodic_coeff_cyclicIsogenyPolynomial_j (k : ℕ) :
    Periodic ((fun τ : ℍ ↦ (cyclicIsogenyPolynomial n j τ).coeff k) ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    rw [← UpperHalfPlane.modular_T_smul]
    exact congrArg (fun p : ℂ[X] ↦ p.coeff k) (cyclicIsogenyPolynomial_smul j_smul_SL2Z _ τ)

/-- Every coefficient of {lean}`cyclicIsogenyPolynomial n j` has a meromorphic width-one cusp
function at $`q = 0`. -/
private theorem meromorphicAt_cuspFunction_coeff_cyclicIsogenyPolynomial_j (k : ℕ) :
    MeromorphicAt (cuspFunction 1 fun τ : ℍ ↦ (cyclicIsogenyPolynomial n j τ).coeff k) 0 := by
  refine TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_pnat_mul one_pos
    (periodic_coeff_cyclicIsogenyPolynomial_j k)
    (mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k) ⟨n, NeZero.pos n⟩ ?_
  simp only [PNat.mk_coe, mul_one, cyclicIsogenyPolynomial_def]
  exact UpperHalfPlane.meromorphicAt_cuspFunction_coeff_prod_X_sub_C
    (fun _ hA ↦ meromorphicAt_cuspFunction_j_toGLReal_smul (mem_primitiveReps.1 hA).1) k

end CyclicExpansion

/-! ### Cyclotomic Galois descent of the $`q`-expansion coefficients -/

section GaloisDescent

variable {n : ℕ} [NeZero n]

/-- The cyclotomic subfield $`\mathbb{Q}(e^{2\pi i / n}) \subseteq \mathbb{C}`. -/
private abbrev cyclotomicSubfield (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({cexp (2 * π * I / n)} : Set ℂ)

/-- The canonical {lean}`n`-th root of unity $`e^{2\pi i / n}` inside {lean}`cyclotomicSubfield n`.
-/
private def zetaCyclotomic (n : ℕ) : cyclotomicSubfield n :=
  ⟨cexp (2 * π * I / n), IntermediateField.mem_adjoin_simple_self ℚ _⟩

private theorem isPrimitiveRoot_zetaCyclotomic : IsPrimitiveRoot (zetaCyclotomic n) n :=
  (IsPrimitiveRoot.map_iff_of_injective (f := (cyclotomicSubfield n).val.toRingHom)
    Subtype.val_injective).1 (Complex.isPrimitiveRoot_exp n (NeZero.ne n))

open scoped Classical in
/-- Algebraic lift inside {lean}`LaurentSeries (cyclotomicSubfield n)` of the width-{lean}`n`
Laurent $`q`-expansion of $`j (A \cdot \tau)`. -/
private def repLaurentSeries (A : FixedDetMatrix (Fin 2) ℤ n) :
    LaurentSeries (cyclotomicSubfield n) :=
  if A ∈ reps (n : ℤ) then
    LaurentSeries.expand (cyclotomicSubfield n) ((A.val 0 0).natAbs ^ 2).toPNat'
      (TauCeti.LaurentSeries.rescale
        (Units.mk0 (zetaCyclotomic n ^ ((A.val 0 0).natAbs * (A.val 0 1).natAbs))
          (pow_ne_zero _ (isPrimitiveRoot_zetaCyclotomic.ne_zero (NeZero.ne n))))
        (HahnSeries.mapRingHom (Int.castRingHom (cyclotomicSubfield n))
          (laurentQExpansion_j_mem_map_rangeS (Int.castRingHom ℂ)).choose))
  else 0

/-- Under {lean}`cyclotomicSubfield n → ℂ`, {lean}`repLaurentSeries A` maps to the width-{lean}`n`
Laurent $`q`-expansion of $`j (A \cdot \tau)`. -/
private theorem map_val_repLaurentSeries {A : FixedDetMatrix (Fin 2) ℤ n} (hA : A ∈ reps (n : ℤ)) :
    HahnSeries.mapRingHom (cyclotomicSubfield n).val.toRingHom (repLaurentSeries A) =
      UpperHalfPlane.laurentQExpansion n (fun τ : ℍ ↦ j (toGLReal (NeZero.ne (n : ℤ)) A • τ)) := by
  simp only [repLaurentSeries, hA, ↓reduceIte]
  rw [laurentQExpansion_j_toGLReal_smul hA]
  conv_rhs => rw [← (laurentQExpansion_j_mem_map_rangeS (Int.castRingHom ℂ)).choose_spec]
  set d : ℕ+ := ((A.val 0 0).natAbs ^ 2).toPNat'
  ext g
  by_cases hdvd : (d : ℤ) ∣ g
  · obtain ⟨r, rfl⟩ := hdvd
    rw [HahnSeries.coeff_mapRingHom, LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_expand_mul,
      TauCeti.LaurentSeries.coeff_rescale, TauCeti.LaurentSeries.coeff_rescale,
      HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, map_mul, map_zpow₀,
      qParam_one_div_eq_exp_pow_of_mem_reps hA]
    simp [zetaCyclotomic]
  · simp [LaurentSeries.coeff_expand_of_not_dvd d _ hdvd]

/-- Every coefficient of {lean}`repLaurentSeries A` is integral over $`\mathbb{Z}`. -/
private theorem repLaurentSeries_coeff_isIntegral {A : FixedDetMatrix (Fin 2) ℤ n}
    (hA : A ∈ reps (n : ℤ)) (g : ℤ) :
    IsIntegral ℤ ((repLaurentSeries A).coeff g) := by
  have h := isIntegral_coeff_laurentQExpansion_j_toGLReal_smul hA g
  rw [← map_val_repLaurentSeries hA, HahnSeries.coeff_mapRingHom] at h
  exact (isIntegral_algHom_iff ((cyclotomicSubfield n).val.restrictScalars ℤ)
    Subtype.val_injective).mp h

/-- Every $`\sigma \in \operatorname{Gal}(\mathbb{Q}(\zeta_n) / \mathbb{Q})` sends
{lean}`repLaurentSeries A` to
{lean}`repLaurentSeries (scaleRep (isPrimitiveRoot_zetaCyclotomic.autToPow ℚ σ) A)`. -/
private theorem map_gal_repLaurentSeries (σ : cyclotomicSubfield n ≃ₐ[ℚ] cyclotomicSubfield n)
    {A : FixedDetMatrix (Fin 2) ℤ n} (hA : A ∈ reps (n : ℤ)) :
    HahnSeries.mapRingHom (σ : cyclotomicSubfield n →+* cyclotomicSubfield n)
        (repLaurentSeries A) =
      repLaurentSeries (scaleRep (isPrimitiveRoot_zetaCyclotomic.autToPow ℚ σ) A) := by
  have hζ : IsPrimitiveRoot (zetaCyclotomic n) n := isPrimitiveRoot_zetaCyclotomic
  set u := hζ.autToPow ℚ σ
  have hBr : scaleRep u A ∈ reps (n : ℤ) := (scaleRep_mem_reps_iff u A).2 hA
  have had : (A.val 0 0).natAbs * (A.val 1 1).natAbs = n :=
    (natAbs_apply_zero_zero_mul_natAbs_apply_one_one hA.1).trans (Int.natAbs_natCast n)
  have hbB : ((scaleRep u A).val 0 1).natAbs =
      (u : ZMod n).val * (A.val 0 1).natAbs % (A.val 1 1).natAbs :=
    natAbs_scaleRep_apply_zero_one_of_mem_reps u hA
  have hpow : σ (zetaCyclotomic n ^ ((A.val 0 0).natAbs * (A.val 0 1).natAbs)) =
      zetaCyclotomic n ^ (((scaleRep u A).val 0 0).natAbs * ((scaleRep u A).val 0 1).natAbs) := by
    rw [scaleRep_apply_zero_zero, map_pow, ← hζ.autToPow_spec ℚ σ, ← pow_mul, hbB]
    rw [Nat.mul_left_comm (u : ZMod n).val, hζ.pow_mul_eq_pow_mul_mod had]
  ext g
  simp only [repLaurentSeries, hA, hBr, ↓reduceIte, HahnSeries.coeff_mapRingHom]
  set dA : ℕ+ := ((A.val 0 0).natAbs ^ 2).toPNat'
  set dB : ℕ+ := (((scaleRep u A).val 0 0).natAbs ^ 2).toPNat'
  have hdAB : dA = dB := by simp [dA, dB]
  by_cases hdvd : (dA : ℤ) ∣ g
  · obtain ⟨r, rfl⟩ := hdvd
    rw [LaurentSeries.coeff_expand_mul, hdAB, LaurentSeries.coeff_expand_mul]
    simp [TauCeti.LaurentSeries.coeff_rescale, Units.val_zpow_eq_zpow_val, hpow]
  · rw [LaurentSeries.coeff_expand_of_not_dvd dA _ hdvd,
      LaurentSeries.coeff_expand_of_not_dvd dB _ (hdAB ▸ hdvd), map_zero]

/-- Integrality over $`\mathbb{Z}` of the Laurent coefficients of each polynomial coefficient of
{lean}`∏ A ∈ s, (X - C (repLaurentSeries A))`. -/
private theorem coeff_prod_repLaurentSeries_isIntegral
    (s : Finset (FixedDetMatrix (Fin 2) ℤ n)) (hs : ∀ A ∈ s, A ∈ reps (n : ℤ)) (k : ℕ) (g : ℤ) :
    IsIntegral ℤ (((∏ A ∈ s, (X - C (repLaurentSeries A))).coeff k).coeff g) := by
  let O := (integralClosure ℤ (cyclotomicSubfield n)).toSubring
  let i := O.subtype
  have hlift (A : s) : ∃ v, HahnSeries.mapRingHom i v = repLaurentSeries A := by
    apply (HahnSeries.mem_map_rangeS (f := i) (x := repLaurentSeries A)).mpr
    exact fun m ↦ ⟨⟨_, repLaurentSeries_coeff_isIntegral (hs A A.property) m⟩, rfl⟩
  choose v hv using hlift
  let P : (LaurentSeries O)[X] := ∏ A ∈ s.attach, (X - C (v A))
  have hP : P.map (HahnSeries.mapRingHom i) = ∏ A ∈ s, (X - C (repLaurentSeries A)) := by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, hv]
    exact Finset.prod_attach s (fun A ↦ X - C (repLaurentSeries A))
  rw [← hP, coeff_map, HahnSeries.coeff_mapRingHom]
  exact ((P.coeff k).coeff g).property

/-- Every $`\sigma \in \operatorname{Gal}(\mathbb{Q}(\zeta_n) / \mathbb{Q})` fixes
{lean}`∏ A ∈ primitiveReps n, (X - C (repLaurentSeries A))`. -/
private theorem map_gal_prod_repLaurentSeries
    (σ : cyclotomicSubfield n ≃ₐ[ℚ] cyclotomicSubfield n) :
    (∏ A ∈ primitiveReps (n : ℤ), (X - C (repLaurentSeries A))).map
        (HahnSeries.mapRingHom (σ : cyclotomicSubfield n →+* cyclotomicSubfield n)) =
      ∏ A ∈ primitiveReps (n : ℤ), (X - C (repLaurentSeries A)) := by
  classical
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  rw [Finset.prod_congr rfl fun A hA ↦ by
      rw [map_gal_repLaurentSeries σ (mem_primitiveReps.1 hA).1],
    ← Finset.prod_image (f := fun A ↦ X - C (repLaurentSeries A))
      (scaleRep_injective (isPrimitiveRoot_zetaCyclotomic.autToPow ℚ σ)).injOn,
    image_scaleRep_primitiveReps]

/-- Every width-one Laurent $`q`-coefficient of
{lean}`fun τ : ℍ ↦ (cyclicIsogenyPolynomial n j τ).coeff k` is an integer. -/
private theorem laurentQExpansion_coeff_cyclicIsogenyPolynomial_j_mem_int (k : ℕ) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun τ : ℍ ↦ (cyclicIsogenyPolynomial n j τ).coeff k)).coeff m ∈
      (algebraMap ℤ ℂ).range := by
  let K := cyclotomicSubfield n
  have hζ : IsPrimitiveRoot (cexp (2 * π * I / n)) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have : IsCyclotomicExtension {n} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton n ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  set PK : (LaurentSeries K)[X] := ∏ A ∈ primitiveReps (n : ℤ), (X - C (repLaurentSeries A))
  let d : ℕ+ := ⟨n, NeZero.pos n⟩
  set x : K := (PK.coeff k).coeff ((d : ℤ) * m)
  have hx_fixed : ∀ σ : K ≃ₐ[ℚ] K, σ x = x := fun σ ↦ by
    simpa [x, coeff_map] using
      congrArg (fun p : (LaurentSeries K)[X] ↦ (p.coeff k).coeff ((d : ℤ) * m))
        (map_gal_prod_repLaurentSeries (n := n) σ)
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).2 hx_fixed
  have hx_int : IsIntegral ℤ x := coeff_prod_repLaurentSeries_isIntegral _
    (fun _ hA ↦ (mem_primitiveReps.1 hA).1) k ((d : ℤ) * m)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 (hq ▸ hx_int))
  refine ⟨z, ?_⟩
  have hexp := UpperHalfPlane.laurentQExpansion_pnat_mul
    (periodic_coeff_cyclicIsogenyPolynomial_j k)
    (meromorphicAt_cuspFunction_coeff_cyclicIsogenyPolynomial_j (n := n) k) d
  have hd_mul : ((d : ℕ) : ℝ) * 1 = n := mul_one _
  rw [hd_mul] at hexp
  have hval_PK : (PK.map (HahnSeries.mapRingHom K.val.toRingHom)).coeff k =
      UpperHalfPlane.laurentQExpansion n
        (fun τ : ℍ ↦ (cyclicIsogenyPolynomial n j τ).coeff k) := by
    simp only [cyclicIsogenyPolynomial_def]
    rw [UpperHalfPlane.laurentQExpansion_coeff_prod_X_sub_C
      (fun _ hA ↦ meromorphicAt_cuspFunction_j_toGLReal_smul (mem_primitiveReps.1 hA).1) k]
    simp only [PK, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    exact congrArg (fun p : (LaurentSeries ℂ)[X] ↦ p.coeff k)
      (Finset.prod_congr rfl fun A hA ↦ by rw [map_val_repLaurentSeries (mem_primitiveReps.1 hA).1])
  have hcoeff := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff ((d : ℤ) * m)) (hval_PK.trans hexp)
  simp only [coeff_map, HahnSeries.coeff_mapRingHom, LaurentSeries.coeff_expand_mul] at hcoeff
  have hx_def : (PK.coeff k).coeff ((d : ℤ) * m) = x := rfl
  rw [← hcoeff, hx_def, ← hq, ← hz]
  simp

end GaloisDescent

/-! ### Construction and properties of the modular polynomial $`\Phi_n(X, Y)` -/

section ModularPolynomial

variable (n : ℕ) [NeZero n]

/-- Each coefficient {lean}`fun τ : ℍ ↦ (cyclicIsogenyPolynomial n j τ).coeff k` is a polynomial in
{name}`j` with integer coefficients. -/
private theorem exists_int_poly_aeval_j_eq_coeff_cyclicIsogenyPolynomial (k : ℕ) :
    ∃ P : ℤ[X], ∀ τ : ℍ, aeval (j τ) P = (cyclicIsogenyPolynomial n j τ).coeff k :=
  exists_aeval_j_eq (mdifferentiable_coeff_cyclicIsogenyPolynomial j_mdifferentiable k)
    (fun γ τ ↦ congrArg (fun p : ℂ[X] ↦ p.coeff k)
      (cyclicIsogenyPolynomial_smul j_smul_SL2Z γ τ))
    (meromorphicAt_cuspFunction_coeff_cyclicIsogenyPolynomial_j k)
    fun m _ ↦ laurentQExpansion_coeff_cyclicIsogenyPolynomial_j_mem_int k m

/-- *The classical modular polynomial $`\Phi_n(X, Y) \in \mathbb{Z}[X][Y]`*: the unique bivariate
polynomial with integer coefficients such that substituting $`X = j(\tau)` gives
$`\operatorname{cyclicIsogenyPolynomial}(n, j, \tau) = \prod_{A \in \operatorname{primitiveReps}(n)} (Y - j(A \cdot \tau))`.
-/
noncomputable def modularPolynomial : ℤ[X][Y] :=
  ∑ k ∈ Finset.range ((primitiveReps (n : ℤ)).card + 1),
    monomial k (exists_int_poly_aeval_j_eq_coeff_cyclicIsogenyPolynomial n k).choose

/-- Substituting $`X = j(\tau)` into {lean}`modularPolynomial n` recovers
{lean}`cyclicIsogenyPolynomial n j τ`. -/
@[simp]
theorem map_aeval_j_modularPolynomial (τ : ℍ) :
    (modularPolynomial n).map ((aeval (j τ) : ℤ[X] →ₐ[ℤ] ℂ) : ℤ[X] →+* ℂ) =
      cyclicIsogenyPolynomial n j τ := by
  ext k
  rw [coeff_map, RingHom.coe_coe, modularPolynomial, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · exact (exists_int_poly_aeval_j_eq_coeff_cyclicIsogenyPolynomial n k).choose_spec τ
  · rw [map_zero, eq_comm]
    refine coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_cyclicIsogenyPolynomial]
    simp only [Finset.mem_range, not_lt] at hk
    omega

-- Not `@[simp]`: `Polynomial.aevalAeval` is an `abbrev` unfolded by
-- `Polynomial.aevalAevalEquiv_apply_apply`, so `@[simp]` fails `simpNF`.
/-- Evaluating {lean}`modularPolynomial n` at $`(j(\tau), w)` evaluates
{lean}`cyclicIsogenyPolynomial n j τ` at {lean}`w`. -/
theorem aevalAeval_j_modularPolynomial (τ : ℍ) (w : ℂ) :
    aevalAeval (j τ) w (modularPolynomial n) = (cyclicIsogenyPolynomial n j τ).eval w := by
  rw [aevalAeval_eq_eval₂, AlgHom.toRingHom_eq_coe, ← eval_map, map_aeval_j_modularPolynomial]

variable {n} in
/-- *Uniqueness of {lean}`modularPolynomial n`.* Any $`\Phi : \mathbb{Z}[X][Y]` whose evaluation at
$`X = j(\tau)` is $`\operatorname{cyclicIsogenyPolynomial}(n, j, \tau)` for all
$`\tau \in \mathbb{H}` equals {lean}`modularPolynomial n`. -/
theorem eq_modularPolynomial_of_map_aeval_j_eq {Φ : ℤ[X][Y]}
    (hΦ : ∀ τ : ℍ,
      Φ.map ((aeval (j τ) : ℤ[X] →ₐ[ℤ] ℂ) : ℤ[X] →+* ℂ) = cyclicIsogenyPolynomial n j τ) :
    Φ = modularPolynomial n := by
  have hk (k : ℕ) : Φ.coeff k = (modularPolynomial n).coeff k := by
    refine aeval_j_injective Int.cast_injective (funext fun τ ↦ ?_)
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff k)
      ((hΦ τ).trans (map_aeval_j_modularPolynomial n τ).symm)
    rwa [coeff_map, coeff_map, RingHom.coe_coe] at h
  ext k m
  rw [hk k]

/-- At level $`n = 1`, the modular polynomial is $`\Phi_1(X, Y) = Y - X`. -/
@[simp]
theorem modularPolynomial_one : modularPolynomial 1 = Y - C X := by
  symm
  refine eq_modularPolynomial_of_map_aeval_j_eq fun τ ↦ ?_
  let I₁ : FixedDetMatrix (Fin 2) ℤ ((1 : ℕ) : ℤ) := ⟨!![1, 0; 0, 1], by simp⟩
  have hI₁_reps : I₁ ∈ reps ((1 : ℕ) : ℤ) :=
    ⟨by simp [I₁], by simp [I₁], by simp [I₁], by simp [I₁]⟩
  have hreps : primitiveReps ((1 : ℕ) : ℤ) = {I₁} := by
    ext A
    simp only [Finset.mem_singleton]
    refine ⟨fun hA ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨⟨h10, h00, -, h11⟩, -⟩ := mem_primitiveReps.1 hA
      exact (reps_one_id A h10 h00 h11).trans
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [I₁])
    · subst h
      exact mem_primitiveReps.2 ⟨hI₁_reps,
        isPrimitive_def.2 ⟨(entryAddMonoidHom ℤ 0 0).toIntLinearMap, by simp [I₁]⟩⟩
  have hsmul : toGLReal (NeZero.ne ((1 : ℕ) : ℤ)) I₁ • τ = τ := by
    rw [toGLReal_smul_eq_vadd_smul one_pos hI₁_reps]
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_pos_real_smul, coe_repsScale]
    simp [I₁]
  rw [cyclicIsogenyPolynomial_def, hreps, Finset.prod_singleton, hsmul]
  simp

/-- The $`Y`-degree of {lean}`modularPolynomial n` is the number of cyclic {lean}`n`-isogenies. -/
@[simp]
theorem natDegree_modularPolynomial :
    (modularPolynomial n).natDegree = (primitiveReps (n : ℤ)).card := by
  refine le_antisymm ?_ ?_
  · rw [modularPolynomial]
    exact natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · have h := natDegree_map_le
      (f := ((aeval (j UpperHalfPlane.I) : ℤ[X] →ₐ[ℤ] ℂ) : ℤ[X] →+* ℂ))
      (p := modularPolynomial n)
    rwa [map_aeval_j_modularPolynomial, natDegree_cyclicIsogenyPolynomial] at h

/-- {lean}`modularPolynomial n` is monic in $`Y`. -/
theorem monic_modularPolynomial : (modularPolynomial n).Monic := by
  rw [Monic, leadingCoeff, natDegree_modularPolynomial]
  refine aeval_j_injective Int.cast_injective (funext fun τ ↦ ?_)
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff (primitiveReps (n : ℤ)).card)
    (map_aeval_j_modularPolynomial n τ)
  rw [coeff_map, ← natDegree_cyclicIsogenyPolynomial j τ,
    ← leadingCoeff, (monic_cyclicIsogenyPolynomial j τ).leadingCoeff] at h
  simpa using h

variable {n}

/-- For every primitive integral matrix {lean}`A` of determinant {lean}`n`,
$`\Phi_n(j(\tau), j(A \cdot \tau)) = 0`. -/
theorem aevalAeval_j_toGLReal_smul_modularPolynomial {A : FixedDetMatrix (Fin 2) ℤ n}
    (hA : TauCeti.IsPrimitive A.val) (τ : ℍ) :
    aevalAeval (j τ) (j (toGLReal (NeZero.ne (n : ℤ)) A • τ)) (modularPolynomial n) = 0 := by
  rw [aevalAeval_j_modularPolynomial]
  exact isRoot_cyclicIsogenyPolynomial j_smul_SL2Z hA τ

/-- The classical modular equation $`\Phi_n(j(\tau), j(n \tau)) = 0`. -/
theorem aevalAeval_j_scaleGL_smul_modularPolynomial (τ : ℍ) :
    aevalAeval (j τ) (j (scaleGL n • τ)) (modularPolynomial n) = 0 := by
  rw [aevalAeval_j_modularPolynomial]
  exact isRoot_cyclicIsogenyPolynomial_scaleGL_smul j_smul_SL2Z τ

/-- The transposed modular polynomial vanishes at $`(j(τ),j(nτ))`. -/
theorem aevalAeval_j_scaleGL_smul_swap_modularPolynomial (τ : ℍ) :
    aevalAeval (j τ) (j (scaleGL n • τ)) (Bivariate.swap (modularPolynomial n)) = 0 := by
  rw [Bivariate.aevalAeval_swap]
  simpa only [scaleGL_smul_S_smul_scaleGL_smul, j_smul_SL2Z] using
    aevalAeval_j_scaleGL_smul_modularPolynomial (n := n) (ModularGroup.S • (scaleGL n • τ))

/-- *Zero locus of the modular polynomial*: $`\Phi_n(j(\tau), j(\tau')) = 0` holds if and only if
{lean}`τ'` is the image of {lean}`τ` under a primitive integral matrix of determinant {lean}`n`. -/
theorem aevalAeval_j_modularPolynomial_eq_zero_iff (τ τ' : ℍ) :
    aevalAeval (j τ) (j τ') (modularPolynomial n) = 0 ↔
      ∃ A : FixedDetMatrix (Fin 2) ℤ n,
        TauCeti.IsPrimitive A.val ∧ toGLReal (NeZero.ne (n : ℤ)) A • τ = τ' := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hτ⟩ ↦ hτ ▸ aevalAeval_j_toGLReal_smul_modularPolynomial hA τ⟩
  rw [aevalAeval_j_modularPolynomial, ← IsRoot.def,
    ← mem_roots (monic_cyclicIsogenyPolynomial j τ).ne_zero,
    roots_cyclicIsogenyPolynomial, Multiset.mem_map] at h
  obtain ⟨B, hB, hjB⟩ := h
  obtain ⟨γ, hγ⟩ := ModularGroup.j_eq_j_iff.1 hjB
  refine ⟨γ • B, (isPrimitive_smul_iff γ B).2 (mem_primitiveReps.1 hB).2, ?_⟩
  rwa [toGLReal_smul_smul]

end ModularPolynomial

end TauCeti.ModularForm
