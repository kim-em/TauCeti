/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Haar
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Borel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized Haar measures on the adeles and the idele norm as a Haar character

Let $`K` be a number field with $`r_2` complex places. This file fixes the normalized additive Haar
measures of the adelic rings of $`K` and computes how multiplication by an idele scales them. A unit
$`x` scales images by its Haar character,
$`\mu(x \cdot s) = \operatorname{distribHaarChar}(x) \cdot \mu(s)`, and so pushes $`\mu` forward to
$`\operatorname{distribHaarChar}(x)^{-1} \cdot \mu`.

* *The finite adeles.* $`\mu_f` is the additive Haar measure on $`\mathbb{A}_{K,f}` giving the
  integral adeles $`\prod_v \mathcal{O}_v` mass $`1`. It is the restricted product of the local Haar
  measures $`\mu_v` with $`\mu_v(\mathcal{O}_v) = 1`
  ({forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar_eq_restrictedAddHaar`). A finite idele $`a`
  has Haar character $`\prod_v \|a_v\|`, so multiplication by $`a` pushes $`\mu_f` forward to
  $`\left(\prod_v \|a_v\|\right)^{-1} \cdot \mu_f`. These are the general results of
  {module}`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar`, specialized to $`\mathcal{O} K`.
  The adelic ideal $`t \hat{O}` of a finite idele $`t` therefore has volume the Haar character of
  $`t`; an integral ideal $`N` has $`\mu_f(N \hat{O}) = N(N)^{-1}`, since $`N \hat{O}` has index
  $`[\mathcal{O} K : N]` in {forward_lean}`Ô`, and with Mathlib's $`N(\mathfrak{D}) = |d_K|` the
  inverse different gives $`\mu_f(\mathfrak{D}^{-1} \hat{O}) = |d_K|`.
* *The infinite adeles.* $`\mu_{\infty}` on $`K_{\infty} = \prod_{w | \infty} K_w` is $`2^{r_2}`
  times the transport of the volume of the Minkowski space
  $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`; it is Lebesgue measure at the real places and twice
  Lebesgue measure at the complex places. A unit $`x` of $`K_{\infty}` has Haar character
  $`\prod_w \|x_w\|^{m_w}`, the multiplicity $`m_w` being $`2` at complex places.
* *The adeles.* $`\mu_{\mathbb{A}} = \mu_{\infty} \times \mu_f` on
  $`\mathbb{A}_K = K_{\infty} \times \mathbb{A}_{K,f}`.
* *The idele norm is the Haar character.* For an idele $`x`, the Haar character of $`x` on the
  additive group of $`\mathbb{A}_K` is the idele norm $`\|x\|`, so multiplication by $`x` pushes
  $`\mu_{\mathbb{A}}` forward to $`\|x\|^{-1} \cdot \mu_{\mathbb{A}}`. Its kernel is the norm-one
  subgroup, and by the product formula every principal idele preserves $`\mu_{\mathbb{A}}`.

The Haar characters do not depend on the normalizations; those enter only in the descriptions of
$`\mu_f` and $`\mu_{\infty}`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar`,
  {forward}`TauCeti.GlobalNumberFields.infiniteAdeleHaar`,
  {forward}`TauCeti.GlobalNumberFields.adeleHaar`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar_integralAdeles`,
  {forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar_eq_restrictedAddHaar`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar_finiteAdelicIdeal`: the volume of the adelic
  ideal $`t \hat{O}` is the Haar character of the finite idele $`t`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar_finiteAdelicIdeal_mk0`,
  {forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal_dual_one`:
  $`\mu_f(N \hat{O}) = N(N)^{-1}` for a nonzero integral ideal $`N`, and
  $`\mu_f(\mathfrak{D}^{-1} \hat{O}) = |d_K|` for the inverse different $`\mathfrak{D}^{-1}`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal`:
  $`\mu_f(I \hat{O}) = N(I)^{-1}` for every nonzero fractional ideal $`I`.
* {forward}`TauCeti.GlobalNumberFields.coe_distribHaarChar_finiteAdeleRing_eq_inv_absNorm`: the Haar
  character of a finite idele $`t`, its idele norm, is $`N(t)^{-1}` for the fractional ideal of
  $`t`.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleHaar_eq_map_pi`: $`\mu_{\infty}` is the product
  of $`dx` at the real places and $`2\,dx\,dy` at the complex places.
* {forward}`TauCeti.GlobalNumberFields.infiniteAdeleHaar_apply`,
  {forward}`TauCeti.GlobalNumberFields.adeleHaar_prod`: evaluation of the infinite and full adelic
  measures.
* {forward}`TauCeti.GlobalNumberFields.map_infiniteAdeleHaar`: $`\mu_{\infty}` transported to
  $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}` is $`2^r_2` times its volume.
* {forward}`TauCeti.GlobalNumberFields.distribHaarChar_finiteAdeleRing`: main's
  {name}`IsDedekindDomain.FiniteAdeleRing.distribHaarChar_eq_finprod`, with the local factors
  written as norms.
* {forward}`TauCeti.GlobalNumberFields.distribHaarChar_infiniteAdeleRing`, from the local characters
  {name}`NumberField.InfinitePlace.distribHaarChar_completion`.
* {forward}`TauCeti.GlobalNumberFields.distribHaarChar_adeleRing_eq_mul`: the Haar character of
  $`\mathbb{A}_K` is the product of those of $`K_{\infty}` and $`\mathbb{A}_{K,f}`.
* {forward}`TauCeti.GlobalNumberFields.distribHaarChar_adeleRing`: the idele norm is the Haar
  character of $`\mathbb{A}_K`.
* {forward}`TauCeti.GlobalNumberFields.map_adeleHaar_mul`,
  {forward}`TauCeti.GlobalNumberFields.distribHaarChar_adeleRing_eq_one_iff`,
  {forward}`TauCeti.GlobalNumberFields.map_adeleHaar_mul_eq_self_iff`,
  {forward}`TauCeti.GlobalNumberFields.map_adeleHaar_mul_unitEmbedding`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, _Algebraic Groups and Number Theory_, Vol. I,
  2nd ed., §3.5, pp. 186–189 (the modulus of an automorphism, and restricted Haar products).
* A. V. Sutherland, _Number Theory I_, MIT 18.785 lecture notes, Lecture 23, §23.3, p. 6.
* The FLT project ([ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT), Apache
  2.0) computes Haar characters on adele rings in
  [FLT/HaarMeasure/HaarChar/FiniteAdeleRing.lean](https://github.com/ImperialCollegeLondon/FLT/blob/main/FLT/HaarMeasure/HaarChar/FiniteAdeleRing.lean)
  (by Kevin Buzzard, Bryan Wang Peng Jun and Pietro Monticone) and
  [FLT/HaarMeasure/HaarChar/AdeleRing.lean](https://github.com/ImperialCollegeLondon/FLT/blob/main/FLT/HaarMeasure/HaarChar/AdeleRing.lean)
  (by Kevin Buzzard, Bryan Wang Peng Jun, Salvatore Mercuri, Pietro Monticone and Ruben Van de
  Velde).
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField RestrictedProduct TauCeti
  TopologicalSpace
open scoped NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-! ### The finite adeles -/

/-- *The normalized Haar measure on the finite adeles*: the additive Haar measure on
$`\mathbb{A}_{K,f}` giving the integral adeles $`\prod_v \mathcal{O}_v` mass $`1`. -/
def finiteAdeleHaar : Measure (FiniteAdeleRing (𝓞 K) K) :=
  addHaarMeasure (FiniteAdeleRing.integralAdelesPositiveCompacts (𝓞 K) K)

theorem finiteAdeleHaar_def :
    finiteAdeleHaar K = addHaarMeasure (FiniteAdeleRing.integralAdelesPositiveCompacts (𝓞 K) K) :=
  (rfl)

instance isAddHaarMeasure_finiteAdeleHaar : (finiteAdeleHaar K).IsAddHaarMeasure := by
  rw [finiteAdeleHaar_def]
  infer_instance

instance regular_finiteAdeleHaar : (finiteAdeleHaar K).Regular := by
  rw [finiteAdeleHaar_def]
  infer_instance

/-- The integral adeles have mass $`1` for {name}`finiteAdeleHaar`. -/
@[simp]
theorem finiteAdeleHaar_integralAdeles :
    finiteAdeleHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K) = 1 :=
  FiniteAdeleRing.coe_integralAdelesPositiveCompacts (𝓞 K) K ▸ addHaarMeasure_self

section AdelicIdeal

/-! ### Volumes of adelic ideals -/

open FiniteAdeleRing
open scoped nonZeroDivisors

variable {K}

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-- The inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1` of `K`, as a unit. -/
local notation "𝔇⁻¹" => Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-- The normalized Haar measure of $`t \hat{O}` is the Haar character of the finite idele {lean}`t`.
-/
theorem finiteAdeleHaar_finiteAdelicIdeal (t : 𝔸fˣ) :
    finiteAdeleHaar K (finiteAdelicIdeal (toFractionalIdeal t)) = distribHaarChar 𝔸f t := by
  have h : (fun x : 𝔸f ↦ (t : 𝔸f) * x) = (t • ·) := funext fun x ↦ (Units.smul_def t x).symm
  rw [t.coe_finiteAdelicIdeal_eq_image rfl, h, Set.image_smul, ← distribHaarChar_mul,
    finiteAdeleHaar_integralAdeles, mul_one]

/-- *The normalized volume of an integral adelic ideal*: for a nonzero ideal {lean}`N` of
{lean}`𝓞 K`, $`\mu_f(N \hat{O}) = N(N)^{-1}`, because $`N \hat{O}` has index $`[\mathcal{O} K : N]`
in {forward_lean}`Ô`. -/
theorem finiteAdeleHaar_finiteAdelicIdeal_mk0 {N : Ideal (𝓞 K)} (hN : N ≠ ⊥) :
    finiteAdeleHaar K
        (finiteAdelicIdeal (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)) =
      (Ideal.absNorm N : ENNReal)⁻¹ := by
  have _ : Finite (𝓞 K ⧸ N) := Ring.HasFiniteQuotients.finiteQuotient hN
  have h := natCard_mul_measure_image_completedIdeal (finiteAdeleHaar K) hN
  rw [image_coe_completedIdeal hN, finiteAdeleHaar_integralAdeles, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at h)

/-- *The volume of the adelic inverse different is the discriminant*:
$`\mu_f(\mathfrak{D}^{-1} \hat{O}) = |d_K|`. Indeed $`\mathfrak{D} \hat{O}` has volume
$`N(\mathfrak{D})^{-1} = |d_K|^{-1}`, and $`\mathfrak{D}^{-1} \hat{O}` and $`\mathfrak{D} \hat{O}`
are $`d \hat{O}` and $`d^{-1} \hat{O}` for one finite idele $`d`, whose volumes are inverse Haar
characters. -/
theorem finiteAdeleHaar_real_finiteAdelicIdeal_dual_one :
    (finiteAdeleHaar K).real (finiteAdelicIdeal 𝔇⁻¹) = |(discr K : ℝ)| := by
  set D := differentIdeal ℤ (𝓞 K)
  have hD : D ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨d, hd⟩ := toFractionalIdeal_surjective (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  have hDd : FractionalIdeal.mk0 K ⟨D, mem_nonZeroDivisors_of_ne_zero hD⟩ =
      toFractionalIdeal d⁻¹ := by
    refine Units.ext ?_
    rw [map_inv, hd, FractionalIdeal.coe_mk0, Units.val_inv_eq_inv_val, Units.val_mk0,
      coeIdeal_differentIdeal ℤ ℚ]
  have h := finiteAdeleHaar_finiteAdelicIdeal_mk0 hD
  rw [hDd, finiteAdeleHaar_finiteAdelicIdeal, map_inv, ENNReal.coe_inv
    (distribHaarChar_pos (A := 𝔸f)).ne', inv_inj, absNorm_differentIdeal (K := K)] at h
  rw [measureReal_def, ← hd, finiteAdeleHaar_finiteAdelicIdeal, h]
  simp [Nat.cast_natAbs]

/-- $`\mu_f(t \hat{O})` is the Haar character of {lean}`t`, as a real number. -/
private theorem finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal (t : 𝔸fˣ) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal (toFractionalIdeal t)) =
      distribHaarChar 𝔸f t := by
  rw [measureReal_def, finiteAdeleHaar_finiteAdelicIdeal, ENNReal.coe_toReal]

/-- $`\mu_f(I \hat{O}) = N(I)^{-1}` for an integral ideal {lean}`I`. -/
private theorem finiteAdeleHaar_real_finiteAdelicIdeal_of_le_one
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hI : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal I) =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hI
  have hN0 : N ≠ ⊥ := by
    rintro rfl
    exact I.ne_zero (by rw [← hN, FractionalIdeal.coeIdeal_bot])
  have hI' : I = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩ :=
    Units.ext (by rw [FractionalIdeal.coe_mk0, hN])
  rw [measureReal_def, hI', finiteAdeleHaar_finiteAdelicIdeal_mk0 hN0, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm, ENNReal.toReal_inv, ENNReal.toReal_natCast, Rat.cast_natCast]

/-- *The normalized volume of an adelic ideal*: $`\mu_f(I \hat{O}) = N(I)^{-1}` for every nonzero
fractional ideal {lean}`I`, where $`N(I)` is its absolute norm. -/
theorem finiteAdeleHaar_real_finiteAdelicIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal I) =
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  -- With `d ∈ 𝓞 K` the denominator of `I`, the ideals `D = (d)` and `D I` are integral. Both
  -- sides are multiplicative in the ideal and agree on integral ideals, so the claim for `I`
  -- follows from the claims for `D` and `D I`.
  set d : K := algebraMap (𝓞 K) K (I : FractionalIdeal (𝓞 K)⁰ K).den
  have hd : d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (I : FractionalIdeal (𝓞 K)⁰ K).den.property
  set D : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ d)
      ((FractionalIdeal.spanSingleton_ne_zero_iff).2 hd)
  have hD : (D : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [Units.val_mk0, ← FractionalIdeal.coeIdeal_span_singleton]
    exact FractionalIdeal.coeIdeal_le_one
  have hDI : ((D * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [Units.val_mul, Units.val_mk0, FractionalIdeal.den_mul_self_eq_num']
    exact FractionalIdeal.coeIdeal_le_one
  obtain ⟨t, rfl⟩ := toFractionalIdeal_surjective I
  obtain ⟨u, hu⟩ := toFractionalIdeal_surjective D
  -- `μ_f(D I) = χ(u t)` and `μ_f(D) = χ(u)`, where `χ` is the Haar character.
  have h1 := finiteAdeleHaar_real_finiteAdelicIdeal_of_le_one hDI
  rw [← hu, ← map_mul, finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal] at h1
  have h2 := finiteAdeleHaar_real_finiteAdelicIdeal_of_le_one hD
  rw [← hu, finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal] at h2
  rw [finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal]
  simp only [map_mul, NNReal.coe_mul, Units.val_mul, Rat.cast_mul, mul_inv] at h1
  have hN : ((FractionalIdeal.absNorm ((toFractionalIdeal u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.2 (toFractionalIdeal u).ne_zero
  rw [h2] at h1
  exact mul_left_cancel₀ (inv_ne_zero hN) h1

/-- *The idele norm of a finite idele is the inverse norm of its ideal.* Multiplication by a finite
idele {lean}`t` scales additive Haar measure on the finite adeles by
$`|t| = \prod_v |t_v|_v = N(t)^{-1}`, where $`N(t)` is the absolute norm of the fractional ideal of
{lean}`t`. -/
theorem coe_distribHaarChar_finiteAdeleRing_eq_inv_absNorm (t : 𝔸fˣ) :
    (distribHaarChar 𝔸f t : ℝ) =
      ((FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  rw [← finiteAdeleHaar_real_finiteAdelicIdeal_toFractionalIdeal,
    finiteAdeleHaar_real_finiteAdelicIdeal]

end AdelicIdeal

/-- An additive Haar measure on $`\mathbb{A}_{K,f}` giving the integral adeles mass $`1` is
{name}`finiteAdeleHaar`. -/
theorem eq_finiteAdeleHaar {μ : Measure (FiniteAdeleRing (𝓞 K) K)} [μ.IsAddHaarMeasure]
    (hμ : μ (FiniteAdeleRing.integralAdeles (𝓞 K) K) = 1) : μ = finiteAdeleHaar K :=
  ((addHaarMeasure_eq_iff (FiniteAdeleRing.integralAdelesPositiveCompacts (𝓞 K) K) μ).2
    (by rwa [FiniteAdeleRing.coe_integralAdelesPositiveCompacts])).symm

/-- *{name}`finiteAdeleHaar` is a restricted product of local Haar measures*: it is the restricted
product of the normalized additive Haar measures $`\mu_v` on the local fields $`K_v`, those with
$`\mu_v(\mathcal{O}_v) = 1` ({name}`TauCeti.existsUnique_isAddHaarMeasure_measure_integer_eq_one`).
This is {name}`IsDedekindDomain.FiniteAdeleRing.addHaarMeasure_eq_restrictedAddHaar` for these
measures. -/
theorem finiteAdeleHaar_eq_restrictedAddHaar :
    finiteAdeleHaar K =
      restrictedAddHaar (G := fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (fun v ↦ v.adicCompletionIntegers K)
        (fun v ↦ localAddHaar (v.adicCompletion K))
        (.of_forall fun v ↦ v.localAddHaar_adicCompletionIntegers) :=
  FiniteAdeleRing.addHaarMeasure_eq_restrictedAddHaar (𝓞 K) K _
    (fun v ↦ v.localAddHaar_adicCompletionIntegers)

/-- *The Haar character of a finite idele*, in terms of the norms of the local fields: a finite
idele {lean}`a` scales Haar measure on $`\mathbb{A}_{K,f}` by $`\prod_v \|a_v\|`. This is
{name}`IsDedekindDomain.FiniteAdeleRing.distribHaarChar_eq_finprod`, whose local factors $`|a_v|_v`
are the norms $`\|a_v\|`
({name}`IsDedekindDomain.HeightOneSpectrum.normalizedAbsoluteValue_adicCompletion_eq_nnnorm`).
-/
theorem distribHaarChar_finiteAdeleRing (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    distribHaarChar (FiniteAdeleRing (𝓞 K) K) a =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(a : FiniteAdeleRing (𝓞 K) K) v‖₊ := by
  rw [FiniteAdeleRing.distribHaarChar_eq_finprod]
  exact finprod_congr fun v ↦ v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm _

/-! ### The infinite adeles -/

/-- *The Haar character of the infinite adeles.* A unit {lean}`x` of $`K_{\infty}` scales Haar
measure by $`\prod_w \|x_w\|^{m_w}`. -/
@[simp]
theorem distribHaarChar_infiniteAdeleRing (x : (InfiniteAdeleRing K)ˣ) :
    distribHaarChar (InfiniteAdeleRing K) x =
      ∏ w : InfinitePlace K, ‖(x : InfiniteAdeleRing K) w‖₊ ^ w.mult := by
  let coord (w : InfinitePlace K) : (InfiniteAdeleRing K)ˣ →* w.Completionˣ :=
    Units.map (Pi.evalRingHom (fun w : InfinitePlace K ↦ w.Completion) w).toMonoidHom
  let (w : InfinitePlace K) : DistribMulAction (InfiniteAdeleRing K)ˣ w.Completion :=
    DistribMulAction.compHom _ (coord w)
  let (w : InfinitePlace K) : ContinuousConstSMul (InfiniteAdeleRing K)ˣ w.Completion :=
    ⟨fun a ↦ continuous_const_smul (coord w a)⟩
  have h : distribHaarChar (InfiniteAdeleRing K) x =
      ∏ w : InfinitePlace K, distribHaarChar w.Completion x :=
    distribHaarChar_pi (A := fun w : InfinitePlace K ↦ w.Completion) x
  rw [h]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [distribHaarChar_compHom (coord w), InfinitePlace.distribHaarChar_completion]
  rfl

open scoped Classical in
/-- *The normalized Haar measure on the infinite adeles*: $`2^r_2` times the transport of the volume
of the Minkowski space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, that is, Lebesgue measure at the
real places and twice Lebesgue measure at the complex places. The transport along
{name}`NumberField.InfiniteAdeleRing.continuousAddEquivMixedSpace` is an additive Haar measure by
Mathlib's {name}`ContinuousAddEquiv.isAddHaarMeasure_map`. -/
def infiniteAdeleHaar : Measure (InfiniteAdeleRing K) :=
  (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K •
    (volume : Measure (mixedEmbedding.mixedSpace K)).map
      (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm

open scoped Classical in
theorem infiniteAdeleHaar_def :
    infiniteAdeleHaar K = (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K •
      (volume : Measure (mixedEmbedding.mixedSpace K)).map
        (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm :=
  (rfl)

open scoped Classical in
/-- *$`\mu_{\infty}` is a product of local measures*: transported to the mixed space
$`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`, it is the product of Lebesgue measure $`dx` at the real
places and of $`2\,dx\,dy` at the complex places. These are the self-dual measures of the standard
archimedean characters
({name (scope := "TauCeti.Analysis.Fourier.Archimedean.SelfDual")}`Real.fourierIntegral_fourierIntegral_fourierChar`,
{name (scope := "TauCeti.Analysis.Fourier.Archimedean.SelfDual")}`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`).
-/
theorem infiniteAdeleHaar_eq_map_pi :
    infiniteAdeleHaar K =
      ((Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
          (2 : ℝ≥0) • (volume : Measure ℂ))).map
        (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm := by
  have hpi : (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
      (2 : ℝ≥0) • (volume : Measure ℂ)) =
      (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K •
        Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ (volume : Measure ℂ) := by
    rw [Measure.pi_smul (fun _ ↦ (2 : ℝ≥0)) (fun _ ↦ (volume : Measure ℂ)), Finset.prod_const,
      Finset.card_univ, ENNReal.smul_def, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hpi, Measure.prod_smul_right, Measure.map_smul, infiniteAdeleHaar_def,
    Measure.volume_eq_prod, volume_pi, volume_pi]
  exact (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm.continuous.aemeasurable

open scoped Classical in
/-- {name}`infiniteAdeleHaar` evaluated on a set: $`2^r_2` times the volume of its image in the
Minkowski space. -/
theorem infiniteAdeleHaar_apply (s : Set (InfiniteAdeleRing K)) :
    infiniteAdeleHaar K s = 2 ^ InfinitePlace.nrComplexPlaces K *
      volume (InfiniteAdeleRing.continuousAddEquivMixedSpace K '' s) := by
  have he : MeasurableEmbedding (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm :=
    (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm.toHomeomorph.measurableEmbedding
  rw [infiniteAdeleHaar_def, _root_.smul_apply, he.map_apply, smul_eq_mul]
  exact congrArg (_ * volume ·)
    ((InfiniteAdeleRing.continuousAddEquivMixedSpace K).toHomeomorph.image_eq_preimage_symm s).symm

open scoped Classical in
/-- $`\mu_{\infty}` transported to the Minkowski space $`\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}`
is $`2^r_2` times its volume. -/
theorem map_infiniteAdeleHaar :
    (infiniteAdeleHaar K).map (InfiniteAdeleRing.continuousAddEquivMixedSpace K) =
      ((2 : ℝ≥0) ^ InfinitePlace.nrComplexPlaces K) •
        (volume : Measure (mixedEmbedding.mixedSpace K)) := by
  let e := InfiniteAdeleRing.continuousAddEquivMixedSpace K
  have hm : Measurable (e : InfiniteAdeleRing K → mixedEmbedding.mixedSpace K) :=
    e.continuous.measurable
  have hm' : Measurable (e.symm : mixedEmbedding.mixedSpace K → InfiniteAdeleRing K) :=
    e.symm.continuous.measurable
  rw [infiniteAdeleHaar_def, Measure.map_smul, Measure.map_map hm hm',
    show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Measure.map_id, ENNReal.smul_def,
    ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact hm.aemeasurable

open scoped Classical in
instance isAddHaarMeasure_infiniteAdeleHaar : (infiniteAdeleHaar K).IsAddHaarMeasure := by
  have : ((volume : Measure (mixedEmbedding.mixedSpace K)).map
      (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm).IsAddHaarMeasure :=
    (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm.isAddHaarMeasure_map _
  rw [infiniteAdeleHaar_def]
  exact IsAddHaarMeasure.smul _ (by simp) (by simp)

/-! ### The adeles and the ideles -/

/-- *The normalized Haar measure on the adeles*: the product $`\mu_{\infty} \times \mu_f` of
{name}`infiniteAdeleHaar` and {name}`finiteAdeleHaar` on
$`\mathbb{A}_K = K_{\infty} \times \mathbb{A}_{K,f}`. -/
def adeleHaar : Measure (AdeleRing (𝓞 K) K) :=
  (infiniteAdeleHaar K).prod (finiteAdeleHaar K)

theorem adeleHaar_def : adeleHaar K = (infiniteAdeleHaar K).prod (finiteAdeleHaar K) :=
  (rfl)

/-- {name}`adeleHaar` on a box $`s \times t` is the product of the masses of its two factors. -/
@[simp]
theorem adeleHaar_prod (s : Set (InfiniteAdeleRing K)) (t : Set (FiniteAdeleRing (𝓞 K) K)) :
    adeleHaar K (s ×ˢ t) = infiniteAdeleHaar K s * finiteAdeleHaar K t := by
  rw [adeleHaar_def]
  exact prod_prod s t

instance isAddHaarMeasure_adeleHaar : (adeleHaar K).IsAddHaarMeasure :=
  inferInstanceAs <|
    ((infiniteAdeleHaar K).prod (finiteAdeleHaar K)).IsAddHaarMeasure

/-- *The Haar character of the adeles factors through
$`\mathbb{A}_K = K_{\infty} \times \mathbb{A}_{K,f}`.* The Haar character of an idele on
$`\mathbb{A}_K` is the product of the Haar characters of its infinite part on $`K_{\infty}` and of
its finite part on $`\mathbb{A}_{K,f}`. -/
theorem distribHaarChar_adeleRing_eq_mul (x : IdeleGroup (𝓞 K) K) :
    distribHaarChar (AdeleRing (𝓞 K) K) x =
      distribHaarChar (InfiniteAdeleRing K)
          (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x) *
        distribHaarChar (FiniteAdeleRing (𝓞 K) K) (IdeleGroup.toFiniteIdele (𝓞 K) K x) := by
  let fi : IdeleGroup (𝓞 K) K →* (InfiniteAdeleRing K)ˣ :=
    Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
  let ff : IdeleGroup (𝓞 K) K →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
    Units.map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
  let : DistribMulAction (IdeleGroup (𝓞 K) K) (InfiniteAdeleRing K) :=
    DistribMulAction.compHom _ fi
  let : DistribMulAction (IdeleGroup (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K) :=
    DistribMulAction.compHom _ ff
  let : ContinuousConstSMul (IdeleGroup (𝓞 K) K) (InfiniteAdeleRing K) :=
    ⟨fun a ↦ continuous_const_smul (fi a)⟩
  let : ContinuousConstSMul (IdeleGroup (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K) :=
    ⟨fun a ↦ continuous_const_smul (ff a)⟩
  have h : distribHaarChar (AdeleRing (𝓞 K) K) x =
      distribHaarChar (InfiniteAdeleRing K) x *
        distribHaarChar (FiniteAdeleRing (𝓞 K) K) x :=
    distribHaarChar_prod (A := InfiniteAdeleRing K) (B := FiniteAdeleRing (𝓞 K) K) x
  have hf : IdeleGroup.toFiniteIdele (𝓞 K) K x = ff x :=
    Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x)
  rw [h, distribHaarChar_compHom fi, distribHaarChar_compHom ff, hf]

/-- *The idele norm is the Haar character of the adeles.* Multiplication by an idele {lean}`x`
scales additive Haar measure on $`\mathbb{A}_K` by the idele norm $`\|x\|`:
$`\mu(x \cdot s) = \|x\| \cdot \mu(s)` for regular additive Haar measures $`\mu`. -/
@[simp]
theorem distribHaarChar_adeleRing (x : IdeleGroup (𝓞 K) K) :
    distribHaarChar (AdeleRing (𝓞 K) K) x = ideleNorm x := by
  rw [distribHaarChar_adeleRing_eq_mul, distribHaarChar_infiniteAdeleRing,
    distribHaarChar_finiteAdeleRing]
  refine NNReal.eq ?_
  rw [coe_ideleNorm, NNReal.coe_mul, NNReal.coe_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp [InfinitePlace.completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord]
  · refine ((NNReal.toRealHom : ℝ≥0 →* ℝ).map_finprod_of_injective NNReal.coe_injective _).trans
      (finprod_congr fun v ↦ ?_)
    simp [HeightOneSpectrum.coe_ideleFiniteCoord]

/-- *Pushforward of the adelic Haar measure.* Multiplication by an idele {lean}`x` pushes
{name}`adeleHaar` forward to $`\|x\|^{-1} \cdot` {name}`adeleHaar`. -/
theorem map_adeleHaar_mul (x : IdeleGroup (𝓞 K) K) :
    (adeleHaar K).map ((x : AdeleRing (𝓞 K) K) * ·) = (ideleNorm x : ℝ≥0)⁻¹ • adeleHaar K := by
  simp_rw [← smul_eq_mul, ← Units.smul_def]
  rw [map_smul_eq_inv_distribHaarChar_smul, distribHaarChar_adeleRing]

/-- The kernel of the Haar character of the adeles is the norm-one subgroup of the ideles. -/
theorem distribHaarChar_adeleRing_eq_one_iff (x : IdeleGroup (𝓞 K) K) :
    distribHaarChar (AdeleRing (𝓞 K) K) x = 1 ↔ ideleNorm x = 1 := by
  rw [distribHaarChar_adeleRing, Units.val_eq_one]

/-- An idele preserves {name}`adeleHaar` under multiplication exactly when its idele norm is $`1`.
-/
theorem map_adeleHaar_mul_eq_self_iff (x : IdeleGroup (𝓞 K) K) :
    (adeleHaar K).map ((x : AdeleRing (𝓞 K) K) * ·) = adeleHaar K ↔ ideleNorm x = 1 := by
  simp_rw [← smul_eq_mul, ← Units.smul_def]
  rw [map_smul_eq_self_iff_distribHaarChar_eq_one, distribHaarChar_adeleRing_eq_one_iff]

/-- *The product formula, measure-theoretically.* Multiplication by a principal idele preserves
{name}`adeleHaar`. -/
theorem map_adeleHaar_mul_unitEmbedding (a : Kˣ) :
    (adeleHaar K).map ((IdeleGroup.unitEmbedding (𝓞 K) K a : AdeleRing (𝓞 K) K) * ·) =
      adeleHaar K := by
  rw [map_adeleHaar_mul, ideleNorm_unitEmbedding, Units.val_one, inv_one, one_smul]

end TauCeti.GlobalNumberFields
