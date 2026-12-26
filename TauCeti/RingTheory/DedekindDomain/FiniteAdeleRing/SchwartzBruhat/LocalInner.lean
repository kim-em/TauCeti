/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Local inner products of Schwartz–Bruhat functions

This file defines the local inner product {forward}`IsDedekindDomain.FiniteAdeleRing.localInner` of
complex-valued functions on a finite power of the finite adeles above a set $`S` of finite places.
This pairing supplies the local Gram factor for data indexed by Schwartz–Bruhat functions in the
Schrödinger model.

A Schwartz–Bruhat function above $`S` need not have compact support on the whole finite adele space.
When the local integer rings outside $`S` are compact, restricting it to the box
$`\operatorname{integralBox}(S^c)` of vectors integral outside $`S` has compact support
({name (full := IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.hasCompactSupport_indicator_integralBox_compl)}`IsSchwartzBruhatAbove.hasCompactSupport_indicator_integralBox_compl`).
Consequently, for any measure with open sets measurable (in particular any Borel measure),
multiplying a Schwartz–Bruhat function by a function locally integrable on
$`\operatorname{integralBox}(S^c)` gives an integrable function on
$`\operatorname{integralBox}(S^c)`
({forward (full := IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.integrableOn_integralBox_compl_mul_left)}`IsSchwartzBruhatAbove.integrableOn_integralBox_compl_mul_left`),
and when the measure is finite on compact sets every Schwartz–Bruhat function, its squared norm, and
every pairing integrand $`\operatorname{conj}(f) \cdot g` of two Schwartz–Bruhat functions are
integrable on $`\operatorname{integralBox}(S^c)`.

The local inner product {forward}`IsDedekindDomain.FiniteAdeleRing.localInner` of $`S`, $`\mu`,
$`f` and $`g` integrates
$`\operatorname{conj}(f) \cdot g` over $`\operatorname{integralBox}(S^c)` (returning $`0` when
$`\operatorname{conj}(f) \cdot g` fails to be integrable on $`\operatorname{integralBox}(S^c)`). It
respects almost-everywhere congruence on $`\operatorname{integralBox}(S^c)`
({forward (full := IsDedekindDomain.FiniteAdeleRing.localInner_congr_ae)}`localInner_congr_ae`) and
pointwise congruence when open sets are measurable
({forward (full := IsDedekindDomain.FiniteAdeleRing.localInner_congr)}`localInner_congr`), is
conjugate symmetric, sesquilinear on integrable pairs and finite sums of integrable pairs, computes
overlaps of null-measurable indicators
({forward (full := IsDedekindDomain.FiniteAdeleRing.localInner_indicator_indicator)}`localInner_indicator_indicator`,
specializing to
{forward (full := IsDedekindDomain.FiniteAdeleRing.localInner_indicator_integralBox)}`localInner_indicator_integralBox`),
and for any measure assigning positive measure to nonempty open sets
({name}`MeasureTheory.Measure.IsOpenPosMeasure`) is
positive on functions continuous on $`\operatorname{integralBox}(S^c)` with integrable squared norm
that do not vanish on $`\operatorname{integralBox}(S^c)`
({forward (full := IsDedekindDomain.FiniteAdeleRing.localInner_self_re_pos_of_continuousOn)}`localInner_self_re_pos_of_continuousOn`),
and hence positive definite on Schwartz–Bruhat functions under the preceding compactness and measure
hypotheses
({forward (full := IsDedekindDomain.FiniteAdeleRing.localInner_self_re_pos)}`localInner_self_re_pos`,
{forward (full := IsDedekindDomain.FiniteAdeleRing.localInner_self_eq_zero_iff)}`localInner_self_eq_zero_iff`).

## Provenance

Adapted from the source's local inner product definition, the source's lemma on integrability of
products of Schwartz–Bruhat functions on the integral box, and the source's lemma on intersections
of complemented integral boxes in \[ShortProof\], grh-lean (https://github.com/lsernau/grh-lean),
commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1],
[grh/src/Lib/Weil/MixedModel/SchwartzBruhat.lean][SchwartzBruhat] (Apache 2.0). No source code is
copied.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SchwartzBruhat]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/MixedModel/SchwartzBruhat.lean
-/

public section
noncomputable section

open Function Set MeasureTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate

namespace IsDedekindDomain.FiniteAdeleRing

namespace IsSchwartzBruhatAbove

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Finite ι]
  {S : Set (HeightOneSpectrum R)} {f g : (ι → FiniteAdeleRing R K) → ℂ}
  [∀ v : (Sᶜ : Set (HeightOneSpectrum R)), CompactSpace (v.val.adicCompletionIntegers K)]
  [MeasurableSpace (ι → FiniteAdeleRing R K)] [OpensMeasurableSpace (ι → FiniteAdeleRing R K)]

/-- For compact local integer rings outside {lean}`S` and a measure with open sets measurable (e.g.
a Borel measure), multiplying a Schwartz–Bruhat function above {lean}`S` on the left by a function
locally integrable on $`\operatorname{integralBox}(S^c)` gives an integrable function on
$`\operatorname{integralBox}(S^c)`. -/
theorem integrableOn_integralBox_compl_mul_left (hg : IsSchwartzBruhatAbove S g)
    {μ : Measure (ι → FiniteAdeleRing R K)}
    (hf : LocallyIntegrableOn f (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    IntegrableOn (fun x ↦ f x * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
  have htsupp : tsupport ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator g) ⊆
      (integralBox (K := K) (ι := ι) Sᶜ : Set _) :=
    closure_minimal Set.support_indicator_subset (integralBox Sᶜ).isClosed
  have h : Integrable
      (fun x ↦ f x • (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator g x) μ :=
    hf.integrable_smul_right_of_hasCompactSupport
      hg.continuous_indicator_integralBox_compl.continuousOn
      hg.hasCompactSupport_indicator_integralBox_compl htsupp
  have h' : Integrable
      ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator fun x ↦ f x * g x) μ := by
    have heq : ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator fun x ↦ f x * g x) =
        fun x ↦ f x • (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator g x := by
      ext x
      rw [Set.indicator_mul_right, smul_eq_mul]
    rwa [heq]
  exact (integrable_indicator_iff (integralBox Sᶜ).isOpen.measurableSet).mp h'

/-- For compact local integer rings outside {lean}`S` and a measure with open sets measurable that
is finite on compact sets (e.g. a Borel measure finite on compact sets), every Schwartz–Bruhat
function above {lean}`S` is integrable on the complementary integral box
$`\operatorname{integralBox}(S^c)`. -/
theorem integrableOn_integralBox_compl (hf : IsSchwartzBruhatAbove S f)
    (μ : Measure (ι → FiniteAdeleRing R K)) [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn f (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ :=
  (integrable_indicator_iff (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet).mp <|
    hf.continuous_indicator_integralBox_compl.integrable_of_hasCompactSupport
      hf.hasCompactSupport_indicator_integralBox_compl

/-- For compact local integer rings outside {lean}`S` and a measure with open sets measurable (e.g.
a Borel measure), pairing a function locally integrable on $`\operatorname{integralBox}(S^c)` on the
left with a Schwartz–Bruhat function above {lean}`S` on the right gives an integrable pairing
integrand {lean}`conj f * g` on $`\operatorname{integralBox}(S^c)`. -/
theorem integrableOn_integralBox_compl_conj_mul (hg : IsSchwartzBruhatAbove S g)
    {μ : Measure (ι → FiniteAdeleRing R K)}
    (hf : LocallyIntegrableOn f (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    IntegrableOn (fun x ↦ conj (f x) * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ :=
  hg.integrableOn_integralBox_compl_mul_left
    (Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp hf)

/-- For compact local integer rings outside {lean}`S` and a measure with open sets measurable that
is finite on compact sets, pairing two Schwartz–Bruhat functions above {lean}`S` gives an integrable
pairing integrand {lean}`conj f * g` on $`\operatorname{integralBox}(S^c)`. -/
theorem integrableOn_integralBox_compl_conj_mul_of_isSchwartzBruhatAbove
    (hf : IsSchwartzBruhatAbove S f) (hg : IsSchwartzBruhatAbove S g)
    (μ : Measure (ι → FiniteAdeleRing R K)) [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn (fun x ↦ conj (f x) * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ :=
  hg.integrableOn_integralBox_compl_conj_mul
    (hf.integrableOn_integralBox_compl μ).locallyIntegrableOn

/-- For compact local integer rings outside {lean}`S` and a measure with open sets measurable that
is finite on compact sets, the squared norm of a Schwartz–Bruhat function above {lean}`S` is
integrable on $`\operatorname{integralBox}(S^c)`. -/
theorem integrableOn_integralBox_compl_norm_sq (hf : IsSchwartzBruhatAbove S f)
    (μ : Measure (ι → FiniteAdeleRing R K)) [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
  have h : IntegrableOn (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ))
      (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
    simpa only [Complex.conj_mul', ← Complex.ofReal_pow] using
      hf.integrableOn_integralBox_compl_conj_mul_of_isSchwartzBruhatAbove hf μ
  exact (IntegrableOn.iff_ofReal (f := fun x ↦ ‖f x‖ ^ 2)).mpr h

end IsSchwartzBruhatAbove

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Finite ι]
  {S : Set (HeightOneSpectrum R)} {f g : (ι → FiniteAdeleRing R K) → ℂ}
  [MeasurableSpace (ι → FiniteAdeleRing R K)]

/-- The local inner product above {lean}`S`, with respect to {lean}`μ`: integrate {lean}`conj f * g`
over the vectors integral outside {lean}`S`. By the convention of the Bochner integral,
{lean}`localInner S μ f g` returns $`0` when {lean}`conj f * g` fails to be integrable on
$`\operatorname{integralBox}(S^c)`. With Haar measure normalized by the integral vectors this is the
usual local pairing. -/
def localInner (S : Set (HeightOneSpectrum R)) (μ : Measure (ι → FiniteAdeleRing R K))
    (f g : (ι → FiniteAdeleRing R K) → ℂ) : ℂ :=
  ∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), conj (f x) * g x ∂μ

/-- The defining integral of the local pairing. -/
theorem localInner_def (S : Set (HeightOneSpectrum R))
    (μ : Measure (ι → FiniteAdeleRing R K)) (f g : (ι → FiniteAdeleRing R K) → ℂ) :
    localInner S μ f g =
      ∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), conj (f x) * g x ∂μ := (rfl)

variable (S) (μ : Measure (ι → FiniteAdeleRing R K))

/-- Almost-everywhere congruence of the local pairing on the integration box
$`\operatorname{integralBox}(S^c)`. -/
theorem localInner_congr_ae {f₁ f₂ g₁ g₂ : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : f₁ =ᵐ[μ.restrict (integralBox (K := K) (ι := ι) Sᶜ : Set _)] f₂)
    (hg : g₁ =ᵐ[μ.restrict (integralBox (K := K) (ι := ι) Sᶜ : Set _)] g₂) :
    localInner S μ f₁ g₁ = localInner S μ f₂ g₂ := by
  rw [localInner_def, localInner_def]
  exact integral_congr_ae <| hf.mp <| hg.mono fun x hgx hfx ↦ by
    dsimp only
    rw [hfx, hgx]

/-- Pointwise congruence of the local pairing on the integration box
$`\operatorname{integralBox}(S^c)` when open sets are measurable. -/
theorem localInner_congr [OpensMeasurableSpace (ι → FiniteAdeleRing R K)]
    {f₁ f₂ g₁ g₂ : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : EqOn f₁ f₂ (integralBox (K := K) (ι := ι) Sᶜ : Set _))
    (hg : EqOn g₁ g₂ (integralBox (K := K) (ι := ι) Sᶜ : Set _)) :
    localInner S μ f₁ g₁ = localInner S μ f₂ g₂ :=
  localInner_congr_ae S μ
    (ae_restrict_of_forall_mem (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet hf)
    (ae_restrict_of_forall_mem (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet hg)

/-- The local pairing vanishes when its first argument is zero. -/
@[simp]
theorem localInner_zero_left : localInner S μ 0 g = 0 := by simp [localInner]

/-- The local pairing vanishes when its second argument is zero. -/
@[simp]
theorem localInner_zero_right : localInner S μ f 0 = 0 := by simp [localInner]

/-- The local pairing is conjugate symmetric. -/
@[simp]
theorem localInner_conj_symm : conj (localInner S μ g f) = localInner S μ f g := by
  rw [localInner, ← integral_conj, localInner]
  congr 1
  ext x
  simp [mul_comm]

/-- Scalar multiplication in the second argument of the local pairing. -/
@[simp]
theorem localInner_smul_right (c : ℂ) : localInner S μ f (c • g) = c * localInner S μ f g := by
  simp only [localInner, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- Scalar multiplication in the first argument conjugates the scalar. -/
@[simp]
theorem localInner_smul_left (c : ℂ) :
    localInner S μ (c • f) g = conj c * localInner S μ f g := by
  rw [← localInner_conj_symm, localInner_smul_right, map_mul, localInner_conj_symm]

/-- Negation in the second argument of the local pairing. -/
@[simp]
theorem localInner_neg_right : localInner S μ f (-g) = -localInner S μ f g := by
  simp only [localInner, Pi.neg_apply, mul_neg, integral_neg]

/-- Negation in the first argument of the local pairing. -/
@[simp]
theorem localInner_neg_left : localInner S μ (-f) g = -localInner S μ f g := by
  simp only [localInner, Pi.neg_apply, map_neg, neg_mul, integral_neg]

/-- Additivity of the local pairing in the second argument for pairs with integrable integrands on
$`\operatorname{integralBox}(S^c)`. -/
theorem localInner_add_right {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hg : IntegrableOn (fun x ↦ conj (f x) * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ)
    (hh : IntegrableOn (fun x ↦ conj (f x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ f (g + h) = localInner S μ f g + localInner S μ f h := by
  simp only [localInner, Pi.add_apply, mul_add]
  exact integral_add hg hh

/-- Additivity of the local pairing in the first argument for pairs with integrable integrands on
$`\operatorname{integralBox}(S^c)`. -/
theorem localInner_add_left {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : IntegrableOn (fun x ↦ conj (f x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ)
    (hg : IntegrableOn (fun x ↦ conj (g x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ (f + g) h = localInner S μ f h + localInner S μ g h := by
  simp only [localInner, Pi.add_apply, map_add, add_mul]
  exact integral_add hf hg

/-- Subtraction in the second argument of the local pairing for pairs with integrable integrands on
$`\operatorname{integralBox}(S^c)`. -/
theorem localInner_sub_right {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hg : IntegrableOn (fun x ↦ conj (f x) * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ)
    (hh : IntegrableOn (fun x ↦ conj (f x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ f (g - h) = localInner S μ f g - localInner S μ f h := by
  simp only [localInner, Pi.sub_apply, mul_sub]
  exact integral_sub hg hh

/-- Subtraction in the first argument of the local pairing for pairs with integrable integrands on
$`\operatorname{integralBox}(S^c)`. -/
theorem localInner_sub_left {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : IntegrableOn (fun x ↦ conj (f x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ)
    (hg : IntegrableOn (fun x ↦ conj (g x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ (f - g) h = localInner S μ f h - localInner S μ g h := by
  simp only [localInner, Pi.sub_apply, map_sub, sub_mul]
  exact integral_sub hf hg

/-- Finite-sum additivity of the local pairing in the second argument for summands with integrable
pairing integrands on $`\operatorname{integralBox}(S^c)`. -/
theorem localInner_sum_right {κ : Type*} (s : Finset κ)
    {g : κ → (ι → FiniteAdeleRing R K) → ℂ}
    (hg : ∀ i ∈ s, IntegrableOn (fun x ↦ conj (f x) * g i x)
      (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ f (∑ i ∈ s, g i) = ∑ i ∈ s, localInner S μ f (g i) := by
  unfold localInner
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact MeasureTheory.integral_finsetSum s hg

/-- Finite-sum additivity of the local pairing in the first argument for summands with integrable
pairing integrands on $`\operatorname{integralBox}(S^c)`. -/
theorem localInner_sum_left {κ : Type*} (s : Finset κ)
    {f : κ → (ι → FiniteAdeleRing R K) → ℂ}
    (hf : ∀ i ∈ s, IntegrableOn (fun x ↦ conj (f i x) * g x)
      (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ (∑ i ∈ s, f i) g = ∑ i ∈ s, localInner S μ (f i) g := by
  unfold localInner
  simp only [Finset.sum_apply, map_sum, Finset.sum_mul]
  exact MeasureTheory.integral_finsetSum s hf

/-- The value of the local pairing on the diagonal is the integral of the squared norm. -/
theorem localInner_self : localInner S μ f f =
    ((∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [localInner, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- Diagonal values of the local pairing have zero imaginary part. -/
@[simp]
theorem localInner_self_im : (localInner S μ f f).im = 0 := by
  rw [localInner_self, Complex.ofReal_im]

/-- Diagonal values of the local pairing have nonnegative real part. -/
theorem localInner_self_re_nonneg : 0 ≤ (localInner S μ f f).re := by
  rw [localInner_self, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

section Indicators

/-- The local pairing of the unit indicators of two sets {lean}`A` and {lean}`C` whose intersection
is null-measurable for {lean}`μ.restrict (integralBox (K := K) (ι := ι) Sᶜ : Set _)` equals
{lean}`(μ.real ((integralBox (K := K) (ι := ι) Sᶜ : Set _) ∩ (A ∩ C)) : ℂ)`. -/
theorem localInner_indicator_indicator {A C : Set (ι → FiniteAdeleRing R K)}
    (hAC : NullMeasurableSet (A ∩ C) (μ.restrict (integralBox (K := K) (ι := ι) Sᶜ : Set _))) :
    localInner S μ (A.indicator (fun _ ↦ 1)) (C.indicator (fun _ ↦ 1)) =
      (μ.real ((integralBox (K := K) (ι := ι) Sᶜ : Set _) ∩ (A ∩ C)) : ℂ) := by
  have hind : (fun x ↦ conj (A.indicator (fun _ ↦ (1 : ℂ)) x) * C.indicator (fun _ ↦ (1 : ℂ)) x) =
      (A ∩ C).indicator (fun _ ↦ (1 : ℂ)) := by
    ext x
    by_cases hA : x ∈ A <;> by_cases hC : x ∈ C <;> simp [hA, hC]
  rw [localInner_def, hind, integral_indicator₀ hAC, Measure.restrict_restrict₀ hAC,
    setIntegral_const, Complex.real_smul, mul_one, Set.inter_comm (A ∩ C)]

variable [OpensMeasurableSpace (ι → FiniteAdeleRing R K)]

/-- The local squared norm of the $`\operatorname{integralBox}(S)` indicator is the real-valued mass
{lean}`μ.real (piIntegralAdeles R K ι)` (as a complex number). This agrees with the measure of the
integral lattice when finite—in particular it is $`1` for Haar measure normalized by that
lattice—and equals $`0` when the integral lattice has infinite measure. -/
@[simp]
theorem localInner_indicator_integralBox :
    localInner S μ ((integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1))
      ((integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1)) =
      (μ.real (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) : ℂ) := by
  have hS : NullMeasurableSet
      ((integralBox (K := K) (ι := ι) S : Set (ι → FiniteAdeleRing R K)) ∩
        (integralBox (K := K) (ι := ι) S : Set (ι → FiniteAdeleRing R K)))
      (μ.restrict (integralBox (K := K) (ι := ι) Sᶜ : Set _)) := by
    rw [Set.inter_self]
    exact (integralBox S).isOpen.measurableSet.nullMeasurableSet
  rw [localInner_indicator_indicator S μ hS, Set.inter_self, Set.inter_comm,
    coe_integralBox_inter_coe_integralBox_compl]

end Indicators

section Positivity

/-- A function continuous on $`\operatorname{integralBox}(S^c)` whose squared norm is integrable on
$`\operatorname{integralBox}(S^c)` and which does not vanish identically on
$`\operatorname{integralBox}(S^c)` has strictly positive local squared norm for any measure
assigning positive measure to nonempty open sets. -/
theorem localInner_self_re_pos_of_continuousOn [μ.IsOpenPosMeasure]
    (hf_cont : ContinuousOn f (integralBox (K := K) (ι := ι) Sᶜ : Set _))
    (hf_int : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ)
    (hne : ∃ x ∈ (integralBox (K := K) (ι := ι) Sᶜ : Set _), f x ≠ 0) :
    0 < (localInner S μ f f).re := by
  obtain ⟨x, hx_box, hx_ne⟩ := hne
  rw [localInner_self, Complex.ofReal_re,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hf_int]
  have hcont_sq : ContinuousOn (fun y ↦ ‖f y‖ ^ 2) (integralBox (K := K) (ι := ι) Sᶜ : Set _) :=
    hf_cont.norm.pow 2
  have hopen :
      IsOpen (support (fun y ↦ ‖f y‖ ^ 2) ∩ (integralBox (K := K) (ι := ι) Sᶜ : Set _)) := by
    rw [Set.inter_comm]
    exact hcont_sq.isOpen_inter_preimage (integralBox Sᶜ).isOpen isOpen_ne
  have hne' : (support (fun y ↦ ‖f y‖ ^ 2) ∩
      (integralBox (K := K) (ι := ι) Sᶜ : Set _)).Nonempty :=
    ⟨x, by simpa only [mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] using hx_ne, hx_box⟩
  exact hopen.measure_pos μ hne'

variable [∀ v : (Sᶜ : Set (HeightOneSpectrum R)), CompactSpace (v.val.adicCompletionIntegers K)]
  [OpensMeasurableSpace (ι → FiniteAdeleRing R K)] [IsFiniteMeasureOnCompacts μ]

/-- A nonzero Schwartz–Bruhat function above {lean}`S` has strictly positive local squared norm when
local integer rings outside {lean}`S` are compact and {lean}`μ` has open sets measurable (e.g. a
Borel measure), is finite on compact sets, and assigns positive measure to nonempty open sets. -/
theorem localInner_self_re_pos [μ.IsOpenPosMeasure] (hf : IsSchwartzBruhatAbove S f)
    (hne : f ≠ 0) : 0 < (localInner S μ f f).re := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  exact localInner_self_re_pos_of_continuousOn S μ hf.isLocallyConstant.continuous.continuousOn
    (hf.integrableOn_integralBox_compl_norm_sq μ)
    ⟨projectPlaces S x, projectPlaces_mem_integralBox_compl S x, by
      simpa only [hf.project_eq, Pi.zero_apply] using hx⟩

/-- On Schwartz–Bruhat functions above {lean}`S`, the local squared norm vanishes exactly at
$`f = 0` when local integer rings outside {lean}`S` are compact and {lean}`μ` has open sets
measurable (e.g. a Borel measure), is finite on compact sets, and assigns positive measure to
nonempty open sets. -/
@[simp]
theorem localInner_self_eq_zero_iff [μ.IsOpenPosMeasure] (hf : IsSchwartzBruhatAbove S f) :
    localInner S μ f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hpos := localInner_self_re_pos S μ hf hne
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end Positivity

end IsDedekindDomain.FiniteAdeleRing
