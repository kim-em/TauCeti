/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import TauCeti.Analysis.Complex.CauchyRiemann.Similarity.Weak
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Wirtinger.RealBoundary.Reflection
import TauCeti.Analysis.Sobolev.Local.Reflection.Odd
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The similarity principle up to a totally real boundary for a variable structure

Let $`\Omega \subseteq \mathbb{C}` be a conjugation-invariant open set, write $`z = s + i t` and
$`\Omega^+ = \Omega \cap \{0 \le t\}` for its closed upper part, and let $`R` be a continuous linear
automorphism of a real normed space $`V` (for $`V = \mathbb{C}^n` with boundary values in
$`\mathbb{R}^n`, coordinatewise conjugation). Let $`\xi` be a weak solution on $`\Omega^+` of the
linear Cauchy–Riemann equation

$`\partial_s \xi + J \partial_t \xi + C \xi = 0`

in the sense of {name}`TauCeti.IsWeakLinearCauchyRiemannOn`: continuous up to the real axis, with a
weak derivative on $`\Omega \cap \{0 < t\}` that is locally $`L^p` up to the axis, and satisfying
the equation almost everywhere. Assume the totally real boundary condition $`R \xi(s) = \xi(s)` on
$`\Omega \cap \mathbb{R}`.

Reflecting by $`\xi(\operatorname{conj}(z)) = R \xi(z)`,
$`J(\operatorname{conj}(z)) = -R J(z) R^{-1}` and $`C(\operatorname{conj}(z)) = R C(z) R^{-1}` gives
a weak solution of the reflected equation on all of $`\Omega`
({forward}`TauCeti.IsWeakLinearCauchyRiemannOn.ite_conj`): the sign in the reflection of $`J` is
forced by
$`\partial_t (\xi \circ \operatorname{conj}) = -(\partial_t \xi) \circ \operatorname{conj}`. If
moreover $`J` is continuous and $`W^{1,p}` up to the axis with $`J^2 = -1`, and $`J(s)` anticommutes
with $`R` on $`\Omega \cap \mathbb{R}` (for $`R = \operatorname{conj}`, this holds when
$`J(s) = i`), then the reflected structure is continuous and $`W^{1,p}` across the axis, with square
$`-1`. So the interior theory of {module}`TauCeti.Analysis.Complex.CauchyRiemann.Similarity.Weak`
applies to the reflected solution, and its conclusions restrict to $`\Omega^+`, where the reflection
is $`\xi`. This is the boundary version of the Carleman similarity principle and of its consequences
for a variable structure, the case McDuff–Salamon reduce to by reflection in Appendix B.4; the
structure $`i` was treated in
{module -checked}`TauCeti.Analysis.Complex.CauchyRiemann.RealBoundary.Similarity`.

## Main results

* {forward}`TauCeti.IsWeakLinearCauchyRiemannOn.ite_conj`: the reflection of a
  weak solution on $`\Omega^+` with the boundary condition is a weak solution on $`\Omega`.
* {forward}`TauCeti.exists_similarity_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg`: near every
  point of $`\Omega`, boundary points included, $`\xi = \Phi \sigma` on the upper part of a disc,
  with $`\Phi` a continuous $`W^{1,p}` family of invertible real-linear maps with $`J \Phi = \Phi i`
  on the upper part and $`\sigma` holomorphic on the whole disc.
* {forward}`TauCeti.eqOn_zero_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg_of_forall_isBigO`:
  unique continuation from a zero of infinite order, also at a point of the real axis.
* {forward}`TauCeti.eqOn_zero_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg_of_eqOn_zero`: unique
  continuation from a nonempty open subset of $`\Omega^+`.
* {forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg`:
  the zeros of a solution that is not identically zero are isolated in $`\Omega^+`, also near the
  axis.
* {forward}`TauCeti.exists_isTheta_pow_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg`: each zero in
  $`\Omega^+`, also on the axis, has a finite positive order $`m`, with $`\|\xi z\|` comparable to
  $`\|z - z_0\|^m` within $`\Omega^+`.

The reflection rests on {name}`ContinuousOn.ite_conj`, {name}`TauCeti.HasWeakFDerivOn.ite_conj` and
{name}`TauCeti.MemWkpLoc.ite_conj`: continuity and weak derivatives glue across the axis for a map
continuous up to the axis whose boundary values are fixed by the twisting map.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications *52*, 2012, Theorem 2.3.5 and Appendix B.4.
-/

public section

open Complex MeasureTheory TopologicalSpace Set Filter Metric
open scoped ComplexConjugate ENNReal

namespace TauCeti

/-! ### The reflected equation -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} {Ω : Opens ℂ}
  {R : V ≃L[ℝ] V} {J C : ℂ → V →L[ℝ] V} {ξ : ℂ → V}

/-- *The reflected equation.* Let {lean}`Ω` be conjugation invariant and $`1 \le p`, and let
{lean}`ξ` be a weak solution of $`\partial_s \xi + J \partial_t \xi + C \xi = 0` on
$`\Omega \cap \{0 \le \operatorname{im}\}` with $`R \xi(s) = \xi(s)` on $`\Omega \cap \mathbb{R}`.
Then its reflection $`\xi(\operatorname{conj}(z)) = R \xi(z)` is a weak solution on {lean}`Ω` of the
reflected equation, with $`J(\operatorname{conj}(z)) = -R J(z) R^{-1}` and
$`C(\operatorname{conj}(z)) = R C(z) R^{-1}`. -/
theorem IsWeakLinearCauchyRiemannOn.ite_conj (hp : 1 ≤ p)
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hξ : IsWeakLinearCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J C ξ)
    (hξR : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (ξ x) = ξ x) :
    IsWeakLinearCauchyRiemannOn p Ω
      (fun z ↦ if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z)))
      (fun z ↦ if 0 ≤ z.im then C z else R.conjContinuousAlgEquiv (C (conj z)))
      (fun z ↦ if 0 ≤ z.im then ξ z else R (ξ (conj z))) := by
  obtain ⟨hc, hu, D, hD, hDp, hae⟩ := isWeakLinearCauchyRiemannOn_iff.1 hξ
  set L' := (ContinuousLinearMap.compL ℝ ℂ V V (R : V →L[ℝ] V)).comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ V).flip (conjCLE : ℂ →L[ℝ] ℂ))
  have hD' := hD.ite_conj (fun _ hz _ ↦ hΩ hz) (R : V →L[ℝ] V) hc hξR (hDp.mono_exponent hp)
  refine isWeakLinearCauchyRiemannOn_iff_of_isOpen.2
    ⟨ContinuousOn.ite_conj (fun _ hz _ ↦ hΩ hz) R.continuous hc hξR,
    hu.ite_conj hΩ (R : V →L[ℝ] V), twistedReflection L' D, hD',
    hDp.twistedReflection hΩ L', ?_⟩
  -- The equation above the axis, and at the conjugate point below it.
  rw [interior_inter_setOf_im_nonneg Ω.isOpen] at hae
  have hup := (ae_restrict_iff' (measurableSet_lt measurable_const Complex.measurable_im)).1
    (by rwa [Measure.restrict_restrict (measurableSet_lt measurable_const Complex.measurable_im),
      inter_comm] : ∀ᵐ z ∂(volume.restrict (Ω : Set ℂ)).restrict {z : ℂ | 0 < z.im},
        D z 1 + J z (D z I) + C z (ξ z) = 0)
  have hdown := (ae_restrict_iff' (measurableSet_lt Complex.measurable_im measurable_const)).1
    (by rw [Measure.restrict_restrict (measurableSet_lt Complex.measurable_im measurable_const),
      inter_comm]; exact ae_restrict_im_neg_of_ae_restrict_im_pos (fun _ hz _ ↦ hΩ hz) hae :
      ∀ᵐ z ∂(volume.restrict (Ω : Set ℂ)).restrict {z : ℂ | z.im < 0},
        D (conj z) 1 + J (conj z) (D (conj z) I) + C (conj z) (ξ (conj z)) = 0)
  filter_upwards [hup, hdown, ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz₁ hz₂ hz
  rcases hz.lt_or_gt with hz | hz
  -- Below the axis each term is `R` of the term at `conj z`, since `conj I = -I` and `R⁻¹ R = 1`.
  · have h := congrArg R (hz₂ hz)
    simp only [map_add, map_zero] at h
    simp [hz, not_le.2 hz, L', ← h]
  · simpa [hz.le, twistedReflection_of_im_pos hz] using hz₁ hz

/-! ### The reflected structure -/

/-- The reflected structure squares to $`-1` on {lean}`Ω` when {lean}`J` does on
$`\Omega \cap \{0 \le \operatorname{im}\}`. -/
private theorem ite_conj_comp_self (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hJ2 : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z ∘L J z = -ContinuousLinearMap.id ℝ V) :
    ∀ z ∈ (Ω : Set ℂ),
      (if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z))) ∘L
        (if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z))) =
          -ContinuousLinearMap.id ℝ V := by
  intro z hz
  by_cases hz' : 0 ≤ z.im
  · simpa [hz'] using hJ2 z ⟨hz, hz'⟩
  · have h := hJ2 (conj z) ⟨hΩ hz, by simpa using (not_le.1 hz').le⟩
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congr($h (R.symm v))
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply] at hv
    simp [hz', hv]

/-- *The reflected data.* Let $`1 \le p`, let {lean}`Ω` be conjugation invariant, let {lean}`J` be
continuous and $`W^{1,p}` up to the axis with $`J^2 = -1` and $`J(s)` anticommuting with {lean}`R`
on the axis, let {lean}`C` be locally $`L^p` up to the axis, and let {lean}`ξ` be a weak solution on
$`\Omega \cap \{0 \le \operatorname{im}\}` with $`R \xi(s) = \xi(s)` on the axis. Then the reflected
structure is continuous and $`W^{1,p}` on {lean}`Ω` with square $`-1`, the reflected coefficient is
locally $`L^p` on {lean}`Ω`, and the reflected solution is a weak solution on {lean}`Ω`: the
hypotheses of the interior similarity principle. -/
private theorem reflection_hypotheses (hp : 1 ≤ p) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ2 : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hC : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hξ : IsWeakLinearCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J C ξ)
    (hξR : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (ξ x) = ξ x) :
    MemWkpLoc p Ω 1 (fun z ↦ if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z))) ∧
      ContinuousOn (fun z ↦ if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z))) Ω ∧
      (∀ z ∈ (Ω : Set ℂ),
        (if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z))) ∘L
          (if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z))) =
            -ContinuousLinearMap.id ℝ V) ∧
      MemLpLoc p Ω (fun z ↦ if 0 ≤ z.im then C z else R.conjContinuousAlgEquiv (C (conj z))) ∧
      IsWeakLinearCauchyRiemannOn p Ω
        (fun z ↦ if 0 ≤ z.im then J z else -R.conjContinuousAlgEquiv (J (conj z)))
        (fun z ↦ if 0 ≤ z.im then C z else R.conjContinuousAlgEquiv (C (conj z)))
        (fun z ↦ if 0 ≤ z.im then ξ z else R (ξ (conj z))) := by
  -- The twisting maps `X ↦ R X R⁻¹` of the coefficient and `X ↦ -R X R⁻¹` of the structure.
  let K : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V :=
    (R.conjContinuousAlgEquiv.toContinuousLinearEquiv : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V)
  have hK (z : ℂ) : K (C (conj z)) = R.conjContinuousAlgEquiv (C (conj z)) := by
    simp [K]
  have hLJ (z : ℂ) : (-K) (J (conj z)) = -R.conjContinuousAlgEquiv (J (conj z)) := by
    simp [K]
  have hL : ∀ x : ℝ, (x : ℂ) ∈ Ω → (-K) (J x) = J x := fun x hx ↦
    ContinuousLinearMap.ext fun v ↦ by simp [K, hJR x hx]
  simp only [← hLJ, ← hK]
  exact ⟨hJ.ite_conj hp hΩ (-K) hJc hL,
    ContinuousOn.ite_conj (fun _ hz _ ↦ hΩ hz) (-K).continuous hJc hL,
    by simpa only [hLJ] using ite_conj_comp_self hΩ hJ2, hC.ite_conj hΩ K,
    by simpa only [hLJ, hK] using hξ.ite_conj hp hΩ hξR⟩

/-! ### The similarity principle and its consequences -/

/-- *The similarity principle up to a totally real boundary* (Carleman; McDuff–Salamon, Theorem
2.3.5, with the reflection of Appendix B.4). Let {lean}`W` be a finite-dimensional complex normed
space, $`2 < p < \infty`, {lean}`Ω` conjugation invariant, and {lean}`R` a real-linear automorphism
of {lean}`W`. Let {lean}`J` be continuous and $`W^{1,p}` up to the real axis on
$`\Omega \cap \{0 \le \operatorname{im}\}`, with $`J^2 = -1` there and $`J(s)` anticommuting with
{lean}`R` on $`\Omega \cap \mathbb{R}`, let {lean}`C` be locally $`L^p` up to the axis, and let
{lean}`ξ` be a weak solution of $`\partial_s \xi + J \partial_t \xi + C \xi = 0` on
$`\Omega \cap \{0 \le \operatorname{im}\}` with $`R \xi(s) = \xi(s)` on $`\Omega \cap \mathbb{R}`.
Then every point $`z_0 \in \Omega`, in particular every real one, is the centre of a disc in
{lean}`Ω` carrying a continuous $`W^{1,p}` family $`\Phi` of invertible real-linear maps with
$`J \Phi = \Phi i` on the upper part of the disc, and a holomorphic $`\sigma` on the disc, with
$`\xi = \Phi \sigma` on the upper part of the disc. -/
theorem exists_similarity_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (hp : 2 < p)
    (hp_top : p ≠ ∞) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) {R : W ≃L[ℝ] W} {J C : ℂ → W →L[ℝ] W}
    {ξ : ℂ → W} (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ2 : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z ∘L J z = -ContinuousLinearMap.id ℝ W)
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hC : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hξ : IsWeakLinearCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J C ξ)
    (hξR : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (ξ x) = ξ x) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r > 0, ball z₀ r ⊆ Ω ∧ ∃ (Φ : ℂ → W →L[ℝ] W) (σ : ℂ → W),
      ContinuousOn Φ (ball z₀ r) ∧ MemWkpLoc p (ball z₀ r) 1 Φ ∧
      (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      (∀ z ∈ ball z₀ r ∩ {z | 0 ≤ z.im},
        J z ∘L Φ z = Φ z ∘L (I • ContinuousLinearMap.id ℝ W)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧
      EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨hJ', hJc', hJ2', hC', hξ'⟩ := reflection_hypotheses (one_le_two.trans hp.le) hΩ hJ
    hJc hJ2 hJR hC hξ hξR
  obtain ⟨r, hr, hrΩ, Φ, σ, hΦc, hΦW, hΦu, hJΦ, hσ, hξσ⟩ :=
    exists_similarity_of_isWeakLinearCauchyRiemannOn hp hp_top hJ' hJc' hJ2' hC' hξ' hz₀
  refine ⟨r, hr, hrΩ, Φ, σ, hΦc, hΦW, hΦu, fun z hz ↦ ?_, hσ, fun z hz ↦ ?_⟩
  · simpa [hz.2.out] using hJΦ z hz.1
  · simpa [hz.2.out] using hξσ hz.1

open Asymptotics Topology in
/-- *Unique continuation from a zero of infinite order, up to a totally real boundary.* Let
{lean}`V` be finite-dimensional, $`2 < p \le \infty`, {lean}`Ω` conjugation invariant with
$`\Omega \cap \{0 \le \operatorname{im}\}` preconnected, and let {lean}`J`, {lean}`C`, {lean}`ξ` and
{lean}`R` be as in {name}`TauCeti.exists_similarity_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg`.
If {lean}`ξ` vanishes to infinite order within $`\{0 \le \operatorname{im}\}` at a point of
$`\Omega \cap \{0 \le \operatorname{im}\}`, possibly on the real axis, it vanishes on
$`\Omega \cap \{0 \le \operatorname{im}\}`. -/
theorem eqOn_zero_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg_of_forall_isBigO
    [FiniteDimensional ℝ V] (hp : 2 < p) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΩc : IsPreconnected ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ2 : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hC : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hξ : IsWeakLinearCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J C ξ)
    (hξR : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (ξ x) = ξ x) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im})
    (h₀ : ∀ n : ℕ, ξ =O[𝓝[{z | 0 ≤ z.im}] z₀] fun z ↦ (z - z₀) ^ n) :
    EqOn ξ 0 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨hJ', hJc', hJ2', hC', hξ'⟩ := reflection_hypotheses (one_le_two.trans hp.le) hΩ hJ
    hJc hJ2 hJR hC hξ hξR
  obtain ⟨W, hWΩ, hWo, hWc, hW⟩ :=
    exists_isPreconnected_isOpen_superset_inter_im_nonneg_of_symmetric Ω.isOpen hΩ hΩc
  have h := eqOn_zero_of_isWeakLinearCauchyRiemannOn_of_forall_isBigO (Ω := ⟨W, hWo⟩) hp hWc
    (hJ'.mono hWΩ) (hJc'.mono hWΩ) (fun z hz ↦ hJ2' z (hWΩ hz)) (hC'.mono_set hWΩ)
    (hξ'.mono hWΩ) (hW hz₀) fun n ↦ isBigO_ite_conj_sub_pow (R : V →L[ℝ] V) hz₀.2.out (h₀ n)
  intro z hz
  simpa [hz.2.out] using h (hW hz)

/-- *Isolated zeros up to a totally real boundary.* Let {lean}`V` be finite-dimensional,
$`2 < p \le \infty`, {lean}`Ω` conjugation invariant with $`\Omega \cap \{0 \le \operatorname{im}\}`
preconnected, and let {lean}`J`, {lean}`C`, {lean}`ξ` and {lean}`R` be as in
{name}`TauCeti.exists_similarity_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg`. If {lean}`ξ` is
not identically zero on $`\Omega \cap \{0 \le \operatorname{im}\}`, its zeros form a discrete subset
of $`\Omega \cap \{0 \le \operatorname{im}\}`, also near the real axis. -/
theorem setOf_ne_zero_mem_codiscreteWithin_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg
    [FiniteDimensional ℝ V] (hp : 2 < p) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΩc : IsPreconnected ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ2 : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hC : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hξ : IsWeakLinearCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J C ξ)
    (hξR : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (ξ x) = ξ x)
    (hne : ∃ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ξ z ≠ 0) :
    {z | ξ z ≠ 0} ∈ codiscreteWithin ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨hJ', hJc', hJ2', hC', hξ'⟩ := reflection_hypotheses (one_le_two.trans hp.le) hΩ hJ
    hJc hJ2 hJR hC hξ hξR
  obtain ⟨W, hWΩ, hWo, hWc, hW⟩ :=
    exists_isPreconnected_isOpen_superset_inter_im_nonneg_of_symmetric Ω.isOpen hΩ hΩc
  obtain ⟨z₁, hz₁, hξz₁⟩ := hne
  have h := setOf_ne_zero_mem_codiscreteWithin_of_isWeakLinearCauchyRiemannOn
    (Ω := ⟨W, hWo⟩) hp hWc (hJ'.mono hWΩ) (hJc'.mono hWΩ) (fun z hz ↦ hJ2' z (hWΩ hz))
    (hC'.mono_set hWΩ) (hξ'.mono hWΩ) ⟨z₁, hW hz₁, by simpa [hz₁.2.out] using hξz₁⟩
  filter_upwards [codiscreteWithin_mono hW h, self_mem_codiscreteWithin _] with z hz hzΩ
  simpa [hzΩ.2.out] using hz

/-- *Unique continuation from an open set, up to a totally real boundary.* Let {lean}`V` be
finite-dimensional, $`2 < p \le \infty`, {lean}`Ω` conjugation invariant with
$`\Omega \cap \{0 \le \operatorname{im}\}` preconnected, and let {lean}`J`, {lean}`C`, {lean}`ξ` and
{lean}`R` be as in {name}`TauCeti.exists_similarity_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg`.
If {lean}`ξ` vanishes on a nonempty open subset of $`\Omega \cap \{0 \le \operatorname{im}\}`, it
vanishes on $`\Omega \cap \{0 \le \operatorname{im}\}`, also on the real axis. -/
theorem eqOn_zero_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg_of_eqOn_zero
    [FiniteDimensional ℝ V] (hp : 2 < p) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΩc : IsPreconnected ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ2 : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hC : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hξ : IsWeakLinearCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J C ξ)
    (hξR : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (ξ x) = ξ x) {U : Set ℂ} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUΩ : U ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (h₀ : EqOn ξ 0 U) :
    EqOn ξ 0 ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨hJ', hJc', hJ2', hC', hξ'⟩ := reflection_hypotheses (one_le_two.trans hp.le) hΩ hJ
    hJc hJ2 hJR hC hξ hξR
  obtain ⟨W, hWΩ, hWo, hWc, hW⟩ :=
    exists_isPreconnected_isOpen_superset_inter_im_nonneg_of_symmetric Ω.isOpen hΩ hΩc
  have h := eqOn_zero_of_isWeakLinearCauchyRiemannOn_of_eqOn_zero (Ω := ⟨W, hWo⟩) hp hWc
    (hJ'.mono hWΩ) (hJc'.mono hWΩ) (fun z hz ↦ hJ2' z (hWΩ hz)) (hC'.mono_set hWΩ)
    (hξ'.mono hWΩ) hU hUne (hUΩ.trans hW) fun z hz ↦ by simpa [(hUΩ hz).2.out] using h₀ hz
  intro z hz
  simpa [hz.2.out] using h (hW hz)

open Asymptotics Topology in
/-- *Positive orders up to a totally real boundary.* Let {lean}`V` be finite-dimensional,
$`2 < p \le \infty`, {lean}`Ω` conjugation invariant with $`\Omega \cap \{0 \le \operatorname{im}\}`
preconnected, and let {lean}`J`, {lean}`C`, {lean}`ξ` and {lean}`R` be as in
{name}`TauCeti.exists_similarity_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg`, with {lean}`ξ` not
identically zero on $`\Omega \cap \{0 \le \operatorname{im}\}`. Then each zero
$`z_0 \in \Omega \cap \{0 \le \operatorname{im}\}` of {lean}`ξ`, possibly on the real axis, has a
finite positive order $`m`: $`\|\xi z\|` is comparable to $`\|z - z_0\|^m` for $`z` near {lean}`z₀`
in $`\{0 \le \operatorname{im}\}`. -/
theorem exists_isTheta_pow_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg
    [FiniteDimensional ℝ V] (hp : 2 < p) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΩc : IsPreconnected ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 J)
    (hJc : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJ2 : ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z ∘L J z = -ContinuousLinearMap.id ℝ V)
    (hJR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (J x v) = -J x (R v))
    (hC : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hξ : IsWeakLinearCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J C ξ)
    (hξR : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (ξ x) = ξ x)
    (hne : ∃ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, ξ z ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (hξ₀ : ξ z₀ = 0) :
    ∃ m : ℕ, 0 < m ∧ ξ =Θ[𝓝[{z | 0 ≤ z.im}] z₀] fun z ↦ (z - z₀) ^ m := by
  obtain ⟨hJ', hJc', hJ2', hC', hξ'⟩ := reflection_hypotheses (one_le_two.trans hp.le) hΩ hJ
    hJc hJ2 hJR hC hξ hξR
  obtain ⟨W, hWΩ, hWo, hWc, hW⟩ :=
    exists_isPreconnected_isOpen_superset_inter_im_nonneg_of_symmetric Ω.isOpen hΩ hΩc
  obtain ⟨z₁, hz₁, hξz₁⟩ := hne
  obtain ⟨m, hm, hθ⟩ := exists_isTheta_pow_of_isWeakLinearCauchyRiemannOn
    (Ω := ⟨W, hWo⟩) hp hWc (hJ'.mono hWΩ) (hJc'.mono hWΩ) (fun z hz ↦ hJ2' z (hWΩ hz))
    (hC'.mono_set hWΩ) (hξ'.mono hWΩ) ⟨z₁, hW hz₁, by simpa [hz₁.2.out] using hξz₁⟩ (hW hz₀)
    (by simpa [hz₀.2.out] using hξ₀)
  exact ⟨m, hm, EventuallyEq.trans_isTheta
    (eventually_nhdsWithin_of_forall fun z hz ↦ by simp [hz.out]) (hθ.mono nhdsWithin_le_nhds)⟩

end TauCeti
