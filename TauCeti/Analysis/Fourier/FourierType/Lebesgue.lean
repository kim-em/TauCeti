/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.Analysis.Fourier.FourierType.SequenceSpace
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator
import TauCeti.MeasureTheory.Function.Lp.Linfty.DisjointIndicator
import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Lebesgue
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier type of Lebesgue spaces

For conjugate exponents $`p, q` and $`p \le r \le q`, the scalar Lebesgue space $`L^r(\mu)` has
Fourier bound $`1` at $`(p, q)` on every finite-dimensional real inner product space. The measure
$`\mu` is arbitrary. At $`p = 1`, the bound holds for every Banach fibre, including $`r = \infty`.

For $`p > 1`, apply {name}`ContinuousLinearMap.hasTensorExtension_Lp` to the scalar Fourier
operator. The two mixed-norm interchanges in that construction preserve its norm bound. The
elementary tensor formula identifies the resulting operator with the Bochner Fourier integral on
$`L^1 \cap L^p`, by {name}`TauCeti.fourierBound_iff_hasTensorExtension`.

Conversely, let $`V` be nonzero, let $`1 \le r < \infty` and $`p < \infty`, and let $`L^r(\mu)` be
infinite-dimensional. Then $`L^r(\mu)` contains an isometric copy of the sequence space
$`\mathcal{l}^r`, spanned by normalized indicators of pairwise disjoint sets
({name}`TauCeti.exists_linearIsometry_lp_Lp_of_not_finiteDimensional`). For $`p < \infty`, Fourier
bounds pass to subspaces ({name}`TauCeti.FourierBound.of_linearIsometry`), and $`\mathcal{l}^r` has
no Fourier bound at $`(p, q)` when $`r < p` or $`q < r` ({name}`TauCeti.not_fourierBound_lp_of_lt`,
{name}`TauCeti.not_fourierBound_lp_of_gt`), so $`L^r(\mu)` has none either
({forward}`TauCeti.not_fourierBound_Lp_of_lt`, {forward}`TauCeti.not_fourierBound_Lp_of_gt`). Both
obstructions hold for $`L^r(\mu; X)` with any nonzero complex Banach space $`X`, which contains
$`\mathcal{l}^r(X)` along the same indicators. For conjugate exponents, an infinite-dimensional
$`L^r(\mu)` with $`r < \infty` therefore has a Fourier bound at $`(p, q)` exactly when
$`p \le r \le q` ({forward}`TauCeti.exists_fourierBound_Lp_iff`); there a Fourier bound forces
$`p \le 2` ({name}`TauCeti.FourierBound.le_two`), so $`p < \infty` is automatic. For
$`1 \le p \le 2` this says that it has Fourier type $`p` exactly when $`p \le \min(r, r')`, as
$`\mathcal{l}^r` does. The dimension hypothesis cannot be dropped: for a Dirac measure $`\mu`,
$`L^r(\mu)` is isometric to $`\mathbb{C}`, which has Fourier bound $`1` at all conjugate exponents
with $`p \le 2` ({name}`TauCeti.fourierBound_complex`).

At $`r = \infty` an infinite-dimensional space has Fourier type $`1` only. If the scalar space
$`L^\infty(\mu)` is infinite-dimensional, it contains disjoint indicators of sets of positive
measure, so $`L^\infty(\mu; X)` contains an isometric copy of $`\ell^\infty(\mathbb{N}; X)`
({name}`TauCeti.exists_linearIsometry_lp_top_Lp_top_of_not_finiteDimensional`). For $`q < \infty`
that sequence space has no Fourier bound at $`(p, q)` on a nonzero space $`V`
({name}`TauCeti.not_fourierBound_lp_of_gt`), and Fourier bounds pass to subspaces
({name}`TauCeti.FourierBound.of_linearIsometry`). The same holds for the endpoint
{name}`TauCeti.linftySigma` of classes with σ-finite support, whose disjoint sets can be chosen
inside a single σ-finite support. For conjugate exponents, an infinite-dimensional scalar
$`L^\infty` therefore has a Fourier bound at $`(p, q)` exactly when $`q = \infty`, that is, $`p = 1`
({forward}`TauCeti.exists_fourierBound_Lp_top_iff`,
{forward}`TauCeti.exists_fourierBound_linftySigma_iff`). Without infinite dimension this fails: for
a Dirac measure, $`L^\infty(\mu)` is a copy of $`\mathbb{C}`, which has Fourier type $`p` for every
$`p \le 2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §2.4 (Fourier type of Lebesgue spaces).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace α]
  {μ : Measure α} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- *Fourier type of $`L^r`.* For conjugate exponents $`p, q` and $`p \le r \le q`, the scalar
Lebesgue space $`L^r(\mu)` has Fourier bound $`1` at $`(p, q)`, for any measure {lean}`μ`. In
particular $`\|\mathcal{F} f\|_{L^q(V; L^r(\mu))} \le \|f\|_{L^p(V; L^r(\mu))}` on $`L^1 \cap L^p`.
-/
theorem fourierBound_Lp (hpr : p ≤ r) (hrq : r ≤ q) (hpq : p⁻¹ + q⁻¹ = 1) :
    FourierBound (Lp ℂ r μ) V p q 1 := by
  have : p.HolderConjugate q := ENNReal.holderTriple_iff p q 1 |>.2 (by rwa [inv_one])
  by_cases hp : p = 1
  · have hq : q = ∞ := by simpa [hp] using hpq
    subst p q
    exact fourierBound_one_top
  have hp₂ : p ≤ 2 := by
    by_contra h
    exact h ((hpr.trans hrq).trans (ENNReal.HolderConjugate.le_two (le_of_not_ge h)))
  have hp_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp
  obtain ⟨T, hT, hTF⟩ := fourierBound_iff.1 (fourierBound_complex (V := V) hp₂ hpq)
  exact (fourierBound_iff_hasTensorExtension hp_top hTF).2
    ⟨T.hasTensorExtension_Lp μ hpr hrq hq_top,
      (T.norm_tensorExtension_Lp_le hpr hrq hq_top).trans hT⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]

/-- *$`L^r` has no Fourier bound at $`(p, q)` for $`r < p`.* For $`p < \infty`, a nonzero space
{lean}`V` and a nonzero complex Banach space {lean}`X`, if the scalar Lebesgue space $`L^r(\mu)` is
infinite-dimensional and $`r < p`, then $`L^r(\mu; X)` has no Fourier bound at $`(p, q)`. -/
theorem not_fourierBound_Lp_of_lt [Nontrivial V] (hdim : ¬ FiniteDimensional ℂ (Lp ℂ r μ))
    (hp : p ≠ ∞) (hrp : r < p) {A : ℝ≥0} : ¬ FourierBound (Lp X r μ) V p q A := fun h ↦ by
  obtain ⟨J⟩ := exists_linearIsometry_lp_Lp_of_not_finiteDimensional (E := X) (ι := ℕ)
    hrp.ne_top hdim
  exact not_fourierBound_lp_of_lt hrp (h.of_linearIsometry J hp)

/-- *$`L^r` has no Fourier bound at $`(p, q)` for $`q < r`.* For $`p < \infty`, $`r < \infty`, a
nonzero space {lean}`V` and a nonzero complex Banach space {lean}`X`, if the scalar Lebesgue space
$`L^r(\mu)` is infinite-dimensional and $`q < r`, then $`L^r(\mu; X)` has no Fourier bound at
$`(p, q)`.
-/
theorem not_fourierBound_Lp_of_gt [Nontrivial V] (hdim : ¬ FiniteDimensional ℂ (Lp ℂ r μ))
    (hp : p ≠ ∞) (hr : r ≠ ∞) (hqr : q < r) {A : ℝ≥0} :
    ¬ FourierBound (Lp X r μ) V p q A := fun h ↦ by
  obtain ⟨J⟩ := exists_linearIsometry_lp_Lp_of_not_finiteDimensional (E := X) (ι := ℕ) hr hdim
  exact not_fourierBound_lp_of_gt hqr (h.of_linearIsometry J hp)

/-- *Fourier type of an infinite-dimensional $`L^r`.* For conjugate exponents $`p, q`, $`r < \infty`
and a nonzero space {lean}`V`, an infinite-dimensional scalar Lebesgue space $`L^r(\mu)` has a
Fourier bound at $`(p, q)` if and only if $`p \le r \le q`. -/
theorem exists_fourierBound_Lp_iff [Nontrivial V] (hr : r ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    (hdim : ¬ FiniteDimensional ℂ (Lp ℂ r μ)) :
    (∃ A, FourierBound (Lp ℂ r μ) V p q A) ↔ p ≤ r ∧ r ≤ q := by
  refine ⟨fun ⟨A, h⟩ ↦ ?_, fun ⟨hpr, hrq⟩ ↦ ⟨1, fourierBound_Lp hpr hrq hpq⟩⟩
  have : Nontrivial (Lp ℂ r μ) := not_subsingleton_iff_nontrivial.1 fun _ ↦ hdim inferInstance
  have hp : p ≠ ∞ := ((h.le_two hpq).trans_lt ENNReal.ofNat_lt_top).ne
  exact ⟨not_lt.1 fun hrp ↦ not_fourierBound_Lp_of_lt hdim hp hrp h,
    not_lt.1 fun hqr ↦ not_fourierBound_Lp_of_gt hdim hp hr hqr h⟩

section Linfty

variable {A : ℝ≥0}

/-- *An infinite-dimensional $`L^\infty` has no Fourier bound for $`q < \infty`.* If the scalar
space $`L^\infty(\mu)` is infinite-dimensional, then for $`p, q < \infty`, a nonzero complex Banach
space {lean}`X` and a nonzero space {lean}`V`, the Bochner space $`L^\infty(\mu; X)` has no Fourier
bound at $`(p, q)`. -/
theorem not_fourierBound_Lp_top [Nontrivial V] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (h : ¬ FiniteDimensional ℂ (Lp ℂ ∞ μ)) : ¬ FourierBound (Lp X ∞ μ) V p q A := fun hA ↦
  let ⟨J⟩ := exists_linearIsometry_lp_top_Lp_top_of_not_finiteDimensional (ι := ℕ) (E := X) h
  not_fourierBound_lp_of_gt (ι := ℕ) hq.lt_top (hA.of_linearIsometry J hp)

/-- *An infinite-dimensional $`L^\infty` with σ-finite support has no Fourier bound for
$`q < \infty`.* If the scalar space {lean}`TauCeti.linftySigma ℂ ℂ μ` is infinite-dimensional, then
for $`p, q < \infty`, a nonzero complex Banach space {lean}`X` and a nonzero space {lean}`V`, the
space {lean}`TauCeti.linftySigma ℂ X μ` has no Fourier bound at $`(p, q)`. -/
theorem not_fourierBound_linftySigma [Nontrivial V] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (h : ¬ FiniteDimensional ℂ (linftySigma ℂ ℂ μ)) :
    ¬ FourierBound (linftySigma ℂ X μ) V p q A := fun hA ↦
  let ⟨J⟩ := exists_linearIsometry_lp_top_linftySigma_of_not_finiteDimensional (ι := ℕ) (E := X) h
  not_fourierBound_lp_of_gt (ι := ℕ) hq.lt_top (hA.of_linearIsometry J hp)

/-- *Fourier type of an infinite-dimensional $`L^\infty`.* For conjugate exponents $`p, q` and a
nonzero space {lean}`V`, an infinite-dimensional scalar space $`L^\infty(\mu)` has a Fourier bound
at $`(p, q)` if and only if $`q = \infty`, that is, $`p = 1`. -/
theorem exists_fourierBound_Lp_top_iff [Nontrivial V] (hpq : p⁻¹ + q⁻¹ = 1)
    (h : ¬ FiniteDimensional ℂ (Lp ℂ ∞ μ)) :
    (∃ A, FourierBound (Lp ℂ ∞ μ) V p q A) ↔ q = ∞ :=
  have : Nontrivial (Lp ℂ ∞ μ) := not_subsingleton_iff_nontrivial.1 fun _ ↦ h inferInstance
  exists_fourierBound_iff_eq_top_of_forall_not_fourierBound hpq fun _ hp hq ↦
    not_fourierBound_Lp_top hp hq h

/-- *Fourier type of an infinite-dimensional $`L^\infty` with σ-finite support.* For conjugate
exponents $`p, q` and a nonzero space {lean}`V`, if the scalar space
{lean}`TauCeti.linftySigma ℂ ℂ μ` is infinite-dimensional, it has a Fourier bound at $`(p, q)` if
and only if $`q = \infty`, that is, $`p = 1`. -/
theorem exists_fourierBound_linftySigma_iff [Nontrivial V] (hpq : p⁻¹ + q⁻¹ = 1)
    (h : ¬ FiniteDimensional ℂ (linftySigma ℂ ℂ μ)) :
    (∃ A, FourierBound (linftySigma ℂ ℂ μ) V p q A) ↔ q = ∞ :=
  have : Nontrivial (linftySigma ℂ ℂ μ) :=
    not_subsingleton_iff_nontrivial.1 fun _ ↦ h inferInstance
  exists_fourierBound_iff_eq_top_of_forall_not_fourierBound hpq fun _ hp hq ↦
    not_fourierBound_linftySigma hp hq h

end Linfty

end TauCeti
