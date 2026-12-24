/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.MultiIndex
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed Sobolev norms on partially periodic domains

A family of weak partial derivatives ({name}`TauCeti.IsWeakDerivFamily`) is taken on the whole
Euclidean covering space. Integrating the squared derivatives over a measurable fundamental
domain gives the mixed Sobolev norm of a periodic function. The derivative condition across the
boundary of that domain is part of the definition.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ}

/-- The sum of squared $`L^2` norms of the derivatives over the chosen set. -/
noncomputable def derivativeFamilyNormSq (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (k + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple n m,
    ∫⁻ x in F, ‖g α x‖ₑ ^ 2

/-- Unfolds {name}`derivativeFamilyNormSq` into its sum of integrals. -/
theorem derivativeFamilyNormSq_def (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) :
    derivativeFamilyNormSq F k g = ∑ m ∈ Finset.range (k + 1),
      ∑ α ∈ Finset.Nat.antidiagonalTuple n m, ∫⁻ x in F, ‖g α x‖ₑ ^ 2 :=
  (rfl)

/-- The squared mixed Sobolev norm over {lean}`F`. It is infinite if there is no family of weak
derivatives through order {lean}`k` on the whole cover. -/
noncomputable def sobolevNormSq (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨅ (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) (_ : IsWeakDerivFamily k u g),
    derivativeFamilyNormSq F k g

/-- Each weak derivative family computes the same mixed Sobolev norm. -/
theorem _root_.TauCeti.IsWeakDerivFamily.sobolevNormSq_eq {F : Set (EuclideanSpace ℝ (Fin n))}
    {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g) :
    sobolevNormSq F k u = derivativeFamilyNormSq F k g := by
  apply le_antisymm
  · exact (iInf_le _ g).trans (iInf_le _ hg)
  · refine le_iInf fun h ↦ le_iInf fun hh ↦ ?_
    simp only [derivativeFamilyNormSq]
    refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun α hα ↦ ?_
    apply le_of_eq
    apply lintegral_congr_ae
    have hm' : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hweight := Finset.Nat.mem_antidiagonalTuple.mp hα
    filter_upwards [ae_restrict_of_ae (hg.ae_eq hh α (hweight.le.trans hm'))] with x hx
    rw [hx]

/-- Without a weak derivative family through order {lean}`k`, the mixed Sobolev norm is infinite. -/
theorem sobolevNormSq_eq_top_of_not_exists {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : ¬∃ g, IsWeakDerivFamily k u g) :
    sobolevNormSq F k u = ⊤ :=
  top_unique <| le_iInf fun g ↦ le_iInf fun hg ↦ (h ⟨g, hg⟩).elim

/-- At order zero the mixed norm is just the squared $`L^2` norm on the designated set. -/
@[simp]
theorem sobolevNormSq_zero (F : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    sobolevNormSq F 0 u = ∫⁻ x in F, ‖u x‖ₑ ^ 2 := by
  have hu : IsWeakDerivFamily 0 u (fun _ ↦ u) :=
    .intro rfl fun _ _ h ↦ (Nat.not_lt_zero _ h).elim
  rw [hu.sobolevNormSq_eq]
  simp [derivativeFamilyNormSq, Finset.Nat.antidiagonalTuple_zero_right]

/-- Finite mixed Sobolev norm is equivalent to a global weak derivative family of finite norm. -/
theorem sobolevNormSq_lt_top_iff {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    sobolevNormSq F k u < ⊤ ↔
      ∃ g, IsWeakDerivFamily k u g ∧ derivativeFamilyNormSq F k g < ⊤ := by
  constructor
  · intro hn
    by_cases h : ∃ g, IsWeakDerivFamily k u g
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, hg, hg.sobolevNormSq_eq ▸ hn⟩
    · exact (not_lt_of_ge (sobolevNormSq_eq_top_of_not_exists h).ge hn).elim
  · rintro ⟨g, hg, hn⟩
    rwa [hg.sobolevNormSq_eq]

/-- Multiplying a function by a constant {lean}`a` multiplies its squared mixed Sobolev norm by
{lean}`‖a‖ₑ ^ 2`. -/
theorem sobolevNormSq_const_mul (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) :
    sobolevNormSq F k (fun x ↦ a * u x) = ‖a‖ₑ ^ 2 * sobolevNormSq F k u := by
  by_cases hu : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := hu
    rw [(hg.const_mul a).sobolevNormSq_eq, hg.sobolevNormSq_eq]
    simp only [derivativeFamilyNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_congr fun x ↦ by rw [eNorm_mul, mul_pow]
  · rw [sobolevNormSq_eq_top_of_not_exists hu]
    rcases eq_or_ne a 0 with rfl | ha
    · have h0 : (fun x ↦ (0 : ℝ) * u x) = 0 := funext fun x ↦ zero_mul (u x)
      rw [h0, isWeakDerivFamily_zero.sobolevNormSq_eq]
      simp [derivativeFamilyNormSq]
    · have hnone : ¬∃ g, IsWeakDerivFamily k (fun x ↦ a * u x) g := by
        rintro ⟨g, hg⟩
        have h := hg.const_mul a⁻¹
        simp only [inv_mul_cancel_left₀ ha] at h
        exact hu ⟨_, h⟩
      rw [sobolevNormSq_eq_top_of_not_exists hnone, ENNReal.mul_top (by simpa using ha)]

/-- The squared mixed Sobolev norm for a finite-dimensional real vector field. -/
noncomputable def sobolevNormSqVec {N : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) : ℝ≥0∞ :=
  ∑ j, sobolevNormSq F k (fun x ↦ u x j)

/-- Unfolds {name}`sobolevNormSqVec` into the sum of the coordinate squared mixed norms. -/
theorem sobolevNormSqVec_def {N : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) :
    sobolevNormSqVec F k u = ∑ j, sobolevNormSq F k (fun x ↦ u x j) :=
  (rfl)

/-- At order zero the vector mixed norm is the sum of the coordinate squared $`L^2` norms. -/
@[simp]
theorem sobolevNormSqVec_zero {N : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) :
    sobolevNormSqVec F 0 u = ∑ j, ∫⁻ x in F, ‖u x j‖ₑ ^ 2 := by
  simp [sobolevNormSqVec]

/-- A vector field has finite mixed Sobolev norm exactly when every coordinate does. -/
theorem sobolevNormSqVec_lt_top_iff {N : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} :
    sobolevNormSqVec F k u < ⊤ ↔ ∀ j, sobolevNormSq F k (fun x ↦ u x j) < ⊤ := by
  simp [sobolevNormSqVec, ENNReal.sum_lt_top]

section Membership

variable {V : Type*} [NormedAddCommGroup V] {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {ν : (EuclideanSpace ℝ (Fin n) → V) → ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → V}

variable (Λ ν u) in
/-- The field {lean}`u` is {lean}`Λ`-periodic, locally square integrable on the covering space, and
has finite value under the functional {lean}`ν`. The intended use takes
{forward_lean}`ν = sobolevNormSq F k` (or {forward_lean}`sobolevNormSqVec F k`) for a fundamental
domain $`F` of {lean}`Λ`, which expresses membership in the mixed Sobolev space of order $`k`;
nothing in this definition ties {lean}`ν` to {lean}`Λ`. -/
def MemSobolev : Prop :=
  (∀ a ∈ Λ, Function.Periodic u a) ∧
    MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ν u < ⊤

/-- Unfolds {name}`MemSobolev` into its three conditions. -/
theorem memSobolev_iff :
    MemSobolev Λ ν u ↔ (∀ a ∈ Λ, Function.Periodic u a) ∧
      MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ν u < ⊤ :=
  Iff.rfl

/-- Build mixed Sobolev membership from periodicity, local square integrability and finiteness
of {lean}`ν`. -/
theorem MemSobolev.intro (hp : ∀ a ∈ Λ, Function.Periodic u a)
    (hl : MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n)))) (hν : ν u < ⊤) :
    MemSobolev Λ ν u :=
  ⟨hp, hl, hν⟩

/-- A mixed Sobolev field is periodic under every element of {lean}`Λ`. -/
theorem MemSobolev.periodic (h : MemSobolev Λ ν u) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Λ) :
    Function.Periodic u a :=
  h.1 a ha

/-- A mixed Sobolev field is locally square integrable on the covering space. -/
theorem MemSobolev.memLpLoc (h : MemSobolev Λ ν u) :
    MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  h.2.1

/-- A mixed Sobolev field has finite value under {lean}`ν`. -/
theorem MemSobolev.lt_top (h : MemSobolev Λ ν u) : ν u < ⊤ :=
  h.2.2

/-- Mixed Sobolev membership implies almost-everywhere strong measurability on the cover,
also at order zero. -/
theorem MemSobolev.aestronglyMeasurable (h : MemSobolev Λ ν u) : AEStronglyMeasurable u volume := by
  simpa only [Measure.restrict_univ] using
    h.memLpLoc.aestronglyMeasurable_restrict isOpen_univ.isLocallyClosed

end Membership

section Continuity

variable {V : Type*} [NormedAddCommGroup V] {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {ν : (EuclideanSpace ℝ (Fin n) → V) → ℝ≥0∞} {I : Set ℝ} {base : V}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → V}

variable (Λ ν I base U) in
/-- Continuity in time of the field {lean}`U` on {lean}`I` with values in the mixed Sobolev space,
relative to the constant state {lean}`base`: for every $`t \in I` the field $`U(t) - \mathrm{base}`
satisfies {lean}`MemSobolev Λ ν`, and $`\nu(U(t') - U(t))` tends to $`0` as $`t'` tends to $`t`
within {lean}`I`. The intended {lean}`ν` is a squared mixed Sobolev norm such as
{forward_lean}`sobolevNormSq F k` for a fundamental domain $`F` of {lean}`Λ`. -/
def IsContinuousIn : Prop :=
  (∀ t ∈ I, MemSobolev Λ ν (fun x ↦ U (t, x) - base)) ∧
    ∀ t ∈ I, Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0)

/-- Unfolds {name}`IsContinuousIn` into its two conditions. -/
theorem isContinuousIn_iff :
    IsContinuousIn Λ ν I base U ↔ (∀ t ∈ I, MemSobolev Λ ν (fun x ↦ U (t, x) - base)) ∧
      ∀ t ∈ I, Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0) :=
  Iff.rfl

/-- Build time continuity from Sobolev membership relative to {lean}`base` and convergence of
differences. -/
theorem IsContinuousIn.intro (hmem : ∀ t ∈ I, MemSobolev Λ ν (fun x ↦ U (t, x) - base))
    (hlim : ∀ t ∈ I, Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0)) :
    IsContinuousIn Λ ν I base U :=
  ⟨hmem, hlim⟩

/-- On {lean}`I`, a continuous field differs from the base state by a mixed Sobolev field. -/
theorem IsContinuousIn.memSobolev (h : IsContinuousIn Λ ν I base U) {t : ℝ} (ht : t ∈ I) :
    MemSobolev Λ ν (fun x ↦ U (t, x) - base) :=
  h.1 t ht

/-- On {lean}`I`, a continuous field has finite {lean}`ν`-distance from the base state. -/
theorem IsContinuousIn.lt_top (h : IsContinuousIn Λ ν I base U) {t : ℝ} (ht : t ∈ I) :
    ν (fun x ↦ U (t, x) - base) < ⊤ :=
  (h.memSobolev ht).lt_top

/-- On {lean}`I`, the {lean}`ν`-distance between nearby times tends to $`0`. -/
theorem IsContinuousIn.tendsto (h : IsContinuousIn Λ ν I base U) {t : ℝ} (ht : t ∈ I) :
    Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0) :=
  h.2 t ht

end Continuity

end TauCeti.PartiallyPeriodicSobolev
