/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormal families of functions in $`L^2`

A family $`\varphi : \iota \to E \to \mathbb{k}` of real or complex functions is orthonormal on a
set $`I` of indices with respect to a measure $`\mu` ({forward}`TauCeti.IsOrthonormalOn` of φ, I and
μ) when the functions $`\varphi k`, $`k \in I`, are measurable and orthonormal in $`L^2(\mu)`.
Nothing is asked of $`\varphi k` for $`k \notin I`. The predicate speaks about functions rather than
classes in {name (full := MeasureTheory.Lp)}`Lp`, so it can be used for kernels that are evaluated
at points.

## Main definitions

* {forward}`TauCeti.IsOrthonormalOn` of φ, I and μ: the $`\varphi k`, $`k \in I`, are measurable and
  orthonormal in $`L^2(\mu)`.

## Main results

* {forward}`TauCeti.isOrthonormalOn_iff`: the defining properties.
* {forward}`TauCeti.IsOrthonormalOn.mono`: orthonormality passes to smaller index sets.
* {forward}`TauCeti.IsOrthonormalOn.integral_mul_star_self`:
  $`\int \varphi(k) \cdot \operatorname{star}(\varphi(k)) = 1` for $`k \in I`.
-/

public section

open MeasureTheory ComplexConjugate

namespace TauCeti

variable {ι E 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] [MeasurableSpace E]

/-- The functions $`\varphi k`, $`k \in I`, are measurable and orthonormal in $`L^2(\mu)`; nothing
is asked of $`\varphi k` for $`k \notin I`. -/
def IsOrthonormalOn (φ : ι → E → 𝕜) (I : Set ι) (μ : Measure E) : Prop :=
  (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
    ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0

/-- The defining properties of an orthonormal family. -/
theorem isOrthonormalOn_iff {φ : ι → E → 𝕜} {I : Set ι} {μ : Measure E} :
    IsOrthonormalOn φ I μ ↔ (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0 :=
  Iff.rfl

/-- An orthonormal family stays orthonormal on a smaller index set. -/
theorem IsOrthonormalOn.mono {φ : ι → E → 𝕜} {I J : Set ι} {μ : Measure E}
    (h : IsOrthonormalOn φ I μ) (hJI : J ⊆ I) : IsOrthonormalOn φ J μ :=
  ⟨fun k hk ↦ h.1 k (hJI hk), fun k hk ↦ h.2.1 k (hJI hk),
    fun i hi j hj ↦ h.2.2 i (hJI hi) j (hJI hj)⟩

/-- The functions of an orthonormal family have unit norm, in the form
$`\int \varphi(k) \cdot \operatorname{star}(\varphi(k)) = 1`. -/
theorem IsOrthonormalOn.integral_mul_star_self {φ : ι → E → 𝕜} {I : Set ι} {μ : Measure E}
    (h : IsOrthonormalOn φ I μ) {k : ι} (hk : k ∈ I) : ∫ x, φ k x * star (φ k x) ∂μ = 1 := by
  simpa [mul_comm] using h.2.2 k hk k hk

end TauCeti
