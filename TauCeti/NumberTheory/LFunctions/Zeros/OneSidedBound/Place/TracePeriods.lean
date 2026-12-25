/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Hermitian

set_option doc.verso true

/-!
# Periods of cyclotomic frame forms

On rational vectors the frame forms in complex place coordinates are scaled relative traces. Suppose
$`I` times its conjugate contains the relative different. A frame form of scale $`b` with frame
vector in $`I^{-1}` then sends rational vectors whose selected coordinate is in $`I^{-1}`,
diagonally embedded and scaled by $`c`, into any module $`\Lambda` over the quadratic integers
containing $`b \cdot c`. The Weil ideal is the motivating case. Without any ideal membership
conditions, the form still sends all scaled rational vectors to torsion points modulo $`\Lambda`
when $`b \cdot c \in \Lambda`.

The period calculation is the trace step in
the source's lemma that a tight frame gives a resolution product, in
[New/Derivatives/Vacuum/TightFrames.lean][TightFrames] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at [72fead1][grhlean-72fead1].

[TightFrames]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/TightFrames.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open Algebra NumberField NumberField.IsCMField
open scoped BigOperators ComplexConjugate nonZeroDivisors

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- In complex place coordinates, the linear form associated to a frame vector {lean}`w` in
coordinate {lean}`i` is the row with coefficients $`b \cdot \operatorname{conj}(\tau(w))`. -/
def frameLinearForm {ι : Type*} (b : ℂ) (w : P.hostField s) (i : ι) :
    ((ZMod (P.q₁ s))ˣ × ι → ℂ) →L[ℂ] ℂ :=
  ∑ τ, (b * conj (P.hostEmbedding s τ w)) • ContinuousLinearMap.proj (R := ℂ) (τ, i)

/-- Evaluate the frame form by summing the contributions of the place coordinates. -/
@[simp] theorem frameLinearForm_apply {ι : Type*} (b : ℂ) (w : P.hostField s) (i : ι)
    (z : (ZMod (P.q₁ s))ˣ × ι → ℂ) :
    P.frameLinearForm s b w i z = ∑ τ, (b * conj (P.hostEmbedding s τ w)) * z (τ, i) := by
  simp [frameLinearForm]

/-- On the diagonal image of a rational vector scaled by {lean}`c`, the frame form is the relative
Hermitian trace in the selected coordinate, scaled by $`b \cdot c`. -/
theorem frameLinearForm_hostEmbedding {ι : Type*} (b c : ℂ) (w : P.hostField s) (i : ι)
    (x : ι → P.hostField s) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) =
      (b * c) * algebraMap P.baseField ℂ
        (trace P.baseField (P.hostField s) (x i * complexConj (P.hostField s) w)) := by
  rw [frameLinearForm_apply, ← sum_hostEmbedding_eq_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [map_mul]
  have hc : P.hostEmbedding s τ (complexConj (P.hostField s) w) =
      conj (P.hostEmbedding s τ w) :=
    complexEmbedding_complexConj (P.hostField s) (P.hostEmbedding s τ).toRingHom w
  rw [hc]
  ring

/-- A frame vector in the inverse fractional ideal of {lean}`I` takes the scaled period lattice
built from that ideal into {lean}`Λ` if {lean}`I` times its conjugate contains the relative
different. The scales of the form and the diagonal embedding combine to the one-variable period
$`b \cdot c \in \Lambda`. No tightness assumption is needed. -/
theorem frameLinearForm_hostEmbedding_mem {ι : Type*} {b c : ℂ} {Λ : Submodule (𝓞 P.baseField) ℂ}
    (hbc : b * c ∈ Λ) (I : Ideal (𝓞 (P.hostField s)))
    (hI : differentIdeal (𝓞 P.baseField) (𝓞 (P.hostField s)) ≤
      I * I.map (ringOfIntegersComplexConj (P.hostField s)).toRingHom)
    {w : P.hostField s} (hw : w ∈ (I : FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s))⁻¹)
    (i : ι) (x : ι → P.hostField s)
    (hx : x i ∈ (I : FractionalIdeal (𝓞 (P.hostField s))⁰ (P.hostField s))⁻¹) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) ∈ Λ := by
  obtain ⟨r, hr⟩ := I.trace_mul_complexConj_mem_of_differentIdeal_le hI hx hw
  rw [frameLinearForm_hostEmbedding, ← hr, mul_comm (b * c)]
  simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField ℂ]
    using Λ.smul_mem r hbc

/-- Even away from the period lattice, the frame form sends rational translates to torsion points of
the one-variable lattice. This uses only that the combined scale $`b \cdot c` is a period. -/
theorem frameLinearForm_hostEmbedding_mem_torsionPoints {ι : Type*} {b c : ℂ}
    {Λ : Submodule (𝓞 P.baseField) ℂ} (hbc : b * c ∈ Λ) (w : P.hostField s) (i : ι)
    (x : ι → P.hostField s) :
    P.frameLinearForm s b w i (fun τ ↦ c * P.hostEmbedding s τ.1 (x τ.2)) ∈
      (Λ.restrictScalars ℤ).torsionPoints := by
  let t := trace P.baseField (P.hostField s) (x i * complexConj (P.hostField s) w)
  obtain ⟨n, hn, hnint⟩ := exists_integral_multiples ℤ ℚ ({t} : Finset P.baseField)
  let r : 𝓞 P.baseField := ⟨n • t, hnint t (Finset.mem_singleton_self t)⟩
  refine Submodule.mem_torsionPoints_iff.mpr ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, ?_⟩
  have hmem : n • ((b * c) * algebraMap P.baseField ℂ t) ∈ Λ := by
    convert Λ.smul_mem r hbc using 1
    rw [Algebra.smul_def (R := 𝓞 P.baseField),
      IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField ℂ]
    simp [r, zsmul_eq_mul, mul_left_comm, mul_comm, mul_assoc]
  rw [frameLinearForm_hostEmbedding, Submodule.restrictScalars_mem]
  -- In the quotient, multiplication by `n` and `n.natAbs` have the same kernel.
  simpa only [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, natAbs_nsmul_eq_zero,
    t] using hmem

end TauCeti.OneSidedBound.Parameters
