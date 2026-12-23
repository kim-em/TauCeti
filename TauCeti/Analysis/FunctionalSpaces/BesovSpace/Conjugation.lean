/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LowPass
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation on the Besov spaces

A continuous conjugate-linear map $`L`, continuous and $`\mathbb{C}`-conjugate-linear from $`F` to
$`G`, for instance complex conjugation on $`\mathbb{C}`, acts on $`F`-valued tempered distributions
by $`(L(u))(\psi) = L(u(\operatorname{conj}(\psi)))` ({name}`TemperedDistribution.conjPostcompCLM`).
The $`j`-th Littlewood–Paley block $`\Delta_j` is the Fourier multiplier by the $`j`-th piece
$`\psi_j` of the inhomogeneous Littlewood–Paley partition, a real and even function, so it commutes
with this action ({forward}`TemperedDistribution.littlewoodPaleyBlock_conjPostcompCLM`). On $`L^p`
functions the action is $`f \mapsto L \circ f`, of norm at most $`\|L\|`. Hence $`L` maps the Besov
space $`B^s_{p,q}(E, F)` into $`B^s_{p,q}(E, G)`
({forward}`TemperedDistribution.MemBesov.conjPostcompCLM`): the blocks of $`L(u)` are the $`L^p`
functions $`L \circ \Delta_j u`.

In particular the complex conjugate and the real part of a scalar tempered distribution in
$`B^s_{p,q}` are again in $`B^s_{p,q}`. This is the input for describing the Besov spaces of
sections of real vector bundles, whose chart components are real parts of complex tempered
distributions.

If $`L` fixes $`u`, it fixes the values of every low-frequency cut-off
$`S_m u = \sum_{k < m} \Delta_k u` almost everywhere
({forward}`TauCeti.BesovSpace.ae_apply_lowPass_eq`): the cut-offs of a real distribution are real
functions.

## Main declarations

* {forward}`TemperedDistribution.littlewoodPaleyBlock_conjPostcompCLM`:
  $`\Delta_j(L(u)) = L(\Delta_j(u))`.
* {forward}`TemperedDistribution.MemBesov.conjPostcompCLM`: conjugate-linear maps preserve
  $`B^s_{p,q}`.
* {forward}`TauCeti.BesovSpace.ae_apply_lowPass_eq`: $`L` fixes the cut-offs of a distribution it
  fixes.

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, Section 2.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

namespace TemperedDistribution

/-- *The Littlewood–Paley blocks commute with conjugate-linear maps.* The symbol $`\psi_j` of the
block $`\Delta_j` is real and even, so $`\Delta_j(L(u)) = L(\Delta_j(u))`. -/
@[simp]
theorem littlewoodPaleyBlock_conjPostcompCLM (φ : ContDiffBump (0 : E)) (j : ℕ)
    (L : F →L⋆[ℂ] G) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock G φ j (conjPostcompCLM L u) =
      conjPostcompCLM L (littlewoodPaleyBlock F φ j u) := by
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_conjPostcompCLM L
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)]
  simp [φ.inhomogeneousLittlewoodPaley_neg]

variable [CompleteSpace F] [CompleteSpace G]

/-- *Conjugate-linear maps preserve the Besov spaces.* If $`u \in B^s_{p,q}(E, F)` and
{lean}`L : F →L⋆[ℂ] G` is a continuous conjugate-linear map, then $`L u \in B^s_{p,q}(E, G)`: its
blocks are the $`L^p` functions $`L \circ \Delta_j u`. -/
theorem MemBesov.conjPostcompCLM {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (L : F →L⋆[ℂ] G) :
    (conjPostcompCLM L u).MemBesov φ s p q := by
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  refine memBesov_iff.2 ⟨fun j ↦ L.compLp (f j), fun j ↦ ?_,
    (hmem.const_mul ‖L‖).mono fun j ↦ ?_⟩
  · rw [littlewoodPaleyBlock_conjPostcompCLM, hf j, conjPostcompCLM_toTemperedDistribution_eq]
  · rw [Real.norm_of_nonneg (by positivity), mul_left_comm]
    gcongr
    exact L.norm_compLp_le (f j)

end TemperedDistribution

namespace TauCeti.BesovSpace

open TemperedDistribution

variable [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *A conjugate-linear map fixing {lean}`u` fixes its low-frequency cut-offs.* If
{lean}`L : F →L⋆[ℂ] F` fixes the tempered distribution of $`u \in B^s_{p,q}`, then
$`L(S_m(u)(x)) = S_m(u)(x)` for almost every $`x`. For complex conjugation this says that the
cut-offs of a real distribution are real. -/
theorem ae_apply_lowPass_eq {L : F →L⋆[ℂ] F} {u : BesovSpace F φ s p q}
    (hu : conjPostcompCLM L u.toDistr = u.toDistr) (m : ℕ) :
    ∀ᵐ x, L (u.lowPass m x) = u.lowPass m x := by
  refine (conjPostcompCLM_toTemperedDistribution_eq_self_iff L _).1 ?_
  simp only [coe_lowPass, littlewoodPaleyLowPass_apply, map_sum,
    ← littlewoodPaleyBlock_conjPostcompCLM, hu]

end TauCeti.BesovSpace
