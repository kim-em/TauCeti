/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz
import TauCeti.Analysis.Distribution.ChangeOfVariables.Localized
import scripts.DocRoles

set_option doc.verso true

/-!
# Localized changes of variables in Besov spaces

Let $`e` be a smooth open partial homeomorphism of a finite-dimensional real inner product space
$`E` with smooth inverse, such as a transition map between two charts of a manifold, and let
$`\theta` be a smooth function with compact support in the source of $`e`. This file shows that the
operator $`u \mapsto \theta \cdot (u \circ e)`, extended by $`0` off the source, is bounded on
Schwartz functions in the $`B^s_{p,q}` norm, for every real $`s` and all $`1 \le p, q \le \infty`
({forward}`TauCeti.BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp`). This includes the
Hölder–Zygmund norms $`\mathcal{C}^s = B^s_{\infty,\infty}` and negative orders. These are the
estimates comparing the readings of a function on a manifold in two overlapping charts, through
which Besov estimates proved in charts are patched together on a manifold.

## The argument

The pullback along a bijection $`\Phi` of $`E` with bounded derivatives is bounded on $`B^s_{p,q}`
({name}`TauCeti.BesovSpace.compCLM`), and so is multiplication by a Schwartz function
({name}`TauCeti.BesovSpace.smulLeftCLM`). A partition of unity writes $`\theta \cdot (u \circ e)` as
a finite sum $`\sum_i \chi_i \cdot (u \circ \Phi_i)` of such pullbacks multiplied by Schwartz
functions ({name}`TauCeti.exists_sum_smul_comp_eq_smul_comp`), so
$`u \mapsto \theta \cdot (u \circ e)` is bounded in every norm in which these pullbacks and
multiplications are bounded ({name}`TauCeti.exists_norm_le_of_eq_smul_comp`), as for $`H^s`
({name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.LocalizedChangeOfVariables")}`TauCeti.BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp`).

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.10.2 (diffeomorphisms and
  localization in Besov spaces).
-/

public section

noncomputable section

namespace TauCeti.BesovSpace

open scoped ENNReal SchwartzMap ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- *Localized changes of variables are bounded on $`B^s_{p,q}`.* Let {lean}`e` be a smooth open
partial homeomorphism of {lean}`E` with smooth inverse and {lean}`θ` a smooth function with compact
support in the source of {lean}`e`. Then $`u \mapsto \theta \cdot (u \circ e)`, extended by $`0` off
the source, is bounded on Schwartz functions in the $`B^s_{p,q}` norm, for every real {lean}`s` and
all $`1 \le p, q \le \infty`: there is a constant $`C` with
$`\|v\|_{B^s_{p,q}} \le C \|u\|_{B^s_{p,q}}` whenever $`v = \theta \cdot (u \circ e)`. -/
theorem exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp {e : OpenPartialHomeomorph E E}
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target) {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθe : tsupport θ ⊆ e.source)
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ C, ∀ u v : 𝓢(E, F), (∀ x, v x = θ x • u (e x)) →
      ‖SchwartzMap.toBesovSpaceCLM F φ s p q v‖ ≤
        C * ‖SchwartzMap.toBesovSpaceCLM F φ s p q u‖ := by
  refine TauCeti.exists_norm_le_of_eq_smul_comp (SchwartzMap.toBesovSpaceCLM F φ s p q)
    (fun Φ hΦ hΨ hΦb hΨb ↦ ?_) (fun χ ↦ ?_) he he' hθ hθc hθe
  · let T := compCLM F φ s p q Φ hΦ hΨ (fun k hk _ ↦ hΦb k hk) (fun k hk _ ↦ hΨb k hk)
    exact ⟨‖T‖, fun u ↦ by simpa [T] using T.le_opNorm (SchwartzMap.toBesovSpaceCLM F φ s p q u)⟩
  · let T := smulLeftCLM F φ s p q (χ : E → ℂ) fun k _ ↦ ⟨_, χ.norm_iteratedFDeriv_le_seminorm ℝ k⟩
    exact ⟨‖T‖, fun u ↦ by simpa [T] using T.le_opNorm (SchwartzMap.toBesovSpaceCLM F φ s p q u)⟩

end TauCeti.BesovSpace
