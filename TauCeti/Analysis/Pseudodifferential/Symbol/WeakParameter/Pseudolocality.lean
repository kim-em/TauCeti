/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Pseudolocality
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform pseudolocality in the weakly parametric calculus

For compactly supported Schwartz cutoffs $`\psi` and $`\chi` with disjoint supports and a weakly
parameter-dependent symbol $`a`, the operators $`\psi \operatorname{Op}(a(r)) \chi` map $`H^s` into
$`H^t` for all real $`s` and $`t`, with norms bounded uniformly in $`r \in R`. The output of a local
parametrix $`\psi_1 \operatorname{Op}(B_n(r)) \varphi` of $`1 - r A`
({module -checked}`TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix`) is
not confined near the support of $`\varphi`, and this makes its part away from that support harmless
uniformly in the spectral parameter.

## Main results

* {forward}`TauCeti.WeakParameterSymbol.exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le`:
  between cutoffs with disjoint supports, weakly parametric operators map every $`H^s` into every
  $`H^t`, uniformly in the parameter.

## Proof outline

This is uniform pseudolocality
({name}`TauCeti.Symbol.exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le`) applied to the
symbols $`a(r)`, whose seminorms are bounded uniformly in $`r`
({name}`TauCeti.WeakParameterSymbol.bddAbove_seminorm_toSymbol`).

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff SchwartzMap BesselPotentialSpace

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : Opens ℂ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {d m : ℝ}

/-- *Weakly parametric operators between separated cutoffs are uniformly smoothing.* Let {lean}`a`
be a weakly parameter-dependent symbol, for instance the truncated parametrix $`\psi_1 B_n` of
$`1 - r p`, and let {lean}`ψ` and {lean}`χ` be compactly supported Schwartz functions with disjoint
supports. For all real {lean}`s` and {lean}`t` the operators
$`v \mapsto \psi \operatorname{Op}(a(r)) (\chi v)` map $`H^s` into $`H^t`, with operator norms
bounded uniformly in $`r \in R`. This controls the part of a local parametrix
$`\psi_1 \operatorname{Op}(B_n(r)) \varphi` read away from the support of $`\varphi`, uniformly in
the spectral parameter. -/
theorem exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le
    (a : WeakParameterSymbol n R V W d m) {ψ χ : 𝓢(CoordinateSpace n, ℂ)}
    (hψ : HasCompactSupport ψ) (hχ : HasCompactSupport χ)
    (hψχ : Disjoint (tsupport ψ) (tsupport χ)) (s t : ℝ) :
    ∃ C, ∀ r : R, ∃ T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{t}(CoordinateSpace n, W),
      ‖T‖ ≤ C ∧ ∀ v, (T v).toDistr =
        ((Symbol.smulLeft (ψ.smooth ⊤) (a.toSymbol r.property)).quantizeSobolev
          (Symbol.hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ _) s
            (BesselPotentialSpace.smulLeftCLM s χ v)).toDistr :=
  Symbol.exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le
    (fun K α β ↦ a.bddAbove_seminorm_toSymbol K α β) hψ hχ hψχ s t

end WeakParameterSymbol

end TauCeti
