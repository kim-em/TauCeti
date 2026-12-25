/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex

import TauCeti.NumberTheory.Padics.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal ideal of the integers of $`\mathbb{C}_p`

The maximal ideal of $`{\mathcal{O}_{\mathbb{C}}}_p` is not finitely generated. This is the case
$`K = \mathbb{C}_p` of {name}`TauCeti.not_fg_maximalIdeal_integer`, since $`\mathbb{C}_p` is densely
normed. That theorem concerns the closed unit ball of the norm, while
$`{\mathcal{O}_{\mathbb{C}}}_p` is cut out by the valuation of $`\mathbb{C}_p`; the two are the same
subring. Thus the valuation ring of $`\mathbb{C}_p` satisfies the non-finite-generation condition
used in almost mathematics.

We also characterize membership in the maximal ideal by $`\|a\| < 1` in $`\mathbb{C}_p`
({forward}`TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one`), and record that $`p` is a
non-unit as a {name}`Fact` instance, so that the ring structure of the tilt [PreTilt][PreTilt] of
$`{\mathcal{O}_{\mathbb{C}}}_p` at $`p` is available.

## References

* P. Scholze, _Perfectoid spaces_, §4, Lemma 4.2 and its proof.

[PreTilt]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Perfection.html#PreTilt
-/

public section

namespace TauCeti.PadicComplexInt

open IsLocalRing
open scoped NNReal

variable (p : ℕ) [Fact p.Prime]

/-- The prime {lean}`p` lies in the maximal ideal of the ring of integers of $`\mathbb{C}_p`. -/
theorem natCast_mem_maximalIdeal : (p : 𝓞_ℂ_[p]) ∈ maximalIdeal 𝓞_ℂ_[p] := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpv : Valued.v ((p : 𝓞_ℂ_[p]) : ℂ_[p]) < 1 := by
    rw [SubringClass.coe_natCast, PadicComplex.valuation_p]
    exact (div_lt_one (zero_lt_one.trans hp)).mpr hp
  exact (Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v)).mpr hpv

/-- The maximal ideal of the ring of integers of $`\mathbb{C}_p` is not finitely generated. -/
theorem not_fg_maximalIdeal : ¬ (maximalIdeal 𝓞_ℂ_[p]).FG := by
  intro hfg
  refine TauCeti.not_fg_maximalIdeal_integer (K := ℂ_[p]) ?_
  -- `𝓞_ℂ_[p]` is the closed unit ball of the norm, so it is the subring `Valued.integer ℂ_[p]`.
  have h : 𝓞_ℂ_[p].toSubring = _ := Subring.ext fun x ↦
    PadicComplexInt.mem_iff_norm_le_one.trans Valued.integer.mem_iff.symm
  let e : 𝓞_ℂ_[p] ≃+* _ := RingEquiv.subringCongr h
  exact map_ringEquiv_maximalIdeal e ▸ hfg.map e.toRingHom


/-- An element of $`{\mathcal{O}_{\mathbb{C}}}_p` lies in the maximal ideal iff its norm in
$`\mathbb{C}_p` is strictly less than $`1`. -/
theorem mem_maximalIdeal_iff_norm_lt_one {p : ℕ} [Fact p.Prime] {a : 𝓞_ℂ_[p]} :
    a ∈ maximalIdeal 𝓞_ℂ_[p] ↔ ‖(a : ℂ_[p])‖ < 1 :=
  (Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v)).trans <| by
    rw [← NNReal.coe_lt_coe, PadicComplex.valuation_coe, NNReal.coe_one]

/-- The prime {lean}`p` is not a unit in the ring of integers $`{\mathcal{O}_{\mathbb{C}}}_p`. -/
instance : Fact ¬IsUnit (p : 𝓞_ℂ_[p]) :=
  ⟨(IsLocalRing.mem_maximalIdeal _).mp (natCast_mem_maximalIdeal p)⟩

end TauCeti.PadicComplexInt
