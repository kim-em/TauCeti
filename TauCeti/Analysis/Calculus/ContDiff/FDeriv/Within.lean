/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of within-derivative lifts

If $`f : E \to F` is $`C^n` on a set $`s` with unique derivatives and $`m + 1 \le n`, then its
within-derivative lift
$`q \mapsto \bigl(f(q_1), \operatorname{fderivWithin}_{\Bbbk}(f, s, q_1) \circ q_2\bigr)` is $`C^m`
on {forward_lean}`s ×ˢ Set.univ` ({forward}`ContDiffOn.prodMk_fderivWithin_comp`). This is the
variational lift used to propagate higher regularity along first-order equations and flows.
-/

public section

open scoped ContDiff

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Smoothness of the first-order within-derivative lift.* If $`f : E \to F` is $`C^n` on a set
{lean}`s` with unique derivatives and $`m + 1 \le n`, then the lifted map
$`q \mapsto \bigl(f(q_1), \operatorname{fderivWithin}_{\Bbbk}(f, s, q_1) \circ q_2\bigr)` on
{lean}`E × (G →L[𝕜] E)` is $`C^m` on {lean}`s ×ˢ Set.univ`. -/
theorem ContDiffOn.prodMk_fderivWithin_comp {m n : ℕ∞ω} {s : Set E} {f : E → F}
    (hf : ContDiffOn 𝕜 n f s) (hs : UniqueDiffOn 𝕜 s) (hmn : m + 1 ≤ n) :
    ContDiffOn 𝕜 m (fun q : E × (G →L[𝕜] E) ↦ (f q.1, (fderivWithin 𝕜 f s q.1).comp q.2))
      (s ×ˢ Set.univ) :=
  ((hf.of_le (le_trans le_self_add hmn)).comp contDiffOn_fst Set.mapsTo_fst_prod).prodMk
    (((hf.fderivWithin hs hmn).comp contDiffOn_fst Set.mapsTo_fst_prod).clm_comp contDiffOn_snd)
