/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# $`W^{k,p}` on the whole space through tempered derivatives

Let $`E` be a finite-dimensional real inner product space, $`X` a complex Banach space and
$`1 \le p \le \infty`. An $`L^p` function $`f : E \to X` lies in the weak-derivative Sobolev space
$`W^{k,p}(E; X)` ({name}`TauCeti.MemWkp` on the whole space) exactly when each of its iterated
tempered derivatives $`\partial^{v} f` of order at most $`k` lies in $`H^{0,p}(E, X) = L^p(E; X)`
({forward}`TauCeti.memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp`). This is the form in
which the weak-derivative spaces are compared with Mathlib's Bessel-potential spaces
$`H^{s,p}(E, X)`: iterated weak derivatives on the whole space are the iterated tempered derivatives
({name}`TauCeti.hasWeakIteratedLineDerivOn_iff_iteratedLineDerivOp_toTemperedDistribution_eq`).
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution TopologicalSpace LineDeriv
open scoped ENNReal SchwartzMap

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Membership in $`W^{k,p}` through tempered derivatives.* An $`L^p` function on the whole space
lies in $`W^{k,p}(E; X)` exactly when each of its iterated tempered derivatives $`\partial^{v} f` of
order at most {lean}`k` is an $`L^p` function, that is, lies in $`H^{0,p}(E, X)`. This holds for
every complex Banach space {lean}`X` and every $`1 \le p \le \infty`. -/
theorem memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp {k : ℕ}
    {f : Lp X p (volume : Measure E)} :
    MemWkp k p ⊤ f ↔ ∀ n ≤ k, ∀ v : Fin n → E, MemSobolev 0 p (∂^{v} (f : 𝓢'(E, X))) := by
  refine ⟨fun hf n hn v ↦ ?_, fun h ↦ memWkp_iff.2 ⟨?_, fun n hn v ↦ ?_⟩⟩
  · obtain ⟨u', hu', hd⟩ := hf.exists_hasWeakIteratedLineDerivOn hn v
    rw [Measure.restrict_coe_opens_top] at hu'
    have hd' : HasWeakIteratedLineDerivOn volume ⊤ f (hu'.toLp u') v :=
      hd.congr_ae_deriv (by rw [Measure.restrict_coe_opens_top]; exact hu'.coeFn_toLp.symm)
    exact memSobolev_zero_iff.2 ⟨_, hd'.iteratedLineDerivOp_toTemperedDistribution_eq⟩
  · rw [Measure.restrict_coe_opens_top]
    exact Lp.memLp f
  · obtain ⟨g, hg⟩ := memSobolev_zero_iff.1 (h n hn v)
    refine ⟨g, by rw [Measure.restrict_coe_opens_top]; exact Lp.memLp g, ?_⟩
    exact hasWeakIteratedLineDerivOn_of_iteratedLineDerivOp_toTemperedDistribution_eq hg

end TauCeti
