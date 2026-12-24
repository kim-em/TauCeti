/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Prod
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import scripts.DocRoles

set_option doc.verso true

/-!
# Reflexivity of $`W^{k,p}(\Omega)`

For $`1 < p < \infty`, every order $`k` and every open set $`\Omega` of a finite-dimensional real
inner product space, the Sobolev space $`W^{k,p}(\Omega)` is reflexive
({forward}`TauCeti.Wkp.surjective_inclusionInDoubleDual`). Consequently every bounded sequence in
$`W^{k,p}(\Omega)` has a weakly convergent subsequence
({name (scope := "TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact")}`TauCeti.tendsto_subseq_toWeakSpace_of_isBounded`).
This is the compactness that the contradiction arguments for a priori estimates use: a sequence of
solutions normalized in $`W^{k,p}(\Omega)` has a weak limit, which a compact embedding then upgrades
to a strong limit in the lower-order norms.

## The argument

By induction on $`k`. At order $`0` the space is $`L^p(\Omega)`, which is uniformly convex, hence
reflexive ({name}`MeasureTheory.Lp.surjective_inclusionInDoubleDual`). At order $`k + 1`, the map
$`u \mapsto (\operatorname{lowerOrder}(k, u), \operatorname{iteratedGradient}(k, u))` into
$`W^{k,p}(\Omega) \times L^p(\Omega; \nabla^k)` is antilipschitz
({name}`TauCeti.Wkp.antilipschitzWith_lowerOrderL_prod_iteratedGradientL`). Its target is reflexive:
$`W^{k,p}(\Omega)` by induction, $`L^p` with values in the finite-dimensional space of $`k + 1`-st
derivatives by {name}`MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional`, and
their product by {name}`TauCeti.surjective_inclusionInDoubleDual_prod`. A Banach space embedded
antilipschitz in a reflexive space is reflexive
({name}`ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz`).

## References

* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 3.6.
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.1 and Theorem 3.18.
-/

public section

open Function NormedSpace

namespace TauCeti

namespace Wkp

open MeasureTheory TopologicalSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- *$`W^{k,p}(\Omega)` is reflexive for $`1 < p < \infty`*, at every order {lean}`k` and on every
open set $`\Omega`. -/
theorem surjective_inclusionInDoubleDual (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∀ k : ℕ, Surjective (inclusionInDoubleDual ℝ (Wkp mu Omega p k))
  | 0 => Lp.surjective_inclusionInDoubleDual (E := ℝ) hp hp_top
  | k + 1 => by
    exact ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz _
      (antilipschitzWith_lowerOrderL_prod_iteratedGradientL k)
      (surjective_inclusionInDoubleDual_prod (surjective_inclusionInDoubleDual hp hp_top k)
        (Lp.surjective_inclusionInDoubleDual_of_finiteDimensional hp hp_top))

end Wkp

end TauCeti
