/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Matrix.Domain
public import TauCeti.Analysis.CStarAlgebra.Trace.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Projections of $`M_n(B)` under the matrix amplification of a densely defined trace

Let $`\tau` be a densely defined trace on a C⋆-algebra $`B` and $`\tau_n(x) = \Sigma_i \tau(x_{ii})`
its matrix amplification to $`M_n(B)` = {forward_lean (ns := TauCeti)}`CStarMatrix n n B`
({name}`TauCeti.matrixTrace`). Since $`\tau_n` is again a densely defined trace
({name}`TauCeti.IsTrace.isTrace_matrixTrace`, {name}`TauCeti.IsTrace.isDenselyDefined_matrixTrace`),
every projection $`e` of $`M_n(B)` has finite amplified trace $`\tau_n(e) < \infty` and lies in the
domain $`\mathfrak{m}_{\tau_n} = M_n(\mathfrak{m}_{\tau})`, so all its entries lie in
$`\mathfrak{m}_{\tau}` (Thomsen \[WTK\], Lemma 4.11, with Lemma 3.1 (f)).

## Main results

* {forward}`TauCeti.IsTrace.matrixTrace_lt_top_of_isStarProjection`: $`\tau_n(e) < \infty`.
* {forward}`TauCeti.IsTrace.apply_mem_domain_of_isStarProjection`: $`e_{ij} \in \mathfrak{m}_{\tau}`
  for all $`i, j`.

## References

* Klaus Thomsen, _On weights, traces and K-theory_, arXiv:2211.03172, version of 15 March 2024:
  Lemma 3.1 and Lemma 4.11.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞} {n : Type*} [Fintype n]

namespace IsTrace

/-- *Projections of $`M_n(B)` have finite amplified trace.* For a densely defined trace {lean}`τ`,
every projection $`e \in M_n(B)` satisfies $`\tau_n(e) < \infty` (Thomsen \[WTK\], Lemma 4.11). -/
theorem matrixTrace_lt_top_of_isStarProjection (hτ : IsTrace τ) (hd : IsDenselyDefined τ)
    {e : CStarMatrix n n B} (he : IsStarProjection e) : matrixTrace τ n e < ∞ :=
  hτ.isTrace_matrixTrace.lt_top_of_isStarProjection (hτ.isDenselyDefined_matrixTrace hd) he

/-- *Projections of $`M_n(B)` lie in $`M_n(\mathfrak{m}_{\tau})`.* For a densely defined trace
{lean}`τ`, every entry of a projection $`e \in M_n(B)` lies in the domain $`\mathfrak{m}_{\tau}`
(Thomsen \[WTK\], Lemmas 3.1 (f) and 4.11). -/
theorem apply_mem_domain_of_isStarProjection (hτ : IsTrace τ) (hd : IsDenselyDefined τ)
    {e : CStarMatrix n n B} (he : IsStarProjection e) (i j : n) : e i j ∈ domain τ :=
  hτ.mem_domain_matrixTrace_iff.1
    (hτ.isTrace_matrixTrace.mem_domain_of_isStarProjection (hτ.isDenselyDefined_matrixTrace hd) he)
    i j

end IsTrace

end TauCeti
