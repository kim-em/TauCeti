/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic forms along {name}`TauCeti.CompactMatrixStructureGroup.Ad`-invariant multilinear
forms

Let $`G` be a compact matrix structure group with Lie algebra $`\mathfrak{g}`, let $`g \in G`, and
let $`f` be a continuous multilinear map on $`\mathfrak{g} \times \cdots \times \mathfrak{g}` that
is invariant under the adjoint action of this $`g`,
$`f(\operatorname{Ad}(g) X_1, \ldots, \operatorname{Ad}(g) X_k) = f(X_1, \ldots, X_k)`. For
$`\mathfrak{g}`-valued forms $`\varphi_i`, the wedge $`f(\varphi_1 \land \cdots \land \varphi_k)`
along $`f` ({name}`ContinuousMultilinearMap.multilinearWedge`) is unchanged when every $`\varphi_i`
is replaced by $`\operatorname{Ad}(g) \varphi_i`. So a form $`f` invariant under
$`\operatorname{Ad}(g)` for every $`g \in G` gives a wedge invariant under the adjoint action of all
of $`G`.

Under a gauge transformation $`O` the curvature of a connection transforms by
$`F[O \cdot A] = \operatorname{Ad}(O) F[A]`
({name (scope := "TauCeti.Analysis.PDE.YangMills.GaugeIdentities")}`TauCeti.connectionCurvature_gaugeAction`),
pointwise by the adjoint action of the value of $`O`. Hence for an
{name}`TauCeti.CompactMatrixStructureGroup.Ad`-invariant symmetric $`k`-linear form $`f`, the
characteristic form $`f(F \land \cdots \land F)` of a curvature form is gauge invariant; and its
size is controlled by $`\|f(F \land \cdots \land F)\| \le \frac{(2k)!}{2^k} \|f\| \|F\|^k`
({name}`ContinuousMultilinearMap.norm_multilinearWedge_apply_le` with all degrees equal to two).
These are the pointwise facts behind the characteristic numbers $`\int f(F \land \cdots \land F)` of
connections on $`\mathbb{R}^{2k}`. The group need not be connected, so the invariance hypothesis is
stated with group elements $`\operatorname{Ad}(g)`, rather than with the adjoint action of the Lie
algebra.

## Main results

* {forward}`TauCeti.CompactMatrixStructureGroup.multilinearWedge_Ad_compContinuousAlternatingMap`:
  the wedge along a multilinear form invariant under $`\operatorname{Ad}(g)` is invariant under
  $`\operatorname{Ad}(g)` applied to the values of the forms.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1 (the
  characteristic numbers $`\int f(F \land \cdots \land F)` of a connection).
* Johan L. Dupont, _Fibre Bundles and Chern–Weil Theory_, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

namespace TauCeti.CompactMatrixStructureGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  {k : ℕ} {E W : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] {d : Fin k → ℕ}

/-- *Gauge invariance of characteristic forms.* If the multilinear form {lean}`f` on the Lie algebra
$`\mathfrak{g}` of a structure group is invariant under the adjoint action $`\operatorname{Ad}(g)`
of an element {lean}`g` of the group, then
$`f(\operatorname{Ad}(g) \varphi_1 \land \cdots \land \operatorname{Ad}(g) \varphi_k) = f(\varphi_1 \land \cdots \land \varphi_k)`
for all $`\mathfrak{g}`-valued forms $`\varphi_i`. -/
theorem multilinearWedge_Ad_compContinuousAlternatingMap {g : S.group}
    {f : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ S.NormedLieAlgebra) W}
    (hf : ∀ X : Fin k → S.NormedLieAlgebra, f (fun i ↦ S.Ad g (X i)) = f X)
    (φ : ∀ i, E [⋀^Fin (d i)]→L[ℝ] S.NormedLieAlgebra) :
    f.multilinearWedge (fun i ↦
        ((S.Ad g).toContinuousLinearEquiv : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra)
          |>.compContinuousAlternatingMap (φ i)) =
      f.multilinearWedge φ := by
  have hAd : f.compContinuousLinearMap (fun _ ↦
      ((S.Ad g).toContinuousLinearEquiv : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra)) = f :=
    ContinuousMultilinearMap.ext fun X ↦ by simpa using hf X
  rw [ContinuousMultilinearMap.multilinearWedge_compContinuousAlternatingMap, hAd]

end TauCeti.CompactMatrixStructureGroup
