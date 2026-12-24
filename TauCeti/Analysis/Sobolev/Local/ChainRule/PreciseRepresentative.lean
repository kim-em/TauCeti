/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.ChainRule
public import TauCeti.Analysis.Sobolev.Local.Morrey
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition of $`W^{1,p}_{\mathrm{loc}}` maps for $`p > 2` without a continuity hypothesis

Let $`\Omega \subseteq \mathbb{C}` be open, let $`F` be a finite-dimensional real normed space and
let $`2 < p \le \infty`. The chain rule {name}`TauCeti.MemWkpLoc.contDiffOn_comp` assumes that
$`u \in W^{1,p}_{\mathrm{loc}}(\Omega, F)` is continuous on $`\Omega`. For $`p > 2` this hypothesis
is automatic after changing $`u` on a null set: by Morrey's embedding the precise representative
$`u^*` = {name}`TauCeti.MeasureTheory.preciseRepresentative` of
{name}`MeasureTheory.MeasureSpace.volume` and $`u` is continuous on $`\Omega`
({name}`TauCeti.MemWkpLoc.continuousOn_preciseRepresentative`) and agrees with $`u` almost
everywhere on $`\Omega` ({name}`TauCeti.MemLpLoc.ae_eq_preciseRepresentative`). Hence:

* $`g \circ u^* \in W^{1,p}_{\mathrm{loc}}(\Omega)` whenever $`g` is $`C^1` on an open set
  containing $`u^*(\Omega)`;
* $`g \circ u \in W^{1,p}_{\mathrm{loc}}(\Omega)` for every globally $`C^1` map $`g`, with no
  continuity hypothesis on $`u`, since $`g \circ u` and $`g \circ u^*` agree almost everywhere on
  $`\Omega`. Its weak derivative is $`z \mapsto Dg(u^*(z)) \circ Du(z)`;
* likewise $`(z \mapsto g(z, u(z))) \in W^{1,p}_{\mathrm{loc}}(\Omega)` for globally $`C^1` maps
  $`g : \mathbb{C} \times F \to H`.

For a map $`g` that is $`C^1` only on an open set $`W`, the hypothesis is placed on the image of
$`u^*`, not on that of $`u`: the values of $`u` on a null set are irrelevant to
$`W^{1,p}_{\mathrm{loc}}`, while those of $`u^*` are determined by $`u` up to null sets.

The bound $`p > 2` cannot be dropped: for $`p = 4/3` the map $`u = |z|^{-2/5}` lies in $`W^{1,4/3}`
near $`0`, but $`u^2` does not, since its derivative has size $`|z|^{-9/5}` and $`(9/5)(4/3) > 2`.
The Check {forward}`TauCeti.MemWkpLoc.contDiff_comp_update_of_two_lt` treats a smooth map changed at
one point: the continuous chain rule does not apply to it, while the statements here do.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.contDiffOn_comp_preciseRepresentative`:
  $`g \circ u^* \in W^{1,p}_{\mathrm{loc}}(\Omega)` for $`g` $`C^1` on an open set containing
  $`u^*(\Omega)`.
* {forward}`TauCeti.MemWkpLoc.contDiff_comp_of_two_lt`:
  $`g \circ u \in W^{1,p}_{\mathrm{loc}}(\Omega)` for globally $`C^1` $`g`.
* {forward}`TauCeti.HasWeakFDerivOn.contDiff_comp_of_two_lt`: its weak derivative
  $`Dg(u^*) \circ Du`.
* {forward}`TauCeti.MemWkpLoc.contDiff_comp_graph_of_two_lt`: the domain-dependent form
  $`z \mapsto g(z, u(z))`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (composition in local Sobolev spaces).
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

section MemWkpLoc

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {p : ℝ≥0∞} {Ω : Opens ℂ} {u : ℂ → F}

/-- *Composition with the continuous representative.* Let $`2 < p`, let
$`u \in W^{1,p}_{\mathrm{loc}}(\Omega)` and let $`u^*` be its precise representative, which is
continuous on {lean}`Ω` by Morrey's embedding. If {lean}`g` is $`C^1` on an open set {lean}`W`
containing $`u^*(\Omega)`, then $`g \circ u^*` belongs to $`W^{1,p}_{\mathrm{loc}}(\Omega)`. No
continuity hypothesis is placed on {lean}`u` itself. -/
theorem MemWkpLoc.contDiffOn_comp_preciseRepresentative (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u)
    {g : F → G} {W : Set F} (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (huW : MapsTo (preciseRepresentative volume u) Ω W) :
    MemWkpLoc p Ω 1 (fun z => g (preciseRepresentative volume u z)) :=
  (hu.congr_ae (hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le))).contDiffOn_comp
    (hu.continuousOn_preciseRepresentative hp) hW hg huW

/-- *The weak chain rule with the continuous representative.* Let $`2 < p`, let
$`u \in W^{1,p}_{\mathrm{loc}}(\Omega)` have weak derivative {lean}`Du` on {lean}`Ω` and let $`u^*`
be its precise representative. If {lean}`g` is $`C^1` on an open set {lean}`W` containing
$`u^*(\Omega)`, then $`g \circ u^*` has weak derivative $`z \mapsto Dg(u^*(z)) \circ Du(z)` on
{lean}`Ω`. -/
theorem HasWeakFDerivOn.contDiffOn_comp_preciseRepresentative (hp : 2 < p)
    (hu : MemWkpLoc p Ω 1 u) {Du : ℂ → ℂ →L[ℝ] F} (hDu : HasWeakFDerivOn volume Ω u Du)
    {g : F → G} {W : Set F} (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (huW : MapsTo (preciseRepresentative volume u) Ω W) :
    HasWeakFDerivOn volume Ω (fun z => g (preciseRepresentative volume u z))
      fun z => (fderiv ℝ g (preciseRepresentative volume u z)).comp (Du z) :=
  (hDu.congr_ae (hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le))).contDiffOn_comp
    (hu.continuousOn_preciseRepresentative hp) hW hg huW

/-- *Composition of $`W^{1,p}_{\mathrm{loc}}` maps with $`C^1` maps for $`p > 2`.* If $`2 < p`,
$`u \in W^{1,p}_{\mathrm{loc}}(\Omega)` and {lean}`g` is globally $`C^1`, then $`g \circ u` belongs
to $`W^{1,p}_{\mathrm{loc}}(\Omega)`. Unlike {name}`TauCeti.MemWkpLoc.contDiff_comp`, no continuity
hypothesis is placed on {lean}`u`: the composition agrees almost everywhere on {lean}`Ω` with
$`g \circ u^*` for the continuous precise representative $`u^*`. -/
theorem MemWkpLoc.contDiff_comp_of_two_lt (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u) {g : F → G}
    (hg : ContDiff ℝ 1 g) : MemWkpLoc p Ω 1 (fun z => g (u z)) :=
  (hu.contDiffOn_comp_preciseRepresentative hp isOpen_univ hg.contDiffOn (mapsTo_univ _ _)).congr_ae
    ((hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le)).fun_comp g).symm

/-- *The weak chain rule for $`W^{1,p}_{\mathrm{loc}}` maps and $`C^1` maps for $`p > 2`.* If
$`2 < p`, $`u \in W^{1,p}_{\mathrm{loc}}(\Omega)` has weak derivative {lean}`Du` on {lean}`Ω` and
{lean}`g` is globally $`C^1`, then $`g \circ u` has weak derivative
$`z \mapsto Dg(u^*(z)) \circ Du(z)` on {lean}`Ω`, where $`u^*` is the continuous precise
representative of {lean}`u`. No continuity hypothesis is placed on {lean}`u`. -/
theorem HasWeakFDerivOn.contDiff_comp_of_two_lt (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u)
    {Du : ℂ → ℂ →L[ℝ] F} (hDu : HasWeakFDerivOn volume Ω u Du) {g : F → G}
    (hg : ContDiff ℝ 1 g) :
    HasWeakFDerivOn volume Ω (fun z => g (u z))
      fun z => (fderiv ℝ g (preciseRepresentative volume u z)).comp (Du z) :=
  (hDu.contDiffOn_comp_preciseRepresentative hp hu isOpen_univ hg.contDiffOn
    (mapsTo_univ _ _)).congr_ae
    ((hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le)).fun_comp g).symm

variable [CompleteSpace H] in
/-- *Composition with domain dependence for $`p > 2`.* If $`2 < p`,
$`u \in W^{1,p}_{\mathrm{loc}}(\Omega)` and $`g : \mathbb{C} \times F \to H` is globally $`C^1`,
then $`z \mapsto g(z, u(z))` belongs to $`W^{1,p}_{\mathrm{loc}}(\Omega)`, with no continuity
hypothesis on {lean}`u`. -/
theorem MemWkpLoc.contDiff_comp_graph_of_two_lt (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u)
    {g : ℂ × F → H} (hg : ContDiff ℝ 1 g) : MemWkpLoc p Ω 1 (fun z => g (z, u z)) := by
  have hae := hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le)
  refine ((hu.congr_ae hae).contDiffOn_comp_graph (hu.continuousOn_preciseRepresentative hp)
    isOpen_univ hg.contDiffOn fun _ _ => mem_univ _).congr_ae ?_
  filter_upwards [hae] with z hz
  rw [hz]

/-! ### Check: a smooth map changed at one point -/

/-- *Check: composition without continuity.* Let {lean}`v` be $`C^1`, let $`a \in \Omega` and let
{lean}`c ≠ v a`. The map $`u` = {lean}`Function.update v a c` is not continuous on {lean}`Ω`, so the
continuous chain rule {name}`TauCeti.MemWkpLoc.contDiff_comp` does not apply to it. For $`p > 2` its
composition with any globally $`C^1` map {lean}`g` is nevertheless in
$`W^{1,p}_{\mathrm{loc}}(\Omega)`, by {name}`TauCeti.MemWkpLoc.contDiff_comp_of_two_lt`. -/
theorem MemWkpLoc.contDiff_comp_update_of_two_lt (hp : 2 < p) {v : ℂ → F}
    (hv : ContDiff ℝ 1 v) {a : ℂ} (ha : a ∈ Ω) {c : F} (hc : c ≠ v a) {g : F → G}
    (hg : ContDiff ℝ 1 g) :
    ¬ ContinuousOn (Function.update v a c) Ω ∧
      MemWkpLoc p Ω 1 (fun z => g (Function.update v a c z)) := by
  constructor
  · intro hcont
    have hat : ContinuousAt (Function.update v a c) a :=
      hcont.continuousAt (Ω.isOpen.mem_nhds ha)
    rw [continuousAt_update_same] at hat
    exact hc (tendsto_nhds_unique hat (hv.continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds))
  · have hvW : MemWkpLoc p Ω 1 v :=
      hv.contDiffOn.memWkpLoc (Ω := ⊤) (by simp only [Opens.coe_top, subset_univ])
    refine (hvW.congr_ae ?_).contDiff_comp_of_two_lt hp hg
    filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with z hz
    rw [Function.update_of_ne hz]

end MemWkpLoc

end TauCeti
