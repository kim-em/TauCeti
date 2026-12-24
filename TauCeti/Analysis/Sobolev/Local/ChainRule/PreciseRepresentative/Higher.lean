/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.ChainRule.Higher
public import TauCeti.Analysis.Sobolev.Local.ChainRule.PreciseRepresentative
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition of $`W^{k+1,p}_{\mathrm{loc}}` maps for $`p > 2` without a continuity hypothesis

Let $`\Omega \subseteq \mathbb{C}` be open, let $`F`, $`G` and $`H` be finite-dimensional real
normed spaces, let $`2 < p < \infty` and $`k \ge 0`. The chain rule of every order
{name}`TauCeti.MemWkpLoc.contDiffOn_comp_succ` assumes that
$`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega, F)` is continuous on $`\Omega`. As at order one
({module}`TauCeti.Analysis.Sobolev.Local.ChainRule.PreciseRepresentative`), this hypothesis is
automatic after changing $`u` on a null set: by Morrey's embedding the precise representative $`u^*`
given by {name}`TauCeti.MeasureTheory.preciseRepresentative` applied to {name}`MeasureTheory.volume`
and $`u` is continuous on $`\Omega` and agrees with $`u` almost everywhere on $`\Omega`. Hence:

* $`g \circ u^* \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` whenever $`g` is $`C^{k+1}` on an open set
  containing $`u^*(\Omega)`;
* $`g \circ u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` for every such $`g`, with no continuity
  hypothesis on $`u`, since $`g \circ u` and $`g \circ u^*` agree almost everywhere on $`\Omega`; in
  particular for every globally $`C^{k+1}` map $`g`;
* likewise $`z \mapsto g(z, u(z)) \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` for maps
  $`g : \mathbb{C} \times F \to H` that are $`C^{k+1}` on an open set containing the graph of $`u^*`
  over $`\Omega`, in particular for globally $`C^{k+1}` maps.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.contDiffOn_comp_preciseRepresentative_succ`:
  $`g \circ u^* \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` for $`g` $`C^{k+1}` on an open set containing
  $`u^*(\Omega)`.
* {forward}`TauCeti.MemWkpLoc.contDiffOn_comp_succ_of_two_lt`:
  $`g \circ u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` for the same $`g`.
* {forward}`TauCeti.MemWkpLoc.contDiff_comp_succ_of_two_lt`:
  $`g \circ u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` for globally $`C^{k+1}` maps $`g`.
* {forward}`TauCeti.MemWkpLoc.contDiffOn_comp_graph_preciseRepresentative_succ`,
  {forward}`TauCeti.MemWkpLoc.contDiffOn_comp_graph_succ_of_two_lt` and
  {forward}`TauCeti.MemWkpLoc.contDiff_comp_graph_succ_of_two_lt`: the domain-dependent forms
  $`z \mapsto g (z, u^* z)` and $`z \mapsto g(z, u(z))`.
* {forward}`TauCeti.not_continuousOn_update_and_memWkpLoc_comp_update_succ_of_two_lt`: changing a
  $`C^{k+1}` map at one point of $`\Omega` gives a map that is not continuous on $`\Omega`, but
  whose composition with any globally $`C^{k+1}` map still lies in
  $`W^{k+1,p}_{\mathrm{loc}}(\Omega)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (composition in local Sobolev spaces).
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {Ω : Opens ℂ} {p : ℝ≥0} {k : ℕ} {u : ℂ → F}

/-- *Composition with the continuous representative at every order.* Let $`2 < p < \infty`, let
$`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` and let $`u^*` be its precise representative, which is
continuous on {lean}`Ω` by Morrey's embedding. If {lean}`g` is $`C^{k+1}` on an open set {lean}`W`
containing $`u^*(\Omega)`, then $`g \circ u^*` belongs to $`W^{k+1,p}_{\mathrm{loc}}(\Omega)`. No
continuity hypothesis is placed on {lean}`u` itself. -/
theorem MemWkpLoc.contDiffOn_comp_preciseRepresentative_succ (hp : 2 < p)
    (hu : MemWkpLoc p Ω (k + 1) u) {g : F → G} {W : Set F} (hW : IsOpen W)
    (hg : ContDiffOn ℝ (k + 1) g W) (huW : MapsTo (preciseRepresentative volume u) Ω W) :
    MemWkpLoc p Ω (k + 1) (fun z => g (preciseRepresentative volume u z)) := by
  have hp' : (2 : ℝ≥0∞) < p := by exact_mod_cast hp
  have hae := hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp'.le)
  exact (hu.congr_ae hae).contDiffOn_comp_succ hp
    ((hu.of_le le_add_self).continuousOn_preciseRepresentative hp') hW hg huW

/-- *Composition of $`W^{k+1,p}_{\mathrm{loc}}` maps with locally $`C^{k+1}` maps for $`p > 2`.* Let
$`2 < p < \infty`, let $`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` and let $`u^*` be its precise
representative. If {lean}`g` is $`C^{k+1}` on an open set {lean}`W` containing $`u^*(\Omega)`, then
$`g \circ u` belongs to $`W^{k+1,p}_{\mathrm{loc}}(\Omega)`. No continuity hypothesis is placed on
{lean}`u`: the composition agrees almost everywhere on {lean}`Ω` with $`g \circ u^*`. -/
theorem MemWkpLoc.contDiffOn_comp_succ_of_two_lt (hp : 2 < p) (hu : MemWkpLoc p Ω (k + 1) u)
    {g : F → G} {W : Set F} (hW : IsOpen W) (hg : ContDiffOn ℝ (k + 1) g W)
    (huW : MapsTo (preciseRepresentative volume u) Ω W) :
    MemWkpLoc p Ω (k + 1) (fun z => g (u z)) := by
  have hp' : (2 : ℝ≥0∞) < p := by exact_mod_cast hp
  exact (hu.contDiffOn_comp_preciseRepresentative_succ hp hW hg huW).congr_ae
    ((hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp'.le)).fun_comp g).symm

/-- *Composition of $`W^{k+1,p}_{\mathrm{loc}}` maps with $`C^{k+1}` maps for $`p > 2`.* If
$`2 < p < \infty`, $`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` and {lean}`g` is globally $`C^{k+1}`,
then $`g \circ u` belongs to $`W^{k+1,p}_{\mathrm{loc}}(\Omega)`. Unlike
{name}`TauCeti.MemWkpLoc.contDiff_comp_succ`, no continuity hypothesis is placed on {lean}`u`: the
composition agrees almost everywhere on {lean}`Ω` with $`g \circ u^*` for the continuous precise
representative $`u^*`. -/
theorem MemWkpLoc.contDiff_comp_succ_of_two_lt (hp : 2 < p) (hu : MemWkpLoc p Ω (k + 1) u)
    {g : F → G} (hg : ContDiff ℝ (k + 1) g) : MemWkpLoc p Ω (k + 1) (fun z => g (u z)) :=
  hu.contDiffOn_comp_succ_of_two_lt hp isOpen_univ hg.contDiffOn (mapsTo_univ _ _)

/-- *Composition with domain dependence and the continuous representative.* Let $`2 < p < \infty`,
let $`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` and let $`u^*` be its precise representative. If
$`g : \mathbb{C} \times F \to H` is $`C^{k+1}` on an open set {lean}`W` containing $`(z, u^*(z))`
for every $`z \in \Omega`, then $`z \mapsto g (z, u^* z)` belongs to
$`W^{k+1,p}_{\mathrm{loc}}(\Omega)`. -/
theorem MemWkpLoc.contDiffOn_comp_graph_preciseRepresentative_succ (hp : 2 < p)
    (hu : MemWkpLoc p Ω (k + 1) u) {g : ℂ × F → H} {W : Set (ℂ × F)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ (k + 1) g W) (huW : ∀ z ∈ Ω, (z, preciseRepresentative volume u z) ∈ W) :
    MemWkpLoc p Ω (k + 1) (fun z => g (z, preciseRepresentative volume u z)) := by
  have hp' : (2 : ℝ≥0∞) < p := by exact_mod_cast hp
  have hae := hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp'.le)
  exact (hu.congr_ae hae).contDiffOn_comp_graph_succ hp
    ((hu.of_le le_add_self).continuousOn_preciseRepresentative hp') hW hg huW

/-- *Composition with domain dependence and locally $`C^{k+1}` maps for $`p > 2`.* Let
$`2 < p < \infty`, let $`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` and let $`u^*` be its precise
representative. If $`g : \mathbb{C} \times F \to H` is $`C^{k+1}` on an open set {lean}`W`
containing $`(z, u^*(z))` for every $`z \in \Omega`, then $`z \mapsto g(z, u(z))` belongs to
$`W^{k+1,p}_{\mathrm{loc}}(\Omega)`, with no continuity hypothesis on {lean}`u`. -/
theorem MemWkpLoc.contDiffOn_comp_graph_succ_of_two_lt (hp : 2 < p)
    (hu : MemWkpLoc p Ω (k + 1) u) {g : ℂ × F → H} {W : Set (ℂ × F)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ (k + 1) g W) (huW : ∀ z ∈ Ω, (z, preciseRepresentative volume u z) ∈ W) :
    MemWkpLoc p Ω (k + 1) (fun z => g (z, u z)) := by
  have hp' : (2 : ℝ≥0∞) < p := by exact_mod_cast hp
  refine (hu.contDiffOn_comp_graph_preciseRepresentative_succ hp hW hg huW).congr_ae ?_
  filter_upwards [hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp'.le)] with z hz
  rw [hz]

/-- *Composition with domain dependence at every order for $`p > 2`.* If $`2 < p < \infty`,
$`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` and $`g : \mathbb{C} \times F \to H` is globally
$`C^{k+1}`, then $`z \mapsto g(z, u(z))` belongs to $`W^{k+1,p}_{\mathrm{loc}}(\Omega)`, with no
continuity hypothesis on {lean}`u`. -/
theorem MemWkpLoc.contDiff_comp_graph_succ_of_two_lt (hp : 2 < p) (hu : MemWkpLoc p Ω (k + 1) u)
    {g : ℂ × F → H} (hg : ContDiff ℝ (k + 1) g) : MemWkpLoc p Ω (k + 1) (fun z => g (z, u z)) :=
  hu.contDiffOn_comp_graph_succ_of_two_lt hp isOpen_univ hg.contDiffOn fun _ _ => mem_univ _

/-- *Composition after changing a $`C^{k+1}` map at one point.* Let {lean}`v` be $`C^{k+1}`, let
$`a \in \Omega` and let {lean}`c ≠ v a`. The map $`u` given by {lean}`Function.update v a c` is not
continuous on {lean}`Ω`, so the continuous chain rule {name}`TauCeti.MemWkpLoc.contDiff_comp_succ`
does not apply to it. For $`2 < p < \infty` its composition with any globally $`C^{k+1}` map
{lean}`g` is nevertheless in $`W^{k+1,p}_{\mathrm{loc}}(\Omega)`, by
{name}`TauCeti.MemWkpLoc.contDiff_comp_succ_of_two_lt`. -/
theorem not_continuousOn_update_and_memWkpLoc_comp_update_succ_of_two_lt (hp : 2 < p)
    {v : ℂ → F} (hv : ContDiff ℝ (k + 1) v) {a : ℂ} (ha : a ∈ Ω) {c : F} (hc : c ≠ v a)
    {g : F → G} (hg : ContDiff ℝ (k + 1) g) :
    ¬ ContinuousOn (Function.update v a c) Ω ∧
      MemWkpLoc p Ω (k + 1) (fun z => g (Function.update v a c z)) := by
  have hk : ((1 : ℕ) : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
  refine ⟨(MemWkpLoc.contDiff_comp_update_of_two_lt (p := p) (by exact_mod_cast hp)
    (hv.of_le hk) ha hc (hg.of_le hk)).1, ?_⟩
  have hvW : MemWkpLoc p Ω (k + 1) v :=
    hv.contDiffOn.memWkpLoc (Ω := ⊤) (by simp only [Opens.coe_top, subset_univ])
  refine (hvW.congr_ae ?_).contDiff_comp_succ_of_two_lt hp hg
  filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with z hz
  rw [Function.update_of_ne hz]

end TauCeti
