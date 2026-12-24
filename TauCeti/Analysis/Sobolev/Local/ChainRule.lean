/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain rule for continuous local Sobolev maps

A continuous member $`u` of $`W^{1,p}_{\mathrm{loc}}` on a planar set $`U` composes with a map $`g`
that is $`C^1` on an open set containing $`u '' U` to give a member of $`W^{1,p}_{\mathrm{loc}}(U)`.
The weak derivative of $`g \circ u` on $`\operatorname{interior}(U)` is
$`z \mapsto Dg(u(z)) \circ Du(z)`, by the weak chain rule
{name}`TauCeti.HasWeakFDerivOn.contDiffOn_comp`. On a compact set $`K` it obeys
$`\|D(g \circ u)\|_{L^p(K)} \le \left(\sup_{u(K)} \|Dg\|\right) \|Du\|_{L^p(K)}`, by Mathlib's
{name (full := MeasureTheory.eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul)}`eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul`
with {name}`ContinuousLinearMap.opNNNorm_comp_le`; its $`L^p` membership is
{name}`MeasureTheory.MemLp.clm_comp_of_continuousOn`. The domain-dependent form
$`z \mapsto g(z, u z)` follows by composing with the graph map $`z \mapsto (z, u z)`.

Continuity of $`u` is a hypothesis here. It is automatic for $`p > 2` after changing $`u` on a null
set, by Morrey's embedding. Without continuity, and below that exponent, the statement fails: for
$`p = 4/3` the function $`u = |z|^{-2/5}` lies in $`W^{1,4/3}` near $`0`, but $`u^2` does not, since
its derivative has size $`|z|^{-9/5}` and $`(9/5)(4/3) > 2`.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.contDiffOn_comp`: continuous $`W^{1,p}_{\mathrm{loc}}` maps compose
  with $`C^1` maps.
* {forward}`TauCeti.MemWkpLoc.contDiff_comp`: the same for globally $`C^1` maps.
* {forward}`TauCeti.MemWkpLoc.contDiffOn_comp_graph`: the domain-dependent composition
  $`z \mapsto g(z, u z)`.
* {forward}`TauCeti.MemWkpLoc.ring_inverse`: pointwise inverses of continuous invertible maps into a
  complete normed algebra.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (composition in local Sobolev spaces).
-/

public section

noncomputable section

namespace TauCeti

open Set TopologicalSpace
open scoped ENNReal

section MemWkpLoc

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {p : ℝ≥0∞} {U : Set ℂ} {k : ℕ}

variable [CompleteSpace G]

/-- *Composition of continuous $`W^{1,p}_{\mathrm{loc}}` maps with $`C^1` maps.* If {lean}`u` is
continuous on {lean}`U` and belongs to $`W^{1,p}_{\mathrm{loc}}(U)`, and {lean}`g` is $`C^1` on an
open set containing $`u '' U`, then $`g \circ u` belongs to $`W^{1,p}_{\mathrm{loc}}(U)`. Its weak
derivative on {lean}`interior U` is given by {name}`TauCeti.HasWeakFDerivOn.contDiffOn_comp`, and
its $`L^p` membership on compact sets is {name}`MeasureTheory.MemLp.clm_comp_of_continuousOn` for
the continuous factor $`Dg \circ u`. -/
theorem MemWkpLoc.contDiffOn_comp {u : ℂ → F} {g : F → G} {W : Set F}
    (hu : MemWkpLoc p U 1 u) (huc : ContinuousOn u U) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (huW : MapsTo u U W) : MemWkpLoc p U 1 (fun z => g (u z)) := by
  obtain ⟨Du, hDu, hDup⟩ := hu.exists_weakFDeriv
  have hDgc : ContinuousOn (fderiv ℝ g) W := hg.continuousOn_fderiv_of_isOpen hW le_rfl
  refine memWkpLoc_succ_iff.2 ⟨(hg.continuousOn.comp huc huW).memLpLoc, _,
    hDu.contDiffOn_comp (huc.mono interior_subset) hW hg (huW.mono_left interior_subset), ?_⟩
  rw [memWkpLoc_zero_iff, memLpLoc_iff] at hDup ⊢
  intro K hKU hK
  have hgu : ContinuousOn (fun x => fderiv ℝ g (u x)) K :=
    hDgc.comp (huc.mono hKU) (huW.mono_left hKU)
  exact (hDup K hKU hK).clm_comp_of_continuousOn hgu hK hK.measurableSet subset_rfl

/-- *Composition of continuous $`W^{1,p}_{\mathrm{loc}}` maps with globally $`C^1` maps.* -/
theorem MemWkpLoc.contDiff_comp {u : ℂ → F} {g : F → G} (hu : MemWkpLoc p U 1 u)
    (huc : ContinuousOn u U) (hg : ContDiff ℝ 1 g) : MemWkpLoc p U 1 (fun z => g (u z)) :=
  hu.contDiffOn_comp huc isOpen_univ hg.contDiffOn (mapsTo_univ _ _)

variable [CompleteSpace H] in
/-- *Composition with domain dependence.* If {lean}`u` is continuous on {lean}`U` and belongs to
$`W^{1,p}_{\mathrm{loc}}(U)`, and {lean}`g` is $`C^1` on an open set containing the graph of
{lean}`u` over {lean}`U`, then {lean}`fun z => g (z, u z)` belongs to $`W^{1,p}_{\mathrm{loc}}(U)`.
Its weak derivative on {lean}`interior U` is given by
{name}`TauCeti.HasWeakFDerivOn.contDiffOn_comp_graph`. -/
theorem MemWkpLoc.contDiffOn_comp_graph {u : ℂ → F} {g : ℂ × F → H} {W : Set (ℂ × F)}
    (hu : MemWkpLoc p U 1 u) (huc : ContinuousOn u U) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (huW : ∀ z ∈ U, (z, u z) ∈ W) : MemWkpLoc p U 1 (fun z => g (z, u z)) := by
  have : CompleteSpace F := hu.completeSpace
  have hid : MemWkpLoc p U 1 (fun z : ℂ => z) :=
    contDiff_id.contDiffOn.memWkpLoc (Ω := ⊤) (by simp only [Opens.coe_top, subset_univ])
  exact (hid.prodMk hu).contDiffOn_comp (continuousOn_id.prodMk huc) hW hg huW

omit [CompleteSpace G] in
/-- *Pointwise inverses.* If {lean}`u` is continuous on {lean}`U`, belongs to
$`W^{1,p}_{\mathrm{loc}}(U)` and takes invertible values in a complete normed algebra on {lean}`U`,
then $`z \mapsto (u z)^{-1}` belongs to $`W^{1,p}_{\mathrm{loc}}(U)`, since inversion is smooth on
the open set of units. -/
theorem MemWkpLoc.ring_inverse {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {u : ℂ → R} (hu : MemWkpLoc p U 1 u) (huc : ContinuousOn u U)
    (hunit : ∀ z ∈ U, IsUnit (u z)) : MemWkpLoc p U 1 (fun z => Ring.inverse (u z)) :=
  hu.contDiffOn_comp huc Units.isOpen
    (fun _ ⟨x, hx⟩ => hx ▸ (contDiffAt_ringInverse ℝ x).contDiffWithinAt) hunit

end MemWkpLoc

end TauCeti
