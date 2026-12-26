/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HurewiczFibration.Transport
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport along a loop and the loop action on the Moore fibre

Let $`p : E \to B` be a map with a lifting function $`\Lambda` on paths of the unit interval,
$`b \in B`, and $`F' = \operatorname{Fiber}(p, b)` the fibre over $`b` of the Moore-path replacement
of $`p`, the pairs $`(e, \gamma)` of a point $`e \in E` and a Moore path $`\gamma` from $`p(e)` to
$`b`. The Moore loops at $`b` act strictly on $`F'` from the right,
$`(e, \gamma) \cdot \omega = (e, \gamma \cdot \omega)` ({name}`TauCeti.MooreReplacement.Fiber.act`,
as a continuous self-map {name}`TauCeti.MooreReplacement.Fiber.actLoop`), and the fibre $`p^{-1}(b)`
sits in $`F'` through $`f \mapsto (f, \mathrm{const})`
({name}`TauCeti.MooreLiftingFunction.preimageFiberIncl`).

For a loop $`\gamma` at $`b` on the unit interval, transport along $`\gamma`
({name}`TauCeti.LiftingFunction.transport`) is a self-map of $`p^{-1}(b)`. Including the fibre and
then acting by the Moore loop of $`\gamma` is homotopic to transporting along $`\gamma` and then
including the fibre ({forward}`TauCeti.LiftingFunction.fiberActHomotopy`): at time $`s` the point
$`f` goes to the pair of the lift of $`\gamma` from $`f` at time $`s` with the rest $`\gamma|[s, 1]`
of the loop, which runs from $`(f, \gamma) = (f, \mathrm{const}) \cdot \gamma` to
$`(\Lambda(f, \gamma)(1), \mathrm{const})`.

So on any homotopy-invariant functor of $`F'`, such as its homology, the action of the Moore loop of
$`\gamma` on the image of the fibre is the transport along $`\gamma`; on chains the two maps are
chain-homotopic. This is what identifies the action of $`\pi_1(B, b)` on the homology of the DG
local system $`C_*(F')` of a Hurewicz fibration with the monodromy of the local system of fibre
homology
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology")}`TauCeti.fiberLocalSystemCohomologyRepresentationEquiv`).

## Main definitions

* {forward}`TauCeti.LiftingFunction.fiberActHomotopy` Λ γ: the homotopy from $`(\cdot) \cdot \gamma`
  on the fibre to the transport along $`\gamma`, both followed or preceded by the inclusion of the
  fibre into $`F'`.

## Main results

* {forward}`TauCeti.LiftingFunction.actLoop_comp_preimageFiberIncl_homotopic`: acting by the Moore
  loop of $`\gamma` on the fibre is homotopic to transport along $`\gamma`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter I.7.
-/

public noncomputable section

open scoped NNReal
open unitInterval

universe u v

namespace TauCeti

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  {b : B}

namespace LiftingFunction

open MooreReplacement MooreLiftingFunction

variable (Λ : LiftingFunction p)

private theorem source_drop_toMoorePath (γ : Path b b) (f : p ⁻¹' {b}) (s : I) :
    (γ.toMoorePath.drop (toNNReal s)).source =
      p (Λ.lift f γ.toContinuousMap (γ.source.trans (f.property : p f = b).symm) s) := by
  rw [MoorePath.source_drop, Path.toMoorePath_apply, apply_lift, Path.coe_toContinuousMap]
  exact (γ.extend_apply s.property).trans (congrArg γ (Subtype.ext (coe_toNNReal s)))

/-- The *homotopy from the loop action to transport*: for a loop {lean}`γ` at {lean}`b`, the map
$`f \mapsto (f, \mathrm{const}) \cdot \gamma` from the fibre $`p^{-1}(b)` to $`F'` is homotopic to
$`f \mapsto (\Lambda(f, \gamma)(1), \mathrm{const})`. At time $`s` it sends $`f` to the pair of the
lift $`\Lambda(f, \gamma)(s)` of {lean}`γ` from $`f` with the rest $`\gamma|[s, 1]` of the loop, a
Moore path of length $`1 - s` from $`\gamma s` to {lean}`b`. The fibre $`p^{-1}(b)` is read in $`F'`
through {name}`TauCeti.MooreLiftingFunction.preimageFiberIncl`. -/
def fiberActHomotopy (γ : Path b b) :
    ContinuousMap.Homotopy
      ((Fiber.actLoop γ.toMooreLoop).comp (preimageFiberIncl p b))
      ((preimageFiberIncl p b).comp (Λ.transport γ)) where
  toFun y := Fiber.mk' (MooreReplacement.mk
      (Λ.lift y.2 γ.toContinuousMap (γ.source.trans (y.2.property : p y.2 = b).symm) y.1)
      (γ.toMoorePath.drop (toNNReal y.1)) (source_drop_toMoorePath Λ γ y.2 y.1))
    (by rw [path_mk, MoorePath.target_drop, Path.target_toMoorePath])
  continuous_toFun := by
    have hf : Continuous fun y : I × p ⁻¹' {b} ↦
        Λ.lift y.2 γ.toContinuousMap (γ.source.trans (y.2.property : p y.2 = b).symm) y.1 :=
      continuous_eval.comp ((Λ.continuous_lift
        (continuous_subtypeVal.comp continuous_snd) continuous_const _).prodMk continuous_fst)
    have hg : Continuous fun y : I × p ⁻¹' {b} ↦ γ.toMoorePath.drop (toNNReal y.1) :=
      continuous_const.moorePath_drop (toNNReal_continuous.comp continuous_fst)
    exact Fiber.continuous_mk' (continuous_mk hf hg _) _
  map_zero_left f := by
    refine Fiber.ext (MooreReplacement.ext ?_ ?_)
    · simp
    · simp only [Fiber.val_mk', path_mk, toNNReal_zero, MoorePath.drop_zero,
        ContinuousMap.comp_apply, Fiber.actLoop_apply, Fiber.path_act, val_preimageFiberIncl,
        path_incl,
        Path.toMoorePath_toMooreLoop, MoorePath.refl_trans]
  map_one_left f := by
    refine Fiber.ext (MooreReplacement.ext ?_ ?_)
    · simp [transport_apply_coe]
    · simp only [Fiber.val_mk', path_mk, toNNReal_one, ContinuousMap.comp_apply,
        val_preimageFiberIncl, path_incl]
      rw [MoorePath.drop_of_length_le _ (by rw [Path.length_toMoorePath]),
        Path.target_toMoorePath, (Λ.transport γ f).property]

@[simp]
theorem point_val_fiberActHomotopy (γ : Path b b) (y : I × p ⁻¹' {b}) :
    (Λ.fiberActHomotopy γ y).val.point =
      Λ.lift y.2 γ.toContinuousMap (γ.source.trans (y.2.property : p y.2 = b).symm) y.1 := by
  -- The homotopy is `Fiber.mk'` of its pair by definition, and `Fiber.mk'` has no simp lemma
  -- through the coercion of a homotopy to a function.
  change (Fiber.mk' _ _).val.point = _
  rw [Fiber.val_mk', point_mk]

@[simp]
theorem path_val_fiberActHomotopy (γ : Path b b) (y : I × p ⁻¹' {b}) :
    (Λ.fiberActHomotopy γ y).val.path = γ.toMoorePath.drop (toNNReal y.1) := by
  -- As in `point_val_fiberActHomotopy`: the homotopy is `Fiber.mk'` of its pair by definition.
  change (Fiber.mk' _ _).val.path = _
  rw [Fiber.val_mk', path_mk]

/-- *Acting by a loop on the fibre is transport along it*, up to homotopy in $`F'`: including the
fibre $`p^{-1}(b)` into the fibre $`F'` of the Moore-path replacement and acting by the Moore loop
of a loop {lean}`γ` at {lean}`b` is homotopic to transporting along {lean}`γ` and then including the
fibre. -/
theorem actLoop_comp_preimageFiberIncl_homotopic (γ : Path b b) :
    ((Fiber.actLoop γ.toMooreLoop).comp (preimageFiberIncl p b)).Homotopic
      ((preimageFiberIncl p b).comp (Λ.transport γ)) :=
  ⟨Λ.fiberActHomotopy γ⟩

end LiftingFunction

end TauCeti
