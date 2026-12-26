/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.MappingSpace.Based
public import TauCeti.Topology.MappingSpace.Group
import TauCeti.Topology.Circle.Arc
import scripts.DocRoles

set_option doc.verso true

/-!
# Based maps into the circle from a simply connected compact space

Let $`Y` be a compact, simply connected and locally path-connected space with a basepoint $`y_0`.
Every based map $`f : (Y, y_0) \to (S^1, 1)` lifts uniquely through the covering
{name}`Circle.exp` $`\colon \mathbb{R} \to S^1` to an angle function
$`\theta : Y \to \mathbb{R}` with $`\theta y_0 = 0`
(Mathlib's {name}`IsCoveringMap.existsUnique_continuousMap_lifts`). The lift depends continuously
on $`f` for the compact-open topologies: near a based map $`f_0`, the lift of $`f` is the lift of
$`f_0` plus the principal argument of $`f / f_0`, which is continuous because $`Y` is compact and
$`f / f_0` stays uniformly close to $`1`. So postcomposition with {name}`Circle.exp` is a
homeomorphism $`\operatorname{Map}_*(Y, \mathbb{R}) \simeq_t \operatorname{Map}_*(Y, S^1)`. Since
$`\operatorname{Map}_*(Y, \mathbb{R})` is a linear subspace of $`C(Y, \mathbb{R})`, it is
contractible, and therefore so is $`\operatorname{Map}_*(Y, S^1)`. Combined with the decomposition
$`C(Y, S^1) \simeq_t S^1 \times \operatorname{Map}_*(Y, S^1)` of maps into a topological group,
evaluation at $`y_0` is a homotopy equivalence $`C(Y, S^1) \simeq_h S^1`: this is
{name}`TauCeti.mappingSpaceGroupHomotopyEquiv` applied to y₀ for {forward_lean}`G = Circle`, whose
contractibility hypothesis {forward}`Circle.contractibleSpace_basedMap` supplies.

For $`Y = S^2` this is the statement that $`\operatorname{Map}_*(S^2, S^1)`, a model of
$`\Omega^2S^1`, is contractible and that
$`\operatorname{Map}(S^2, S^1) \simeq S^1 \times \operatorname{Map}_*(S^2, S^1)` is homotopy
equivalent to $`S^1`.

## Main declarations

* {forward}`Circle.basedMapLift`: the angle function of a based circle-valued map, characterized by
  {forward}`Circle.exp_basedMapLift_apply` and {forward}`Circle.eq_basedMapLift`.
* {forward}`Circle.continuous_basedMapLift`: the angle function depends continuously on the map.
* {forward}`Circle.basedMapExpHomeomorph`:
  $`\operatorname{Map}_*(Y, \mathbb{R}) \simeq_t \operatorname{Map}_*(Y, S^1)`, postcomposition with
  {name}`Circle.exp`.
* {forward}`Circle.contractibleSpace_basedMap`: $`\operatorname{Map}_*(Y, S^1)` is contractible.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Proposition 1.33.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.
-/

public section

noncomputable section

open Topology TauCeti

namespace Circle

variable {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  {y₀ : Y}

section Lift

private theorem existsUnique_basedMapLift (f : BasedMap Y Circle y₀ 1) :
    ∃! θ : C(Y, ℝ), θ y₀ = 0 ∧ exp ∘ θ = f.val :=
  isCoveringMap_exp.existsUnique_continuousMap_lifts f.val y₀ 0 (by rw [exp_zero, f.property])

/-- The *angle function* of a based map $`f : (Y, y_0) \to (S^1, 1)` on a simply connected, locally
path-connected space: the unique continuous $`\theta : Y \to \mathbb{R}` with $`\theta y_0 = 0` and
{name}`Circle.exp` $`(\theta(y)) = f(y)` for every $`y`. -/
def basedMapLift (f : BasedMap Y Circle y₀ 1) : BasedMap Y ℝ y₀ 0 :=
  ⟨(existsUnique_basedMapLift f).exists.choose, (existsUnique_basedMapLift f).exists.choose_spec.1⟩

/-- The angle function of {lean}`f` lifts {lean}`f` through {name}`Circle.exp`. -/
@[simp]
theorem exp_basedMapLift_apply (f : BasedMap Y Circle y₀ 1) (y : Y) :
    exp ((basedMapLift f).val y) = f.val y :=
  congr_fun (existsUnique_basedMapLift f).exists.choose_spec.2 y

/-- A based angle function of {lean}`f` is the angle function of {lean}`f`. -/
theorem eq_basedMapLift {f : BasedMap Y Circle y₀ 1} {θ : BasedMap Y ℝ y₀ 0}
    (h : ∀ y, exp (θ.val y) = f.val y) : θ = basedMapLift f :=
  Subtype.ext <| (existsUnique_basedMapLift f).unique ⟨θ.property, funext h⟩
    ⟨(basedMapLift f).property, funext (exp_basedMapLift_apply f)⟩

/-- The angle function of the based map {lean}`fun y ↦ Circle.exp (θ.val y)` is {lean}`θ`. -/
@[simp]
theorem basedMapLift_map_exp (θ : BasedMap Y ℝ y₀ 0) :
    basedMapLift (BasedMap.map exp exp_zero θ) = θ :=
  (eq_basedMapLift fun _ ↦ (BasedMap.map_apply _ _ _ _).symm).symm

/-- Postcomposing the angle function of {lean}`f` with {name}`Circle.exp` gives back {lean}`f`. -/
@[simp]
theorem map_exp_basedMapLift (f : BasedMap Y Circle y₀ 1) :
    BasedMap.map exp exp_zero (basedMapLift f) = f :=
  Subtype.ext <| ContinuousMap.ext fun y ↦ by
    rw [BasedMap.map_apply, exp_basedMapLift_apply]

end Lift

section Continuity

/-- Near {lean}`f₀`, the angle function of {lean}`f` is that of {lean}`f₀` plus the principal
argument of $`f / f_0`, as long as $`f / f_0` avoids $`-1`. -/
private theorem basedMapLift_apply_eq_add_arg {f₀ f : BasedMap Y Circle y₀ 1}
    (hf : ∀ y, f.val y * (f₀.val y)⁻¹ ≠ -1) (y : Y) :
    (basedMapLift f).val y =
      (basedMapLift f₀).val y + Complex.arg (f.val y * (f₀.val y)⁻¹ : Circle) := by
  have hcont : Continuous fun y ↦ Complex.arg (f.val y * (f₀.val y)⁻¹ : Circle) :=
    continuous_iff_continuousAt.2 fun y ↦ (continuousAt_arg (hf y)).comp
      (f := fun y ↦ f.val y * (f₀.val y)⁻¹) (by fun_prop : Continuous _).continuousAt
  let θ : BasedMap Y ℝ y₀ 0 := ⟨(basedMapLift f₀).val + ⟨_, hcont⟩, by
    simp [(basedMapLift f₀).property, f.property, f₀.property]⟩
  have hθ : θ = basedMapLift f := eq_basedMapLift fun y ↦ by
    simp only [θ, add_apply, ContinuousMap.coe_mk, exp_add,
      exp_basedMapLift_apply, exp_arg]
    rw [mul_comm (f.val y), mul_inv_cancel_left]
  -- the value of `θ` at `y` is the right-hand side by construction
  rw [← hθ]
  rfl

end Continuity

section Compact

variable [CompactSpace Y]

/-- The *angle function depends continuously on the map*: for a compact, simply connected and
locally path-connected space {lean}`Y`, the lift
$`\operatorname{Map}_*(Y, S^1) \to \operatorname{Map}_*(Y, \mathbb{R})` through {name}`Circle.exp`
is continuous for the compact-open topologies. -/
theorem continuous_basedMapLift :
    Continuous (basedMapLift : BasedMap Y Circle y₀ 1 → BasedMap Y ℝ y₀ 0) := by
  have h1 : (1 : Circle) ≠ -1 := fun h ↦ by
    have := congrArg ((↑) : Circle → ℂ) h
    norm_num at this
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  refine continuous_iff_continuousAt.2 fun ⟨f₀, y₁⟩ ↦ ?_
  -- the maps `f` with `f / f₀` avoiding `-1` form a neighbourhood of `f₀`, as `Y` is compact
  have hnhds : ∀ᶠ f : BasedMap Y Circle y₀ 1 in 𝓝 f₀,
      ∀ y, f.val y * (f₀.val y)⁻¹ ≠ -1 := by
    have hc : Continuous fun f : BasedMap Y Circle y₀ 1 ↦ f.val * f₀.val⁻¹ :=
      continuous_subtypeVal.mul continuous_const
    filter_upwards [hc.continuousAt.eventually (ContinuousMap.eventually_mapsTo isCompact_univ
      isOpen_ne fun y _ ↦ by
        simpa only [mul_inv_cancel, one_apply, Set.mem_ofPred_eq] using h1)]
      with f hf y
    exact hf (Set.mem_univ y)
  -- on that neighbourhood the angle function is given by `basedMapLift_apply_eq_add_arg`
  refine ContinuousAt.congr ?_ ((hnhds.prod_inl_nhds y₁).mono fun p hp ↦
    (basedMapLift_apply_eq_add_arg hp p.2).symm)
  have hev : Continuous fun p : BasedMap Y Circle y₀ 1 × Y ↦ p.1.val p.2 * (f₀.val p.2)⁻¹ :=
    (continuous_eval.comp (continuous_subtypeVal.prodMap continuous_id)).mul
      (f₀.val.continuous.comp continuous_snd).inv
  refine ((basedMapLift f₀).val.continuous.comp continuous_snd).continuousAt.add
    (ContinuousAt.comp (g := fun w : Circle ↦ Complex.arg w) ?_ hev.continuousAt)
  simpa only [mul_inv_cancel] using continuousAt_arg h1

/-- *Based maps into the circle are based angle functions.* For a compact, simply connected and
locally path-connected space {lean}`Y`, postcomposition with {name}`Circle.exp` is a homeomorphism
$`\operatorname{Map}_*(Y, \mathbb{R}) \simeq_t \operatorname{Map}_*(Y, S^1)`, with inverse the angle
function {name}`Circle.basedMapLift`. -/
def basedMapExpHomeomorph (y₀ : Y) : BasedMap Y ℝ y₀ 0 ≃ₜ BasedMap Y Circle y₀ 1 where
  toFun := BasedMap.map exp exp_zero
  invFun := basedMapLift
  left_inv := basedMapLift_map_exp
  right_inv := map_exp_basedMapLift
  continuous_toFun := BasedMap.continuous_map _ _
  continuous_invFun := continuous_basedMapLift

/-- {name}`Circle.basedMapExpHomeomorph` postcomposes with {name}`Circle.exp`. -/
@[simp]
theorem basedMapExpHomeomorph_apply_val_apply (θ : BasedMap Y ℝ y₀ 0) (y : Y) :
    (basedMapExpHomeomorph y₀ θ).val y = exp (θ.val y) :=
  BasedMap.map_apply _ _ _ _

/-- The inverse of {name}`Circle.basedMapExpHomeomorph` is the angle function. -/
@[simp]
theorem basedMapExpHomeomorph_symm_apply (f : BasedMap Y Circle y₀ 1) :
    (basedMapExpHomeomorph y₀).symm f = basedMapLift f :=
  (rfl)

/-- *$`\operatorname{Map}_*(Y, S^1)` is contractible* for a compact, simply connected and locally
path-connected space {lean}`Y`. For $`Y = S^2` this is the contractibility of
$`\operatorname{Map}_*(S^2, S^1)`, a model of $`\Omega^2S^1`. -/
instance contractibleSpace_basedMap (y₀ : Y) : ContractibleSpace (BasedMap Y Circle y₀ 1) := by
  -- `Map_*(Y, ℝ)` is a linear subspace of `C(Y, ℝ)`, hence contractible
  have hconv : Convex ℝ {θ : C(Y, ℝ) | θ y₀ = 0} := by
    intro θ hθ η hη a b _ _ _
    simp_all
  -- the set `{θ | θ y₀ = 0}` coerces to the subtype `{θ // θ y₀ = 0}`, which is
  -- `BasedMap Y ℝ y₀ 0` by definition, so the convex set's contractibility is that of `Map_*(Y, ℝ)`
  have : ContractibleSpace (BasedMap Y ℝ y₀ 0) :=
    hconv.contractibleSpace ⟨0, zero_apply y₀⟩
  exact (basedMapExpHomeomorph y₀).symm.contractibleSpace

end Compact

end Circle
