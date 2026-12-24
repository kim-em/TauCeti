/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.NormSq
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Analysis.Calculus.Morse.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic model of a Morse critical point and the saddle of the plane

On a product $`E \times F` of finite-dimensional real inner product spaces, with its self-model, the
function $`q (u, v) = -\|u\|^2 + \|v\|^2` is the model of a nondegenerate critical point of index
$`\dim E`, in the normalization of a normalized Morse chart,
$`f = f(p) - \sum_{i<\lambda} y_i^2 + \sum_{i\ge\lambda} y_i^2`, which has no factor $`1/2`. This
file reads off its critical data as a function on a manifold.

* *The model.* The origin is the only critical point of $`q`
  ({forward}`TauCeti.criticalPoints_neg_norm_sq_add_norm_sq`), so $`q` has one critical point
  ({forward}`TauCeti.totalCriticalCount_neg_norm_sq_add_norm_sq`), and it is nondegenerate, so $`q`
  is a Morse function ({forward}`TauCeti.isMorse_neg_norm_sq_add_norm_sq`). Its critical Hessian is
  $`((u, v), (u', v')) \mapsto -2 \langle u, u' \rangle + 2 \langle v, v' \rangle`
  ({forward}`TauCeti.criticalHessian_neg_norm_sq_add_norm_sq_apply`) and its Morse index is
  $`\dim E` ({forward}`TauCeti.manifoldMorseIndex_neg_norm_sq_add_norm_sq`), so its only critical
  point is counted in index $`\dim E` ({forward}`TauCeti.criticalCount_neg_norm_sq_add_norm_sq`).
  Its negative $`(u, v) \mapsto \|u\|^2 - \|v\|^2` has Morse index $`\dim F`
  ({forward}`TauCeti.manifoldMorseIndex_norm_sq_sub_norm_sq`), so the indices of the model and of
  its negative add up to $`\dim E + \dim F`.
* *The saddle of the plane.* For $`E = F = \mathbb{R}` this is $`f (x, y) = -x^2 + y^2` on
  $`\mathbb{R} \times \mathbb{R}`. Its only critical point is the origin
  ({forward}`TauCeti.criticalPoints_neg_sq_add_sq`), so it has one critical point
  ({forward}`TauCeti.totalCriticalCount_neg_sq_add_sq`), which is nondegenerate
  ({forward}`TauCeti.isMorse_neg_sq_add_sq`). In the coordinates of the plane its Hessian is
  $`\operatorname{diag}(-2, 2)`, the bilinear form $`(v, w) \mapsto -2 v_1 w_1 + 2 v_2 w_2`
  ({forward}`TauCeti.criticalHessian_neg_sq_add_sq_apply`), and its Morse index is $`1`
  ({forward}`TauCeti.manifoldMorseIndex_neg_sq_add_sq`). Its negative $`x^2 - y^2` has Morse index
  $`1` as well ({forward}`TauCeti.manifoldMorseIndex_sq_sub_sq`): the indices of $`f` and $`-f` are
  both $`1` and add up to the dimension $`2`.

At a nondegenerate critical point the Morse indices of a function and of its negative always add up
to the dimension
({name (full := TauCeti.IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank)}`manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank`,
in the namespace {name}`TauCeti.IsManifoldNondegenerateCriticalPoint`). In the plane the saddle
splits the dimension $`2` as $`1 + 1`; the bowl $`x^2 + y^2`, which splits it as $`0 + 2`, is in
{module -checked}`TauCeti.Geometry.Manifold.Morse.Examples.Bowl`.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §2, Lemma 2.2 (the Morse lemma), whose normal form this model is.
-/

public section

open Set Module
open scoped Manifold RealInnerProductSpace

namespace TauCeti

/-! ### The model on a product of inner product spaces -/

section Model

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- *The origin is the only critical point* of the model $`(u, v) \mapsto -\|u\|^2 + \|v\|^2`. -/
@[simp]
theorem criticalPoints_neg_norm_sq_add_norm_sq :
    criticalPoints 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) = {0} := by
  ext p
  rw [mem_criticalPoints_iff_fderiv_eq_zero, fderiv_neg_norm_sq_add_norm_sq_eq_zero_iff,
    mem_singleton_iff]

/-- The model $`(u, v) \mapsto -\|u\|^2 + \|v\|^2` has exactly one critical point. -/
@[simp]
theorem totalCriticalCount_neg_norm_sq_add_norm_sq :
    totalCriticalCount 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) = 1 := by
  rw [totalCriticalCount_def, criticalPoints_neg_norm_sq_add_norm_sq, encard_singleton]

/-- *The critical Hessian of the model* $`(u, v) \mapsto -\|u\|^2 + \|v\|^2` is
$`((u, v), (u', v')) \mapsto -2 \langle u, u' \rangle + 2 \langle v, v' \rangle` at every point. -/
theorem criticalHessian_neg_norm_sq_add_norm_sq_apply (p v w : E × F) :
    criticalHessian 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) p v w =
      -2 * ⟪v.1, w.1⟫ + 2 * ⟪v.2, w.2⟫ := by
  rw [criticalHessian_modelSpace]
  exact fderiv_fderiv_neg_norm_sq_add_norm_sq_apply p v w

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- *The model $`(u, v) \mapsto -\|u\|^2 + \|v\|^2` is a Morse function*: its only critical point,
the origin, is nondegenerate. -/
theorem isMorse_neg_norm_sq_add_norm_sq :
    IsMorse 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  refine isMorse_modelSpace_iff.2 ⟨((contDiff_norm_sq ℝ).comp contDiff_fst).neg.add
    ((contDiff_norm_sq ℝ).comp contDiff_snd), hasNondegenerateCriticalPointsOn_iff.2
      fun p _ hp ↦ ?_⟩
  rw [fderiv_neg_norm_sq_add_norm_sq_eq_zero_iff.1 hp]
  exact isNondegenerateCriticalPoint_neg_norm_sq_add_norm_sq

/-- *The model $`(u, v) \mapsto -\|u\|^2 + \|v\|^2` has Morse index $`\dim E`* at every point. -/
theorem manifoldMorseIndex_neg_norm_sq_add_norm_sq (p : E × F) :
    manifoldMorseIndex 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) p = finrank ℝ E := by
  rw [manifoldMorseIndex_modelSpace, morseIndex_neg_norm_sq_add_norm_sq]

/-- The only critical point of the model $`(u, v) \mapsto -\|u\|^2 + \|v\|^2` has index $`\dim E`:
the critical count is $`1` in index $`\dim E` and $`0` in every other index. -/
theorem criticalCount_neg_norm_sq_add_norm_sq (j : ℕ) :
    criticalCount 𝓘(ℝ, E × F) (fun p : E × F ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) j =
      if j = finrank ℝ E then 1 else 0 := by
  rw [criticalCount_def, criticalPoints_neg_norm_sq_add_norm_sq]
  simp only [manifoldMorseIndex_neg_norm_sq_add_norm_sq]
  split_ifs with hj
  · simp [hj]
  · simp [Ne.symm hj]

/-- *The negative $`(u, v) \mapsto \|u\|^2 - \|v\|^2` of the model has Morse index $`\dim F`* at
every point. -/
theorem manifoldMorseIndex_norm_sq_sub_norm_sq (p : E × F) :
    manifoldMorseIndex 𝓘(ℝ, E × F) (fun p : E × F ↦ ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) p = finrank ℝ F := by
  obtain ⟨u, v⟩ := p
  have h : (fun p : E × F ↦ ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) =
      (fun u : E ↦ ‖u‖ ^ 2) ∘ Prod.fst + (fun v : F ↦ -‖v‖ ^ 2) ∘ Prod.snd := by
    ext p
    simp [sub_eq_add_neg]
  rw [manifoldMorseIndex_modelSpace, h, morseIndex_comp_fst_add_comp_snd
    (contDiff_norm_sq ℝ).contDiffAt (contDiff_norm_sq ℝ).neg.contDiffAt, morseIndex_norm_sq,
    morseIndex_neg_norm_sq, zero_add]

end Model

/-! ### The saddle of the plane -/

section Plane

/-- The saddle $`-x^2 + y^2` of the plane is the model $`(u, v) \mapsto -\|u\|^2 + \|v\|^2` on
$`\mathbb{R} \times \mathbb{R}`. -/
private theorem neg_sq_add_sq_eq :
    (fun p : ℝ × ℝ ↦ -p.1 ^ 2 + p.2 ^ 2) = fun p : ℝ × ℝ ↦ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  ext p
  simp [Real.norm_eq_abs, sq_abs]

/-- *The origin is the only critical point of the saddle* $`-x^2 + y^2` of the plane. -/
@[simp]
theorem criticalPoints_neg_sq_add_sq :
    criticalPoints 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ -p.1 ^ 2 + p.2 ^ 2) = {0} := by
  rw [neg_sq_add_sq_eq, criticalPoints_neg_norm_sq_add_norm_sq]

/-- The saddle $`-x^2 + y^2` of the plane has exactly one critical point. -/
@[simp]
theorem totalCriticalCount_neg_sq_add_sq :
    totalCriticalCount 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ -p.1 ^ 2 + p.2 ^ 2) = 1 := by
  rw [neg_sq_add_sq_eq, totalCriticalCount_neg_norm_sq_add_norm_sq]

/-- The saddle $`-x^2 + y^2` of the plane is a Morse function. -/
theorem isMorse_neg_sq_add_sq : IsMorse 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ -p.1 ^ 2 + p.2 ^ 2) := by
  rw [neg_sq_add_sq_eq]
  exact isMorse_neg_norm_sq_add_norm_sq

/-- *The saddle $`-x^2 + y^2` of the plane has Morse index $`1`.* -/
theorem manifoldMorseIndex_neg_sq_add_sq (p : ℝ × ℝ) :
    manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ -p.1 ^ 2 + p.2 ^ 2) p = 1 := by
  rw [neg_sq_add_sq_eq, manifoldMorseIndex_neg_norm_sq_add_norm_sq, finrank_self]

/-- *The Hessian of the saddle $`-x^2 + y^2` of the plane is $`\operatorname{diag}(-2, 2)`*: at
every point it is the bilinear form $`(v, w) \mapsto -2 v_1 w_1 + 2 v_2 w_2` in the coordinates of
$`\mathbb{R} \times \mathbb{R}`. -/
theorem criticalHessian_neg_sq_add_sq_apply (p v w : ℝ × ℝ) :
    criticalHessian 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ -p.1 ^ 2 + p.2 ^ 2) p v w =
      -2 * (v.1 * w.1) + 2 * (v.2 * w.2) := by
  rw [neg_sq_add_sq_eq, criticalHessian_neg_norm_sq_add_norm_sq_apply]
  simp [mul_comm]

/-- *The negative $`x^2 - y^2` of the saddle of the plane has Morse index $`1`*, like the saddle
itself. -/
theorem manifoldMorseIndex_sq_sub_sq (p : ℝ × ℝ) :
    manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) p = 1 := by
  have h : (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) = fun p : ℝ × ℝ ↦ ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by
    ext p
    simp [Real.norm_eq_abs, sq_abs]
  rw [h, manifoldMorseIndex_norm_sq_sub_norm_sq, finrank_self]

end Plane

end TauCeti
