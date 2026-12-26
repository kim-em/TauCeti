/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import TauCeti.Topology.Instances.AddCircle.Cover
import scripts.DocRoles

set_option doc.verso true

/-!
# The translation flow of the circle {forward_lean}`AddCircle (p : ℝ)`

The real line acts on the circle $`\operatorname{AddCircle}(p) = \mathbb{R} / p\mathbb{Z}` by
translation: time $`t` moves $`x` to $`x + [t]`. This is a flow of $`\mathbb{R}` on the circle
({forward_lean}`AddCircle.translationFlow p`), periodic with period $`p`: the time-$`t` map fixes a
point, equivalently is the identity, exactly when $`t` is an integer multiple of $`p`.
Multiplication by an integer $`k` intertwines time $`t` with time $`k t`, and the covering map
{forward_lean}`AddCircle (p : ℝ) → AddCircle (q : ℝ)`, for $`p` a multiple of $`q`, intertwines the
two flows at equal times.

These facts need no smooth structure and no positivity of $`p`. For positive $`p`, the smoothness
of the flow and its generator, the unit vector field $`\partial_t`, are developed in
{module -checked}`TauCeti.Geometry.Manifold.VectorField.AddCircle`.

## Main definitions

* {forward_lean}`AddCircle.translationFlow p`: the flow $`(t, x) \mapsto x + [t]` of $`\mathbb{R}`
  on {forward_lean}`AddCircle (p : ℝ)`.

## Main results

* {forward}`AddCircle.translationFlow_eq_add_right`: the time-$`t` map is the translation by $`[t]`.
* {forward}`AddCircle.translationFlow_apply_eq_self_iff`,
  {forward}`AddCircle.translationFlow_eq_id_iff`, {forward}`AddCircle.translationFlow_add_period`:
  the time-$`t` map fixes a point, equivalently is the identity, exactly when $`t \in p\mathbb{Z}`;
  in particular the flow has period $`p`.
* {forward}`AddCircle.zsmul_translationFlow`, {forward}`AddCircle.coverMap_translationFlow`: the
  integer multiplications and covering maps intertwine the translation flows, rescaling time by $`k`
  and $`1` respectively.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 9 (flows and their infinitesimal generators).
-/

public section

noncomputable section

namespace AddCircle

variable (p : ℝ)

/-- The translation flow of the circle {lean}`AddCircle p`: time $`t` moves $`x` to $`x + [t]`. -/
def translationFlow : Flow ℝ (AddCircle p) where
  toFun t x := x + (t : AddCircle p)
  cont' := continuous_snd.add (continuous_quotient_mk'.comp continuous_fst)
  map_add' t s x := by
    rw [coe_add]
    abel
  map_zero' x := by simp

/-- The translation flow at time {lean}`t` adds the class of {lean}`t`. -/
@[simp]
theorem translationFlow_apply (t : ℝ) (x : AddCircle p) :
    translationFlow p t x = x + (t : AddCircle p) :=
  (rfl)

/-- The time-{lean}`t` map of the translation flow is the translation by the class of {lean}`t`. -/
theorem translationFlow_eq_add_right (t : ℝ) :
    translationFlow p t = (· + (t : AddCircle p)) :=
  (rfl)

/-- The time-{lean}`t` map of the translation flow fixes the point {lean}`x` exactly when {lean}`t`
is an integer multiple of the period {lean}`p`. -/
theorem translationFlow_apply_eq_self_iff {t : ℝ} {x : AddCircle p} :
    translationFlow p t x = x ↔ t ∈ AddSubgroup.zmultiples p := by
  rw [translationFlow_apply, add_eq_left, coe_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]

/-- The time-{lean}`t` map of the translation flow is the identity exactly when {lean}`t` is an
integer multiple of the period {lean}`p`. -/
theorem translationFlow_eq_id_iff {t : ℝ} :
    translationFlow p t = id ↔ t ∈ AddSubgroup.zmultiples p :=
  ⟨fun h ↦ (translationFlow_apply_eq_self_iff p).1 (congrFun h 0),
    fun h ↦ funext fun _ ↦ (translationFlow_apply_eq_self_iff p).2 h⟩

/-- The translation flow has period {lean}`p`. -/
@[simp]
theorem translationFlow_add_period (t : ℝ) :
    translationFlow p (t + p) = translationFlow p t := by
  funext x
  simp

/-- Multiplication by an integer {lean}`k` intertwines the time-{lean}`t` translation of
{lean}`AddCircle p` with the time-$`k t` translation. -/
theorem zsmul_translationFlow (k : ℤ) (t : ℝ) (x : AddCircle p) :
    k • translationFlow p t x = translationFlow p (k * t) (k • x) := by
  rw [translationFlow_apply, translationFlow_apply, smul_add, ← coe_zsmul, zsmul_eq_mul]

/-- For {lean}`p` an integer multiple of {lean}`q`, the covering map
{lean}`AddCircle p → AddCircle q` intertwines the translation flows of the two circles at equal
times. -/
theorem coverMap_translationFlow {q : ℝ} (h : p ∈ AddSubgroup.zmultiples q)
    (t : ℝ) (x : AddCircle p) :
    coverMap h (translationFlow p t x) = translationFlow q t (coverMap h x) := by
  rw [translationFlow_apply, map_add, coverMap_coe, translationFlow_apply]

end AddCircle
