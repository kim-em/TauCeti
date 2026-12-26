/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The inclusion $`\mathrm{RP}^n \subseteq \mathrm{RP}^{n+1}`

Appending a zero last coordinate is Mathlib's linear isometry
$`\mathbb{R}^{n+1} \to \mathbb{R}^{n+2}`, the zero extension
{name}`LinearIsometry.piLpExtendByZero` (with $`p = 2` over $`\mathbb{R}`) along
{name}`Fin.castLE`. It carries unit vectors to unit vectors
({forward}`TauCeti.RealProjectiveSpace.sphereInclusion`) and commutes with the antipodal map, so it
descends to the sphere-quotient models of real projective space: the inclusion
{forward}`TauCeti.RealProjectiveSpace.inclusion` of $`n`, a map
$`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` and a closed embedding
({forward}`TauCeti.RealProjectiveSpace.isClosedEmbedding_inclusion`). Its image consists of the
classes of the unit vectors whose last coordinate vanishes
({forward}`TauCeti.RealProjectiveSpace.mk_mem_range_inclusion_iff`).

In the CW structure {forward_lean}`TauCeti.RealProjectiveSpace.cwComplex (n + 1)`, the cell of
dimension $`i` is the set of classes of the unit vectors whose last nonzero coordinate is the
$`i`-th. So the cells of dimension at most $`n` make up the image of $`\mathrm{RP}^n`
({forward}`TauCeti.RealProjectiveSpace.skeletonLT_eq_range_inclusion`): $`\mathrm{RP}^{n+1}` is
$`\mathrm{RP}^n` with one cell of dimension $`n + 1` attached.

These inclusions model the finite stages of the CW complex $`\bigcup_n \mathrm{RP}^n`.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.inclusion`: the inclusion
  $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}`.
* {forward}`TauCeti.RealProjectiveSpace.mk_mem_range_inclusion_iff`: its image.
* {forward}`TauCeti.RealProjectiveSpace.skeletonLT_eq_range_inclusion`: $`\mathrm{RP}^n` is the
  $`n`-skeleton of $`\mathrm{RP}^{n+1}`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Chapter 0,
  Example 0.4 ($`\mathrm{RP}^{n+1}` as $`\mathrm{RP}^n` with an $`(n + 1)`-cell attached).
* The construction and its API are adapted from the complex analogue
  {module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Inclusion` (the inclusion
  $`\mathrm{CP}^n \subseteq \mathrm{CP}^{n+1}`).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- Appending a zero last coordinate, $`\mathbb{R}^{n+1} \to \mathbb{R}^{n+2}`, on unit vectors. -/
def sphereInclusion (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  ⟨LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1))) x, by
    rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map, norm_eq_of_mem_sphere]⟩

@[simp]
theorem coe_sphereInclusion (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereInclusion n x : EuclideanSpace ℝ (Fin (n + 2))) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1))) x :=
  (rfl)

@[simp]
theorem sphereInclusion_neg (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereInclusion n (-x) = -sphereInclusion n x :=
  Subtype.ext (LinearIsometry.map_neg _ _)

/-- The only index {lean}`j` of {lean}`Fin (n + 2)` with $`n + 1 \le j` is the last one. -/
private theorem eq_last_of_le (j : Fin (n + 2)) (hj : n + 1 ≤ (j : ℕ)) : j = Fin.last (n + 1) :=
  Fin.ext (by have := j.is_lt; rw [Fin.val_last]; omega)

/-- *The inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}`*, sending the class of a unit vector $`x`
to the class of $`(x, 0)` ({forward}`TauCeti.RealProjectiveSpace.inclusion_mk`). -/
def inclusion : C(RealProjectiveSpace n, RealProjectiveSpace (n + 1)) where
  toFun := RealProjectiveSpace.lift n (fun x ↦ mk (n + 1) (sphereInclusion n x))
    fun x ↦ by rw [sphereInclusion_neg, mk_neg]
  continuous_toFun := (isQuotientMap_mk n).continuous_iff.2 <|
    ((continuous_mk (n + 1)).comp <|
      ((LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1)))).continuous.comp
        continuous_subtypeVal).subtype_mk _).congr fun x ↦
        (RealProjectiveSpace.lift_mk n _ _ x).symm

/-- The inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` sends the class of a unit vector {lean}`x`
to the class of $`(x, 0)`. -/
@[simp]
theorem inclusion_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    inclusion n (mk n x) = mk (n + 1) (sphereInclusion n x) :=
  RealProjectiveSpace.lift_mk n _ _ x

/-- The inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` is injective: if $`(x, 0) = \pm(y, 0)` then
$`x = \pm y`. -/
theorem inclusion_injective : Function.Injective (inclusion n) := by
  intro p q h
  induction p using RealProjectiveSpace.inductionOn with | h x => ?_
  induction q using RealProjectiveSpace.inductionOn with | h y => ?_
  rw [inclusion_mk, inclusion_mk, mk_eq_mk_iff, ← sphereInclusion_neg] at h
  have hinj : Function.Injective (sphereInclusion n) := fun x y hxy ↦ Subtype.ext
    ((LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1)))).injective
      (congrArg Subtype.val hxy))
  exact (mk_eq_mk_iff n x y).2 (h.imp (fun h ↦ hinj h) fun h ↦ hinj h)

/-- The inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` is a closed embedding. -/
theorem isClosedEmbedding_inclusion : IsClosedEmbedding (inclusion n) :=
  (inclusion n).continuous.isClosedEmbedding (inclusion_injective n)

/-- *The image of $`\mathrm{RP}^n` in $`\mathrm{RP}^{n+1}`* consists of the classes of the unit
vectors whose last coordinate vanishes. -/
theorem mk_mem_range_inclusion_iff (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    mk (n + 1) y ∈ range (inclusion n) ↔
      (y : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    induction p using RealProjectiveSpace.inductionOn with | h x => ?_
    rw [inclusion_mk, eq_comm, mk_eq_mk_iff] at hp
    rcases hp with rfl | rfl
    · exact EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le _ _ (Fin.val_last _).ge
    · rw [coe_neg_sphere, PiLp.neg_apply, neg_eq_zero, coe_sphereInclusion]
      exact EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le _ _ (Fin.val_last _).ge
  · intro hy
    have hv := EuclideanSpace.piLpExtendByZero_castLEEmb_take (Nat.le_succ (n + 1)) fun j hj ↦ by
      rwa [eq_last_of_le n j hj]
    refine ⟨mk n ⟨EuclideanSpace.take (Nat.le_succ (n + 1)) y, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm,
        ← (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb (Nat.le_succ (n + 1)))).norm_map,
        hv, norm_eq_of_mem_sphere]
    · rw [inclusion_mk]
      exact congrArg (mk (n + 1)) (Subtype.ext hv)

/-- *$`\mathrm{RP}^n` is the {lean}`n`-skeleton of $`\mathrm{RP}^{n+1}`*: the cells of
$`\mathrm{RP}^{n+1}` of dimension at most {lean}`n` make up the image of the inclusion
$`\mathrm{RP}^n \to \mathrm{RP}^{n+1}`. -/
theorem skeletonLT_eq_range_inclusion :
    letI := cwComplex (n + 1)
    (skeletonLT (univ : Set (RealProjectiveSpace (n + 1))) (n + 1) :
      Set (RealProjectiveSpace (n + 1))) = range (inclusion n) := by
  let := cwComplex (n + 1)
  ext p
  obtain ⟨y, rfl⟩ := mk_surjective (n + 1) p
  rw [← Nat.cast_succ, mk_mem_skeletonLT_cwComplex_iff, mk_mem_range_inclusion_iff]
  refine ⟨fun hy ↦ hy _ (Fin.val_last _).ge, fun hy j hj ↦ ?_⟩
  rwa [eq_last_of_le n j hj]

end TauCeti.RealProjectiveSpace
