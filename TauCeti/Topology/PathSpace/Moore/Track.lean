/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.PathSpace.Moore.Between.Basic
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.PathSpace.Moore.Truncate
import scripts.DocRoles

set_option doc.verso true

/-!
# Switching between homotopic maps along a Moore path

Let $`H` be a homotopy from $`\theta_0 : B \to X` to $`\theta_1 : B \to X`. The *track* of $`H` at a
point $`b` ({forward}`ContinuousMap.Homotopy.mooreTrack`) is the path $`t \mapsto H (t, b)` from
$`\theta_0 b` to $`\theta_1 b`, as a Moore path of length one; it depends continuously on $`b`.

A Moore path $`\gamma` in $`B` and a time $`\tau` give the Moore path in $`X`

$`\theta_0 \circ \gamma|[0, \tau]`, then the track of $`H` at $`\gamma \tau`, then
$`\theta_1 \circ \gamma|[\tau, \infty)`

({forward}`TauCeti.MoorePath.mapSplit`): the image of $`\gamma` under $`\theta_0` up to time $`\tau`
and under $`\theta_1` from then on, joined by the track of the homotopy. It runs from
$`\theta_0 (\gamma 0)` to $`\theta_1` of the target of $`\gamma` and depends continuously on the
path and the time ({forward}`Continuous.moorePath_mapSplit`). At time $`0` it is the track at the
source followed by $`\theta_1 \circ \gamma`, and at time the length {name}`TauCeti.MoorePath.length`
of $`\gamma` it is $`\theta_0 \circ \gamma` followed by the track at the target.

Since Moore concatenation is strictly associative, splitting a concatenation $`\alpha \cdot \beta`
inside one of its two pieces splits that piece and maps the other one whole:

* $`\operatorname{mapSplit}(\alpha \cdot \beta, \operatorname{length}(\alpha) + u) = (\theta_0 \circ \alpha) \cdot \operatorname{mapSplit}(\beta, u)`
  ({forward}`TauCeti.MoorePath.mapSplit_trans_length_add`);
* $`\operatorname{mapSplit}(\alpha \cdot \beta, \tau) = \operatorname{mapSplit}(\alpha, \tau) \cdot (\theta_1 \circ \beta)`
  for $`\tau \le \operatorname{length}(\alpha)` ({forward}`TauCeti.MoorePath.mapSplit_trans_of_le`).

These are the multiplicativity laws that make the paths of trajectories with a marked time, mapped
by $`\theta_0` before the mark and by $`\theta_1` after it, compatible with breaking, as in the
continuation cocycles comparing the twisting cocycles built from homotopic collapse maps.

Tracks and splitting are natural in the target: if the homotopy $`H'` is $`H` followed by a map
$`g`, the track of $`H'` is the track of $`H` mapped by $`g`
({forward}`ContinuousMap.Homotopy.map_mooreTrack`), and so is the splitting along $`H'`
({forward}`TauCeti.MoorePath.map_mapSplit`).

## Main definitions

* {forward}`ContinuousMap.Homotopy.mooreTrack`: the track $`t \mapsto H (t, b)` of a homotopy at a
  point.
* {forward}`ContinuousMap.Homotopy.mooreTrackLoop`: the track at a point which both maps send to
  $`x`, as a Moore loop at $`x`.
* {forward}`ContinuousMap.Homotopy.mooreTrackPath`: the track at a point which the two maps send to
  $`x_0` and to $`x_1`, as a Moore path from $`x_0` to $`x_1`.
* {forward}`TauCeti.MoorePath.mapSplit`: a Moore path mapped by $`\theta_0` before a time and by
  $`\theta_1` after it.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6.
-/

public section

noncomputable section

open scoped NNReal
open Set

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {θ₀ θ₁ : C(B, X)}

namespace ContinuousMap.Homotopy

/-- The *track* of a homotopy {lean}`H` from {lean}`θ₀` to {lean}`θ₁` at a point $`b`: the path
$`t \mapsto H (t, b)` from $`\theta_0 b` to $`\theta_1 b`, as a Moore path of length one. It depends
continuously on $`b`. -/
def mooreTrack (H : θ₀.Homotopy θ₁) : C(B, TauCeti.MoorePath X) where
  toFun b := (H.evalAt b).toMoorePath
  continuous_toFun := by
    simp only [Path.toMoorePath_eq_ofUnitPath]
    refine TauCeti.MoorePath.continuous_ofUnitPath.comp <|
      ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [Function.uncurry_def, Path.coe_toContinuousMap, evalAt_apply]
    fun_prop

variable (H : θ₀.Homotopy θ₁) (b : B)

/-- The track of a homotopy at a point is the path {name}`ContinuousMap.Homotopy.evalAt` it traces,
as a Moore path. -/
theorem mooreTrack_eq_toMoorePath : H.mooreTrack b = (H.evalAt b).toMoorePath :=
  (rfl)

@[simp]
theorem mooreTrack_apply (t : ℝ≥0) : H.mooreTrack b t = H (projIcc 0 1 zero_le_one t, b) := by
  rw [mooreTrack_eq_toMoorePath, Path.toMoorePath_eq_ofUnitPath, TauCeti.MoorePath.ofUnitPath_apply,
    Path.coe_toContinuousMap, evalAt_apply]

@[simp]
theorem length_mooreTrack : (H.mooreTrack b).length = 1 := by
  rw [mooreTrack_eq_toMoorePath, Path.length_toMoorePath]

@[simp]
theorem source_mooreTrack : (H.mooreTrack b).source = θ₀ b := by
  rw [mooreTrack_eq_toMoorePath, Path.source_toMoorePath]

@[simp]
theorem target_mooreTrack : (H.mooreTrack b).target = θ₁ b := by
  rw [mooreTrack_eq_toMoorePath, Path.target_toMoorePath]

/-- The *track loop* of a homotopy {lean}`H` from {lean}`θ₀` to {lean}`θ₁` at a point {lean}`b`
which both maps send to {lean}`x`: the track $`t \mapsto H (t, b)`, as a Moore loop at {lean}`x` of
length one. -/
def mooreTrackLoop {b : B} {x : X} (h₀ : θ₀ b = x) (h₁ : θ₁ b = x) : TauCeti.MooreLoopSpace X x :=
  ⟨H.mooreTrack b, by simp [h₀], by simp [h₁]⟩

@[simp]
theorem toMoorePath_mooreTrackLoop {b : B} {x : X} (h₀ : θ₀ b = x) (h₁ : θ₁ b = x) :
    (H.mooreTrackLoop h₀ h₁).toMoorePath = H.mooreTrack b :=
  (rfl)

/-- The *track path* of a homotopy {lean}`H` from {lean}`θ₀` to {lean}`θ₁` at a point {lean}`b`
which {lean}`θ₀` sends to {lean}`x₀` and {lean}`θ₁` to {lean}`x₁`: the track $`t \mapsto H (t, b)`,
as a Moore path from {lean}`x₀` to {lean}`x₁` of length one. -/
def mooreTrackPath {b : B} {x₀ x₁ : X} (h₀ : θ₀ b = x₀) (h₁ : θ₁ b = x₁) :
    TauCeti.MoorePathBetween X x₀ x₁ :=
  ⟨H.mooreTrack b, by simp [h₀], by simp [h₁]⟩

@[simp]
theorem toMoorePath_mooreTrackPath {b : B} {x₀ x₁ : X} (h₀ : θ₀ b = x₀) (h₁ : θ₁ b = x₁) :
    (H.mooreTrackPath h₀ h₁).toMoorePath = H.mooreTrack b :=
  TauCeti.MoorePathBetween.toMoorePath_mk _ _

/-- *The track of a homotopy is natural in the target*: if the homotopy {lean}`H'` is {lean}`H`
followed by {lean}`g`, its track at {lean}`b` is the track of {lean}`H` at {lean}`b` mapped by
{lean}`g`. -/
theorem map_mooreTrack {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' θ₁' : C(B, X')}
    {H' : θ₀'.Homotopy θ₁'} (hH : ∀ p, H' p = g (H p)) :
    (H.mooreTrack b).map g = H'.mooreTrack b :=
  TauCeti.MoorePath.ext (by simp) fun t ↦ by simp [TauCeti.MoorePath.map_apply, hH]

/-- *The track loop of a homotopy is natural in the target*: if the homotopy {lean}`H'` is {lean}`H`
followed by {lean}`g`, its track loop at {lean}`b` is the image under $`\Omega g` (that is,
{name}`TauCeti.MooreLoopSpace.map` applied to {lean}`g`) of the track loop of {lean}`H` at
{lean}`b`. -/
theorem map_mooreTrackLoop {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' θ₁' : C(B, X')}
    {H' : θ₀'.Homotopy θ₁'} (hH : ∀ p, H' p = g (H p)) {b : B} {x : X} {x' : X'} (hg : g x = x')
    (h₀ : θ₀ b = x) (h₁ : θ₁ b = x) (h₀' : θ₀' b = x') (h₁' : θ₁' b = x') :
    TauCeti.MooreLoopSpace.map g hg (H.mooreTrackLoop h₀ h₁) = H'.mooreTrackLoop h₀' h₁' :=
  TauCeti.MooreLoopSpace.ext <| by
    rw [TauCeti.MooreLoopSpace.toMoorePath_map, toMoorePath_mooreTrackLoop,
      toMoorePath_mooreTrackLoop, H.map_mooreTrack b g hH]

end ContinuousMap.Homotopy

namespace TauCeti

namespace MoorePath

/-- A Moore path {lean}`γ` mapped by {lean}`θ₀` up to the time {lean}`τ` and by {lean}`θ₁` from then
on, joined at {lean}`γ τ` by the track of a homotopy {lean}`H` from {lean}`θ₀` to {lean}`θ₁`:
$`\theta_0 \circ \gamma|[0, \tau]`, then {lean}`fun t : unitInterval => H (t, γ τ)`, then
$`\theta_1 \circ \gamma|[\tau, \infty)`. -/
def mapSplit (H : θ₀.Homotopy θ₁) (γ : MoorePath B) (τ : ℝ≥0) : MoorePath X :=
  ((γ.truncate τ).map θ₀).trans ((H.mooreTrack (γ τ)).trans ((γ.drop τ).map θ₁) (by simp))
    (by simp)

variable (H : θ₀.Homotopy θ₁)

theorem mapSplit_def (γ : MoorePath B) (τ : ℝ≥0) :
    γ.mapSplit H τ = ((γ.truncate τ).map θ₀).trans
      ((H.mooreTrack (γ τ)).trans ((γ.drop τ).map θ₁) (by simp)) (by simp) :=
  (rfl)

@[simp]
theorem source_mapSplit (γ : MoorePath B) (τ : ℝ≥0) : (γ.mapSplit H τ).source = θ₀ γ.source := by
  simp [mapSplit]

@[simp]
theorem target_mapSplit (γ : MoorePath B) (τ : ℝ≥0) : (γ.mapSplit H τ).target = θ₁ γ.target := by
  simp [mapSplit]

/-- Splitting a Moore path adds the length one of the track to its length. -/
@[simp]
theorem length_mapSplit (γ : MoorePath B) (τ : ℝ≥0) : (γ.mapSplit H τ).length = γ.length + 1 := by
  simp only [mapSplit, length_trans, length_map, length_truncate, length_drop,
    ContinuousMap.Homotopy.length_mooreTrack]
  rw [add_left_comm, add_comm (min τ γ.length), min_comm τ, tsub_add_min, add_comm]

/-- Split at time $`0`, a Moore path is the track at its source followed by its image under
{lean}`θ₁`. -/
@[simp]
theorem mapSplit_zero (γ : MoorePath B) :
    γ.mapSplit H 0 = (H.mooreTrack γ.source).trans (γ.map θ₁) (by simp) := by
  simp [mapSplit, source_def]

/-- Split at its length, a Moore path is its image under {lean}`θ₀` followed by the track at its
target. -/
@[simp]
theorem mapSplit_length (γ : MoorePath B) :
    γ.mapSplit H γ.length = (γ.map θ₀).trans (H.mooreTrack γ.target) (by simp) := by
  simp [mapSplit, target_def]

/-- Splitting a concatenation inside its second piece maps the first piece by {lean}`θ₀`. -/
@[simp]
theorem mapSplit_trans_length_add (α β : MoorePath B) (h : α.target = β.source) (u : ℝ≥0) :
    (α.trans β h).mapSplit H (α.length + u) =
      (α.map θ₀).trans (β.mapSplit H u) (by simp [h]) := by
  simp only [mapSplit, truncate_trans_length_add, drop_trans_length_add, trans_apply_length_add,
    map_trans]
  exact trans_assoc ..

/-- Splitting a concatenation inside its first piece maps the second piece by {lean}`θ₁`. -/
theorem mapSplit_trans_of_le (α β : MoorePath B) (h : α.target = β.source) {τ : ℝ≥0}
    (hτ : τ ≤ α.length) :
    (α.trans β h).mapSplit H τ = (α.mapSplit H τ).trans (β.map θ₁) (by simp [h]) := by
  simp only [mapSplit, truncate_trans_of_le _ _ _ hτ, drop_trans_of_le _ _ _ hτ,
    trans_apply_of_le _ _ _ hτ, map_trans]
  -- Reassociate `(θ₀ ∘ α|[0, τ]) · ((track · θ₁ ∘ α|[τ, ∞)) · θ₁ ∘ β)` on the right.
  refine Eq.trans ?_ (trans_assoc _ _ _ _ (by simp [h])).symm
  congr 1
  exact (trans_assoc _ _ _ _ (by simp [h])).symm

/-- *Splitting is natural in the target*: if the homotopy {lean}`H'` is {lean}`H` followed by
{lean}`g`, splitting along {lean}`H'` is splitting along {lean}`H` and then mapping by {lean}`g`. -/
theorem map_mapSplit {X' : Type*} [TopologicalSpace X'] (g : C(X, X')) {θ₀' θ₁' : C(B, X')}
    {H' : θ₀'.Homotopy θ₁'} (hH : ∀ p, H' p = g (H p)) (γ : MoorePath B) (τ : ℝ≥0) :
    (γ.mapSplit H τ).map g = γ.mapSplit H' τ := by
  obtain rfl : g.comp θ₀ = θ₀' := ContinuousMap.ext fun b ↦ by simpa using (hH (0, b)).symm
  obtain rfl : g.comp θ₁ = θ₁' := ContinuousMap.ext fun b ↦ by simpa using (hH (1, b)).symm
  simp only [mapSplit_def, map_trans, map_map, H.map_mooreTrack _ g hH]

/-- Splitting is continuous in the path and the time. -/
@[fun_prop]
theorem _root_.Continuous.moorePath_mapSplit {Y : Type*} [TopologicalSpace Y]
    {f : Y → MoorePath B} {g : Y → ℝ≥0} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y ↦ (f y).mapSplit H (g y) := by
  simp only [mapSplit]
  refine ((continuous_map θ₀).comp (hf.moorePath_truncate hg)).moorePath_trans
    ((H.mooreTrack.continuous.comp (hf.moorePath_eval hg)).moorePath_trans
      ((continuous_map θ₁).comp (hf.moorePath_drop hg)) _) _

end MoorePath

end TauCeti
