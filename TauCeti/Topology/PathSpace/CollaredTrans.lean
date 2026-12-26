/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.Topology.PathSpace.Prepend
public import TauCeti.Topology.UnitInterval.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import scripts.DocRoles

set_option doc.verso true

/-!
# Collared concatenation of paths

The concatenation {name}`Path.trans` of two paths $`\gamma_1` and $`\gamma_2` runs through each of
them at double speed, so even when $`\gamma_1` and $`\gamma_2` are smooth it is in general not
smooth where they meet, nor, for loops, where it closes up. The *collared concatenation*
{forward}`Path.collaredTrans` of $`\gamma_1` and $`\gamma_2` reparametrizes it by the
map {forward}`Path.collaredTransReparam` of the unit interval: it runs through $`\gamma_1` as
$`t \mapsto \gamma_1 (\beta (6 t - 1))` on $`[0, 1/2]` and through $`\gamma_2` as
$`t \mapsto \gamma_2 (\beta (6 t - 4))` on $`[1/2, 1]`, with
{forward_lean}`β = Real.smoothTransition` ({forward}`Path.collaredTrans_apply_of_le`,
{forward}`Path.collaredTrans_apply_of_lt`). So it rests at its start, at the junction and at its end
on the collars $`[0, 1/6]`, $`[1/3, 2/3]` and $`[5/6, 1]`, and the collared concatenation of two
smooth loops based at a point is smooth as a periodic map. The collared concatenation of two
constant paths is constant ({forward}`Path.collaredTrans_refl`). On the two halves
$`t \mapsto t / 2` and $`t \mapsto (1 + t) / 2` of the unit interval it runs through $`\gamma_1` and
$`\gamma_2` along $`t \mapsto \beta (3 t - 1)` ({forward}`Path.collaredTrans_apply_half_left`,
{forward}`Path.collaredTrans_apply_half_right`); the same holds for every map of the unit interval
shaped like it, such as a frame along it ({forward}`TauCeti.apply_half_left_of_collaredTrans_shape`,
{forward}`TauCeti.apply_half_right_of_collaredTrans_shape`).

Being a reparametrization, the collared concatenation is joined to the concatenation by the
straight-line reparametrization homotopy {name}`Path.reparamHomotopy`, which is continuous on the
whole path space. Its trace at the concatenation {name}`Path.trans` of $`\gamma_1` and
$`\gamma_2` gives the isomorphism {forward}`Path.collaredTransHom` of $`\gamma_1` and
$`\gamma_2`, a morphism from {name}`Path.trans` of $`\gamma_1` and $`\gamma_2` to
{forward}`Path.collaredTrans` of $`\gamma_1` and $`\gamma_2` in the fundamental groupoid of the
path space, an identity for constant paths ({forward}`Path.collaredTransHom_refl`).

## Main definitions

* {forward_lean}`Path.transReparam f g`: a reparametrization of the unit interval under which the
  concatenation of two paths runs through them along {forward_lean}`Real.smoothTransition ∘ f` and
  {forward_lean}`Real.smoothTransition ∘ g`.
* {forward}`Path.collaredTransReparam`: the reparametrization of the unit interval.
* {forward}`Path.collaredTrans` of $`\gamma_1` and $`\gamma_2`: the collared concatenation of two
  paths.
* {forward}`Path.collaredTransHom` of $`\gamma_1` and $`\gamma_2`: the class joining the
  concatenation to the collared concatenation in the fundamental groupoid of the path space.
-/

public section

noncomputable section

open Set CategoryTheory
open scoped Manifold

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b c : X}

/-- The reparametrization of the unit interval that is $`t \mapsto \beta (f (3 t)) / 2` on
$`[0, 1/2]` and $`t \mapsto (1 + \beta (g (3 t - 2))) / 2` on $`(1/2, 1]`, where
{forward_lean}`β = Real.smoothTransition` ({forward}`Path.coe_transReparam_of_le`,
{forward}`Path.coe_transReparam_of_lt`): the curve concatenation {name}`TauCeti.curveConcat` of
{lean}`fun r ↦ Real.smoothTransition (f r) / 2` and
{lean}`fun r ↦ (1 + Real.smoothTransition (g r)) / 2`. Under it the concatenation
{name}`Path.trans` of two paths $`\gamma_1` and $`\gamma_2` runs through $`\gamma_1` along
$`\beta \circ f` and then through $`\gamma_2` along $`\beta \circ g`, each at triple speed. It
is continuous and fixes $`0` and $`1` when $`\beta \circ f` rests at $`1`
from time $`1` on, $`\beta \circ g` rests at $`0` up to time $`0`, $`\beta (f 0) = 0` and
$`\beta (g 1) = 1` ({forward}`Path.continuous_transReparam`, {forward}`Path.transReparam_zero`,
{forward}`Path.transReparam_one`). -/
def transReparam (f g : ℝ → ℝ) (t : unitInterval) : unitInterval :=
  ⟨TauCeti.curveConcat (fun r ↦ Real.smoothTransition (f r) / 2)
    (fun r ↦ (1 + Real.smoothTransition (g r)) / 2) t, by
    rcases le_or_gt (t : ℝ) 2⁻¹ with ht | ht
    · rw [TauCeti.curveConcat_of_le ht]
      have h₀ := Real.smoothTransition.nonneg (f (3 * t))
      have h₁ := Real.smoothTransition.le_one (f (3 * t))
      constructor <;> linarith
    · rw [TauCeti.curveConcat_of_lt ht]
      have h₀ := Real.smoothTransition.nonneg (g (3 * t - 2))
      have h₁ := Real.smoothTransition.le_one (g (3 * t - 2))
      constructor <;> linarith⟩

variable {f g : ℝ → ℝ}

private theorem coe_transReparam (t : unitInterval) :
    (transReparam f g t : ℝ) = TauCeti.curveConcat (fun r ↦ Real.smoothTransition (f r) / 2)
      (fun r ↦ (1 + Real.smoothTransition (g r)) / 2) t :=
  (rfl)

/-- On $`[0, 1/2]` the reparametrization {lean}`Path.transReparam f g` is
$`t \mapsto \beta (f (3 t)) / 2`. -/
theorem coe_transReparam_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (transReparam f g t : ℝ) = Real.smoothTransition (f (3 * t)) / 2 := by
  rw [coe_transReparam, TauCeti.curveConcat_of_le (by linarith)]

/-- On $`(1/2, 1]` the reparametrization {lean}`Path.transReparam f g` is
$`t \mapsto (1 + \beta (g (3 t - 2))) / 2`. -/
theorem coe_transReparam_of_lt {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    (transReparam f g t : ℝ) = (1 + Real.smoothTransition (g (3 * t - 2))) / 2 := by
  rw [coe_transReparam, TauCeti.curveConcat_of_lt (by linarith)]

/-- The reparametrization {lean}`Path.transReparam f g` is continuous when {lean}`f` and {lean}`g`
are, {lean}`f` is at least $`1` from time $`1` on and {lean}`g` is at most $`0` up to time $`0`. -/
theorem continuous_transReparam (hf : Continuous f) (hg : Continuous g)
    (hf₁ : ∀ r, 1 ≤ r → 1 ≤ f r) (hg₀ : ∀ r ≤ 0, g r ≤ 0) : Continuous (transReparam f g) :=
  ((ContMDiff.curveConcat (I := 𝓘(ℝ, ℝ)) (n := 0) (y := 1 / 2)
    (γ₁ := fun r ↦ Real.smoothTransition (f r) / 2)
    (γ₂ := fun r ↦ (1 + Real.smoothTransition (g r)) / 2)
    (contMDiff_zero_iff.2 ((Real.smoothTransition.continuous.comp hf).div_const 2))
    (contMDiff_zero_iff.2
      ((continuous_const.add (Real.smoothTransition.continuous.comp hg)).div_const 2))
    (fun r hr ↦ by rw [Real.smoothTransition.one_of_one_le (hf₁ r hr)])
    (fun r hr ↦ by
      rw [Real.smoothTransition.zero_of_nonpos (hg₀ r hr)]
      norm_num)).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The reparametrization {lean}`Path.transReparam f g` fixes $`0` when {lean}`f 0 ≤ 0`. -/
theorem transReparam_zero (hf : f 0 ≤ 0) : transReparam f g 0 = 0 :=
  Subtype.ext <| by
    rw [coe_transReparam_of_le (by norm_num), Icc.coe_zero, mul_zero,
      Real.smoothTransition.zero_of_nonpos hf, zero_div]

/-- The reparametrization {lean}`Path.transReparam f g` fixes $`1` when {lean}`1 ≤ g 1`. -/
theorem transReparam_one (hg : 1 ≤ g 1) : transReparam f g 1 = 1 :=
  Subtype.ext <| by
    rw [coe_transReparam_of_lt (by norm_num), Icc.coe_one]
    norm_num [Real.smoothTransition.one_of_one_le hg]

/-- The reparametrization {lean}`Path.transReparam id id`, under which the concatenation of two
paths runs through them along {name}`Real.smoothTransition` at triple speed, is continuous. -/
theorem continuous_transReparam_id_id : Continuous (transReparam id id) :=
  continuous_transReparam continuous_id continuous_id (fun _ h ↦ h) fun _ h ↦ h

/-- The reparametrization of the unit interval under which the concatenation of two paths becomes
their collared concatenation {forward}`Path.collaredTrans`: $`t \mapsto \beta (6 t - 1) / 2` on
$`[0, 1/2]` and $`t \mapsto (1 + \beta (6 t - 4)) / 2` on $`(1/2, 1]`, where
{forward_lean}`β = Real.smoothTransition`. It is {name}`Path.transReparam` for $`r \mapsto 2 r - 1`
and $`r \mapsto 2 r`. -/
def collaredTransReparam : unitInterval → unitInterval :=
  transReparam (fun r ↦ 2 * r - 1) (fun r ↦ 2 * r)

/-- On $`[0, 1/2]` the reparametrization of the collared concatenation is
$`t \mapsto \beta (6 t - 1) / 2`. -/
theorem coe_collaredTransReparam_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (collaredTransReparam t : ℝ) = Real.smoothTransition (6 * t - 1) / 2 := by
  rw [collaredTransReparam, coe_transReparam_of_le ht, ← mul_assoc]
  norm_num

/-- On $`(1/2, 1]` the reparametrization of the collared concatenation is
$`t \mapsto (1 + \beta (6 t - 4)) / 2`. -/
theorem coe_collaredTransReparam_of_lt {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    (collaredTransReparam t : ℝ) = (1 + Real.smoothTransition (6 * t - 4)) / 2 := by
  rw [collaredTransReparam, coe_transReparam_of_lt ht, mul_sub, ← mul_assoc]
  norm_num

/-- The reparametrization of the collared concatenation is continuous. -/
theorem continuous_collaredTransReparam : Continuous collaredTransReparam :=
  continuous_transReparam (by fun_prop) (by fun_prop) (fun _ hr ↦ by linarith)
    fun _ hr ↦ by linarith

/-- The reparametrization of the collared concatenation fixes $`0`. -/
@[simp]
theorem collaredTransReparam_zero : collaredTransReparam 0 = 0 :=
  transReparam_zero (by norm_num)

/-- The reparametrization of the collared concatenation fixes $`1`. -/
@[simp]
theorem collaredTransReparam_one : collaredTransReparam 1 = 1 :=
  transReparam_one (by norm_num)

/-- The *collared concatenation* of two paths: their concatenation {lean}`γ₁.trans γ₂`,
reparametrized so that it runs through {lean}`γ₁` as $`t \mapsto \gamma_1 (\beta (6 t - 1))` on
$`[0, 1/2]` and through {lean}`γ₂` as $`t \mapsto \gamma_2 (\beta (6 t - 4))` on $`[1/2, 1]`, with
{forward_lean}`β = Real.smoothTransition`. It rests at its start, at the junction and at its end on
the collars $`[0, 1/6]`, $`[1/3, 2/3]` and $`[5/6, 1]`, so that the collared concatenation of two
smooth loops based at a point is smooth, unlike their concatenation. It is joined to the
concatenation by {forward}`Path.collaredTransHom`. -/
@[expose]
def collaredTrans (γ₁ : Path a b) (γ₂ : Path b c) : Path a c :=
  (γ₁.trans γ₂).reparam collaredTransReparam continuous_collaredTransReparam
    collaredTransReparam_zero collaredTransReparam_one

theorem collaredTrans_def (γ₁ : Path a b) (γ₂ : Path b c) :
    γ₁.collaredTrans γ₂ = (γ₁.trans γ₂).reparam collaredTransReparam
      continuous_collaredTransReparam collaredTransReparam_zero collaredTransReparam_one :=
  (rfl)

/-- On $`[0, 1/2]` the collared concatenation runs through the first path. -/
theorem collaredTrans_apply_of_le (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    γ₁.collaredTrans γ₂ t = γ₁.extend (Real.smoothTransition (6 * t - 1)) := by
  have hβ₀ := Real.smoothTransition.nonneg (6 * (t : ℝ) - 1)
  have hβ₁ := Real.smoothTransition.le_one (6 * (t : ℝ) - 1)
  have hc : (collaredTransReparam t : ℝ) ≤ 1 / 2 := by
    rw [coe_collaredTransReparam_of_le ht]
    linarith
  rw [collaredTrans_def, coe_reparam, Function.comp_apply, trans_apply, dite_eq_left hc,
    extend_apply _ ⟨hβ₀, hβ₁⟩]
  congr 1
  ext
  simp only [coe_collaredTransReparam_of_le ht]
  ring

/-- On $`(1/2, 1]` the collared concatenation runs through the second path. -/
theorem collaredTrans_apply_of_lt (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : 1 / 2 < (t : ℝ)) :
    γ₁.collaredTrans γ₂ t = γ₂.extend (Real.smoothTransition (6 * t - 4)) := by
  have hβ₀ := Real.smoothTransition.nonneg (6 * (t : ℝ) - 4)
  have hβ₁ := Real.smoothTransition.le_one (6 * (t : ℝ) - 4)
  rw [collaredTrans_def, coe_reparam, Function.comp_apply, trans_apply, extend_apply _ ⟨hβ₀, hβ₁⟩]
  split_ifs with h
  · -- While `γ₂` has not started, the concatenation rests at the junction point.
    rw [coe_collaredTransReparam_of_lt ht] at h
    have hz : Real.smoothTransition (6 * (t : ℝ) - 4) = 0 := by linarith
    have h₂ : 2 * (collaredTransReparam t : ℝ) = 1 := by
      rw [coe_collaredTransReparam_of_lt ht, hz]
      norm_num
    rw [← extend_apply, h₂, extend_one]
    exact ((congrArg γ₂ (Subtype.ext hz : (⟨_, hβ₀, hβ₁⟩ : unitInterval) = 0)).trans
      γ₂.source).symm
  · congr 1
    ext
    simp only [coe_collaredTransReparam_of_lt ht]
    ring

/-- On $`[0, 1/2]` the collared concatenation runs through the first path along
$`t \mapsto \beta (6 t - 1)`, with {forward_lean}`β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_of_le' (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    γ₁.collaredTrans γ₂ t = γ₁ (unitInterval.smoothTransition (6 * t - 1)) := by
  rw [collaredTrans_apply_of_le _ _ ht,
    extend_apply _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
  exact congrArg γ₁ (Subtype.ext (unitInterval.coe_smoothTransition _).symm)

/-- On $`(1/2, 1]` the collared concatenation runs through the second path along
$`t \mapsto \beta (6 t - 4)`, with {forward_lean}`β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_of_lt' (γ₁ : Path a b) (γ₂ : Path b c) {t : unitInterval}
    (ht : 1 / 2 < (t : ℝ)) :
    γ₁.collaredTrans γ₂ t = γ₂ (unitInterval.smoothTransition (6 * t - 4)) := by
  rw [collaredTrans_apply_of_lt _ _ ht,
    extend_apply _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
  exact congrArg γ₂ (Subtype.ext (unitInterval.coe_smoothTransition _).symm)

end Path

namespace TauCeti

/-! # Maps shaped like the collared concatenation

The following lemmas are about a map $`g` of the unit interval which runs through $`g_1` along
$`t \mapsto \beta (6 t - 1)` on $`[0, 1/2]`, or through $`g_2` along $`t \mapsto \beta (6 t - 4)` on
$`(1/2, 1]`, as the collared concatenation does ({forward}`Path.collaredTrans_apply_of_le'`,
{forward}`Path.collaredTrans_apply_of_lt'`). Besides the collared concatenation itself, such maps
are for instance frames along it built from frames along the two paths. On the two halves
$`t \mapsto t / 2` and $`t \mapsto (1 + t) / 2` of the unit interval, $`g` runs through $`g_1` and
$`g_2` along the same reparametrization $`t \mapsto \beta (3 t - 1)`. -/

variable {Y : Type*} {g g₁ g₂ : unitInterval → Y}

/-- A map which runs through {lean}`g₁` as the collared concatenation does starts where {lean}`g₁`
starts. -/
theorem apply_zero_of_collaredTrans_shape
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1))) : g 0 = g₁ 0 := by
  rw [hg₁ 0 (by norm_num), unitInterval.smoothTransition_of_nonpos (by norm_num)]

/-- A map which runs through {lean}`g₂` as the collared concatenation does ends where {lean}`g₂`
ends. -/
theorem apply_one_of_collaredTrans_shape
    (hg₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      g t = g₂ (unitInterval.smoothTransition (6 * t - 4))) : g 1 = g₂ 1 := by
  rw [hg₂ 1 (by norm_num), unitInterval.smoothTransition_of_one_le (by norm_num)]

/-- At the point $`s = t / 2` of the first half, a map which runs through {lean}`g₁` as the collared
concatenation does is $`g_1 (\beta (3 t - 1))`. -/
theorem apply_half_left_of_collaredTrans_shape
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1)))
    {s t : unitInterval} (hs : (s : ℝ) = t / 2) :
    g s = g₁ (unitInterval.smoothTransition (3 * t - 1)) := by
  rw [hg₁ _ (by rw [hs]; linarith [t.property.2]), hs,
    show 6 * ((t : ℝ) / 2) - 1 = 3 * t - 1 by ring]

/-- At the point $`s = (1 + t) / 2` of the second half, a map which runs through {lean}`g₁` and then
{lean}`g₂` as the collared concatenation does, with {lean}`g₁ 1 = g₂ 0`, is
$`g_2 (\beta (3 t - 1))`. -/
theorem apply_half_right_of_collaredTrans_shape
    (hg₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      g t = g₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hg₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      g t = g₂ (unitInterval.smoothTransition (6 * t - 4)))
    (h₁₂ : g₁ 1 = g₂ 0) {s t : unitInterval} (hs : (s : ℝ) = (1 + t) / 2) :
    g s = g₂ (unitInterval.smoothTransition (3 * t - 1)) := by
  rcases t.property.1.lt_or_eq with ht | ht
  · rw [hg₂ _ (by rw [hs]; linarith), hs,
      show 6 * ((1 + (t : ℝ)) / 2) - 4 = 3 * t - 1 by ring]
  · rw [hg₁ _ (by rw [hs, ← ht]; norm_num), hs, ← ht,
      unitInterval.smoothTransition_of_one_le (by norm_num), h₁₂,
      unitInterval.smoothTransition_of_nonpos (by norm_num)]

end TauCeti

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b c : X}

/-- At the point $`s = t / 2` of the first half, the collared concatenation is
$`\gamma_1 (\beta (3 t - 1))`, with {forward_lean}`β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_half_left (γ₁ : Path a b) (γ₂ : Path b c) {s t : unitInterval}
    (hs : (s : ℝ) = t / 2) :
    γ₁.collaredTrans γ₂ s = γ₁ (unitInterval.smoothTransition (3 * t - 1)) :=
  TauCeti.apply_half_left_of_collaredTrans_shape (fun _ ↦ collaredTrans_apply_of_le' γ₁ γ₂) hs

/-- At the point $`s = (1 + t) / 2` of the second half, the collared concatenation is
$`\gamma_2 (\beta (3 t - 1))`, with {forward_lean}`β = unitInterval.smoothTransition`. -/
theorem collaredTrans_apply_half_right (γ₁ : Path a b) (γ₂ : Path b c) {s t : unitInterval}
    (hs : (s : ℝ) = (1 + t) / 2) :
    γ₁.collaredTrans γ₂ s = γ₂ (unitInterval.smoothTransition (3 * t - 1)) :=
  TauCeti.apply_half_right_of_collaredTrans_shape (fun _ ↦ collaredTrans_apply_of_le' γ₁ γ₂)
    (fun _ ↦ collaredTrans_apply_of_lt' γ₁ γ₂) (γ₁.target.trans γ₂.source.symm) hs

/-- The collared concatenation of two constant paths is constant. -/
@[simp]
theorem collaredTrans_refl (a : X) : (refl a).collaredTrans (refl a) = refl a :=
  Path.ext <| funext fun t ↦ by simp [collaredTrans_def]

/-- The class of the straight-line path, in the space of paths from {lean}`a` to {lean}`c`, from the
concatenation of two paths to their collared concatenation, through the paths
$`t \mapsto \gamma((1 - r) t + r f(t))`, where $`\gamma` is the concatenation {lean}`γ₁.trans γ₂`
and $`f` is the reparametrization of {name}`Path.collaredTrans`. It is an isomorphism in the
fundamental groupoid of the path space. -/
def collaredTransHom (γ₁ : Path a b) (γ₂ : Path b c) :
    (⟨γ₁.trans γ₂⟩ : FundamentalGroupoid (Path a c)) ⟶ ⟨γ₁.collaredTrans γ₂⟩ :=
  Homotopic.Quotient.mk <| (reparamHomotopy collaredTransReparam continuous_collaredTransReparam
    collaredTransReparam_zero collaredTransReparam_one).evalAt (γ₁.trans γ₂)

theorem collaredTransHom_def (γ₁ : Path a b) (γ₂ : Path b c) :
    collaredTransHom γ₁ γ₂ = Homotopic.Quotient.mk ((reparamHomotopy collaredTransReparam
      continuous_collaredTransReparam collaredTransReparam_zero collaredTransReparam_one).evalAt
        (γ₁.trans γ₂)) :=
  (rfl)

/-- For constant paths, the path from the concatenation to the collared concatenation is
constant, so its class is an identity, read along the equality of the two constant paths. -/
theorem collaredTransHom_refl (a : X) :
    collaredTransHom (refl a) (refl a) = eqToHom (by rw [collaredTrans_refl, refl_trans_refl]) := by
  rw [collaredTransHom_def]
  -- Every path in this family is a reparametrization of a constant path, hence constant.
  have h (r : unitInterval) : (reparamHomotopy collaredTransReparam continuous_collaredTransReparam
      collaredTransReparam_zero collaredTransReparam_one).evalAt ((refl a).trans (refl a)) r =
        (refl a).trans (refl a) :=
    Path.ext <| funext fun t ↦ by
      rw [ContinuousMap.Homotopy.evalAt_apply, reparamHomotopy_apply, Homotopy.eval_apply,
        ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy,
        Homotopy.reparam_apply]
      simp only [refl_trans_refl, refl_extend, ContinuousMap.const_apply, refl_apply]
  exact Homotopic.Quotient.mk_eq_eqToHom_of_forall_apply_eq _ h

end Path
