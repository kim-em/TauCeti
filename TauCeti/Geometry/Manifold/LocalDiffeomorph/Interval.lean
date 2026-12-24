/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Open intervals as smooth reparametrizations of $`(-1, 1)`

Every nonempty open interval of $`\mathbb{R}`, with endpoints $`a < b` in {name}`EReal`, is the
image of the bounded interval {lean}`Set.Ioo (-1 : ℝ) 1` under an increasing partial diffeomorphism
of $`\mathbb{R}` of every smoothness class
({forward}`TauCeti.OpenInterval.exists_partialDiffeomorph_Ioo`). Curves on an open parameter
interval with infinite endpoints can therefore be reparametrized to curves on a bounded interval.

The partial diffeomorphisms are built from four pieces, each obtained from Mathlib's
{name}`Real.tanPartialHomeomorph` or {name}`Real.expPartialHomeomorph` and affine homeomorphisms of
$`\mathbb{R}` through {name}`TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph`:

* {forward}`TauCeti.OpenInterval.tanPartialDiffeomorph`: $`x \mapsto \tan (\pi / 2 \cdot x)` from
  {lean}`Set.Ioo (-1 : ℝ) 1` onto $`\mathbb{R}`;
* {forward}`TauCeti.OpenInterval.addExpPartialDiffeomorph`: $`y \mapsto a + \exp y` from
  $`\mathbb{R}` onto {forward_lean}`Set.Ioi (a : ℝ)`;
* {forward}`TauCeti.OpenInterval.subExpNegPartialDiffeomorph`: $`y \mapsto b - \exp (-y)` from
  $`\mathbb{R}` onto {forward_lean}`Set.Iio (b : ℝ)`;
* {forward}`TauCeti.OpenInterval.affinePartialDiffeomorph`: the increasing affine map from
  {lean}`Set.Ioo (-1 : ℝ) 1` onto {forward_lean}`Set.Ioo (a : ℝ) b`.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti.OpenInterval

variable {n : WithTop ℕ∞}

/-! ## {lean}`Ioo (-1) 1` onto $`\mathbb{R}` -/

private theorem image_mul_Ioo_neg_one_one :
    (Real.pi / 2 * ·) '' Ioo (-1) 1 = Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [image_mul_left_Ioo (by positivity)]
  simp

private theorem mul_mem_Ioo_pi_div_two {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    Real.pi / 2 * x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  image_mul_Ioo_neg_one_one ▸ mem_image_of_mem _ hx

/-- $`x \mapsto \tan (\pi / 2 \cdot x)` as a partial diffeomorphism from {lean}`Ioo (-1) 1` onto
$`\mathbb{R}`. -/
def tanPartialDiffeomorph (n : WithTop ℕ∞) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (((Homeomorph.mulLeft₀ (Real.pi / 2) (by positivity)).toOpenPartialHomeomorphOfImageEq
      (Ioo (-1) 1) isOpen_Ioo (Ioo (-(Real.pi / 2)) (Real.pi / 2))
        (by rw [Homeomorph.coe_mulLeft₀]; exact image_mul_Ioo_neg_one_one)).trans'
        Real.tanPartialHomeomorph
          (by rw [Homeomorph.toOpenPartialHomeomorphOfImageEq_target,
            Real.tanPartialHomeomorph_source]))
    (by
      refine ContDiffOn.congr (f := fun x ↦ Real.tan (Real.pi / 2 * x)) (fun x hx ↦ ?_)
        fun x _ ↦ by simp
      simp only [OpenPartialHomeomorph.trans'_source,
        Homeomorph.toOpenPartialHomeomorphOfImageEq_source] at hx
      exact (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (mul_mem_Ioo_pi_div_two hx)).ne').comp
        x (contDiffAt_const.mul contDiffAt_id) |>.contDiffWithinAt)
    (((contDiff_const (c := 2 / Real.pi)).mul Real.contDiff_arctan).contDiffOn.congr
      fun y _ ↦ by simp)

/-- The source of {name}`tanPartialDiffeomorph` is {lean}`Ioo (-1) 1`. -/
@[simp] theorem tanPartialDiffeomorph_source :
    (tanPartialDiffeomorph n).source = Ioo (-1) 1 := by
  simp [tanPartialDiffeomorph]

/-- The target of {name}`tanPartialDiffeomorph` is $`\mathbb{R}`. -/
@[simp] theorem tanPartialDiffeomorph_target : (tanPartialDiffeomorph n).target = univ := by
  simp [tanPartialDiffeomorph]

/-- $`\operatorname{tanPartialDiffeomorph}(n, x) = \tan(\pi / 2 \cdot x)`. -/
@[simp] theorem tanPartialDiffeomorph_apply (x : ℝ) :
    tanPartialDiffeomorph n x = Real.tan (Real.pi / 2 * x) := by
  simp [tanPartialDiffeomorph]

/-- The inverse of {name}`tanPartialDiffeomorph` is $`y \mapsto 2 / \pi \cdot \arctan y`. -/
@[simp] theorem tanPartialDiffeomorph_toPartialEquiv_symm_apply (y : ℝ) :
    (tanPartialDiffeomorph n).toPartialEquiv.symm y = 2 / Real.pi * Real.arctan y := by
  simp [tanPartialDiffeomorph]

/-- The inverse of {name}`tanPartialDiffeomorph` is $`y \mapsto 2 / \pi \cdot \arctan y`. Not
{attr}`@[simp]`: {tactic}`simp` already rewrites
{lean}`(tanPartialDiffeomorph n).symm` to
{lean}`(tanPartialDiffeomorph n).toPartialEquiv.symm` by
{name}`PartialDiffeomorph.symm_toPartialEquiv`, then applies
{name}`tanPartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem tanPartialDiffeomorph_symm_apply (y : ℝ) :
    (tanPartialDiffeomorph n).symm y = 2 / Real.pi * Real.arctan y := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm, tanPartialDiffeomorph_toPartialEquiv_symm_apply]

/-- {name}`tanPartialDiffeomorph` is increasing on its source. -/
theorem strictMonoOn_tanPartialDiffeomorph :
    StrictMonoOn (tanPartialDiffeomorph n) (Ioo (-1) 1) := by
  intro x hx y hy hxy
  simp only [tanPartialDiffeomorph_apply]
  exact Real.strictMonoOn_tan (mul_mem_Ioo_pi_div_two hx) (mul_mem_Ioo_pi_div_two hy)
    (mul_lt_mul_of_pos_left hxy (by positivity))

/-! ### $`\mathbb{R}` onto half-lines -/

/-- $`y \mapsto a + \exp y` as a partial diffeomorphism from $`\mathbb{R}` onto {lean}`Ioi a`. -/
def addExpPartialDiffeomorph (n : WithTop ℕ∞) (a : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (Real.expPartialHomeomorph.trans' ((Homeomorph.addLeft a).toOpenPartialHomeomorphOfImageEq
      (Ioi 0) isOpen_Ioi (Ioi a) (by simp)) (by simp))
    (((contDiff_const (c := a)).add Real.contDiff_exp).contDiffOn.congr fun y _ ↦ by simp)
    (by
      refine ContDiffOn.congr (f := fun x ↦ Real.log (x - a)) ?_ fun x _ ↦ by
        simp [Homeomorph.addLeft_symm, neg_add_eq_sub]
      simp only [OpenPartialHomeomorph.trans'_target,
        Homeomorph.toOpenPartialHomeomorphOfImageEq_target]
      exact Real.contDiffOn_log.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun x hx ↦ (sub_pos.2 hx).ne')

/-- The source of {name}`addExpPartialDiffeomorph` is $`\mathbb{R}`. -/
@[simp] theorem addExpPartialDiffeomorph_source (a : ℝ) :
    (addExpPartialDiffeomorph n a).source = univ := by
  simp [addExpPartialDiffeomorph]

/-- The target of {lean}`addExpPartialDiffeomorph n a` is {lean}`Ioi a`. -/
@[simp] theorem addExpPartialDiffeomorph_target (a : ℝ) :
    (addExpPartialDiffeomorph n a).target = Ioi a := by
  simp [addExpPartialDiffeomorph]

/-- {lean}`addExpPartialDiffeomorph n a y = a + Real.exp y`. -/
@[simp] theorem addExpPartialDiffeomorph_apply (a y : ℝ) :
    addExpPartialDiffeomorph n a y = a + Real.exp y := by
  simp [addExpPartialDiffeomorph]

/-- The inverse of {lean}`addExpPartialDiffeomorph n a` is $`x \mapsto \log (x - a)`. -/
@[simp] theorem addExpPartialDiffeomorph_toPartialEquiv_symm_apply (a x : ℝ) :
    (addExpPartialDiffeomorph n a).toPartialEquiv.symm x = Real.log (x - a) := by
  simp [addExpPartialDiffeomorph, Homeomorph.addLeft_symm, neg_add_eq_sub]

/-- The inverse of {lean}`addExpPartialDiffeomorph n a` is $`x \mapsto \log (x - a)`. Not
{attr}`@[simp]`: {tactic}`simp` already rewrites
{lean}`(addExpPartialDiffeomorph n a).symm` to
{lean}`(addExpPartialDiffeomorph n a).toPartialEquiv.symm` by
{name}`PartialDiffeomorph.symm_toPartialEquiv`, then applies
{name}`addExpPartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem addExpPartialDiffeomorph_symm_apply (a x : ℝ) :
    (addExpPartialDiffeomorph n a).symm x = Real.log (x - a) := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm,
    addExpPartialDiffeomorph_toPartialEquiv_symm_apply]

/-- {name}`addExpPartialDiffeomorph` is increasing. -/
theorem strictMono_addExpPartialDiffeomorph (a : ℝ) :
    StrictMono (addExpPartialDiffeomorph n a) := by
  intro x y h
  simpa only [addExpPartialDiffeomorph_apply] using add_lt_add_right (Real.exp_lt_exp.2 h) a

/-- $`y \mapsto b - \exp (-y)` as a partial diffeomorphism from $`\mathbb{R}` onto {lean}`Iio b`. -/
def subExpNegPartialDiffeomorph (n : WithTop ℕ∞) (b : ℝ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    (((Homeomorph.neg ℝ).toOpenPartialHomeomorph.trans' Real.expPartialHomeomorph (by simp)).trans'
      ((IsometryEquiv.subLeft b).toHomeomorph.toOpenPartialHomeomorphOfImageEq
        (Ioi 0) isOpen_Ioi (Iio b) (by simp)) (by simp))
    (((contDiff_const (c := b)).sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn.congr
      fun y _ ↦ by simp)
    (by
      refine ContDiffOn.congr (f := fun x ↦ -Real.log (b - x)) ?_ fun x _ ↦ by
        simp [neg_add_eq_sub]
      simp only [OpenPartialHomeomorph.trans'_target,
        Homeomorph.toOpenPartialHomeomorphOfImageEq_target]
      exact (Real.contDiffOn_log.comp (contDiff_const.sub contDiff_id).contDiffOn
        fun x hx ↦ (sub_pos.2 hx).ne').neg)

/-- The source of {name}`subExpNegPartialDiffeomorph` is $`\mathbb{R}`. -/
@[simp] theorem subExpNegPartialDiffeomorph_source (b : ℝ) :
    (subExpNegPartialDiffeomorph n b).source = univ := by
  simp [subExpNegPartialDiffeomorph]

/-- The target of {lean}`subExpNegPartialDiffeomorph n b` is {lean}`Iio b`. -/
@[simp] theorem subExpNegPartialDiffeomorph_target (b : ℝ) :
    (subExpNegPartialDiffeomorph n b).target = Iio b := by
  simp [subExpNegPartialDiffeomorph]

/-- {lean}`subExpNegPartialDiffeomorph n b y = b - Real.exp (-y)`. -/
@[simp] theorem subExpNegPartialDiffeomorph_apply (b y : ℝ) :
    subExpNegPartialDiffeomorph n b y = b - Real.exp (-y) := by
  simp [subExpNegPartialDiffeomorph]

/-- The inverse of {lean}`subExpNegPartialDiffeomorph n b` is $`x \mapsto -\log (b - x)`. -/
@[simp] theorem subExpNegPartialDiffeomorph_toPartialEquiv_symm_apply (b x : ℝ) :
    (subExpNegPartialDiffeomorph n b).toPartialEquiv.symm x = -Real.log (b - x) := by
  simp [subExpNegPartialDiffeomorph, neg_add_eq_sub]

/-- The inverse of {lean}`subExpNegPartialDiffeomorph n b` is $`x \mapsto -\log (b - x)`. Not
{attr}`@[simp]`: {tactic}`simp` already rewrites
{lean}`(subExpNegPartialDiffeomorph n b).symm` to
{lean}`(subExpNegPartialDiffeomorph n b).toPartialEquiv.symm` by
{name}`PartialDiffeomorph.symm_toPartialEquiv`, then applies
{name}`subExpNegPartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem subExpNegPartialDiffeomorph_symm_apply (b x : ℝ) :
    (subExpNegPartialDiffeomorph n b).symm x = -Real.log (b - x) := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm,
    subExpNegPartialDiffeomorph_toPartialEquiv_symm_apply]

/-- {name}`subExpNegPartialDiffeomorph` is increasing. -/
theorem strictMono_subExpNegPartialDiffeomorph (b : ℝ) :
    StrictMono (subExpNegPartialDiffeomorph n b) := by
  intro x y h
  simpa only [subExpNegPartialDiffeomorph_apply] using
    sub_lt_sub_left (Real.exp_lt_exp.2 (neg_lt_neg h)) b

/-! ### Bounded intervals -/

/-- The increasing affine map from {lean}`Ioo (-1) 1` onto {lean}`Ioo a b`, as a partial
diffeomorphism. -/
def affinePartialDiffeomorph (n : WithTop ℕ∞) {a b : ℝ} (hab : a < b) :
    PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n :=
  PartialDiffeomorph.ofOpenPartialHomeomorph
    ((affineHomeomorph ((b - a) / 2) ((a + b) / 2)
      (half_pos (sub_pos.2 hab)).ne').toOpenPartialHomeomorphOfImageEq
        (Ioo (-1) 1) isOpen_Ioo (Ioo a b) (by
          rw [affineHomeomorph_image_Ioo _ _ _ _ (half_pos (sub_pos.2 hab))]
          congr 1 <;> ring))
    ((((contDiff_const (c := (b - a) / 2)).mul contDiff_id).add
      (contDiff_const (c := (a + b) / 2))).contDiffOn.congr fun x _ ↦ by simp)
    (((contDiff_id.sub (contDiff_const (c := (a + b) / 2))).div_const
      ((b - a) / 2)).contDiffOn.congr fun y _ ↦ by simp)

/-- The source of {name}`affinePartialDiffeomorph` is {lean}`Ioo (-1) 1`. -/
@[simp] theorem affinePartialDiffeomorph_source {a b : ℝ} (hab : a < b) :
    (affinePartialDiffeomorph n hab).source = Ioo (-1) 1 := by
  simp [affinePartialDiffeomorph]

/-- The target of {lean}`affinePartialDiffeomorph n hab` is {lean}`Ioo a b`. -/
@[simp] theorem affinePartialDiffeomorph_target {a b : ℝ} (hab : a < b) :
    (affinePartialDiffeomorph n hab).target = Ioo a b := by
  simp [affinePartialDiffeomorph]

/-- {lean}`affinePartialDiffeomorph n hab x = (b - a) / 2 * x + (a + b) / 2`. -/
@[simp] theorem affinePartialDiffeomorph_apply {a b : ℝ} (hab : a < b) (x : ℝ) :
    affinePartialDiffeomorph n hab x = (b - a) / 2 * x + (a + b) / 2 := by
  simp [affinePartialDiffeomorph]

/-- The inverse of {lean}`affinePartialDiffeomorph n hab` is
$`y \mapsto (2 \cdot y - a - b) / (b - a)`. -/
@[simp] theorem affinePartialDiffeomorph_toPartialEquiv_symm_apply {a b : ℝ} (hab : a < b)
    (y : ℝ) :
    (affinePartialDiffeomorph n hab).toPartialEquiv.symm y = (2 * y - a - b) / (b - a) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  simp [affinePartialDiffeomorph]
  field_simp
  ring

/-- The inverse of {lean}`affinePartialDiffeomorph n hab` is
$`y \mapsto (2 \cdot y - a - b) / (b - a)`. Not {attr}`@[simp]`: {tactic}`simp` already rewrites
{lean}`(affinePartialDiffeomorph n hab).symm` to
{lean}`(affinePartialDiffeomorph n hab).toPartialEquiv.symm` by
{name}`PartialDiffeomorph.symm_toPartialEquiv`, then applies
{name}`affinePartialDiffeomorph_toPartialEquiv_symm_apply`. -/
theorem affinePartialDiffeomorph_symm_apply {a b : ℝ} (hab : a < b) (y : ℝ) :
    (affinePartialDiffeomorph n hab).symm y = (2 * y - a - b) / (b - a) := by
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm,
    affinePartialDiffeomorph_toPartialEquiv_symm_apply]

/-- {name}`affinePartialDiffeomorph` is increasing. -/
theorem strictMono_affinePartialDiffeomorph {a b : ℝ} (hab : a < b) :
    StrictMono (affinePartialDiffeomorph n hab) := by
  intro x y h
  simpa only [affinePartialDiffeomorph_apply] using
    add_lt_add_left (mul_lt_mul_of_pos_left h (half_pos (sub_pos.2 hab))) ((a + b) / 2)

/-! ### Every nonempty open interval -/

/-- *Open intervals are reparametrizations of $`(-1, 1)`.* For $`a < b` in {name}`EReal`, there is
an increasing $`C^n` partial diffeomorphism of $`\mathbb{R}` from {lean}`Ioo (-1) 1` onto the open
interval {lean}`{x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}`, for every {lean}`n`. -/
theorem exists_partialDiffeomorph_Ioo (n : WithTop ℕ∞) {a b : EReal} (hab : a < b) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ n, Φ.source = Ioo (-1) 1 ∧
      Φ.target = {x : ℝ | a < x ∧ (x : EReal) < b} ∧ StrictMonoOn Φ (Ioo (-1) 1) := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact absurd hab (lt_irrefl _)
    | coe b =>
      refine ⟨(tanPartialDiffeomorph n).trans (subExpNegPartialDiffeomorph n b), ?_, ?_, ?_⟩
      · simp
      · ext x
        simp
      · rw [PartialDiffeomorph.coe_trans]
        exact (strictMono_subExpNegPartialDiffeomorph b).comp_strictMonoOn
          strictMonoOn_tanPartialDiffeomorph
    | top =>
      refine ⟨tanPartialDiffeomorph n, tanPartialDiffeomorph_source, ?_,
        strictMonoOn_tanPartialDiffeomorph⟩
      ext x
      simp
  | coe a =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_lt_bot)
    | coe b =>
      have hab' : a < b := EReal.coe_lt_coe_iff.1 hab
      refine ⟨affinePartialDiffeomorph n hab', affinePartialDiffeomorph_source hab', ?_,
        (strictMono_affinePartialDiffeomorph hab').strictMonoOn _⟩
      ext x
      simp [EReal.coe_lt_coe_iff]
    | top =>
      refine ⟨(tanPartialDiffeomorph n).trans (addExpPartialDiffeomorph n a), ?_, ?_, ?_⟩
      · simp
      · ext x
        simp [EReal.coe_lt_coe_iff]
      · rw [PartialDiffeomorph.coe_trans]
        exact (strictMono_addExpPartialDiffeomorph a).comp_strictMonoOn
          strictMonoOn_tanPartialDiffeomorph
  | top => exact absurd hab (not_top_lt)

end TauCeti.OpenInterval
