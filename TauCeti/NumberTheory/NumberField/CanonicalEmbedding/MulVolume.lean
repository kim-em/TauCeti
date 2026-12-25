/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import Mathlib.RingTheory.Complex
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
public import TauCeti.RingTheory.NormTrace.Pi
public import TauCeti.RingTheory.NormTrace.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume scaling of multiplication on the mixed space

Multiplication by a fixed point $`c` of the mixed space is an $`\mathbb{R}`-linear endomorphism
whose determinant is the $`\mathbb{R}`-algebra norm of $`c`, so it scales Lebesgue measure by the
absolute value of that norm. The norm is computed here as one factor per real place and one
{name}`Complex.normSq` per complex place. This algebra-norm calculation holds for any field with
finitely many infinite places. For a number field, its absolute value is
{name (full := NumberField.mixedEmbedding.norm)}`mixedEmbedding.norm` of $`c`.

Specialising to the image of a unit, which has mixed norm one, gives that the unit action on the
mixed space leaves the volume of every set unchanged.

## Main results

* {forward}`NumberField.mixedEmbedding.algebraNorm_apply`: the $`\mathbb{R}`-algebra norm of $`c`,
  as a product over the places;
* {forward}`NumberField.mixedEmbedding.abs_algebraNorm`: the absolute value of that norm is
  {name (full := NumberField.mixedEmbedding.norm)}`mixedEmbedding.norm` of $`c`;
* {forward}`NumberField.mixedEmbedding.abs_det_changeOfVariables`: the absolute value of the real
  determinant of the $`\operatorname{mixedSpace}(K)`-linear change of variables
  $`z \mapsto \sum_i z_i \cdot b_i` of $`\iota \to \operatorname{mixedSpace}(K)`, for any family
  $`b` of vectors of $`\iota \to K`, is $`|N(\det b)|`;
* {forward}`NumberField.mixedEmbedding.volume_image_mul_left`: multiplication by $`c` scales volume
  by {name (full := NumberField.mixedEmbedding.norm)}`mixedEmbedding.norm` of $`c`;
* {forward}`NumberField.mixedEmbedding.mixedSpace.map_volume_mul_left`: the corresponding
  pushforward of volume for a multiplier of nonzero algebra norm;
* {forward}`NumberField.mixedEmbedding.integral_comp_mul_left`: the corresponding change of
  variables $`\int g(c x)\,dx = \operatorname{norm}(c)^{-1} \cdot \int g(x)\,dx` in an integral;
* the {name}`MeasureTheory.SMulInvariantMeasure` instance for the action of the units
  $`(\mathcal{O}_K)^\times` on {name}`NumberField.mixedEmbedding.mixedSpace` $`K` with respect to
  {name}`MeasureTheory.volume`: the unit action preserves volume, so Mathlib's
  {name}`MeasureTheory.measure_smul` and {name}`MeasureTheory.measure_preimage_smul` apply.
-/

public section

open MeasureTheory NumberField NumberField.InfinitePlace

open scoped Pointwise

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K]

open scoped Classical in
/-- *The $`\mathbb{R}`-algebra norm of a point of the mixed space.* Each real coordinate contributes
its own factor and each complex coordinate contributes the norm of multiplication by a complex
number, namely {name}`Complex.normSq`. -/
theorem algebraNorm_apply [Fintype (InfinitePlace K)] (c : mixedSpace K) :
    Algebra.norm ℝ c = (∏ w, c.1 w) * ∏ w, Complex.normSq (c.2 w) := by
  simp [TauCeti.Algebra.norm_prod, TauCeti.Algebra.norm_pi, Algebra.norm_complex_apply]

variable [NumberField K]

/-- *The absolute $`\mathbb{R}`-algebra norm of {lean}`c` is the mixed norm of {lean}`c`.* Reach for
this rather than {name}`algebraNorm_apply` when the norm feeds a measure-scaling lemma such as
{name}`Measure.addHaar_image_linearMap`, which asks for the absolute value. -/
theorem abs_algebraNorm (c : mixedSpace K) : |Algebra.norm ℝ c| = mixedEmbedding.norm c := by
  -- Both sides are the same product of local absolute values: a real place contributes `|c.1 w|`,
  -- a complex place `Complex.normSq (c.2 w) = ‖c.2 w‖ ^ 2`.
  classical
  rw [algebraNorm_apply, abs_mul, Finset.abs_prod, Finset.abs_prod,
    mixedEmbedding.norm_eq_prod_mul_prod]
  simp [Complex.normSq_eq_norm_sq]

open scoped Classical in
/-- *Multiplication by {lean}`c` scales volume by the mixed norm of {lean}`c`.* The set {lean}`A` is
arbitrary, so there is no measurability hypothesis to discharge. Its specialisation to the action of
a unit, where the factor is one, is the {name}`SMulInvariantMeasure` instance below. -/
theorem volume_image_mul_left (c : mixedSpace K) (A : Set (mixedSpace K)) :
    volume ((c * ·) '' A) = ENNReal.ofReal (mixedEmbedding.norm c) * volume A := by
  have h : (c * ·) = ⇑(Algebra.lmul ℝ (mixedSpace K) c) := funext fun _ ↦ by simp
  rw [h, Measure.addHaar_image_linearMap, ← Algebra.norm_apply, abs_algebraNorm]

open scoped Classical in
/-- Left multiplication by {lean}`c` of nonzero algebra norm pushes volume on the mixed space
forward to volume scaled by the reciprocal of the mixed norm of {lean}`c`. -/
theorem mixedSpace.map_volume_mul_left (c : mixedSpace K) (hc : Algebra.norm ℝ c ≠ 0) :
    (volume : Measure (mixedSpace K)).map (c * ·) =
      ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (f := Algebra.lmul ℝ (mixedSpace K) c) (by rwa [← Algebra.norm_apply])
  have hmul : ⇑(Algebra.lmul ℝ (mixedSpace K) c) = (c * ·) := funext fun _ ↦ by simp
  rwa [← Algebra.norm_apply, abs_inv, abs_algebraNorm, hmul] at h

open scoped Classical in
/-- *Change of variables for multiplication on the mixed space.* The substitution
$`x \mapsto c \cdot x` divides an integral over the mixed space by {lean}`mixedEmbedding.norm c`; if
that norm is $`0`, both sides are $`0`. No integrability or measurability hypothesis on {lean}`g` is
needed. -/
theorem integral_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : mixedSpace K → E) (c : mixedSpace K) :
    ∫ x, g (c * x) = (mixedEmbedding.norm c)⁻¹ • ∫ x, g x := by
  have h := Measure.integral_comp_linearMap volume g (Algebra.lmul ℝ (mixedSpace K) c)
  have hc : ⇑(Algebra.lmul ℝ (mixedSpace K) c) = (c * ·) := funext fun _ ↦ by simp
  rwa [hc, ← Algebra.norm_apply, abs_algebraNorm] at h

open scoped Classical in
/-- *The unit action preserves volume.* With it, {name}`measure_smul` and
{name}`measure_preimage_smul` are the volume equations for $`u \cdot A` and
$`(x \mapsto u \cdot x)^{-1}(A)`, and {name}`measurePreserving_smul` and the
{name}`IsFundamentalDomain` lemmas apply to the unit action. For a general multiplier $`c`, where
the factor is {name (full := NumberField.mixedEmbedding.norm)}`mixedEmbedding.norm` of $`c`, use
{name}`volume_image_mul_left`. -/
instance : SMulInvariantMeasure (𝓞 K)ˣ (mixedSpace K) volume :=
  -- A unit has mixed norm one, so the factor `volume_image_mul_left` supplies is one.
  have h (v : (𝓞 K)ˣ) (A : Set (mixedSpace K)) : volume (v • A) = volume A := by
    simp [← Set.image_smul, volume_image_mul_left]
  -- The preimage under `u` is the image under `u⁻¹`.
  ⟨fun u s _ ↦ by rw [Set.preimage_smul, h]⟩

open scoped Classical in
/-- The absolute value of the real determinant of the change of variables
$`z \mapsto \sum_i z_i \cdot b_i` of {lean}`ι → mixedSpace K` is the absolute value of the algebra
norm of $`\det b`. -/
theorem abs_det_changeOfVariables {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ι → K) :
    |LinearMap.det
      ((Matrix.toLin' (Matrix.of fun j i ↦ mixedEmbedding K (b i j))).restrictScalars ℝ)| =
      |(Algebra.norm ℚ (Matrix.of b).det : ℝ)| := by
  have hA : (Matrix.of fun j i ↦ mixedEmbedding K (b i j)) =
      ((Matrix.of b).map (mixedEmbedding K)).transpose := rfl
  rw [LinearMap.det_restrictScalars, Matrix.toLin'_apply', Matrix.det_mulVecLin, hA,
    Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, abs_algebraNorm,
    norm_eq_norm]
  simp

end NumberField.mixedEmbedding
