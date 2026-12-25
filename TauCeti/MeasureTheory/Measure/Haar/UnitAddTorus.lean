/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Constructions.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume on the unit torus

Mathlib states its results on Fourier series on the unit torus
$`\operatorname{UnitAddTorus}(d) = (\mathbb{R} / \mathbb{Z})^d`, such as
{name}`UnitAddTorus.orthonormal_mFourier` and the definition of {name}`UnitAddTorus.mFourierCoeff`,
for a file-local measure: the product of the Haar probability measures
{name}`AddCircle.haarAddCircle` on the circle factors. This file records that this product is the
global {name (full := MeasureTheory.MeasureSpace.volume)}`volume` on the torus, so that those
results can be read for {name (full := MeasureTheory.MeasureSpace.volume)}`volume`.

## Main results

* An instance stating that the volume on the unit circle {name}`UnitAddCircle` is a probability
  measure.
* {forward}`TauCeti.UnitAddCircle.map_mul_toCircle_haarAddCircle`: rotating the circle-valued
  variable {lean}`fun (z : AddCircle (1 : ℝ)) ↦ z.toCircle` of Haar probability by a fixed point of
  the circle preserves its law.
* {forward}`TauCeti.UnitAddCircle.haarAddCircle_eq_volume`: on the unit circle the Haar probability
  measure is the volume.
* {forward}`TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`: the volume on the unit torus is the
  product of the Haar probability measures on its circle factors.
* {forward}`TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume`: the Fourier coefficients on the
  unit torus are integrals for the volume.
* {forward}`TauCeti.UnitAddCircle.map_coe_restrict_Ioc` and
  {forward}`TauCeti.UnitAddTorus.map_coe_restrict_pi_Ioc`: an interval of length $`n` covers the
  circle evenly, and a cube of side $`n` the torus: Lebesgue measure on it, pushed forward, is $`n`,
  or $`n^d`, times the Haar probability measure.
* {forward}`TauCeti.UnitAddCircle.volume_eq_haarAddCircle`: the volume on the unit circle is the
  Haar probability measure.
* {forward}`TauCeti.UnitAddCircle.measurePreserving_coe_Icc` and
  {forward}`TauCeti.UnitAddCircle.measurePreserving_equivIoc`: the covering map restricted to the
  fundamental domain $`[0, 1]`, and its inverse reading a point of the circle in $`(0, 1]`,
  identify Lebesgue measure on $`[0, 1]` with the Haar probability measure.
* {syntax command}`open scoped TauCeti.UnitAddTorus.Haar` makes the Haar probability measure the
  volume on the unit circle, as in Mathlib's own proofs, so that results such as
  {name}`UnitAddTorus.orthonormal_mFourier` apply to
  {name (full := MeasureTheory.MeasureSpace.volume)}`volume` directly;
  {forward}`TauCeti.UnitAddTorus.Haar.isProbabilityMeasure_volume` and
  {forward}`TauCeti.UnitAddTorus.Haar.isAddHaarMeasure_volume` record that this volume is a
  probability measure and an additive Haar measure.
-/

public section

open MeasureTheory Set UnitAddTorus
open scoped NNReal

namespace TauCeti

/-- The volume on the unit circle $`\mathbb{R} / \mathbb{Z}` is a probability measure. -/
instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

namespace UnitAddCircle

/-- Rotating the circle-valued variable {lean}`fun (z : AddCircle (1 : ℝ)) ↦ z.toCircle` of Haar
probability on {lean}`AddCircle (1 : ℝ)` by a fixed point of the circle does not change its law. -/
theorem map_mul_toCircle_haarAddCircle (a : Circle) :
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (fun z ↦ a * z.toCircle) =
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map AddCircle.toCircle := by
  let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm a
  have hrot : (fun z : AddCircle (1 : ℝ) ↦ a * z.toCircle) = AddCircle.toCircle ∘ (· + θ) := by
    funext z
    rw [Function.comp_apply, AddCircle.toCircle_add,
      ← AddCircle.homeomorphCircle_apply one_ne_zero θ,
      (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply, mul_comm]
  have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
  rw [hrot, ← Measure.map_map hm (measurable_add_const θ),
    (measurePreserving_add_right AddCircle.haarAddCircle θ).map_eq]

/-- On the unit circle $`\mathbb{R} / \mathbb{Z}`, of length one, the Haar probability measure is
the volume. -/
theorem haarAddCircle_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- *An interval of length {lean}`n` covers the circle {lean}`n` times*: Lebesgue measure on
$`(a, a + n]`, pushed to the circle $`\mathbb{R} / \mathbb{Z}`, is {lean}`n` times the Haar
probability measure. -/
theorem map_coe_restrict_Ioc (a : ℝ) (n : ℕ) :
    (volume.restrict (Ioc a (a + n))).map ((↑) : ℝ → UnitAddCircle) =
      (n : ℝ≥0) • AddCircle.haarAddCircle := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hU : Ioc a (a + ↑(n + 1)) = Ioc a (a + n) ∪ Ioc (a + n) (a + n + 1) := by
      push_cast
      rw [← add_assoc, Ioc_union_Ioc_eq_Ioc (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith)]
    rw [hU, Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Measure.map_add _ _ (by fun_prop), ih, (UnitAddCircle.measurePreserving_mk (a + n)).map_eq,
      ← haarAddCircle_eq_volume]
    push_cast
    rw [add_smul, one_smul]

/-- The volume on the unit circle $`\mathbb{R} / \mathbb{Z}` is the Haar probability measure. -/
theorem volume_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- A measure-preserving coordinate in the unit additive circle gives a circle-valued variable
whose law is unchanged by rotation. -/
theorem _root_.MeasureTheory.MeasurePreserving.map_mul_toCircle
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → AddCircle (1 : ℝ)}
    (hu : MeasurePreserving u μ volume) (a : Circle) :
    μ.map (fun ω ↦ a * (u ω).toCircle) = μ.map (fun ω ↦ (u ω).toCircle) := by
  have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
  calc μ.map (fun ω ↦ a * (u ω).toCircle)
      = (μ.map u).map (fun z ↦ a * z.toCircle) :=
        (Measure.map_map (g := fun z : AddCircle (1 : ℝ) ↦ a * z.toCircle)
          ((measurable_const_mul a).comp hm) hu.measurable).symm
    _ = (μ.map u).map AddCircle.toCircle := by
        rw [hu.map_eq, volume_eq_haarAddCircle, map_mul_toCircle_haarAddCircle]
    _ = μ.map (fun ω ↦ (u ω).toCircle) := Measure.map_map hm hu.measurable

/-- The covering map $`\mathbb{R} \to \mathbb{R} / \mathbb{Z}` carries Lebesgue measure on the
fundamental domain $`[0, 1]` to the Haar probability measure. -/
theorem measurePreserving_coe_Icc :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Icc 0 1))
      AddCircle.haarAddCircle := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rwa [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc, volume_eq_haarAddCircle] at h

/-- Reading a point of the unit circle $`\mathbb{R} / \mathbb{Z}` in $`(0, 1]` carries the Haar
probability measure to Lebesgue measure on $`[0, 1]`. -/
theorem measurePreserving_equivIoc :
    MeasurePreserving (fun y : UnitAddCircle ↦ (AddCircle.equivIoc 1 0 y : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Icc 0 1)) := by
  have hI : (volume : Measure ℝ).restrict (Icc 0 1) = volume.restrict (Ioc 0 (0 + 1)) := by
    rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hI, ← volume_eq_haarAddCircle]
  exact (measurePreserving_subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (T := 1) (a := 0))

end UnitAddCircle

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

/-- The volume on the unit torus is the product of the Haar probability measures on its circle
factors. -/
theorem volume_eq_pi_haarAddCircle :
    (volume : Measure (UnitAddTorus d)) = Measure.pi fun _ ↦ AddCircle.haarAddCircle := by
  rw [volume_pi]
  congr 1
  funext
  simp [AddCircle.volume_eq_smul_haarAddCircle]

/-- The Fourier coefficients of {lean}`f` are integrals for the volume of the torus. Mathlib defines
{name}`mFourierCoeff` using the Haar probability measure on each circle factor; this is the volume.
-/
theorem mFourierCoeff_eq_integral_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : UnitAddTorus d → E) (n : d → ℤ) :
    mFourierCoeff f n = ∫ z, mFourier (-n) z • f z := by
  rw [volume_eq_pi_haarAddCircle]
  -- Mathlib defines `mFourierCoeff` with its file-local normalization
  -- `volume = haarAddCircle` on `UnitAddCircle`, whose product measure is the measure above.
  rfl

/-- *A cube of side {lean}`n` covers the torus $`n^d` times*: Lebesgue measure on
$`\prod_i (a_i, a_i + n]`, pushed to the torus $`(\mathbb{R} / \mathbb{Z})^d`, is $`n^d` times the
product of the Haar probability measures on the circle factors. -/
theorem map_coe_restrict_pi_Ioc (a : d → ℝ) (n : ℕ) :
    ((volume : Measure (d → ℝ)).restrict (univ.pi fun i ↦ Ioc (a i) (a i + n))).map
        (fun x i ↦ (x i : UnitAddCircle)) =
      ((n : ℝ≥0) ^ Fintype.card d) • Measure.pi fun _ : d ↦ AddCircle.haarAddCircle := by
  rw [volume_pi, Measure.restrict_pi_pi, Measure.pi_map_pi (fun _ ↦ by fun_prop)]
  simp_rw [UnitAddCircle.map_coe_restrict_Ioc]
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ENNReal.coe_pow]

/-- Reducing the angles modulo $`1` carries the uniform measure on $`[0,1]^d` to the Haar measure of
the torus $`(\mathbb{R} / \mathbb{Z})^d`. -/
theorem measurePreserving_coe_pi_Icc :
    MeasurePreserving (fun (t : d → ℝ) i ↦ (t i : UnitAddCircle))
      (volume.restrict (univ.pi fun _ : d ↦ Icc (0 : ℝ) 1)) volume := by
  rw [volume_pi, volume_eq_pi_haarAddCircle, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ ↦ UnitAddCircle.measurePreserving_coe_Icc

end UnitAddTorus

/-! ### The Haar probability measure as the volume

Mathlib states its Fourier results on the torus, such as {name}`UnitAddTorus.orthonormal_mFourier`,
for the measure space {name}`instMeasureSpaceUnitAddCircle` on the unit circle, whose volume is the
Haar probability measure {name}`AddCircle.haarAddCircle`, but makes it an instance only locally, as
it does the facts that this volume is a probability measure and an additive Haar measure. Opening
the scope TauCeti.UnitAddTorus.Haar makes it the measure space on the unit circle, with those two
facts as instances, and hence gives the product of the Haar probability measures as the volume on
the torus. -/

namespace UnitAddTorus.Haar

attribute [scoped instance 2000] instMeasureSpaceUnitAddCircle

/-- With the scope TauCeti.UnitAddTorus.Haar open, the volume on the unit circle is the Haar
probability measure, so it is a probability measure. -/
scoped instance isProbabilityMeasure_volume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- With the scope TauCeti.UnitAddTorus.Haar open, the volume on the unit circle is the Haar
probability measure, so it is an additive Haar measure. -/
scoped instance isAddHaarMeasure_volume :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

end UnitAddTorus.Haar

end TauCeti
