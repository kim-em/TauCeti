/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Flat
public import TauCeti.Probability.PointProcess.Poisson.Mecke
import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import scripts.DocRoles

set_option doc.verso true

/-!
# Poisson flat processes

An affine $`k`-flat of $`\mathbb{R}^d` has parameters $`(\vartheta, y)`, a rotation $`\vartheta` and
a point $`y` of the coordinates $`i \ge k`, and is the flat
$`\operatorname{affineFlat}(k, \vartheta, y) = \vartheta (L_k + y)` (see
{name}`TauCeti.affineFlat`). A stationary Poisson $`k`-flat process is a Poisson random measure on
the parameters with intensity measure
$`\operatorname{flatIntensity}(d, k, \gamma, \rho) = \gamma (\rho \otimes \lambda)` (see
{forward}`TauCeti.flatIntensity`), where $`\gamma \ge 0` and $`\rho` is a measure on the rotations.
When $`\rho` is a probability measure, $`\gamma` is the intensity of the process and its directional
distribution, the law of the direction $`\vartheta L_k` of a typical flat, is the image of $`\rho`
under $`\vartheta \mapsto \vartheta L_k`. The results here only need $`\rho` to be σ-finite, with
the image of $`\rho` in place of the directional distribution. For the rotation probability
$`\rho = \operatorname{rotationMeasure}(d)` the process is isotropic and its intensity measure is
$`\gamma` times the invariant flat measure. A negative $`\gamma` counts as $`0`.

The flats of the process are those of the atoms of the random measure. Two distinct atoms are in
general position almost surely, in two senses proved here:

* for $`2k < d`, two distinct flats are disjoint;
* if the image of $`\rho` under $`\vartheta \mapsto \vartheta L_k` gives measure zero to every
  direction, no two distinct flats are translates of each other.

In both cases the exceptional pairs of parameters form a null set for the square of the intensity
measure, and a Poisson random measure has almost surely no two distinct atoms in such a set
({name}`TauCeti.Probability.IsPoissonRandomMeasure.ae_notMem_of_prod_eq_zero`). For $`2k < d` the
flats meeting a fixed flat have offsets of Lebesgue measure zero, whatever their rotation; for the
second statement, translates have the same direction, and pairs of rotations with the same direction
are null for $`\rho \otimes \rho` when the image of $`\rho` gives measure zero to every direction.

## Main definitions

* {forward}`TauCeti.flatIntensity`: the intensity measure $`\gamma (\rho \otimes \lambda)` of a
  stationary $`k`-flat process.

## Main results

* {forward}`TauCeti.flatIntensity_rotationMeasure`: for the rotation probability, the intensity
  measure is $`\gamma` times the flat measure.
* {forward}`TauCeti.poissonFlat_disjoint`: for $`2k < d`, almost surely two distinct flats of a
  stationary Poisson $`k`-flat process are disjoint.
* {forward}`TauCeti.poissonFlat_not_translate`: if the image of $`\rho` gives measure zero to every
  direction, almost surely no two distinct flats are translates of each other.

## References

* R. Schneider and W. Weil, _Stochastic and Integral Geometry_, Springer, 2008, Theorem 4.4.2 and
  (4.25)–(4.28), p. 126, and Theorem 4.4.5, p. 128.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

open Probability

variable {d k : ℕ}

/-- The intensity measure $`\gamma (\rho \otimes \lambda)` of a stationary {lean}`k`-flat process in
$`\mathbb{R}^d`, on the parameters $`(\vartheta, y)` of the flats $`\vartheta (L_k + y)`. When
{lean}`ρ` is a probability measure, $`\gamma \ge 0` is the intensity of the process and its
directional distribution is the image of {lean}`ρ` under $`\vartheta \mapsto \vartheta L_k`; in
general {lean}`ρ` is any measure on the rotations. For $`\gamma < 0` it is the zero measure. -/
def flatIntensity (d k : ℕ) (γ : ℝ) (ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ)) :
    Measure (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ)) :=
  ENNReal.ofReal γ • ρ.prod volume

/-- The defining formula for the intensity measure of a flat process: $`\rho \otimes \lambda` scaled
by {lean}`ENNReal.ofReal γ`. -/
theorem flatIntensity_def (d k : ℕ) (γ : ℝ) (ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ)) :
    flatIntensity d k γ ρ = ENNReal.ofReal γ • ρ.prod volume :=
  (rfl)

/-- The intensity measure of an isotropic flat process, with the rotation probability as $`\rho`, is
{lean}`γ` times the invariant measure on affine flats. -/
theorem flatIntensity_rotationMeasure (d k : ℕ) (γ : ℝ) :
    flatIntensity d k γ (rotationMeasure d) = ENNReal.ofReal γ • flatMeasure d k := by
  rw [flatIntensity_def, flatMeasure_def]

instance instSigmaFiniteFlatIntensity (γ : ℝ) (ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ))
    [SigmaFinite ρ] : SigmaFinite (flatIntensity d k γ ρ) := by
  rw [flatIntensity_def, ← ENNReal.ofNNReal_toNNReal, ← ENNReal.smul_def]
  exact SMul.sigmaFinite γ.toNNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ}
  {ρ : Measure (Matrix.orthogonalGroup (Fin d) ℝ)} [SigmaFinite ρ]
  {N : Ω → Measure (Matrix.orthogonalGroup (Fin d) ℝ × ({i : Fin d // k ≤ i.val} → ℝ))}

/-- *Distinct flats are disjoint* (Schneider–Weil, Theorem 4.4.5): for $`2k < d`, almost surely
any two distinct atoms of a stationary Poisson {lean}`k`-flat process give disjoint flats. -/
theorem poissonFlat_disjoint (hk : 2 * k < d)
    (hN : IsPoissonRandomMeasure P N (flatIntensity d k γ ρ)) :
    ∀ᵐ ω ∂P, ∀ p ∈ (N ω).positiveSingletons, ∀ q ∈ (N ω).positiveSingletons, p ≠ q →
      Disjoint (affineFlat k p.1 p.2) (affineFlat k q.1 q.2) := by
  have hB := measurableSet_setOf_affineFlat_inter_nonempty (d := d) (k := k)
  -- The pairs of meeting flats are null: for each first flat, the second offsets are null.
  have hnull : (flatIntensity d k γ ρ).prod (flatIntensity d k γ ρ)
      {p | (affineFlat k p.1.1 p.1.2 ∩ affineFlat k p.2.1 p.2.2).Nonempty} = 0 := by
    refine Measure.measure_prod_null_of_ae_null hB (.of_forall fun p ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [flatIntensity_def, smul_apply, Measure.measure_prod_null_of_ae_null
      (measurable_prodMk_left hB) (.of_forall fun g ↦ volume_setOf_affineFlat_inter_nonempty hk
        p.1 g p.2), smul_zero]
  filter_upwards [hN.ae_notMem_of_prod_eq_zero hnull] with ω hω p hp q hq hpq
  exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 (hω p hp q hq hpq))

/-- *No distinct flats are translates* (Schneider–Weil, Theorem 4.4.5): if the image of {lean}`ρ`
under $`\vartheta \mapsto \vartheta L_k` (the directional distribution when {lean}`ρ` is a
probability measure) gives every direction measure zero, then almost surely no two distinct atoms of
a stationary Poisson {lean}`k`-flat process give flats that are translates of each other. -/
theorem poissonFlat_not_translate
    (hρ : NullSingletonClass (ρ.map fun g ↦ rotateSubspace g (coordSubspace d k)))
    (hN : IsPoissonRandomMeasure P N (flatIntensity d k γ ρ)) :
    ∀ᵐ ω ∂P, ∀ p ∈ (N ω).positiveSingletons, ∀ q ∈ (N ω).positiveSingletons, p ≠ q →
      ∀ x : EuclideanSpace ℝ (Fin d), (· + x) '' affineFlat k p.1 p.2 ≠ affineFlat k q.1 q.2 := by
  have hD := measurable_rotateSubspace_const (d := d) (coordSubspace d k)
  -- The pairs with the same direction are null: for each first flat, the rotations of the second
  -- flat with that direction form a null set, an atom of the directional distribution.
  have hnull : (flatIntensity d k γ ρ).prod (flatIntensity d k γ ρ)
      {p | rotateSubspace p.1.1 (coordSubspace d k) = rotateSubspace p.2.1 (coordSubspace d k)} =
        0 := by
    refine Measure.measure_prod_null_of_ae_null
      (measurableSet_eq_fun (hD.comp measurable_fst.fst) (hD.comp measurable_snd.fst))
      (.of_forall fun p ↦ ?_)
    have hρ0 : ρ ((fun g ↦ rotateSubspace g (coordSubspace d k)) ⁻¹'
        {rotateSubspace p.1 (coordSubspace d k)}) = 0 := by
      rw [← Measure.map_apply hD (measurableSet_singleton _)]
      exact measure_singleton _
    refine measure_mono_null (t := ((fun g ↦ rotateSubspace g (coordSubspace d k)) ⁻¹'
      {rotateSubspace p.1 (coordSubspace d k)}) ×ˢ univ) (fun q hq ↦ ⟨Eq.symm hq, trivial⟩) ?_
    simp [flatIntensity_def, hρ0]
  filter_upwards [hN.ae_notMem_of_prod_eq_zero hnull] with ω hω p hp q hq hpq x hx
  exact hω p hp q hq hpq (rotateSubspace_coordSubspace_eq_of_image_add_affineFlat hx)

end TauCeti
