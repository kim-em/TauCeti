/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman measure of the weight model

The Duistermaat–Heckman measure of a Hamiltonian torus action is the pushforward of the Liouville
measure by the moment map. This file computes it for the linear model $`\mathbb{C}^{\iota}` of
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic`, whose moment map is
$`\mu(q, p) = -\frac{1}{2} \sum_i (q_i^2 + p_i^2) \alpha_i` for weights
$`\alpha_i \in \mathfrak{t}^*`. The Liouville measure $`|\omega^n / n!|` of the standard form
$`\omega = \Sigma dq_i \land dp_i` is Lebesgue measure in the coordinates $`(q, p)`
({name}`TauCeti.SymplecticForm.liouvilleMeasure_constSmooth_stdSymplecticForm`), so the computations
are carried out for the pushforward of {name (full := MeasureTheory.MeasureSpace.volume)}`volume` on
{forward_lean}`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, and then restated for the
Duistermaat–Heckman measure of the symplectic manifold $`\mathbb{C}^{\iota}`
({forward}`TauCeti.duistermaatHeckmanMeasure_weightMomentMap`,
{forward}`Module.Basis.duistermaatHeckmanMeasure_weightMomentMap_neg`).

Since $`\mu` is the linear map $`a \mapsto \Sigma_i a_i (-\alpha_i)` applied to the moment map
$`(|z_i|^2 / 2)_i` of the reversed rotation action $`z_i \mapsto \exp(-i \theta_i) z_i`
({name}`TauCeti.weightMomentMap_eq_linearCombination_comp_halfSqRadii`), and the latter pushes
Lebesgue measure to $`(2\pi)^{|\iota|}` times Lebesgue measure on the closed positive orthant
({name}`TauCeti.map_volume_euclideanSpace_half_sq_add_sq`), for arbitrary weights the pushforward of
Lebesgue measure by $`\mu` is $`(2\pi)^{|\iota|}` times the image of Lebesgue measure on the orthant
under that linear map ({forward}`TauCeti.map_volume_weightMomentMap`).

When the negated weights form a basis $`b` of $`\mathfrak{t}^*`, so that
$`\mu = \frac{1}{2} \sum_i (q_i^2 + p_i^2) b_i` is the moment map of the action
$`z_i \mapsto \exp(-i b_i(\xi)) z_i`, this pushforward is $`(2\pi)^{|\iota|}` times the Haar measure
{name}`Module.Basis.addHaar` of $`b` (which gives the parallelepiped spanned by $`b` measure one)
restricted to the cone $`\{\nu \mid \forall i,\ 0 \le \operatorname{repr}_b(\nu)_i\}`
({forward}`Module.Basis.map_volume_weightMomentMap_neg`); that cone is the image of $`\mu`
({name}`Module.Basis.range_weightMomentMap_neg`). If $`b` is a $`\mathbb{Z}`-basis of the weight
lattice of a torus, {name}`Module.Basis.addHaar` of $`b` is the Lebesgue measure on
$`\mathfrak{t}^*` for which the weight lattice has covolume one. For the standard torus
$`\mathbb{R}^{\iota} / (2\pi\mathbb{Z})^{\iota}` acting on $`\mathbb{C}^{\iota}` by
$`z_j \mapsto \exp(-i \theta_j) z_j`, with moment map $`\mu_j = |z_j|^2 / 2`, this is the statement
that the Duistermaat–Heckman measure is $`(2\pi)^{|\iota|}` times Lebesgue measure on the positive
orthant. Near a fixed point of a symplectic toric manifold the action is modelled on this one, so
this is also the local form of the Duistermaat–Heckman measure there.

For a circle acting with positive weights, $`z_i \mapsto \exp(-i a_i \theta) z_i` with $`a_i > 0`,
the moment map is $`H = \Sigma_i a_i (q_i^2 + p_i^2) / 2`, and its Duistermaat–Heckman measure has a
density: it is $`(2\pi)^n` times the measure on $`[0, \infty)` with density
$`s^{n-1} / ((n-1)! \prod_i a_i)`, where $`n \ge 1` is the number of weights. This pushforward of
Lebesgue measure is general measure theory, proved in
{module}`TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant`
({name}`TauCeti.map_volume_sum_mul_half_sq_add_sq`). On the chamber $`(0, \infty)` of regular values
the density is a polynomial of degree $`n - 1`, and the factor $`1 / \prod_i a_i` records the
weights. For example, for weights $`(k, k)` on $`\mathbb{C}^2` the density is $`(2\pi)^2 s / k^2`.
The same computation for the weights $`a_i \nu` along a covector $`\nu \in \mathfrak{t}^*` gives the
Duistermaat–Heckman measure of the corresponding circle subgroup action, supported on the ray
through $`\nu` ({forward}`TauCeti.duistermaatHeckmanMeasure_weightMomentMap_neg_smul`).

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* Victor Guillemin, _Moment maps and combinatorial invariants of Hamiltonian $`T^n`-spaces_,
  Progress in Mathematics 122, Birkhäuser (1994), Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

variable {ι : Type*} [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

namespace TauCeti

variable [MeasurableSpace (StrongDual ℝ 𝔱)] [BorelSpace (StrongDual ℝ 𝔱)]

/-- *The Duistermaat–Heckman measure of the weight model.* For arbitrary weights {lean}`α`, the
moment map $`\mu = -\frac{1}{2} \sum_i (q_i^2 + p_i^2) \alpha_i` pushes Lebesgue measure on
$`\mathbb{C}^{\iota}` to $`(2\pi)^{|\iota|}` times the image of Lebesgue measure on the closed
positive orthant under $`a \mapsto \Sigma_i a_i (-\alpha_i)`. -/
theorem map_volume_weightMomentMap (α : ι → StrongDual ℝ 𝔱) :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).map (weightMomentMap α) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι •
        (volume.restrict (univ.pi fun _ ↦ Ici (0 : ℝ))).map
          (Fintype.linearCombination ℝ (-α)) := by
  have hL : Measurable (Fintype.linearCombination ℝ (-α)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hfun : weightMomentMap α = Fintype.linearCombination ℝ (-α) ∘
      fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fun i ↦ (x.1 i ^ 2 + x.2 i ^ 2) / 2 := by
    rw [weightMomentMap_eq_linearCombination_comp_halfSqRadii]
    congr 1
    ext x i
    simp
  rw [hfun, ← Measure.map_map hL (by fun_prop), map_volume_euclideanSpace_half_sq_add_sq,
    Measure.map_smul]
  exact hL.aemeasurable

/-- *The Duistermaat–Heckman measure of the weight model, as a symplectic manifold.* Regard
$`\mathbb{C}^{\iota}` as a manifold with the standard symplectic form $`\Sigma dq_i \land dp_i`,
whose Liouville measure is Lebesgue measure. Then the Duistermaat–Heckman measure of
$`\mu = -\frac{1}{2} \sum_i (q_i^2 + p_i^2) \alpha_i` is $`(2\pi)^{|\iota|}` times the image of
Lebesgue measure on the closed positive orthant under $`a \mapsto \Sigma_i a_i (-\alpha_i)`. -/
theorem duistermaatHeckmanMeasure_weightMomentMap (α : ι → StrongDual ℝ 𝔱) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth.duistermaatHeckmanMeasure
        (Fintype.card ι) (weightMomentMap α) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι •
        (volume.restrict (univ.pi fun _ ↦ Ici (0 : ℝ))).map
          (Fintype.linearCombination ℝ (-α)) := by
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def,
    SymplecticForm.liouvilleMeasure_constSmooth_stdSymplecticForm, map_volume_weightMomentMap]

/-! ### Circle actions with positive weights -/

/-- *The Duistermaat–Heckman measure of the weight model of a circle action.* For weights $`a_i > 0`
and a covector $`\nu \in \mathfrak{t}^*`, the moment map
$`\mu = \frac{1}{2} \sum_i (q_i^2 + p_i^2) a_i \nu` of the action
$`z_i \mapsto \exp(-i a_i \nu(\xi)) z_i` on $`\mathbb{C}^{\iota}`, for {lean}`ι` with $`n \ge 1`
elements, pushes Lebesgue measure to $`(2\pi)^n` times the image under $`s \mapsto s \nu` of the
measure on $`[0, \infty)` with density $`s^{n-1} / ((n-1)! \prod_i a_i)`. -/
theorem map_volume_weightMomentMap_neg_smul [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (ν : StrongDual ℝ 𝔱) :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).map
        (weightMomentMap fun i ↦ -(a i • ν)) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι •
        ((volume.restrict (Ici 0)).withDensity fun s ↦ ENNReal.ofReal
          (s ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial * ∏ i, a i))).map
            fun s ↦ s • ν := by
  have hfun : weightMomentMap (fun i ↦ -(a i • ν)) =
      (fun s : ℝ ↦ s • ν) ∘ fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ∑ i, a i * ((x.1 i ^ 2 + x.2 i ^ 2) / 2) := by
    funext x
    rw [weightMomentMap_def, Function.comp_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext ξ
    simp only [smul_neg, smul_smul, neg_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_volume_sum_mul_half_sq_add_sq ha, Measure.map_smul]
  exact (continuous_id.smul continuous_const).measurable.aemeasurable

/-- *The Duistermaat–Heckman measure of the weight model of a circle action, as a symplectic
manifold.* Regard $`\mathbb{C}^{\iota}`, for {lean}`ι` with $`n \ge 1` elements, as a manifold with
the standard symplectic form $`\Sigma dq_i \land dp_i`. For weights $`a_i > 0` and a covector
$`\nu \in \mathfrak{t}^*`, the Duistermaat–Heckman measure of
$`\mu = \frac{1}{2} \sum_i (q_i^2 + p_i^2) a_i \nu` is $`(2\pi)^n` times the image under
$`s \mapsto s \nu` of the measure on $`[0, \infty)` with density $`s^{n-1} / ((n-1)! \prod_i a_i)`.
-/
theorem duistermaatHeckmanMeasure_weightMomentMap_neg_smul [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (ν : StrongDual ℝ 𝔱) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth.duistermaatHeckmanMeasure
        (Fintype.card ι) (weightMomentMap fun i ↦ -(a i • ν)) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι •
        ((volume.restrict (Ici 0)).withDensity fun s ↦ ENNReal.ofReal
          (s ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial * ∏ i, a i))).map
            fun s ↦ s • ν := by
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def,
    SymplecticForm.liouvilleMeasure_constSmooth_stdSymplecticForm,
    map_volume_weightMomentMap_neg_smul ha]

end TauCeti

namespace Module.Basis

open TauCeti

variable [MeasurableSpace (StrongDual ℝ 𝔱)] [BorelSpace (StrongDual ℝ 𝔱)]

/-- *The Duistermaat–Heckman measure of the weight model with a basis of negated weights.* If
{lean}`b` is a basis of $`\mathfrak{t}^*`, the moment map
$`\mu = \frac{1}{2} \sum_i (q_i^2 + p_i^2) b_i` of the action $`z_i \mapsto \exp(-i b_i(\xi)) z_i`
pushes Lebesgue measure on $`\mathbb{C}^{\iota}` to $`(2\pi)^{|\iota|}` times the Haar measure
normalized by {lean}`b`, restricted to the cone {lean}`{ν | ∀ i, 0 ≤ b.repr ν i}`, which is the
image of $`\mu` ({name}`Module.Basis.range_weightMomentMap_neg`). -/
theorem map_volume_weightMomentMap_neg (b : Basis ι ℝ (StrongDual ℝ 𝔱)) :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).map (weightMomentMap (-⇑b)) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι • b.addHaar.restrict {ν | ∀ i, 0 ≤ b.repr ν i} := by
  have : FiniteDimensional ℝ (StrongDual ℝ 𝔱) := b.finiteDimensional_of_finite
  rw [map_volume_weightMomentMap, neg_neg]
  congr 1
  let L := b.equivFun.symm.toContinuousLinearEquiv
  have hL : (Fintype.linearCombination ℝ ⇑b : (ι → ℝ) → StrongDual ℝ 𝔱) = L :=
    funext fun a ↦ (b.equivFun_symm_apply a).symm
  have hmap : (Pi.basisFun ℝ ι).map L.toLinearEquiv = b := by
    classical
    ext i : 1
    rw [Basis.map_apply, Pi.basisFun_apply]
    -- `L` is `b.equivFun.symm`, repackaged as a continuous linear equivalence.
    exact Basis.equivFun_symm_single b i
  have hvol : (volume : Measure (ι → ℝ)).map L = b.addHaar := by
    rw [← Module.Basis.addHaar_basisFun, Module.Basis.map_addHaar, hmap]
  have hS : L ⁻¹' {ν | ∀ i, 0 ≤ b.repr ν i} = univ.pi fun _ ↦ Ici 0 := by
    ext a
    simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi, mem_Ici, L,
      LinearEquiv.coe_toContinuousLinearEquiv', ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hSm : MeasurableSet {ν : StrongDual ℝ 𝔱 | ∀ i, 0 ≤ b.repr ν i} := by
    rw [← L.symm.preimage_symm_preimage {ν | ∀ i, 0 ≤ b.repr ν i}, L.symm_symm, hS]
    exact L.symm.continuous.measurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)
  rw [hL, ← hvol, Measure.restrict_map L.continuous.measurable hSm, hS]

/-- *The Duistermaat–Heckman measure of the weight model with a basis of negated weights, as a
symplectic manifold.* If {lean}`b` is a basis of $`\mathfrak{t}^*`, the moment map
$`\mu = \frac{1}{2} \sum_i (q_i^2 + p_i^2) b_i` of the action $`z_i \mapsto \exp(-i b_i(\xi)) z_i`
on $`\mathbb{C}^{\iota}`, with the standard symplectic form, has Duistermaat–Heckman measure
$`(2\pi)^{|\iota|}` times the Haar measure normalized by {lean}`b`, restricted to the cone
{lean}`{ν | ∀ i, 0 ≤ b.repr ν i}`. For the standard torus
$`\mathbb{R}^{\iota} / (2\pi\mathbb{Z})^{\iota}` acting by $`z_j \mapsto \exp(-i \theta_j) z_j`,
with {lean}`b` the standard basis of the weight lattice, this is $`(2\pi)^{|\iota|}` times Lebesgue
measure on the positive orthant. -/
theorem duistermaatHeckmanMeasure_weightMomentMap_neg (b : Basis ι ℝ (StrongDual ℝ 𝔱)) :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth.duistermaatHeckmanMeasure
        (Fintype.card ι) (weightMomentMap (-⇑b)) =
      ENNReal.ofReal (2 * π) ^ Fintype.card ι • b.addHaar.restrict {ν | ∀ i, 0 ≤ b.repr ν i} := by
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def,
    SymplecticForm.liouvilleMeasure_constSmooth_stdSymplecticForm, map_volume_weightMomentMap_neg]

end Module.Basis
