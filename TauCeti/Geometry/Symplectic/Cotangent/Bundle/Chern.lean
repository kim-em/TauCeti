/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Geometry.Symplectic.Manifold.Aspherical
public import TauCeti.Topology.VectorBundle.Smul
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number of a cotangent bundle vanishes on spheres and tori

Let $`T^*M`, the bundle {name}`TauCeti.CotangentBundle` of $`I` and $`M` be the cotangent bundle of
a manifold with a finite-dimensional model, with its canonical symplectic form $`\omega = -d\lambda`
({name}`TauCeti.CotangentBundle.symplecticForm`). This file proves that the first Chern number of
$`\omega` vanishes on every sphere: $`c_1 : \pi_2(T\cdot M, p) \to \mathbb{Z}` is zero at every
point $`p` ({forward}`TauCeti.CotangentBundle.firstChernHom_symplecticForm_eq_zero`). Together with
the exactness of $`\omega`, which makes the symplectic area of every sphere vanish, this is the
symplectic asphericity of cotangent bundles that Hamiltonian Floer theory on $`T\cdot M` assumes.

The proof uses the fibre negation $`\nu(q, p) = (q, -p)` ({name}`TauCeti.CotangentBundle.fiberNeg`),
the fibre dilation by $`-1` ({name}`TauCeti.vectorBundleScalarDiffeomorph`), defined in
{module}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise`.

* It is anti-symplectic, $`\nu^* \omega = -\omega`
  ({name}`TauCeti.CotangentBundle.mpullback_fiberNeg_symplecticForm`, also from
  {module}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise`), so it reverses the first Chern
  number ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_map_of_mpullback_eq_neg`).
* It is homotopic to the identity through the fibre dilations by $`1 - 2t`, $`t \in [0, 1]`
  ({forward}`TauCeti.CotangentBundle.fiberNegHomotopy`), so it preserves the first Chern number.

So the first Chern number of every sphere is its own negative
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_eq_zero_of_mpullback_eq_neg`).
Classically the same vanishing is read off the zero section, along which $`T(T\cdot M)` is the
complexification $`TM \otimes \mathbb{C}` of $`TM`, a bundle isomorphic to its own conjugate.

The same argument applies to maps of the torus, read as maps of the square agreeing on opposite
edges: for every almost complex structure $`J` tamed by $`\omega`, the clutching number of
$`(T(T\cdot M), J)` ({name}`TauCeti.torusClutchingNumber`) vanishes on every map of the torus
({forward}`TauCeti.CotangentBundle.torusClutchingNumber_symplecticForm_eq_zero`). Together with the
exactness of $`\omega`, which makes the symplectic area of every torus vanish, this is the
symplectic atoroidality of cotangent bundles
({forward}`TauCeti.CotangentBundle.isSymplecticallyAtoroidal_symplecticForm`), under which
Hamiltonian Floer theory on $`T\cdot M` is graded on every free homotopy class of loops. In
particular cotangent bundles are symplectically aspherical
({forward}`TauCeti.CotangentBundle.isSymplecticallyAspherical_symplecticForm`).

The first Chern number on spheres is defined on Hausdorff σ-compact manifolds, so the base is
assumed Hausdorff and σ-compact there; then so is $`T\cdot M`
({name}`TauCeti.CotangentBundle.sigmaCompactSpace`), and the model of the base is
finite-dimensional. The base may have boundary or corners.

## Main results

* {forward}`TauCeti.CotangentBundle.fiberNegHomotopy`: the fibre negation is homotopic to the
  identity.
* {forward}`TauCeti.CotangentBundle.firstChernHom_symplecticForm_eq_zero`: the first Chern number of
  the canonical symplectic form vanishes on $`\pi_2(T\cdot M, p)`.
* {forward}`TauCeti.CotangentBundle.torusClutchingNumber_symplecticForm_eq_zero`: the first Chern
  number of $`(T(T\cdot M), J)`, for $`J` tamed by the canonical symplectic form, vanishes on every
  map of the torus.
* {forward}`TauCeti.CotangentBundle.isSymplecticallyAtoroidal_symplecticForm`,
  {forward}`TauCeti.CotangentBundle.isSymplecticallyAspherical_symplecticForm`: cotangent bundles
  are symplectically atoroidal and aspherical.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading of the Floer
  homology of $`T\cdot Q`, which uses $`2 c_1(T(T^*Q)) = 0`).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford (2017),
  Section 2.6 (the first Chern class of a symplectic manifold).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- *The fibre negation is homotopic to the identity*, through the fibre dilations
$`(q, p) \mapsto (q, (1 - 2t) p)`, $`t \in [0, 1]`. -/
def fiberNegHomotopy :
    (ContinuousMap.id (CotangentBundle I M)).Homotopy
      ⟨fiberNeg I M, (fiberNeg I M).continuous⟩ where
  toFun q := ⟨q.2.proj, (1 - 2 * (q.1 : ℝ)) • q.2.snd⟩
  continuous_toFun :=
    (continuous_const.sub (continuous_const.mul
      (continuous_subtypeVal.comp continuous_fst))).smul_totalSpace continuous_snd
  map_zero_left p := by simp
  map_one_left p := by
    rw [ContinuousMap.coe_mk, fiberNeg_apply]
    norm_num

@[simp]
theorem fiberNegHomotopy_apply (t : unitInterval) (p : CotangentBundle I M) :
    fiberNegHomotopy I M (t, p) = ⟨p.proj, (1 - 2 * (t : ℝ)) • p.snd⟩ :=
  (rfl)

variable [FiniteDimensional ℝ E]

/-- *The first Chern number of a cotangent bundle vanishes on tori.* For every almost complex
structure {lean}`J` on $`T\cdot M` tamed by the canonical symplectic form $`\omega`, regarded at any
smoothness level {lean}`n` and with any complex model fibre {lean}`G`, the clutching number of
$`(T(T\cdot M), J)` vanishes on every map {lean}`u` of the torus, read as a map of the square
agreeing on opposite edges. -/
theorem torusClutchingNumber_symplecticForm_eq_zero (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * Module.finrank ℂ G)]
    {J : SmoothAlmostComplexStructure (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)}
    (hJ : (symplecticForm I M).Tames J) (n : ℕ∞)
    (u : C(Fin 2 → unitInterval, CotangentBundle I M)) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber u = 0 :=
  hJ.torusClutchingNumber_eq_zero_of_mpullback_eq_neg G n (fiberNeg I M)
    mpullback_fiberNeg_symplecticForm (fiberNegHomotopy I M) u hR hT

variable [T2Space M] [SigmaCompactSpace M]

/-- *The first Chern number of a cotangent bundle vanishes on spheres.* For the canonical symplectic
form $`\omega` of $`T\cdot M`, the first Chern number $`c_1 : \pi_2(T\cdot M, p) \to \mathbb{Z}` is
zero at every point {lean}`p`. -/
theorem firstChernHom_symplecticForm_eq_zero (p : CotangentBundle I M) :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.firstChernHom p = 0 :=
  SmoothTwoForm.IsNondegenerate.firstChernHom_eq_zero_of_mpullback_eq_neg _ (fiberNeg I M)
    mpullback_fiberNeg_symplecticForm (fiberNegHomotopy I M) p

/-- *Cotangent bundles are symplectically atoroidal*: the canonical symplectic form
$`\omega = -d\lambda` is exact, so the symplectic area of every torus vanishes, and the first Chern
number of every torus vanishes. -/
theorem isSymplecticallyAtoroidal_symplecticForm :
    (symplecticForm I M).IsSymplecticallyAtoroidal where
  isNondegenerate := isSymplectic_symplecticForm.isNondegenerate
  vanishesOnTori := by
    rw [← mextDeriv_neg_liouvilleForm]
    exact vanishesOnTori_mextDeriv ((-liouvilleForm I M).isSmoothForm.of_le (by simp))
  torusChernNumber_eq_zero u := by
    have h := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
    let G := EuclideanSpace ℂ (Fin (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) / 2))
    have : Fact (Module.finrank ℝ (E × (E →L[ℝ] ℝ)) = 2 * Module.finrank ℂ G) :=
      ⟨h.two_mul_finrank_euclideanSpace (u 0)⟩
    obtain ⟨J, hJ⟩ := h.exists_compatible
    by_cases hu : (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]
    · rw [h.torusChernNumber_eq_torusClutchingNumber G hJ.tames ⊤ u]
      exact torusClutchingNumber_symplecticForm_eq_zero G hJ.tames ⊤ u hu.1 hu.2
    · exact h.torusChernNumber_eq_zero_of_not_periodic hu

/-- *Cotangent bundles are symplectically aspherical*: the symplectic area and the first Chern
number of every sphere vanish. -/
theorem isSymplecticallyAspherical_symplecticForm :
    (symplecticForm I M).IsSymplecticallyAspherical :=
  isSymplecticallyAtoroidal_symplecticForm.isSymplecticallyAspherical

end TauCeti.CotangentBundle
