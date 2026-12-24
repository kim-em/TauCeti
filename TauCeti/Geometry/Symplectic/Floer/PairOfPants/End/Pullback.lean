/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import scripts.DocRoles

set_option doc.verso true

/-!
# The ends of a Floer pair of pants in a manifold as Floer half-cylinders

Let $`\omega` be a two-form on a manifold $`M` and let $`K` be a Hamiltonian perturbation on the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` with values in functions on $`M`, equal to
$`H_q(t) dt` beyond some height $`T_0` on each end $`q`. On the end $`q`, the positive end chart
$`\varphi'_q(s, t) = \varphi_q(\pm s, \pm t)` ({name}`TauCeti.Floer.positiveEndChart`) is
holomorphic, and beyond $`T_0` it pulls $`K` back to $`H'_q(t) dt` for the positive end Hamiltonian
$`H'_q(t, x) = \pm H_q(\pm t, x)` ({name}`TauCeti.Floer.positiveEndHamiltonian`). This file
transfers the Floer equation and the energy of a map $`u : S \to M` to $`u \circ \varphi'_q`:

* since the perturbed derivative is natural under changes of domain coordinates
  ({name}`TauCeti.SmoothTwoForm.perturbedMFDeriv_perturbationPullback`), $`u \circ \varphi'_q`
  solves the Floer equation of a half-cylinder for $`H'_q` exactly when $`u` solves
  $`(du - X_K)^{0,1} = 0`, since the derivative of $`\varphi'_q` is complex linear and invertible
  ({forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff`);
  so for a $`C^n` solution $`u` on $`S`, with $`n \ge 1`, and structures $`J_q(t)` beyond $`T_0`,
  the reading $`u \circ \varphi'_q` is $`C^n` on the half-cylinder $`s > 0`, of period one in $`t`,
  and solves the Floer equation of $`H'_q(t) dt` and $`J_q(t)` beyond the height $`\max T_0 2`
  ({forward (full := TauCeti.SmoothTwoForm.contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart)}`SmoothTwoForm.contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart`,
  and for the Floer equation alone
  {forward (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le)}`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le`);
* its energy over a part $`s` of a band of angular width one beyond $`\max T_0 0` is the energy of
  $`u` over $`\varphi'_q(s)`
  ({forward}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset`),
  and more generally, when $`u` is only defined on an open set $`U` containing the part $`\pm s > a`
  of the end, for $`a \ge T_0`, on a part $`s` of a band beyond $`a`
  ({forward (full := TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen)}`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen`);
* so its energy over a half-cylinder $`(a, \infty) \times [0, 1]` with $`a \ge \max T_0 0` is at
  most the energy of $`u` over $`S`
  ({forward}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le`), and
  more generally, when $`u` is only defined near the end, at most its energy over any open set
  containing the part $`\pm s > a` of the end
  ({forward (full := TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen)}`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen`,
  and for a measurable subset of a band of angular width one
  {forward (full := TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen)}`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen`);
* pointwise, its energy density is the Jacobian of $`\varphi'_q` times the energy density of $`u`
  ({forward}`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_positiveEndChart`);
* at the time $`\pm t` of the end, $`X_{H'_q(\pm t)} = \pm X_{H_q(t)}`
  ({forward}`TauCeti.SmoothTwoForm.hamiltonianVectorField_positiveEndHamiltonian_endSign_mul`).

The datum $`H'_q(t) dt` does not depend on $`s`, so the same holds for the translated ends
$`v(z) = u(\varphi'_q(z + (R, 0)))` at every height $`R`: they solve one cylindrical Floer equation,
whatever $`R`
({forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add`),
and their energy over a part of a window of angular width one is the energy of $`u` over its image
({forward}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq`),
hence at most the energy of $`u` over $`S`
({forward}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le`).
Both hold as well when $`u` is only defined on an open set containing the part $`\pm s > a` of the
end, for $`a \ge T_0`
({forward (full := TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen)}`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen`,
{forward (full := TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen)}`SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen`).
These are the two inputs of compactness along the ends, where the heights $`R` tend to infinity.

These are used in {module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold` to
obtain the orbits at the ends of a pair of pants in a manifold, and, for a constant form, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit` for a symplectic vector
space.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the asymptotics of the pair-of-pants product.
-/

public section

open Set Filter MeasureTheory Function TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold ENNReal

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

/-! ### Hamiltonian vector fields in positive end charts -/

/-- At the time $`\pm t` of the end, the Hamiltonian vector field of the positive end Hamiltonian
$`H'_q` is $`\pm` that of $`H_q` at the time {lean}`t`: $`X_{H'_q(\pm t)} = \pm X_{H_q(t)}`. -/
theorem hamiltonianVectorField_positiveEndHamiltonian_endSign_mul (q : Puncture) (t : ℝ)
    (x : M) :
    ω.hamiltonianVectorField (positiveEndHamiltonian H q (q.endSign * t)) x =
      q.endSign • ω.hamiltonianVectorField (H q t) x := by
  rw [← hamiltonianVectorField_const_smul]
  congr 1
  funext y
  rw [positiveEndHamiltonian_apply, endSign_mul_endSign_mul, Pi.smul_apply, smul_eq_mul]


/-! ### The ends of a Floer pair of pants as Floer half-cylinders -/

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- Beyond {lean}`T₀` on the end {lean}`q`, the components of {lean}`K` in the end coordinates are
differentiable in the target point when the end Hamiltonian is. -/
private theorem mdifferentiableAt_perturbation_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (v : ℂ) (y : M) :
    MDifferentiableAt I 𝓘(ℝ)
      (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) y := by
  have hre : T₀ ≤ q.endSign *
      (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).re := by
    rw [positiveEndChart_apply, re_endCoord_endChart]
    simpa [← mul_assoc] using hζ
  have h : (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) = fun x ↦
      H q (q.endCoord (Complex.equivRealProdCLM.symm (positiveEndChart q ζ))).im x *
        q.endAngularForm (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) v := by
    funext x
    rw [hKH _ x hre, smul_apply, smul_eq_mul]
  rw [h]
  exact ((hHd _) y).mul mdifferentiableAt_const

/-- On the positive end beyond {lean}`T₀`, the pulled-back perturbation is $`H'_q(t) dt`. -/
private theorem perturbedMFDeriv_comp_positiveEndChart_eq {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) {u : ℝ × ℝ → M} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ =
      ω.perturbedMFDeriv
        (perturbationPullback (positiveEndChart q)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal)
        (perturbationPullback (positiveEndChart q)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag)
        (u ∘ positiveEndChart q) ζ := by
  have hs := funext fun x ↦
    perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ x
  have ht := funext fun x ↦
    perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [perturbedMFDeriv_apply, perturbedMFDeriv_apply, hs, ht]

/-- *The ends of a Floer pair of pants are exactly Floer half-cylinders.* Let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be
differentiable at the image $`\varphi'_q(\zeta)` of a point {lean}`ζ` with $`s \ge T_0` of the
positive end chart. Then $`u \circ \varphi'_q` solves the Floer equation
$`\partial_s v + J (\partial_t v - X_{H'_q}(v)) = 0` of a half-cylinder at {lean}`ζ`, for the end
Hamiltonian $`H'_q` of the positive end, exactly when {lean}`u` solves the Floer equation
$`(du - X_K)^{0,1} = 0` for the almost complex structure {lean}`J` at $`\varphi'_q(\zeta)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {ζ : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u (positiveEndChart q ζ)))} (hζ : T₀ ≤ ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) ζ).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q ζ)).toLinearMap := by
  have hφ := isComplexLinearMap_fderiv_positiveEndChart q ζ
  -- The perturbed derivative of `u ∘ φ'_q` is that of `u` composed with the derivative of `φ'_q`.
  rw [perturbedMFDeriv_comp_positiveEndChart_eq hKH hH hζ,
    ω.perturbedMFDeriv_perturbationPullback
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) hu
      (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ 1 _)
      (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ Complex.I _),
    ContinuousLinearMap.toLinearMap_comp]
  exact isComplexLinearMap_comp_iff_of_surjective hφ (surjective_fderiv_positiveEndChart q ζ)

/-- *The ends of a Floer pair of pants solve the Floer equation of a half-cylinder.* Let {lean}`K`
be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let
{lean}`u` solve the Floer equation $`(du - X_K)^{0,1} = 0` for the almost complex structure
{lean}`J` at the image $`\varphi'_q(\zeta)` of a point {lean}`ζ` with $`s \ge T_0` of the positive
end chart. Then $`u \circ \varphi'_q` solves the Floer equation
$`\partial_s v + J (\partial_t v - X_{H'_q}(v)) = 0` of a half-cylinder at {lean}`ζ`, for the end
Hamiltonian $`H'_q` of the positive end. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {ζ : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u (positiveEndChart q ζ)))} (hζ : T₀ ≤ ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ).toLinearMap :=
  (isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_iff hKH hH hHd hζ hu).2 hfloer

/-- *The end of a Floer solution with a cylindrical end solves the Floer equation of a
half-cylinder.* Let {lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q` of
$`S = \mathbb{C} \setminus \{0, 1\}`, and let {lean}`u` be a $`C^1` solution on $`S` of the Floer
equation of {lean}`K` for structures {lean}`J` which on the end {lean}`q` beyond {lean}`T₀` are
structures $`J_q(t)` in the positive end chart $`\varphi'_q`. Then its reading $`u \circ \varphi'_q`
solves the Floer equation of the cylindrical datum $`H'_q(t) dt`, for the end Hamiltonian $`H'_q` in
the positive end chart, and the structures $`J_q(t)` beyond the height {lean}`max T₀ 2`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (z : ℝ × ℝ) (hz : max T₀ 2 ≤ z.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (u (positiveEndChart q z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) z).toLinearMap := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  have hS : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right T₀ 2])
  have hJz : J (positiveEndChart q z) = Jq z.2 := funext fun x ↦
    hJe z.1 z.2 x ((le_max_left T₀ 2).trans hz)
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    ((le_max_left T₀ 2).trans hz)
    ((hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).mdifferentiableAt
      one_ne_zero) (hfl _ hS)
  rwa [hJz] at h

/-- *The reading of a Floer solution with a cylindrical end.* Let {lean}`K` be equal to $`H_q(t) dt`
beyond {lean}`T₀` on the end {lean}`q` of $`S = \mathbb{C} \setminus \{0, 1\}`, and let {lean}`u` be
a $`C^n` solution on $`S`, with $`n \ge 1`, of the Floer equation of {lean}`K` for structures
{lean}`J` which on the end {lean}`q` beyond {lean}`T₀` are structures $`J_q(t)` in the positive end
chart $`\varphi'_q`. Then its reading $`u \circ \varphi'_q` is $`C^n` on the half-cylinder $`s > 0`,
of period one in $`t`, and solves the Floer equation of the cylindrical datum $`H'_q(t) dt` and the
structures $`J_q(t)` beyond the height {lean}`max T₀ 2`. -/
theorem contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ positiveEndChart q) (Ioi 0 ×ˢ univ) ∧
      (∀ s, Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      ∀ z : ℝ × ℝ, max T₀ 2 ≤ z.1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (Jq z.2 ((u ∘ positiveEndChart q) z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
            (u ∘ positiveEndChart q) z).toLinearMap :=
  -- The points of positive height lie in `S`.
  ⟨hu.comp (contDiff_positiveEndChart q _).contMDiff.contMDiffOn fun _ hz ↦
      positiveEndChart_mem_thricePuncturedSphereReal hz.1,
    fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one],
    isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le hKH hH hHs hJe
      (hu.of_le hn) hfl⟩

/-- *The energy density of an end of a Floer pair of pants.* Let {lean}`K` be equal to $`H_q(t) dt`
beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be
differentiable at the image $`\varphi'_q(\zeta)` of a point {lean}`ζ` with $`s \ge T_0` of the
positive end chart. Then the energy density of $`u \circ \varphi'_q` for the end Hamiltonian $`H'_q`
at {lean}`ζ` is the Jacobian of $`\varphi'_q` at {lean}`ζ` times the energy density of {lean}`u` at
$`\varphi'_q(\zeta)`. -/
theorem floerEnergyDensity_comp_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ)) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ).det * ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q ζ) := by
  rw [floerEnergyDensity_def, perturbedMFDeriv_comp_positiveEndChart_eq hKH hH hζ,
    ← floerEnergyDensity_def]
  exact ω.floerEnergyDensity_perturbationPullback
    (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) hu
    (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ 1 _)
    (mdifferentiableAt_perturbation_positiveEndChart hKH hHd hζ Complex.I _)

/-- *The energy of a part of an end of a Floer solution on an open set is the energy of its image.*
Let {lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable
$`H_q`, and let {lean}`u` be differentiable on an open set {lean}`U` which contains the part
$`\pm s > a` of the end {lean}`q`, for some $`a \ge T_0`. The energy of $`u \circ \varphi'_q` for
the end Hamiltonian $`H'_q` over a measurable subset {lean}`s` of a band
$`(a, \infty) \times (t_0, t_0 + 1)` of angular width one is the energy of {lean}`u` over the image
$`\varphi'_q(s)`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ Ioi a ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) =
      ∫⁻ z in positiveEndChart q '' s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
  -- On `s` the energy density is the Jacobian times the energy density of `u`.
  have hdens : ∀ ζ ∈ s, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) ζ =
        |(fderiv ℝ (positiveEndChart q) ζ).det| * e (positiveEndChart q ζ) := by
    intro ζ hζ
    have hζU := haU ζ (hst hζ).1
    rw [abs_of_pos (det_fderiv_positiveEndChart_pos q ζ)]
    exact floerEnergyDensity_comp_positiveEndChart hKH hH hHd (haT.trans (hst hζ).1.le)
      ((hu _ hζU).mdifferentiableAt (hU.mem_nhds hζU))
  exact (lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul hs
    ((injOn_positiveEndChart q t₀).mono
      (hst.trans (prod_mono (subset_univ _) Ioo_subset_Ico_self)))
    (fun ζ _ ↦ (contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) hdens).symm

/-- *The energy of a part of an end of a Floer solution on an open set.* Let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be
differentiable on an open set {lean}`U` which contains the part $`\pm s > a` of the end {lean}`q`,
for some $`a \ge T_0`. The energy of $`u \circ \varphi'_q` for the end Hamiltonian $`H'_q` over a
measurable subset {lean}`s` of a band $`(a, \infty) \times (t_0, t_0 + 1)` of angular width one is
at most the energy of {lean}`u` over {lean}`U`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ Ioi a ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  rw [setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen q hKH hH hHd
    hU hu haT haU hs hst]
  refine lintegral_mono_set ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  exact haU ζ (hst hζ).1

/-- *The energy of a part of an end of a Floer pair of pants is the energy of its image.* Let
{lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable
$`H_q`, and let {lean}`u` be differentiable on $`S`. The energy of $`u \circ \varphi'_q` for the end
Hamiltonian $`H'_q` over a measurable subset {lean}`s` of a band
$`(\max T_0 0, \infty) \times (t_0, t_0 + 1)` of angular width one is the energy of {lean}`u` over
the image $`\varphi'_q(s)`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : s ⊆ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) =
      ∫⁻ z in positiveEndChart q '' s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right T₀ 0).trans_lt hζ))
    hs hst

/-- *The energy of a part of an end of a Floer pair of pants.* Let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be
differentiable on $`S`. The energy of $`u \circ \varphi'_q` for the end Hamiltonian $`H'_q` over a
measurable subset {lean}`s` of a band $`(\max T_0 0, \infty) \times (t_0, t_0 + 1)` of angular width
one is at most the energy of {lean}`u` over $`S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : s ⊆ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right T₀ 0).trans_lt hζ))
    hs hst

/-- *The energy of an end of a Floer solution on an open set.* Let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be
differentiable on an open set {lean}`U` which contains the part $`\pm s > a` of the end {lean}`q`,
for some $`a \ge T_0`. The energy of $`u \circ \varphi'_q` for the end Hamiltonian $`H'_q` over the
half-cylinder $`(a, \infty) \times [0, 1]` is at most the energy of {lean}`u` over {lean}`U`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) :
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- The closed band differs from the open one by a null set.
  have hae : (Ioi a ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Ioi a ×ˢ Ioo 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ioo_ae_eq_Icc.symm
  rw [setLIntegral_congr hae]
  exact setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q hKH hH hHd
    hU hu haT haU (measurableSet_Ioi.prod measurableSet_Ioo) (by rw [zero_add])

/-- *The energy of an end of a Floer pair of pants.* Let {lean}`K` be equal to $`H_q(t) dt` beyond
{lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be differentiable on
$`S`. The energy of $`u \circ \varphi'_q` for the end Hamiltonian $`H'_q` over the half-cylinder
$`(a, \infty) \times [0, 1]`, for {lean}`a ≥ max T₀ 0`, is at most the energy of {lean}`u` over
$`S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_le (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    {a : ℝ} (ha₀ : 0 ≤ a) (haT : T₀ ≤ a) :
    ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu haT fun _ hζ ↦
      positiveEndChart_mem_thricePuncturedSphereReal (ha₀.trans_lt hζ)


/-! ### Translated ends -/

/-- *The translated ends of a Floer pair of pants solve one cylindrical Floer equation.* Let
{lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable
$`H_q`, let {lean}`R` be a height, and let {lean}`u` solve the Floer equation
$`(du - X_K)^{0,1} = 0` for the structure {lean}`J` at the image $`\varphi'_q(z + (R, 0))` of a
point {lean}`z` with {lean}`T₀ ≤ z.1 + R`. Then the translated end
$`v(w) = u(\varphi'_q(w + (R, 0)))` solves $`\partial_s v + J (\partial_t v - X_{H'_q(t)}(v)) = 0`
at {lean}`z`, for the end Hamiltonian $`H'_q` of the positive end, which does not depend on
{lean}`R`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (R : ℝ) {z : ℝ × ℝ}
    {J : AlmostComplexStructure (TangentSpace I (u (positiveEndChart q (z + (R, 0)))))}
    (hz : T₀ ≤ z.1 + R)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (R, 0))))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q (z + (R, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun w ↦ u (positiveEndChart q (w + (R, 0)))) z).toLinearMap := by
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    (ζ := z + (R, 0)) (by simpa using hz) hu hfloer
  -- The datum `H'_q(t) dt` is invariant under the translation `(s, t) ↦ (s + R, t)`.
  have heq := ω.perturbedMFDeriv_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) (R, 0) z
  simp only [Prod.snd_add, add_zero, comp_apply] at heq
  rwa [heq]

/-- *The energy of a translated end of a Floer solution on an open set is the energy of its image.*
Let {lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable
$`H_q`, and let {lean}`u` be differentiable on an open set {lean}`U` which contains the part
$`\pm s > a` of the end {lean}`q`, for some $`a \ge T_0`. Let {lean}`R` be a height and {lean}`s` a
measurable set whose translate $`s + (R, 0)` lies in a band $`(a, \infty) \times (t_0, t_0 + 1)` of
angular width one. Then the energy of the translated end $`z \mapsto u(\varphi'_q(z + (R, 0)))` for
the end Hamiltonian $`H'_q` over {lean}`s` is the energy of {lean}`u` over the image of {lean}`s`
under $`z \mapsto \varphi'_q(z + (R, 0))`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi a ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) =
      ∫⁻ z in (fun z ↦ positiveEndChart q (z + (R, 0))) '' s, ENNReal.ofReal
        (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  -- The energy of the translated end over `s` is that of `u ∘ φ'_q` over `s + (R, 0)`.
  have h := ω.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) (R, 0)
    ((· + ((R, 0) : ℝ × ℝ)) '' s)
  rw [preimage_image_eq _ (add_left_injective _)] at h
  simp only [Prod.snd_add, add_zero, comp_apply] at h
  rw [h, setLIntegral_floerEnergyDensity_comp_positiveEndChart_eq_of_subset_of_isOpen q hKH hH hHd
    hU hu haT haU ((measurableEmbedding_addRight _).measurableSet_image' hs)
    (by rintro _ ⟨z, hz, rfl⟩; exact hst z hz), image_image]

/-- *The energy of a translated end of a Floer pair of pants is the energy of its image.* Let
{lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable
$`H_q`, and let {lean}`u` be differentiable on $`S`. Let {lean}`R` be a height and {lean}`s` a
measurable set whose translate $`s + (R, 0)` lies in a band
$`(\max T_0 0, \infty) \times (t_0, t_0 + 1)` of angular width one. Then the energy of the
translated end $`z \mapsto u(\varphi'_q(z + (R, 0)))` for the end Hamiltonian $`H'_q` over {lean}`s`
is the energy of {lean}`u` over the image of {lean}`s` under $`z \mapsto \varphi'_q(z + (R, 0))`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) =
      ∫⁻ z in (fun z ↦ positiveEndChart q (z + (R, 0))) '' s, ENNReal.ofReal
        (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right T₀ 0).trans_lt hζ))
    R hs hst

/-- *The energy of a translated end of a Floer solution on an open set.* Let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be
differentiable on an open set {lean}`U` which contains the part $`\pm s > a` of the end {lean}`q`,
for some $`a \ge T_0`. Let {lean}`R` be a height and {lean}`s` a measurable set whose translate
$`s + (R, 0)` lies in a band $`(a, \infty) \times (t_0, t_0 + 1)` of angular width one. Then the
energy of the translated end $`z \mapsto u(\varphi'_q(z + (R, 0)))` for the end Hamiltonian $`H'_q`
over {lean}`s` is at most the energy of {lean}`u` over {lean}`U`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u U) {a : ℝ} (haT : T₀ ≤ a)
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi a ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) ≤
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  rw [setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen q hKH hH hHd hU hu haT
    haU R hs hst]
  refine lintegral_mono_set ?_
  rintro _ ⟨z, hz, rfl⟩
  exact haU _ (hst z hz).1

/-- *The energy of a translated end of a Floer pair of pants.* Let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for differentiable $`H_q`, and let {lean}`u` be
differentiable on $`S`. Let {lean}`R` be a height and {lean}`s` a measurable set whose translate
$`s + (R, 0)` lies in a band $`(\max T_0 0, \infty) \times (t_0, t_0 + 1)` of angular width one.
Then the energy of the translated end $`z \mapsto u(\varphi'_q(z + (R, 0)))` for the end Hamiltonian
$`H'_q` over {lean}`s` is at most the energy of {lean}`u` over $`S`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (R : ℝ) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ}
    (hst : ∀ z ∈ s, z + (R, 0) ∈ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) :
    ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z) ≤
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) :=
  setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen q hKH hH hHd
    isOpen_thricePuncturedSphereReal hu (le_max_left T₀ 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right T₀ 0).trans_lt hζ))
    R hs hst

end SmoothTwoForm

end TauCeti
