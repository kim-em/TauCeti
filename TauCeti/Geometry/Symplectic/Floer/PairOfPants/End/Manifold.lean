/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Asymptotic orbits at the ends of a Floer pair of pants in a manifold

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M`, such as a closed
symplectic manifold, let $`K` be a Hamiltonian perturbation on the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` equal to $`H_q(t) dt` beyond some height $`T_0` on each end
$`q`, for period-one Hamiltonians $`H_q` on $`M`, and let $`u : S \to M` solve the Floer equation
$`(du - X_K)^{0,1} = 0` with image in a compact set $`B \subseteq M`. This file proves that when
$`u` has finite energy it breaks off a $`1`-periodic orbit of $`H_q` at each end $`q` and converges
along the whole end when $`(e \circ u) \circ \varphi'_q` has bounded derivative on a strip and the
$`1`-periodic orbits of $`H_q` in $`B` are isolated or nondegenerate. When some end loop is
contractible, it suffices to check the orbits in the contractible sector. The energy identity
appears in {module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold.Energy`.

The vector-space counterparts are
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit` and
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Convergence`. On a manifold
target, uniform convergence and uniform tameness near $`B` are measured through a $`C^1` map
$`e : M \to F` into a finite-dimensional normed space, injective on $`B` and with injective
differential at the points of $`B`. On a compact Hausdorff manifold such a map exists by Mathlib's
{name (scope := "Mathlib.Geometry.Manifold.WhitneyEmbedding")}`exists_embedding_euclidean_of_compact`.

*Positive end charts.* On the end $`q`, the positive end chart
$`\varphi'_q(s, t) = \varphi_q(\pm s, \pm t)` ({name}`TauCeti.Floer.positiveEndChart`), with the
sign $`+1` on the input ends $`0`, $`1` and $`-1` on the output end $`\infty`, is holomorphic, and
beyond $`T_0` it pulls $`K` back to $`H'_q(t) dt` for the positive end Hamiltonian
$`H'_q(t, x) = \pm H_q(\pm t, x)` ({name}`TauCeti.Floer.positiveEndHamiltonian`). By
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback`, $`u \circ \varphi'_q` solves
the half-cylinder Floer equation for $`H'_q`
({name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart`), and its
energy over $`(a, \infty) \times [0, 1]` with $`a \ge \max T_0 0` is at most the energy of $`u` over
$`S` ({name}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le`).
Reading a (contractible) $`1`-periodic orbit of $`H'_q` with the time $`\pm t` of the end gives a
(contractible) $`1`-periodic orbit of $`H_q`, and vice versa
({forward}`TauCeti.SmoothTwoForm.mem_periodicSolutions_comp_endSign_mul`,
{forward}`TauCeti.SmoothTwoForm.mem_periodicSolutions_positiveEndHamiltonian_iff`,
{forward}`TauCeti.SmoothTwoForm.mem_contractiblePeriodicSolutions_comp_endSign_mul`, and
{forward}`TauCeti.SmoothTwoForm.mem_contractiblePeriodicSolutions_positiveEndHamiltonian_iff`).
Since this reading fixes $`t = 0`, $`1`-periodic orbits of $`H_q` isolated at $`t = 0` give
$`1`-periodic orbits of $`H'_q` isolated at $`t = 0`
({forward}`TauCeti.SmoothTwoForm.forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq`).
On an input end $`H'_q = H_q`, so the orbits of $`H'_q` at every end are nondegenerate when those of
$`H_q` at the input ends and of $`H'_{\infty}` are
({forward}`TauCeti.SmoothTwoForm.isNondegenerateFixedPt_positiveEndHamiltonian`). Read in the charts
of $`M`, the data $`H'_q` and $`J_q(\pm t)` of the positive end chart are as smooth as those of the
end ({forward}`TauCeti.Floer.contDiffOn_almostComplexInChartAt_endSign_mul`, and in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_positiveEndHamiltonian)}`contDiffOn_hamiltonianVectorFieldInChartAt_positiveEndHamiltonian`).

*Orbits and convergence at the ends.* Applying the manifold half-cylinder theorems of
{module}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Manifold` to $`u \circ \varphi'_q` gives, at
a fixed end $`q`:

* along a sequence $`s_n \to \infty`, uniform convergence (after $`e`) and pointwise convergence in
  $`M` of the end loops $`t \mapsto u(\varphi_q(\pm s_n, t))` to a $`1`-periodic orbit of $`H_q` in
  $`B`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isCompact)}`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isCompact`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer)}`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). Only the part of the domain along
  the end matters: the same holds for a map defined only on an open set containing the part
  $`\pm s > a` of one end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen)}`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`),
  which applies to the ends of other punctured spheres built from $`S`;
* along the whole end $`s \to \infty`, when $`(e \circ u) \circ \varphi'_q` has bounded derivative
  on a strip and the $`1`-periodic orbits of $`H_q` in $`B` (or only the contractible ones, when
  some end loop is contractible in $`M`) are isolated — in particular when $`H_q` is $`C^2` on a
  Hausdorff boundaryless manifold and each such orbit starts at a nondegenerate fixed point of
  $`\operatorname{timeDependentFlowOf}(X_{H_q}, 0, 1)` — uniform and pointwise convergence of
  $`t \mapsto u(\varphi_q(\pm s, t))` to a single $`1`-periodic orbit $`y_q` of $`H_q`, again also
  for a map defined only on an open set containing the part $`\pm s > a` of the end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isOpen)}`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isOpen`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated)}`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact)}`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer)}`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer`,
  and their contractible counterparts
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated)}`exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact)}`exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact`,
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer)}`exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer`).

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the asymptotics and the energy identity of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on
  Hamiltonian perturbations on punctured surfaces and their energy identities.
-/

public section

open Set Filter Topology MeasureTheory Function TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold ENNReal

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

/-! ### Orbits in positive end charts -/

/-- Reading a one-periodic orbit of the positive end Hamiltonian $`H'_q` with the time $`\pm t` of
the end gives a one-periodic orbit of $`H_q`. -/
theorem mem_periodicSolutions_comp_endSign_mul {q : Puncture} {x : ℝ → M}
    (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
      1) :
    (fun t ↦ x (q.endSign * t)) ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 :=
  by
  rw [mem_periodicSolutions] at hx ⊢
  refine ⟨fun t ↦ ?_, periodic_comp_endSign_mul hx.2⟩
  -- The velocity `±X_{H'_q(±t)}` of `x` at `±t`, rescaled by the sign of the end, is `X_{H_q(t)}`.
  have h : (1 : ℝ →L[ℝ] ℝ).smulRight (ω.hamiltonianVectorField (H q t) (x (q.endSign * t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q (q.endSign * t))
            (x (q.endSign * t))) ∘SL (1 : ℝ →L[ℝ] ℝ).smulRight q.endSign := by
    simp [ContinuousLinearMap.smulRight_comp_smulRight,
      hamiltonianVectorField_positiveEndHamiltonian_endSign_mul, smul_smul]
  rw [h]
  refine (hx.1 (q.endSign * t)).comp t (hasMFDerivAt_iff_hasFDerivAt.2 ?_)
  exact ((hasDerivAt_id' t).const_mul q.endSign).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext_ring (by simp))

/-- *Isolated orbits in positive end charts.* Time reversal fixes $`t = 0`, so if every
$`1`-periodic orbit of $`H_q` in {lean}`B` is isolated at $`t = 0` among the $`1`-periodic orbits of
$`H_q` in {lean}`B`, then so is every $`1`-periodic orbit in {lean}`B` of the positive end
Hamiltonian $`H'_q(t) = \pm H_q(\pm t)`. -/
theorem forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq {q : Puncture}
    {B : Set M}
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) → ∀ᶠ p in 𝓝 (y 0),
        ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          (∀ t, y' t ∈ B) → y' 0 = p → y' = y) :
    ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      (∀ t, x t ∈ B) → ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
        (∀ t, x' t ∈ B) → x' 0 = p → x' = x := by
  intro x hx hxB
  have h0 := hiso (fun t ↦ x (q.endSign * t)) (mem_periodicSolutions_comp_endSign_mul hx)
    (fun t ↦ hxB _)
  rw [mul_zero] at h0
  refine h0.mono fun p hp x' hx' hx'B hx'0 ↦ funext fun t ↦ ?_
  have heq := congrFun (hp (fun r ↦ x' (q.endSign * r))
    (mem_periodicSolutions_comp_endSign_mul hx') (fun r ↦ hx'B _)
    (by simpa only [mul_zero] using hx'0)) (q.endSign * t)
  simpa only [← mul_assoc, endSign_mul_self, one_mul] using heq

/-- A curve {lean}`x` is a $`1`-periodic orbit of the positive end Hamiltonian $`H'_q` if and only
if $`t \mapsto x(\pm t)`, with the sign of the end, is a $`1`-periodic orbit of $`H_q`. -/
theorem mem_periodicSolutions_positiveEndHamiltonian_iff {q : Puncture} {x : ℝ → M} :
    x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 ↔
      (fun t ↦ x (q.endSign * t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 := by
  refine ⟨mem_periodicSolutions_comp_endSign_mul, fun hx ↦ ?_⟩
  have hx' : (fun t ↦ (fun r ↦ x (q.endSign * r)) (q.endSign * t)) = x := by
    funext t
    simp only [endSign_mul_endSign_mul]
  have h := mem_periodicSolutions_comp_endSign_mul (ω := ω) (H := positiveEndHamiltonian H)
    (by rwa [positiveEndHamiltonian_positiveEndHamiltonian])
  rwa [hx'] at h

/-- Reading a contractible $`1`-periodic orbit of the positive end Hamiltonian $`H'_q` with the time
$`\pm t` of the end gives a contractible $`1`-periodic orbit of $`H_q`. -/
theorem mem_contractiblePeriodicSolutions_comp_endSign_mul {q : Puncture} {x : ℝ → M}
    (hx : x ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) :
    (fun t ↦ x (q.endSign * t)) ∈
      contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 := by
  obtain ⟨hx, g, hg, hgx⟩ := mem_contractiblePeriodicSolutions.1 hx
  have h := hg.exists_addCircle_comp_mul one_ne_zero q.endSign_ne_zero
  rw [abs_endSign, div_one] at h
  obtain ⟨g', hg', hgg'⟩ := h
  exact mem_contractiblePeriodicSolutions.2
    ⟨mem_periodicSolutions_comp_endSign_mul hx, g', hg', fun t ↦ by rw [hgg', hgx, mul_comm]⟩

/-- A curve {lean}`x` is a contractible $`1`-periodic orbit of the positive end Hamiltonian $`H'_q`
if and only if $`t \mapsto x(\pm t)` is a contractible $`1`-periodic orbit of $`H_q`. -/
theorem mem_contractiblePeriodicSolutions_positiveEndHamiltonian_iff {q : Puncture} {x : ℝ → M} :
    x ∈ contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 ↔
      (fun t ↦ x (q.endSign * t)) ∈
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 := by
  refine ⟨mem_contractiblePeriodicSolutions_comp_endSign_mul, fun hx ↦ ?_⟩
  have hx' : (fun t ↦ (fun r ↦ x (q.endSign * r)) (q.endSign * t)) = x := by
    funext t
    simp only [endSign_mul_endSign_mul]
  have h := mem_contractiblePeriodicSolutions_comp_endSign_mul (ω := ω)
    (H := positiveEndHamiltonian H) (by rwa [positiveEndHamiltonian_positiveEndHamiltonian])
  rwa [hx'] at h

/-- The orbits of the positive end Hamiltonian $`H'_r` are nondegenerate at every end {lean}`r` if
those of {lean}`H r` at every input end $`r \ne \infty` and of the reversed output Hamiltonian
$`H'_{\infty}` are: on an input end $`H'_r = H r`. -/
theorem isNondegenerateFixedPt_positiveEndHamiltonian
    (hnd : ∀ r, r ≠ inf → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H r t)) 0 1) (y 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) 0 1) (x 0))
    (r : Puncture) : ∀ x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H r t)) 0 1) (x 0) := by
  by_cases hr : r = inf
  · subst hr
    exact hndinf
  · rw [positiveEndHamiltonian_of_endSign_eq_one H (endSign_eq_one hr)]
    exact hnd r hr

/-- Let {lean}`u` be defined on an open set {lean}`U` containing the part $`\pm s > a` of the end
{lean}`q`, for some $`a \ge T_0`. Beyond {lean}`a`, $`u \circ \varphi'_q` is a $`C^1`,
$`1`-periodic, {lean}`B`-valued, finite-energy solution of the coordinate half-cylinder Floer
equation for $`H'_q`. -/
private theorem positiveEndChart_halfCylinder (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    {B : Set M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) (huB : ∀ z ∈ U, u z ∈ B)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haT : T₀ ≤ a) (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun w ↦ u (positiveEndChart q w)) (Ioi a ×ˢ univ) ∧
      (∀ s, a < s → Periodic (fun t ↦ u (positiveEndChart q (s, t))) 1) ∧
      (∀ s, a < s → ∀ t, u (positiveEndChart q (s, t)) ∈ B) ∧
      (∀ z ∈ Ioi a ×ˢ Icc 0 1,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (positiveEndChart q w)) z stdComplexLineReal +
          J (positiveEndChart q z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ u (positiveEndChart q w)) z stdComplexLineImag -
              ω.hamiltonianVectorField (positiveEndHamiltonian H q z.2)
                (u (positiveEndChart q z))) = 0) ∧
      ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (fun w ↦ u (positiveEndChart q w)) z) ≠ ⊤ := by
  have hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t) := fun t ↦
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  refine ⟨hu.comp (contDiff_positiveEndChart q 1).contMDiff.contMDiffOn fun z hz ↦ haU z hz.1,
    fun _ _ _ ↦ by simp only [positiveEndChart_add_one],
    fun s hs t ↦ huB _ (haU (s, t) hs), fun z hz ↦ ?_,
    ne_top_of_le_ne_top hE (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q
      hKH hH hHd hU (hu.mdifferentiableOn one_ne_zero) haT haU)⟩
  have hS := haU z hz.1
  have hcl := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    (haT.trans hz.1.le) ((hu.contMDiffAt (hU.mem_nhds hS)).mdifferentiableAt one_ne_zero)
    (hfloer _ hS)
  have hiff := (ω.isComplexLinearMap_perturbedMFDeriv_iff (fun _ _ ↦ 0)
    (fun w ↦ positiveEndHamiltonian H q w.2) (fun w ↦ u (positiveEndChart q w)) z
    (J (positiveEndChart q z))).1 hcl
  simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hiff

/-- Transfer a $`1`-periodic orbit {lean}`x` of $`H'_q` in {lean}`B` and uniform/pointwise
convergence of $`u(\varphi'_q(\sigma i, \cdot))` to {lean}`x` into a $`1`-periodic orbit
$`t \mapsto x(\pm t)` of $`H_q` in {lean}`B` and convergence of the end loops
$`u(\varphi_q(\pm\sigma i, \cdot))`. -/
theorem mem_periodicSolutions_and_tendstoUniformly_endChart_of_positiveEndChart
    {ι α : Type*} [UniformSpace α] {f : M → α} {l : Filter ι} {σ : ι → ℝ} {B : Set M}
    {u : ℝ × ℝ → M} {q : Puncture} {x : ℝ → M}
    (hx : x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
    (hxB : ∀ t, x t ∈ B)
    (hconv : TendstoUniformly (fun i t ↦ f (u (positiveEndChart q (σ i, t)))) (f ∘ x) l)
    (hpt : ∀ t, Tendsto (fun i ↦ u (positiveEndChart q (σ i, t))) l (𝓝 (x t))) :
    (fun t ↦ x (q.endSign * t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ∧
      (∀ t, x (q.endSign * t) ∈ B) ∧
      TendstoUniformly (fun i t ↦ f (u (endChart q (q.endSign * σ i, t))))
        (f ∘ fun t ↦ x (q.endSign * t)) l ∧
      ∀ t, Tendsto (fun i ↦ u (endChart q (q.endSign * σ i, t))) l
        (𝓝 (x (q.endSign * t))) := by
  refine ⟨mem_periodicSolutions_comp_endSign_mul hx, fun _ ↦ hxB _, ?_, fun t ↦ ?_⟩
  · rw [funext fun i ↦ comp_endChart_eq_comp_positiveEndChart (fun z ↦ f (u z)) q (σ i)]
    exact hconv.comp _
  · simpa only [endChart_eq_positiveEndChart] using hpt (q.endSign * t)

/-! ### Asymptotic orbits at the ends -/

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {e : M → F}

/-- Reading a family of structures $`J(t)` with the time $`\pm t` of the end {lean}`q`, as in the
positive end chart, keeps it $`C^n` in the charts of {lean}`M`. -/
theorem _root_.TauCeti.Floer.contDiffOn_almostComplexInChartAt_endSign_mul {n : WithTop ℕ∞}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} (q : Puncture) {α : M}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target)) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (q.endSign * z.2))
      (univ ×ˢ (extChartAt I α).target) :=
  contDiffOn_almostComplexInChartAt_comp (f := fun z : ℝ × ℝ ↦ (z.1, q.endSign * z.2)) hJ
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)) fun _ hp ↦ ⟨mem_univ _, hp.2⟩

namespace IsNondegenerate

/-- The Hamiltonian vector field of the positive end Hamiltonian $`H'_q(t)` of a $`C^{n+1}` end
Hamiltonian $`H_q`, read in the chart at {lean}`α`, is $`C^n`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_positiveEndHamiltonian
    (hω : ω.IsNondegenerate) {q : Puncture} {n : ℕ∞}
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (H q))) (s : Set (ℝ × ℝ))
    (α : M) :
    ContDiffOn ℝ n
      (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ positiveEndHamiltonian H q z.2)
      (s ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (fun _ _ _ ↦
    ((contMDiff_uncurry_positiveEndHamiltonian hHs).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α

/-! #### Breaking off periodic orbits along sequences -/

/-- *A finite-energy Floer solution breaks off an orbit along an end of the pair of pants.* Let
{lean}`ω` be a nondegenerate two-form on a manifold {lean}`M`, let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on an end {lean}`q`, for a $`1`-periodic $`C^1` Hamiltonian $`H_q`,
and let {lean}`u` be $`C^1` on an open set {lean}`U`, with image in a compact set {lean}`B`, solving
the Floer equation $`(du - X_K)^{0,1} = 0` on {lean}`U`. Let $`e : M \to F` be a $`C^1` map into a
finite-dimensional normed space, injective on {lean}`B` and with injective differential at the
points of {lean}`B`, and suppose that the almost complex structures are uniformly tame with respect
to {lean}`e` on {lean}`U`: $`c \|de(v)\|^2 \le \omega(v, J(z)(v))` with $`c > 0`. If the energy of
{lean}`u` over {lean}`U` is finite and {lean}`U` contains the part $`\pm s > a` of the end
{lean}`q`, then there are a $`1`-periodic orbit $`y` of the Hamiltonian vector field of $`H_q` in
{lean}`B` and $`s_n \to \infty` such that the loops $`t \mapsto u(\varphi_q(\pm s_n, t))`, with the
sign of the end, converge to $`y`, pointwise in {lean}`M` and uniformly after applying {lean}`e`.

Only the part of {lean}`U` along the end matters, so {lean}`u` need not be defined on the whole pair
of pants: this applies to the ends of domains that contain an end of $`S`, such as the ends of a
plumbed four-punctured sphere. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen
    (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B) (he_inj : InjOn e B)
    (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) (huB : ∀ z ∈ U, u z ∈ B)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z v))
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨hu', hper', huB', hfloer', hE'⟩ :=
    positiveEndChart_halfCylinder q hKH hH hHs hU hu huB hfloer hE (le_max_left T₀ a)
      fun ζ hζ ↦ haU ζ ((le_max_right T₀ a).trans_lt hζ)
  obtain ⟨x, hx, hxB, σ, -, hσ, hconv, hpt, -⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_isCompact
      (contMDiff_uncurry_positiveEndHamiltonian hHs)
      (periodic_positiveEndHamiltonian hH) he hB he_inj hde hu' hper' huB'
      (fun z ↦ J (positiveEndChart q z)) hc
      (fun z hz v ↦ hJc _ (haU _ ((le_max_right T₀ a).trans_lt hz.1)) v) hfloer' hE'
  obtain ⟨hy, hyB, hconv', hpt'⟩ :=
    mem_periodicSolutions_and_tendstoUniformly_endChart_of_positiveEndChart hx hxB hconv hpt
  exact ⟨_, hy, hyB, σ, hσ, hconv', hpt'⟩

/-- *A finite-energy Floer pair of pants in a manifold breaks off an orbit at each end.* Let
{lean}`ω` be a nondegenerate two-form on a manifold {lean}`M`, let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on an end {lean}`q`, for a $`1`-periodic $`C^1` Hamiltonian $`H_q`,
and let {lean}`u` be $`C^1` on $`S`, with image in a compact set {lean}`B`, solving the Floer
equation $`(du - X_K)^{0,1} = 0` on $`S`. Let $`e : M \to F` be a $`C^1` map into a
finite-dimensional normed space, injective on {lean}`B` and with injective differential at the
points of {lean}`B`, and suppose that the almost complex structures are uniformly tame with respect
to {lean}`e`: $`c \|de(v)\|^2 \le \omega(v, J(z)(v))` with $`c > 0`. If the energy of {lean}`u` over
$`S` is finite, then at the end {lean}`q` there are a $`1`-periodic orbit $`y` of the Hamiltonian
vector field of $`H_q` in {lean}`B` and $`s_n \to \infty` such that the loops
$`t \mapsto u(\varphi_q(\pm s_n, t))`, with the sign of the end, converge to $`y`, pointwise in
{lean}`M` and uniformly after applying {lean}`e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isCompact
    (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B) (he_inj : InjOn e B)
    (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z v))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) :=
  hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen q hKH hH hHs he hB
    he_inj hde isOpen_thricePuncturedSphereReal hu huB J hc hJc hfloer hE (a := 0)
    fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ

/-- *A finite-energy Floer pair of pants in a closed manifold breaks off an orbit at each end.* Let
{lean}`ω` be a nondegenerate two-form on a compact manifold {lean}`M`, let {lean}`K` be equal to
$`H_q(t) dt` beyond {lean}`T₀` on an end {lean}`q`, for a $`1`-periodic $`C^1` Hamiltonian $`H_q`,
and let {lean}`u` be $`C^1` on $`S`, solving the Floer equation $`(du - X_K)^{0,1} = 0` on $`S`. Let
$`e : M \to F` be a $`C^1` injective map with injective differential into a finite-dimensional
normed space, and suppose that the almost complex structures are uniformly tame with respect to
{lean}`e`: $`c \|de(v)\|^2 \le \omega(v, J(z)(v))` with $`c > 0`. If the energy of {lean}`u` over
$`S` is finite, then at the end {lean}`q` there are a $`1`-periodic orbit $`y` of the Hamiltonian
vector field of $`H_q` and $`s_n \to \infty` such that the loops
$`t \mapsto u(\varphi_q(\pm s_n, t))`, with the sign of the end, converge to $`y`, pointwise in
{lean}`M` and uniformly after applying {lean}`e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer
    [CompactSpace M] (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z v))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isCompact q hKH hH hHs
      he isCompact_univ he_inj.injOn (fun p _ ↦ hde p) hu (fun _ _ ↦ mem_univ _) J hc hJc hfloer hE
  exact ⟨y, hy, h⟩

/-! #### Convergence of the ends to isolated and nondegenerate orbits -/

/-- *Convergence of an end of a Floer solution in a manifold to an isolated orbit.* Let {lean}`ω` be
a nondegenerate two-form on a finite-dimensional manifold {lean}`M`, {lean}`K` equal to $`H_q(t) dt`
beyond {lean}`T₀` on an end {lean}`q` for a $`1`-periodic $`C^1` Hamiltonian $`H_q`, and {lean}`u` a
$`C^1` map on an open set {lean}`U` containing the part $`\pm s > a` of the end {lean}`q`, with
image in a compact set $`B \subseteq M`, solving $`(du - X_K)^{0,1} = 0` on {lean}`U` with finite
energy over {lean}`U`. Let $`e : M \to F` be $`C^1`, injective on {lean}`B` with injective
differential at the points of {lean}`B`. Suppose that on $`(b, \infty) \times [0, 1]` in the
positive end chart $`\varphi'_q` the derivative of $`(e \circ u) \circ \varphi'_q` is bounded and
$`c \|de(v)\|^2 \le \omega(v, J(\varphi'_q(z))(v))` with $`c > 0`, and that each $`1`-periodic orbit
$`y` of $`H_q` in {lean}`B` is isolated at $`t = 0` among the $`1`-periodic orbits of $`H_q` in
{lean}`B`. Then the end loops $`t \mapsto u(\varphi_q(\pm s, t))` converge as $`s \to \infty` to a
single $`1`-periodic orbit $`y` of $`H_q` in {lean}`B`, uniformly after {lean}`e` and pointwise in
{lean}`M`.

Only the part of {lean}`U` along the end matters, so {lean}`u` need not be defined on the whole pair
of pants: this applies to solutions defined off finitely many points, such as the limits of
sequences of Floer solutions off their bubbling points. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isOpen
    (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B)
    (he_inj : InjOn e B) (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (huB : ∀ z ∈ U, u z ∈ B) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) {b C : ℝ}
    (hC : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ ((e ∘ u) ∘ positiveEndChart q) z‖ ≤ C)
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) → ∀ᶠ p in 𝓝 (y 0),
        ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          (∀ t, y' t ∈ B) → y' 0 = p → y' = y) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  set a' := max (max T₀ a) b
  have haa : a ≤ a' := (le_max_right _ _).trans (le_max_left _ _)
  have haT : T₀ ≤ a' := (le_max_left _ _).trans (le_max_left _ _)
  have hab {z : ℝ × ℝ} (hz : z ∈ Ioi a' ×ˢ Icc 0 1) : z ∈ Ioi b ×ˢ Icc 0 1 :=
    ⟨(le_max_right _ _).trans_lt hz.1, hz.2⟩
  obtain ⟨hu', hper', huB', hfloer', hE'⟩ :=
    positiveEndChart_halfCylinder q hKH hH hHs hU hu huB hfloer hE haT
      fun ζ hζ ↦ haU ζ (haa.trans_lt hζ)
  obtain ⟨x, hx, hxB, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_isolated
      (contMDiff_uncurry_positiveEndHamiltonian hHs)
      (periodic_positiveEndHamiltonian hH) he hB he_inj hde hu' hper' huB'
      (fun z ↦ J (positiveEndChart q z)) hc (fun z hz v ↦ hJc z (hab hz) v) hfloer' hE'
      (fun z hz ↦ hC z (hab hz))
      (forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq hiso)
  exact ⟨_, mem_periodicSolutions_and_tendstoUniformly_endChart_of_positiveEndChart
    (σ := id) hx hxB hconv hpt⟩

/-- *Convergence of an end of a Floer pair of pants in a manifold to an isolated orbit.* Let
{lean}`ω` be a nondegenerate two-form on a finite-dimensional manifold {lean}`M`, {lean}`K` equal to
$`H_q(t) dt` beyond {lean}`T₀` on an end {lean}`q` for a $`1`-periodic $`C^1` Hamiltonian $`H_q`,
and {lean}`u` a $`C^1` map on $`S` with image in a compact set $`B \subseteq M`, solving
$`(du - X_K)^{0,1} = 0` on $`S` with finite energy. Let $`e : M \to F` be $`C^1`, injective on
{lean}`B` with injective differential at the points of {lean}`B`. Suppose that on
$`(b, \infty) \times [0, 1]` in the positive end chart $`\varphi'_q` the derivative of
$`(e \circ u) \circ \varphi'_q` is bounded and $`c \|de(v)\|^2 \le \omega(v, J(\varphi'_q(z))(v))`
with $`c > 0`, and that each $`1`-periodic orbit $`y` of $`H_q` in {lean}`B` is isolated at $`t = 0`
among the $`1`-periodic orbits of $`H_q` in {lean}`B`. Then the end loops
$`t \mapsto u(\varphi_q(\pm s, t))` converge as $`s \to \infty` to a single $`1`-periodic orbit $`y`
of $`H_q` in {lean}`B`, uniformly after {lean}`e` and pointwise in {lean}`M`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated
    (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B)
    (he_inj : InjOn e B) (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {b C : ℝ}
    (hC : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ ((e ∘ u) ∘ positiveEndChart q) z‖ ≤ C)
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) → ∀ᶠ p in 𝓝 (y 0),
        ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          (∀ t, y' t ∈ B) → y' 0 = p → y' = y) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) :=
  hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isOpen q hKH hH hHs
    he hB he_inj hde isOpen_thricePuncturedSphereReal hu huB J hfloer hE (a := 0)
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ) hC hc hJc hiso

/-- *Convergence of an end of a Floer pair of pants in a manifold to a nondegenerate orbit.* Let
{lean}`ω` be a nondegenerate two-form on a Hausdorff boundaryless manifold {lean}`M`, {lean}`K`
equal to $`H_q(t) dt` beyond {lean}`T₀` on an end {lean}`q` for a $`1`-periodic $`C^2` Hamiltonian
$`H_q`, and {lean}`u` a $`C^1` map on $`S` with image in a compact set $`B \subseteq M`, solving
$`(du - X_K)^{0,1} = 0` on $`S` with finite energy. Let $`e : M \to F` be $`C^1`, injective on
{lean}`B` with injective differential at the points of {lean}`B`. Suppose that on
$`(b, \infty) \times [0, 1]` in the positive end chart $`\varphi'_q` the derivative of
$`(e \circ u) \circ \varphi'_q` is bounded and $`c \|de(v)\|^2 \le \omega(v, J(\varphi'_q(z))(v))`
with $`c > 0`, and that every $`1`-periodic orbit $`y` of $`H_q` in {lean}`B` is nondegenerate:
$`y(0)` is a nondegenerate fixed point of $`\operatorname{timeDependentFlowOf}(X_{H_q}, 0, 1)`. Then
the end loops $`t \mapsto u(\varphi_q(\pm s, t))` converge as $`s \to \infty` to a single
$`1`-periodic orbit $`y` of $`H_q` in {lean}`B`, uniformly after {lean}`e` and pointwise in
{lean}`M`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact
    [T2Space M] [BoundarylessManifold I M] (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B)
    (he_inj : InjOn e B) (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {b C : ℝ}
    (hC : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ ((e ∘ u) ∘ positiveEndChart q) z‖ ≤ C)
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1, (∀ t, y t ∈ B) ∧
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) :=
  hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated q hKH hH
    (hHs.of_le one_le_two) he hB he_inj hde hu huB J hfloer hE hC hc hJc
    (hω.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq hHs hnd)

/-- *Convergence of an end of a Floer pair of pants in a closed manifold to a nondegenerate orbit.*
Specialization of
{name}`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact` when
{lean}`M` is compact and {forward_lean}`B = univ`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer
    [CompactSpace M] [T2Space M] [BoundarylessManifold I M] (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {b C : ℝ}
    (hC : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ ((e ∘ u) ∘ positiveEndChart q) z‖ ≤ C)
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact q hKH hH
      hHs he isCompact_univ he_inj.injOn (fun p _ ↦ hde p) hu (fun _ _ ↦ mem_univ _) J hfloer hE
      hC hc hJc fun y hy _ ↦ hnd y hy
  exact ⟨y, hy, h⟩

/-- *Convergence of a contractible end of a Floer pair of pants to an isolated contractible orbit.*
Under the hypotheses of
{name}`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated`, if some
end loop $`t \mapsto u(\varphi_q(\pm s, t))` ($`s > 0`) is contractible in {lean}`M` and every
contractible $`1`-periodic orbit of $`H_q` in {lean}`B` is isolated at $`t = 0` among contractible
$`1`-periodic orbits of $`H_q` in {lean}`B` (noncontractible orbits need not be isolated), then
$`t \mapsto u(\varphi_q(\pm s, t))` converges as $`s \to \infty` to a single contractible
$`1`-periodic orbit $`y` of $`H_q` in {lean}`B`. -/
theorem
    exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated
    (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B)
    (he_inj : InjOn e B) (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
    (hnull : ∃ s > 0, ∃ g : C(AddCircle (1 : ℝ), M), g.Nullhomotopic ∧
      ∀ t : ℝ, g t = u (endChart q (q.endSign * s, t)))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {b C : ℝ}
    (hC : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ ((e ∘ u) ∘ positiveEndChart q) z‖ ≤ C)
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hiso : ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) → ∀ᶠ p in 𝓝 (y 0),
        ∀ y' ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          (∀ t, y' t ∈ B) → y' 0 = p → y' = y) :
    ∃ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) ∧
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  set a := max (max T₀ 0) b
  have ha₀ : 0 ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have haT : T₀ ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have hab {z : ℝ × ℝ} (hz : z ∈ Ioi a ×ˢ Icc 0 1) : z ∈ Ioi b ×ˢ Icc 0 1 :=
    ⟨(le_max_right _ _).trans_lt hz.1, hz.2⟩
  obtain ⟨hu', hper', huB', hfloer', hE'⟩ :=
    positiveEndChart_halfCylinder q hKH hH hHs isOpen_thricePuncturedSphereReal hu huB
      hfloer hE haT fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (ha₀.trans_lt hζ)
  -- Propagate null-homotopy along `(0, ∞)` to height `a + 1` and reverse/keep speed `±1`.
  have hnull' : ∃ s > a, ∃ g : C(AddCircle (1 : ℝ), M), g.Nullhomotopic ∧
      ∀ t : ℝ, g t = u (positiveEndChart q (s, t)) := by
    obtain ⟨s₀, hs₀, h₀⟩ := hnull
    have huc : ContinuousOn (fun w : ℝ × ℝ ↦ u (endChart q (q.endSign * w.1, w.2)))
        (Ioi 0 ×ˢ univ) :=
      hu.continuousOn.comp
        (((contDiff_endChart q 0).continuous.comp
          ((continuous_const.mul continuous_fst).prodMk continuous_snd)).continuousOn)
        fun w hw ↦ by
          rw [endChart_eq_positiveEndChart]
          exact positiveEndChart_mem_thricePuncturedSphereReal hw.1
    obtain ⟨g₁, hg₁, hgg₁⟩ := ((convex_Ioi (0 : ℝ)).isPathConnected ⟨s₀, hs₀⟩)
      |>.exists_nullhomotopic_addCircle_of_periodic huc
        (fun _ _ _ ↦ by simp only [endChart_add_one]) hs₀ h₀ (ha₀.trans_lt (lt_add_one a))
    have h₂ := hg₁.exists_addCircle_comp_mul one_ne_zero q.endSign_ne_zero
    rw [abs_endSign, div_one] at h₂
    obtain ⟨g₂, hg₂, hgg₂⟩ := h₂
    refine ⟨a + 1, lt_add_one a, g₂, hg₂, fun t ↦ ?_⟩
    rw [hgg₂, hgg₁, mul_comm t, positiveEndChart_mk]
  have hiso' : ∀ x ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1, (∀ t, x t ∈ B) →
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
        (∀ t, x' t ∈ B) → x' 0 = p → x' = x := by
    intro x hx hxB
    have h0 := hiso (fun t ↦ x (q.endSign * t))
      (mem_contractiblePeriodicSolutions_comp_endSign_mul hx) (fun t ↦ hxB _)
    rw [mul_zero] at h0
    refine h0.mono fun p hp x' hx' hx'B hx'0 ↦ funext fun t ↦ ?_
    have heq := congrFun (hp (fun r ↦ x' (q.endSign * r))
      (mem_contractiblePeriodicSolutions_comp_endSign_mul hx') (fun r ↦ hx'B _)
      (by simpa only [mul_zero] using hx'0)) (q.endSign * t)
    simpa only [← mul_assoc, endSign_mul_self, one_mul] using heq
  obtain ⟨x, hx, hxB, hconv, hpt⟩ :=
    hω.exists_mem_contractiblePeriodicSolutions_tendstoUniformly_atTop_of_floer_of_isolated
      (contMDiff_uncurry_positiveEndHamiltonian hHs)
      (periodic_positiveEndHamiltonian hH) he hB he_inj hde hu' hper' huB' hnull'
      (fun z ↦ J (positiveEndChart q z)) hc (fun z hz v ↦ hJc z (hab hz) v) hfloer' hE'
      (fun z hz ↦ hC z (hab hz)) hiso'
  exact ⟨_, mem_contractiblePeriodicSolutions_comp_endSign_mul hx,
    (mem_periodicSolutions_and_tendstoUniformly_endChart_of_positiveEndChart (σ := id)
      (contractiblePeriodicSolutions_subset hx) hxB hconv hpt).2⟩

/-- *Convergence of a contractible end of a Floer pair of pants to a nondegenerate contractible
orbit.* Specialization of
{name}`exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated`
on a Hausdorff boundaryless manifold with $`H_q` of class $`C^2`, assuming nondegeneracy only on
{name}`TauCeti.contractiblePeriodicSolutions`. -/
theorem
    exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact
    [T2Space M] [BoundarylessManifold I M] (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B)
    (he_inj : InjOn e B) (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (huB : ∀ z ∈ thricePuncturedSphereReal, u z ∈ B)
    (hnull : ∃ s > 0, ∃ g : C(AddCircle (1 : ℝ), M), g.Nullhomotopic ∧
      ∀ t : ℝ, g t = u (endChart q (q.endSign * s, t)))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {b C : ℝ}
    (hC : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ ((e ∘ u) ∘ positiveEndChart q) z‖ ≤ C)
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hnd : ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∃ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      (∀ t, y t ∈ B) ∧
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) :=
  hω.exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isolated
    q hKH hH (hHs.of_le one_le_two) he hB he_inj hde hu huB hnull J hfloer hE hC hc hJc
    fun y hy hyB ↦
      (hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq hHs
        (contractiblePeriodicSolutions_subset hy) (hnd y hy hyB)).mono fun _ hp y' hy' _ ↦
          hp y' (contractiblePeriodicSolutions_subset hy')

/-- *Convergence of a contractible end of a Floer pair of pants in a closed manifold.*
Specialization of
{name}`exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact`
when {lean}`M` is compact and {forward_lean}`B = univ`. -/
theorem exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer
    [CompactSpace M] [T2Space M] [BoundarylessManifold I M] (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hnull : ∃ s > 0, ∃ g : C(AddCircle (1 : ℝ), M), g.Nullhomotopic ∧
      ∀ t : ℝ, g t = u (endChart q (q.endSign * s, t)))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {b C : ℝ}
    (hC : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ‖fderiv ℝ ((e ∘ u) ∘ positiveEndChart q) z‖ ≤ C)
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi b ×ˢ Icc 0 1, ∀ v,
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z) v))
    (hnd : ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∃ y ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨y, hy, -, h⟩ :=
    exists_mem_contractiblePeriodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isCompact
      hω q hKH hH hHs he isCompact_univ he_inj.injOn (fun p _ ↦ hde p) hu (fun _ _ ↦ mem_univ _)
      hnull J hfloer hE hC hc hJc fun y hy _ ↦ hnd y hy
  exact ⟨y, hy, h⟩

end IsNondegenerate

end SmoothTwoForm

end TauCeti
