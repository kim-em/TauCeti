/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Plane.Linearization
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing a continuation cylinder into the end of a PSS plane

PSS planes for two end Hamiltonians are compared by gluing a continuation cylinder into the end of a
plane. Let $`u` solve, on the positive PSS plane $`\mathbb{C}` in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, the Floer equation of the perturbation of the
plane given by $`G`, with $`u \circ \varphi` converging in $`C^1` at an exponential rate to an orbit
$`x` of $`G`, for the end lift $`\varphi(s, t) = \exp(2\pi (s + i t))`. Let $`v` be a continuation
cylinder from $`G` to $`H`, a solution of the Floer equation of the datum $`C(s, t)\, dt` of the
continuation homotopy $`C` ({name}`TauCeti.Floer.continuationHomotopy`), converging to $`x` at the
same rate as $`s \to -\infty`. For a gluing parameter $`R`, the pre-glued plane
$`w_R = \operatorname{preglueEnd}(x, u, v, R)` ({name}`TauCeti.Floer.PSSPlane.preglueEnd`) is $`u`
up to the height $`R - 1` of the end and the translate $`v(s - 2R, t)` beyond $`R + 1`, and it is an
approximate solution of the datum $`K_R = \operatorname{continuationPerturbation}(G, H, 2R)`
({name}`TauCeti.Floer.PSSPlane.continuationPerturbation`) with the continuation neck at $`2R`, which
is the perturbation of $`G` below the height $`2R` and the translated continuation datum
$`C(s - 2R, t)\, dt` beyond the collar. This file corrects $`w_R` to a solution, given right
inverses of the linearized operators along $`w_R` bounded uniformly in $`R`, and then for regular
pieces $`u` and $`v`. It is the plane counterpart of the gluing of a continuation cylinder into an
end of the pair of pants (in the namespace {name}`TauCeti.SymplecticForm`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing")}`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_continuationNecks_preglueEnd`
and
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing")}`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_continuationNecks_preglueEnd_of_regular`).
The results are in the namespace {name}`TauCeti.Floer.PSSPlane`.

* *The pre-gluing error is exponentially small.* For every $`2 \le p < \infty` and every large $`R`,
  $`\rho^{-1/2} F_{K_R}(w_R)` lies in $`L^p(\mathbb{C}, \rho ds dt)` for the cylindrical weight
  $`\rho` of the plane, with norm at most $`C' e^{-\kappa R}`
  ({forward (full := TauCeti.Floer.PSSPlane.exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation)}`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation`).
* *Gluing.* If for every large $`R` the linearized operator of $`K_R` along $`w_R` on
  $`W^{1,p}(\mathbb{C})`, $`2 < p < \infty`, has a right inverse of norm at most $`C_1`, then for
  data of class $`C^{\mathcal{l}}`, with Hamiltonians of class $`C^{\mathcal{l}+1}`, there is a
  classical $`C^{\mathcal{l}}` solution of the Floer equation of $`K_R` within $`C' e^{-\kappa R}`
  of $`w_R` at every point
  ({forward (full := TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation)}`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation`),
  by the Newton iteration along a family of approximate solutions for data depending on $`R`
  ({name}`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero`), which applies on
  the whole plane.
* *Gluing regular pieces.* If the linearized operators
  $`D_u : W^{1,p}(\mathbb{C}) \to L^p(\mathbb{C}, \rho ds dt)`, for the perturbation of the plane
  given by $`G`, and $`D_v : W^{1,p}(\mathbb{R} \times S^1) \to L^p`, for the continuation datum,
  have bounded right inverses, then so does the linearized operator of $`K_R` along $`w_R` for every
  large $`R`, with a bound independent of $`R`
  ({name (full := TauCeti.Floer.PSSPlane.exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation)}`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation`),
  so the conclusion holds with no hypothesis on $`w_R`
  ({forward (full := TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation_of_regular)}`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation_of_regular`).

The error is read off pointwise. At a point $`\varphi(\zeta)` of the end, the datum $`K_R` is the
perturbation of the plane given by the continuation homotopy frozen at the height $`\zeta_1 - 2R`
({name}`TauCeti.Floer.PSSPlane.continuationPerturbation_eq_perturbation`). So the end law of the
Floer operator of a plane (in the namespace {name}`TauCeti.SymplecticForm`,
{name (full := TauCeti.SymplecticForm.det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift)}`det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift`)
bounds the Jacobian of $`\varphi` times $`\|F_{K_R}(w_R)\|^2` at $`\varphi(\zeta)` by
$`((1 + \|J_e\|) \|F'\|)^2`, for the Floer operator $`F'` of the $`s`-independent frozen datum along
$`w_R \circ \varphi` at $`\zeta`.

* *Below the neck* $`w_R` agrees with $`u` near the point, and there $`K_R` is the perturbation of
  $`G` ({name}`TauCeti.Floer.PSSPlane.continuationPerturbation_of_le`), so
  $`F_{K_R}(w_R) = F(u) = 0`.
* *On the neck* $`[R - 1, R + 1] \times [0, 1]`, $`\zeta_1 - 2R \le 0`, so the frozen datum is
  $`G(t)\, dt`. There $`w_R \circ \varphi` is pre-glued from the end of $`u` and from $`v` on the
  part $`s \le 0`, where $`v` solves the Floer equation of $`G`, and the Floer operator of
  $`G(t)\, dt` along it is at most a constant times $`e^{-\kappa R}` (in the namespace
  {name}`TauCeti.SymplecticForm`,
  {name (full := TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn)}`exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn`).
* *Beyond the neck* $`w_R \circ \varphi` is the translate of $`v` near the point, which solves the
  Floer equation of the continuation datum, so the Floer operator of the frozen datum along it
  vanishes, and so does $`F_{K_R}(w_R)`.

So $`F_{K_R}(w_R)` is supported on the image under $`\varphi` of the neck, with the bound there of
the pre-glued plane with no continuation neck, and its norm in $`L^p(\mathbb{C}, \rho ds dt)` is
bounded as for that plane
({name}`TauCeti.Floer.PSSPlane.memLp_and_eLpNorm_inv_sqrt_smul_le_of_eq_zero_of_notMem_image`).

The target is a symplectic vector space, and the end lift is that of the positive plane.

## Main results

In the namespace {name}`TauCeti.Floer.PSSPlane`:

* {forward (full := TauCeti.Floer.PSSPlane.exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation)}`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation`:
  the pre-gluing error of the plane with a continuation neck is $`O(e^{-\kappa R})` in
  $`L^p(\mathbb{C}, \rho ds dt)`.
* {forward (full := TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation)}`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation`:
  given uniformly bounded right inverses, the pre-glued planes with a long continuation neck are
  within $`O(e^{-\kappa R})` of classical solutions.
* {forward (full := TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation_of_regular)}`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation_of_regular`:
  the same for a regular plane and a regular continuation cylinder.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and the gluing of cylinders to their ends.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the pre-gluing construction and gluing by the Newton iteration.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ}

/-! ### The datum with a continuation neck on the end -/

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- At the image of {lean}`ζ` under the end lift of the positive plane, the datum with the
continuation neck at {lean}`L` is the perturbation of the plane given by the continuation homotopy
frozen at the height {lean}`ζ.1 - L`. -/
private theorem continuationPerturbation_realChart (G H : ℝ → V → ℝ) (L : ℝ) (ζ : ℝ × ℝ) :
    positive.continuationPerturbation G H L
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) =
      positive.perturbation (fun t ↦ continuationHomotopy G H (ζ.1 - L, t))
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) := by
  rw [continuationPerturbation_eq_perturbation, re_endCoord_realChart_cylindricalEndLift,
    endSign_positive, one_mul]

/-- *The end law of the datum with a continuation neck.* Let {lean}`ζ.1 ≥ 2`, let the structures at
$`\varphi(\zeta)` be $`J_e(\zeta_2)`, and let {lean}`K` be a jointly $`C^2` Hamiltonian of period
one which is the continuation homotopy frozen at the height {lean}`ζ.1 - L`. Then the Jacobian of
the end lift $`\varphi` at {lean}`ζ` times $`\|F(w)\|^2` at $`\varphi(\zeta)`, for the datum with
the continuation neck at {lean}`L`, is at most $`((1 + \|J_e\|) \|F'\|)^2` for the Floer operator
$`F'` of the cylindrical datum $`K(t)\, dt` along $`w \circ \varphi` at {lean}`ζ`. -/
private theorem det_mul_norm_floerOperator_continuationPerturbation_sq_le (ω : SymplecticForm V)
    {L : ℝ} {K : ℝ → V → ℝ} (hK : Periodic K 1) (hKs : ContDiff ℝ 2 (uncurry K)) {ζ : ℝ × ℝ}
    (hKC : ∀ t, continuationHomotopy G H (ζ.1 - L, t) = K t) (hζ : 2 ≤ ζ.1)
    (hJ : J (realChart positive.cylindricalEndLift ζ) = Je ζ.2) {w : ℝ × ℝ → V}
    (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ)) :
    (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
        ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H L (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H L (Complex.equivRealProdCLM.symm z) y
            Complex.I) w (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤
      ((1 + ‖LinearMap.toContinuousLinearMap
          (Je ζ.2 (w (realChart positive.cylindricalEndLift ζ))).toLinearMap‖) *
        ‖ω.floerOperator (fun q y ↦ (Je q.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun q ↦ K q.2) (w ∘ realChart positive.cylindricalEndLift) ζ‖) ^ 2 :=
  ω.det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift hK hKs
    (by rw [endSign_positive, one_mul]; exact hζ) hJ
    (by simp only [continuationPerturbation_realChart, hKC])
    (by simp only [continuationPerturbation_realChart, hKC]) hw

/-! ### The pre-gluing error -/

/-- *The pre-gluing error with a continuation neck vanishes off the neck.* For
{lean}`R ≥ max (r + 1) 2 + 2`, the Floer operator of the datum with the continuation neck at $`2R`
along the pre-glued plane vanishes at every point of the plane which is not the image under the end
lift $`\varphi` of a point of the neck $`[R - 1, R + 1] \times [0, 1)`: below the neck $`w_R` agrees
with {lean}`u` near the point and the datum is the perturbation of {lean}`G`, and beyond it
$`w_R \circ \varphi` is locally the translated continuation cylinder. -/
private theorem floerOperator_continuationPerturbation_preglueEnd_eq_zero_of_notMem
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {R : ℝ} (hR : max (r + 1) 2 + 2 ≤ R) {z : ℝ × ℝ}
    (hz : z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1)) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R) z = 0 := by
  have hT₁ := le_max_left (r + 1) 2
  have hT₂ := le_max_right (r + 1) 2
  have hR1 : 1 ≤ R := by linarith
  refine eq_zero_of_notMem_image_of_det_mul_norm_sq_le_zero (by linarith) (fun z hlt ↦ ?_)
    (fun ζ hζR _ ↦ ?_) hz
  · -- Below the neck `w_R` agrees with `u` near `z`, where the datum is the perturbation of `G`.
    have hle : positive.endSign * (positive.endCoord (Complex.equivRealProdCLM.symm z)).re ≤
        2 * R := by
      rw [endSign_positive, one_mul]
      linarith
    rw [ω.floerOperator_congr_of_eventuallyEq _ _ _ (preglueEnd_eventuallyEq_of_lt hlt),
      ω.floerOperator_congr_data u rfl
        (funext fun y ↦ by rw [continuationPerturbation_of_le hle y])
        (funext fun y ↦ by rw [continuationPerturbation_of_le hle y])]
    exact huF z
  -- Beyond the neck `w_R ∘ φ` is the translate of `v`, so the frozen datum has no error along it,
  -- and by the end law the Jacobian times `‖F(w_R)‖²` is at most `0`.
  have hF' := ω.floerOperator_continuationHomotopy_eq_zero_of_eventuallyEq
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hvF (c := 2 * R)
    (f := preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) (by
      rw [preglueEnd_eq_preglueEndChart]
      exact preglueEndChart_comp_chart_eventuallyEq isEndChart_realChart_positive hxp hvp
        (by linarith) hζR)
  have hKs : ContDiff ℝ 2 (uncurry fun t ↦ continuationHomotopy G H (ζ.1 - 2 * R, t)) :=
    (contDiff_uncurry_continuationHomotopy hGs hHs).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  refine (det_mul_norm_floerOperator_continuationPerturbation_sq_le ω (L := 2 * R)
    (fun t ↦ continuationHomotopy_add_one hG hH (ζ.1 - 2 * R) t) hKs (fun _ ↦ rfl)
    (by linarith) (hJeq ζ (by linarith))
    ((contDiff_preglueEnd hx hxp hu hv hvp hR1).differentiable one_ne_zero
      (realChart positive.cylindricalEndLift ζ))).trans_eq ?_
  rw [hF', norm_zero, mul_zero, zero_pow two_ne_zero]

/-- *The pre-gluing error with a continuation neck on the neck, uniformly in $`R`.* Under the
hypotheses of
{forward}`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation`,
there is $`c_0` such that for every large $`R` the Floer operator of the datum with the continuation
neck at $`2R` along the pre-glued plane $`w_R` is continuous on the part $`\|w\| > \exp (2\pi r)` of
the plane, vanishes off the image under the end lift $`\varphi` of the neck
$`N = [R - 1, R + 1] \times [0, 1)`, and the Jacobian of $`\varphi` times
$`\|F(w_R) \circ \varphi\|^2` is at most $`(c_0 e^{-\kappa R})^2` on $`N`. -/
private theorem exists_eventually_floerOperator_continuationPerturbation_preglueEnd_bound
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (κ * s)) :
    ∃ c₀, ∀ᶠ R in atTop, 0 ≤ c₀ * Real.exp (-(κ * R)) ∧ r < R - 1 ∧ 1 ≤ R ∧
      ContinuousOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R))
        {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} ∧
      (∀ z ∉ realChart positive.cylindricalEndLift '' (Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1),
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R) z = 0) ∧
      ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Ico (0 : ℝ) 1,
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
          ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R)
            (realChart positive.cylindricalEndLift ζ)‖ ^ 2 ≤
            (c₀ * Real.exp (-(κ * R))) ^ 2 := by
  set φ := realChart positive.cylindricalEndLift
  set Je' : ℝ → V → V →L[ℝ] V := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap
  set T := max (r + 1) 2
  have hT₁ : r + 1 ≤ T := le_max_left _ _
  have hT₂ : 2 ≤ T := le_max_right _ _
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hGs.of_le (by norm_num)) hx
  -- Beyond the height `T` the end of `u` solves the Floer equation of the end datum `G(t) dt`.
  have hUF : ∀ ζ ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun p ↦ Je' p.2) (fun _ _ ↦ 0)
      (fun p ↦ G p.2) (u ∘ φ) ζ = 0 := fun ζ hζ ↦
    ω.floerOperator_comp_realChart_cylindricalEndLift_eq_zero hG hGs
      (by rw [endSign_positive, one_mul]; linarith [hζ.1.out]) (hJeq ζ (by linarith [hζ.1.out]))
      rfl rfl ((hu.differentiable one_ne_zero) _) (huF _)
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn
    isEndChart_realChart_positive (J := Je') (H := G) (T := T) hGs hJe hx hxp hκ
    (.of_forall fun s t _ ↦
      ((hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).differentiable
        one_ne_zero) (s, t)) hux hdux hUF
    (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero (s, t)) hvx hdvx hvp
    ((ω.eqOn_floerOperator_of_continuationHomotopy hvF).mono
      (prod_mono subset_rfl (subset_univ _)))
  -- On the neck the datum is frozen at a height `ζ.1 - 2R ≤ 0`, where it is `G(t) dt`, so the end
  -- law bounds the Jacobian of `φ` times `‖F(w_R) ∘ φ‖²`.
  obtain ⟨c₀, hc₀⟩ := exists_eventually_det_mul_norm_sq_le_of_norm_le hJe hx₁.continuous hxp hvp hκ
    hux hvx ((hC'.and (eventually_ge_atTop (T + 2))).mono fun R ⟨hR, hRT⟩ ζ hζ ↦ by
      rw [← preglueEnd_eq_preglueEndChart] at hR
      exact hR ζ ⟨mem_Ioi.2 (by linarith [hζ.1.1, hRT]), hζ.2⟩
        (by simp only [mem_Iic]; linarith [hζ.1.2, hRT]))
    ((eventually_ge_atTop (T + 2)).mono fun R hRT ζ hζ ↦
      det_mul_norm_floerOperator_continuationPerturbation_sq_le ω (H := H) (L := 2 * R) hG hGs
        (congrFun (continuationHomotopy_eq_left_of_nonpos (by linarith [hζ.1.2])))
        (by linarith [hζ.1.1]) (hJeq ζ (by linarith [hζ.1.1]))
        ((contDiff_preglueEnd hx₁ hxp hu hv hvp (by linarith)).differentiable one_ne_zero _))
  refine ⟨c₀, ?_⟩
  filter_upwards [hc₀, eventually_ge_atTop (T + 2)] with R ⟨hc0, hbd⟩ hRT
  have hw : ContDiff ℝ 1 (preglueEnd x u v R) := contDiff_preglueEnd hx₁ hxp hu hv hvp (by linarith)
  exact ⟨hc0, by linarith, by linarith, continuousOn_floerOperator_of_contDiff ω hJeq hJe
    (contDiff_uncurry_continuationPerturbation (p := positive) hG hH (hGs.of_le (by norm_num))
      (hHs.of_le (by norm_num)) (2 * R) 1)
    (contDiff_uncurry_continuationPerturbation (p := positive) hG hH (hGs.of_le (by norm_num))
      (hHs.of_le (by norm_num)) (2 * R) Complex.I) hw,
    fun z hz ↦ floerOperator_continuationPerturbation_preglueEnd_eq_zero_of_notMem ω hG hH hGs hHs
      hJeq hx₁ hxp hu huF hv hvp hvF hRT hz, hbd⟩

/-- *The pre-gluing error of a PSS plane with a continuation neck, in $`L^p`.* Let {lean}`G` and
{lean}`H` be jointly $`C^2` Hamiltonians of period one, and let the structures {lean}`J` on the
positive PSS plane be, beyond the height {lean}`r` of the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`, a continuous family $`J_e(t)`. Let {lean}`u` be $`C^1` on
the plane and solve the Floer equation of the perturbation of the plane given by {lean}`G`, with
$`u \circ \varphi` converging to a one-periodic orbit {lean}`x` of {lean}`G` in $`C^1` at the
exponential rate $`\kappa > 0`, and let {lean}`v` be a $`C^1` continuation cylinder from {lean}`G`
to {lean}`H` for the structures $`J_e(t)`, of period one in $`t`, converging to {lean}`x` at the
same rate as $`s \to -\infty`. Then for $`2 \le p < \infty` and every large $`R`, the defect
$`\rho^{-1/2} F(w_R)` of the pre-glued plane $`w_R = \operatorname{preglueEnd}(x, u, v, R)` for the
datum with the continuation neck at $`2R`, for the cylindrical weight $`\rho` of the plane, lies in
$`L^p(\mathbb{C}, \rho ds dt)` and has norm at most $`C' e^{-\kappa R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (κ * s))
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R) z) p
          (areaMeasure univ cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I) (preglueEnd x u v R) z) p
          (areaMeasure univ cylindricalWeight)).toReal ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨c₀, hc₀⟩ := exists_eventually_floerOperator_continuationPerturbation_preglueEnd_bound ω
    hG hH hGs hHs hJeq hJe hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨(2 * (2 * π ^ 2) ^ (1 - p.toReal / 2)) ^ p.toReal⁻¹ * c₀, ?_⟩
  filter_upwards [hc₀] with R ⟨hc, hrR, hR1, hF, hvan, hbd⟩
  exact (memLp_and_eLpNorm_inv_sqrt_smul_le_of_eq_zero_of_notMem_image hc hrR hR1 hF hvan hbd hp
    hp').imp_right fun h ↦ h.trans_eq (by ring)

/-! ### Gluing -/

/-- *Gluing a continuation cylinder into the end of a PSS plane, given uniformly bounded right
inverses.* Let $`1 \le \mathcal{l} \le \infty`, let {lean}`G` and {lean}`H` be Hamiltonians of
period one and of class $`C^{\mathcal{l}+1}`, and let the structures {lean}`J` on the positive PSS
plane be of class $`C^{\mathcal{l}}`, equal beyond the height {lean}`r` of the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))` to a family $`J_e(t)` of the end. Let {lean}`u` be a
$`C^{\mathcal{l}}` solution of the Floer equation of the perturbation of the plane given by
{lean}`G`, with $`u \circ \varphi` converging in $`C^1` at the exponential rate $`\kappa > 0` to a
one-periodic orbit {lean}`x` of {lean}`G`, and let {lean}`v` be a $`C^{\mathcal{l}}` continuation
cylinder from {lean}`G` to {lean}`H` for the structures $`J_e(t)`, of period one in $`t`, converging
to {lean}`x` at the same rate as $`s \to -\infty`; let the derivatives of {lean}`u` in the
cylindrical metric $`\rho\, |dw|^2` and of {lean}`v` be bounded. Let $`2 < p < \infty`, and let the
data satisfy the bounds of the Newton iteration
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` uniformly in the
position of the neck: {lean}`J` is bounded, and the derivatives {lean}`J'` of {lean}`J` and $`G'_R`
of the zeroth-order term $`\rho^{-1/2} G_R` of the datum $`K_R` with the continuation neck at $`2R`
in the target point are bounded and Lipschitz in the target point, with constants independent of
$`R`; their continuity, which the Newton iteration also assumes, follows from the regularity of the
data. Suppose that for every large $`R` the linearized operator
$`D_{w_R} : W^{1,p}(\mathbb{C}) \to L^p(\mathbb{C}, \rho ds dt)` of $`K_R` along the pre-glued plane
$`w_R = \operatorname{preglueEnd}(x, u, v, R)` has a right inverse of norm at most {lean}`C₁`. Then
for every large $`R` there is a map $`w` of class $`C^{\mathcal{l}}` on the plane which solves the
Floer equation of $`K_R` at every point and lies within $`C' e^{-\kappa R}` of $`w_R` at every
point. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ (ℓ + 1) (uncurry G)) (hHs : ContDiff ℝ (ℓ + 1) (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ ℓ u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiff ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z)) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧
      (∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueEnd x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 :=
    WithTop.coe_le_coe.2 (one_add_one_eq_two (R := ℕ∞) ▸ add_le_add_left hℓ 1)
  -- For every position of the neck the datum is `C^(ℓ+1)` on the whole plane.
  have hK (R : ℝ) (e : ℂ) := contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs
    hHs (2 * R) e
  -- The continuity of the derivatives `J'` and `G'_R` in the target point follows from the
  -- regularity of the data.
  have hc (R : ℝ) := ω.continuous_fderiv_structure_and_floerConformalZerothOrder
    continuous_cylindricalWeight (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ _))
    (hJℓ.of_le hℓ') ((hK R 1).of_le h2) ((hK R Complex.I).of_le h2) hJ (hG' R)
  -- The orbit `x` is as regular as `G`, so `w_R` is `C^ℓ`.
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField hGs hx).of_le le_self_add
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp ((hu.of_le hℓ').differentiable one_ne_zero) ((hv.of_le hℓ').differentiable one_ne_zero)
    hvp hκ.le huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_continuation ω hG
      hH (hGs.of_le h2) (hHs.of_le h2) hJeq
      (contDiff_uncurry_endStructure_of_eq hJeq hJℓ).continuous
      hx hxp (hu.of_le hℓ') huF (hv.of_le hℓ') hvp hvF hκ hux hdux hvx hdvx hp.le hpt
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_floerOperator_eq_zero
    hasBoundedGeometry_cylindricalWeight (by simp) hℓ hκ
    (w := fun R ↦ preglueEnd x u v R)
    ((eventually_ge_atTop 1).mono fun R hR ↦ (contDiff_preglueEnd hxℓ hxp hu hv hvp hR).contDiffOn)
    (hB'.mono fun R hR z _ ↦ hR z) hp hpt hCF hJℓ.contDiffOn (fun R ↦ (hK R 1).contDiffOn)
    (fun R ↦ (hK R Complex.I).contDiffOn) (hc 0).1.continuousOn (fun R ↦ (hc R).2.continuousOn) hJC
    hJ hJ'K hJ'L hG' hG'K hG'L
    (fun R z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry
      ((hK R 1).of_le h2) z y)
    (fun R z y ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry
      ((hK R Complex.I).of_le h2) z y) hQ
  refine ⟨C', hC'.mono fun R ⟨w, hwℓ, hwF, hwn⟩ ↦ ⟨w, contDiffOn_univ.1 hwℓ,
    fun z ↦ hwF z (mem_univ z), hwn⟩⟩

/-- *Gluing a continuation cylinder into the end of a regular PSS plane.* Under the hypotheses of
{name}`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation`,
with the structures equal to $`J_e(t)` beyond a height $`R_1 \ge 2` of the end lift and essentially
bounded coefficients of the linearized operators along {lean}`u` and {lean}`v`, suppose instead of
uniformly bounded right inverses along the pre-glued planes that {lean}`u` and {lean}`v` are
regular: the linearized operators $`D_u : W^{1,p}(\mathbb{C}) \to L^p(\mathbb{C}, \rho ds dt)` of
the cylindrical metric, for the perturbation of the plane given by {lean}`G`, and
$`D_v : W^{1,p}(\mathbb{R} \times S^1) \to L^p` of the continuation datum have bounded right
inverses. Then for every large $`R` there is a map $`w` of class $`C^{\mathcal{l}}` on the plane
which solves the Floer equation of the datum $`K_R` with the continuation neck at $`2R` at every
point and lies within $`C' e^{-\kappa R}` of the pre-glued plane
$`w_R = \operatorname{preglueEnd}(x, u, v, R)` at every point. The right inverses along $`w_R` are
those of
{name}`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation`, in
the namespace {name}`TauCeti.Floer.PSSPlane`. This is the continuation counterpart of
{name}`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`.
-/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ (ℓ + 1) (uncurry G)) (hHs : ContDiff ℝ (ℓ + 1) (uncurry H)) {R₁ : ℝ}
    (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ ℓ u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiff ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {KJ LG MJ NG : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith MJ (J' z))
    (hG' : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.continuationPerturbation G H (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ LG) (hG'L : ∀ R z, LipschitzWith NG (G' R z))
    {Qu : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧
      (∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.continuationPerturbation G H (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueEnd x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 :=
    WithTop.coe_le_coe.2 (one_add_one_eq_two (R := ℕ∞) ▸ add_le_add_left hℓ 1)
  have hJeq' (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) := hJeq ζ hζ.le
  -- The regular pieces give uniformly bounded right inverses along the pre-glued plane; the end
  -- family `J_e` is as regular as `J`, since it is `J` beyond the height `R₁`.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_continuation ω hG hH
      (hGs.of_le h2) (hHs.of_le h2) ((contDiff_uncurry_endStructure_of_eq hJeq' hJℓ).of_le hℓ')
      (hJℓ.of_le hℓ') hR₁ hJeq hx hxp (hu.of_le hℓ')
      (fun ζ _ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _)) (hv.of_le hℓ') hvp hvF hvBv
      hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueEnd_continuation ω hℓ hG hH hGs hHs
    hJeq' hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJℓ hJC hJ hJ'K hJ'L hG'
    hG'K hG'L hQ

end TauCeti.Floer.PSSPlane
