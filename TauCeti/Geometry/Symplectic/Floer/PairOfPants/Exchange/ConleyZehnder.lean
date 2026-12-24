/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Translation
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import scripts.DocRoles

set_option doc.verso true

/-!
# The index along the input-exchange family in terms of Conley–Zehnder indices

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
$`K_c`, the {name}`TauCeti.Floer.exchangePerturbation` of $`H` and $`c`, $`0 \le c \le 1`, on the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`: the pair-of-pants datum far out on the two input
ends, and on the output end the pair-of-pants datum translated by $`c`, which is $`H_{\infty}(t) dt`
in the end chart $`c + \varphi'_{\infty}` recentred at $`c`. Let $`F` be a finite-dimensional
complex inner product space of complex dimension $`n`, with the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle` ({name}`TauCeti.imInnerSymplecticForm`),
and let $`y_q` be nondegenerate one-periodic orbits of the end Hamiltonians $`H'_q`. This file
proves that the realization $`D_u : W^{1,2}_0(S, F) \to L^2(S, F)` of the linearized Floer operator
of $`K_c`, along a map $`u` whose ends are the orbits $`y_q`, read in the end charts $`\varphi'_0`,
$`\varphi'_1` of the inputs and in the recentred chart $`c + \varphi'_{\infty}` of the output, is
Fredholm of index

$`\operatorname{ind} D_u = \operatorname{CZ}(H'_0, y_0) + \operatorname{CZ}(H'_1, y_1) + \operatorname{CZ}(H'_{\infty}, y_{\infty}) - n`

at every member $`c` (in the namespace {name}`TauCeti.SymplecticForm`,
{forward (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_exchangePerturbation_of_comp_positiveEndChart_eq)}`isFredholm_floerConformalSobolevOperator_exchangePerturbation_of_comp_positiveEndChart_eq`
and
{forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_exchangePerturbation_eq_sum_orbitConleyZehnderIndex_sub)}`index_floerConformalSobolevOperator_exchangePerturbation_eq_sum_orbitConleyZehnderIndex_sub`).
This is the index of a pair of pants with the same orbits at its ends (namespace
{name}`TauCeti.SymplecticForm`,
{name (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub)}`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`),
which the operator along every member of the family shares
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_exchangePerturbation_eq_of_translate`):
the map $`u \circ \Phi_c`, for the map $`\Phi_c` of {name}`TauCeti.Floer.exchangeMap`, which is the
identity near the input ends and the translation by $`c` far out on the output end, is such a pair
of pants.

Far out on the ends, the structures $`J` are $`C^1` families $`J_q(t)` of structures of the end
coordinate; the comparison pair of pants is $`(J \circ \Phi_c, u \circ \Phi_c)`, with the same end
structures. For the index, $`J` is moreover $`\omega`-tame everywhere and $`C^1` and
$`\omega`-compatible over $`S`.

## Main results

* {forward (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_exchangePerturbation_of_comp_positiveEndChart_eq)}`isFredholm_floerConformalSobolevOperator_exchangePerturbation_of_comp_positiveEndChart_eq`,
  in the namespace {name}`TauCeti.SymplecticForm`: the Fredholm property at every member of the
  input-exchange family, along a map whose ends are orbits.
* {forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_exchangePerturbation_eq_sum_orbitConleyZehnderIndex_sub)}`index_floerConformalSobolevOperator_exchangePerturbation_eq_sum_orbitConleyZehnderIndex_sub`,
  in the namespace {name}`TauCeti.SymplecticForm`: the index formula at every member of the
  input-exchange family.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator and its graded commutativity.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix A, on the index of real Cauchy–Riemann operators on punctured Riemann surfaces and
  its stability under deformations.
-/

public section

noncomputable section

open Complex Function Set Filter
open scoped Topology Manifold NNReal

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

/-- *The ends of a map read through $`\Phi_c`.* If $`u \circ \varphi'_q` is $`y_q` beyond the height
{lean}`R` of the input ends and $`u \circ (c + \varphi'_{\infty})` is $`y_{\infty}` beyond {lean}`R`
on the output end recentred at {lean}`c`, then $`u \circ \Phi_c \circ \varphi'_q` is $`y_q` beyond
the height {lean}`max R 2` of every end. -/
private theorem comp_exchangeMap_positiveEndChart_eq {α : Type*} {y : Puncture → ℝ → α}
    {c R : ℝ} {u : ℝ × ℝ → α}
    (hur : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hur_inf : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart inf ζ + (c, 0)) = y inf ζ.2)
    (q : Puncture) (ζ : ℝ × ℝ) (hζ : max R 2 ≤ ζ.1) :
    (u ∘ exchangeMap c) (positiveEndChart q ζ) = y q ζ.2 := by
  have hR : R ≤ ζ.1 := (le_max_left R 2).trans hζ
  have h1 : 1 < (positiveEndCoord q (positiveEndChart q ζ)).1 := by
    rw [fst_positiveEndCoord_positiveEndChart]
    linarith [le_max_right R 2]
  rw [comp_apply]
  by_cases hq : q = inf
  · subst hq
    rw [(exchangeMap_eventuallyEq_add_of_one_lt h1).eq_of_nhds]
    exact hur_inf ζ hR
  · rw [exchangeMap_eq_self_of_pos hq (by linarith)]
    exact hur q hq ζ hR

/-- *The end structures along the orbits are compatible.* If $`J \circ \varphi'_q = J_q(t)` and
$`u \circ \varphi'_q = y_q` beyond the height {lean}`R` of the input ends, and likewise in the
output end chart $`c + \varphi'_{\infty}` recentred at {lean}`c`, with $`|c| \le 1`, then each
$`J_q(t)` is compatible with {lean}`ω` at $`y_q(t)` as soon as {lean}`J` is compatible with
{lean}`ω` along {lean}`u` over $`S`. -/
private theorem compatible_of_comp_positiveEndChart_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : SymplecticForm V} {c R : ℝ} (hc : |c| ≤ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {y : Puncture → ℝ → V}
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hJr : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJr_inf : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hur : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hur_inf : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart inf ζ + (c, 0)) = y inf ζ.2)
    (q : Puncture) (t : ℝ) : ω.Compatible (Je q t (y q t)) := by
  -- Both are the values at the point `Φ_c(φ'_q(max R 2, t))` of `S`.
  have hJ' : J (exchangeMap c (positiveEndChart q (max R 2, t))) = Je q t :=
    comp_exchangeMap_positiveEndChart_eq hJr hJr_inf q _ le_rfl
  have hu' : u (exchangeMap c (positiveEndChart q (max R 2, t))) = y q t :=
    comp_exchangeMap_positiveEndChart_eq hur hur_inf q _ le_rfl
  rw [← hJ', ← hu']
  exact hJc _ ((exchangeMap_mem_thricePuncturedSphereReal_iff hc _).2
    (positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right two_pos)))

/-- *A map whose output end, recentred at {lean}`c`, is an orbit solves the Floer equation there.*
If $`J \circ (c + \varphi'_{\infty})` is a family $`J_{\infty}(t)` of structures of the end
coordinate and $`u \circ (c + \varphi'_{\infty})` is the orbit {lean}`y` of $`H'_{\infty}` beyond
the height $`T \ge 2` of the output end recentred at {lean}`c`, then {lean}`u` solves the Floer
equation of the member $`K_c` of the input-exchange family at the points $`z + (c, 0)` with
{lean}`z` beyond {lean}`T` in the output end where it is differentiable. -/
private theorem isComplexLinearMap_perturbedFDeriv_exchangePerturbation_add
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHd : ∀ q t, Differentiable ℝ (H q t)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H inf t) (y t)) t)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {T : ℝ}
    (hT : 2 ≤ T) (hJr : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {u : ℝ × ℝ → F} (hur : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → u (positiveEndChart inf ζ + (c, 0)) = y ζ.2)
    {z : ℝ × ℝ} (hzT : T < (positiveEndCoord inf z).1) (hu : DifferentiableAt ℝ u (z + (c, 0))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x I)
        u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F) := by
  have hz0 : 0 < (positiveEndCoord inf z).1 := by linarith
  have hz : z ∈ thricePuncturedSphereReal := by
    rw [← positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord hz0]
    exact positiveEndChart_mem_thricePuncturedSphereReal hz0
  -- Translated by `c`, the member `K_c` is the pair-of-pants datum on the output end.
  have h := isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq
    (ω := imInnerSymplecticForm F) (J := fun w ↦ J (w + (c, 0))) (Je := Je)
    (Ks := fun w x ↦ exchangePerturbation H c (equivRealProdCLM.symm (w + (c, 0))) x 1)
    (Kt := fun w x ↦ exchangePerturbation H c (equivRealProdCLM.symm (w + (c, 0))) x I)
    (u := fun w ↦ u (w + (c, 0))) hH hHd hT hJr
    (fun w _ hw ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (by linarith))
    hy hur hz hzT (hu.comp z (differentiableAt_id.add_const _))
  -- `h` is the Floer equation of the translated map and data, which the translation law turns
  -- into the equation at `z + (c, 0)`.
  rw [← perturbedFDeriv_comp_add_right]
  exact h

/-- *The operator along a member is Fredholm when the ends of the map are orbits.* Let $`H_q` be
period-one, jointly $`C^3` Hamiltonians whose end Hamiltonians $`H'_q` have globally Lipschitz
vector fields and nondegenerate one-periodic orbits $`y_q`. For $`0 \le c \le 1`, structures
{lean}`J` that are $`C^1` and $`\omega`-compatible along a $`C^1` map {lean}`u` on $`S`, and equal
to a $`C^1` family $`J_q(t)` of structures of the end coordinate, $`C^2` along $`y_q`, beyond the
height {lean}`R` of the input ends and of the output end recentred at {lean}`c`, where {lean}`u`
runs along the orbits $`y_q`, the realization $`D_u : W^{1,2}_0(S, F) \to L^2(S, F)` of the
linearized Floer operator of {lean}`J` and $`K_c = \operatorname{exchangePerturbation}(H, c)` along
{lean}`u` is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_exchangePerturbation_of_comp_positiveEndChart_eq
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (y q t)).toLinearMap.toContinuousLinearMap)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hJr : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJr_inf : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hur : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hur_inf : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart inf ζ + (c, 0)) = y inf ζ.2) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x I) u).IsFredholm := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs₂ q).differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have hRT : R ≤ max R 2 := le_max_left R 2
  have h2T : 2 ≤ max R 2 := le_max_right R 2
  have huS (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : DifferentiableAt ℝ u z :=
    (hu.differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  -- The output end recentred at `c` lies in `S`, so `u` is differentiable there.
  have hduinf (z : ℝ × ℝ) (hz : 1 ≤ (positiveEndCoord inf z).1) :
      DifferentiableAt ℝ u (z + (c, 0)) := by
    have hzS := positiveEndChart_inf_add_mem_thricePuncturedSphereReal hcabs
      (ζ := positiveEndCoord inf z) (by linarith)
    rw [positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (by linarith)] at hzS
    exact huS _ hzS
  have hlim (q : Puncture) (hq : q ≠ inf) := tendstoUniformly_and_sliceDefect_of_forall_le_eq
    (hy q) (u := u ∘ positiveEndChart q) (hur q hq)
  have hlim_inf := tendstoUniformly_and_sliceDefect_of_forall_le_eq (hy inf)
    (u := fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) hur_inf
  exact isFredholm_floerConformalSobolevOperator_exchangePerturbation
    (imInnerSymplecticForm F) imInnerSymplecticForm_apply hH hHs hc₀ hc₁ hX hy hyp hnd
    (R₁ := max R 2 + 1) hJe
    (compatible_of_comp_positiveEndChart_eq hcabs hJc hJr hJr_inf hur hur_inf) hJx
    (fun q hq ζ hζ ↦ hJr q hq ζ (by linarith))
    (fun ζ hζ ↦ hJr_inf ζ (by linarith)) hJ
    (fun z hz ↦ (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz))) hJc
    (fun q hq z hz hzT ↦ isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq
      (ω := imInnerSymplecticForm F) (Je := Je q) hH hHd h2T (fun ζ hζ ↦ hJr q hq ζ (hRT.trans hζ))
      (fun w _ hw ↦ exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
        (by linarith))
      (hy q) (fun ζ hζ ↦ hur q hq ζ (hRT.trans hζ)) hz (by linarith) (huS z hz))
    (fun z hzT ↦ isComplexLinearMap_perturbedFDeriv_exchangePerturbation_add hH hHd hc₀ hc₁
      (hy inf) h2T (fun ζ hζ ↦ hJr_inf ζ (hRT.trans hζ)) (fun ζ hζ ↦ hur_inf ζ (hRT.trans hζ))
      (by linarith) (hduinf z (by linarith)))
    (fun q hq ↦ (hlim q hq).1.tendstoUniformlyOn) hlim_inf.1.tendstoUniformlyOn
    (fun q hq ↦ (hlim q hq).2.tendstoUniformlyOn) hlim_inf.2.tendstoUniformlyOn

/-- *The index along the input-exchange family is given by the Conley–Zehnder indices of its ends.*
Let {lean}`F` be a finite-dimensional complex inner product space of complex dimension $`n`, with
the symplectic form $`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, and let $`H_q` be
period-one, jointly $`C^3` Hamiltonians on the three ends $`q` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}`, whose end Hamiltonians $`H'_q`, read in the positive end
charts, have globally Lipschitz vector fields and nondegenerate one-periodic orbits $`y_q`. For
$`0 \le c \le 1`, let {lean}`J` be $`\omega`-tame structures that are $`C^1` and
$`\omega`-compatible on $`S`, and {lean}`u` a $`C^3` map on $`S`, such that beyond the height
{lean}`R` of the input ends $`J \circ \varphi'_q = J_q(t)` and $`u \circ \varphi'_q = y_q`, and
beyond the height {lean}`R` of the output end recentred at {lean}`c`, in the chart
$`c + \varphi'_{\infty}`, $`J \circ (c + \varphi'_{\infty}) = J_{\infty}(t)` and
$`u \circ (c + \varphi'_{\infty}) = y_{\infty}`, for $`C^1` families $`J_q(t)` of structures of the
end coordinate that are $`C^2` along $`y_q`. Then the realization
$`D_u : W^{1,2}_0(S, F) \to L^2(S, F)` of the linearized Floer operator of {lean}`J` and the member
$`K_c = \operatorname{exchangePerturbation}(H, c)` of the input-exchange family along {lean}`u`,
which is Fredholm
({name}`isFredholm_floerConformalSobolevOperator_exchangePerturbation_of_comp_positiveEndChart_eq`),
has index

$`\operatorname{ind} D_u = \operatorname{CZ}(H'_0, y_0) + \operatorname{CZ}(H'_1, y_1) + \operatorname{CZ}(H'_{\infty}, y_{\infty}) - n`,

the index of a pair of pants with the same orbits at its ends
({name}`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`): the
pair of pants $`(J \circ \Phi_c, u \circ \Phi_c)`. -/
theorem index_floerConformalSobolevOperator_exchangePerturbation_eq_sum_orbitConleyZehnderIndex_sub
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (y q t)).toLinearMap.toContinuousLinearMap)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJt : ∀ z x, (imInnerSymplecticForm F).Tames (J z x))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (imInnerSymplecticForm F).Compatible (J z x))
    (hJr : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJr_inf : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hu : ContDiffOn ℝ 3 u thricePuncturedSphereReal)
    (hur : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2)
    (hur_inf : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart inf ζ + (c, 0)) = y inf ζ.2) :
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x I) u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  set T := max R 2
  have hRT : R ≤ T := le_max_left R 2
  have h2T : 2 ≤ T := le_max_right R 2
  have hΦ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      exchangeMap c z ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hcabs z).2 hz
  -- The data `(J₀, u₀) = (J ∘ Φ_c, u ∘ Φ_c)` are a pair of pants whose ends are `(J_q, y_q)`.
  set u₀ := u ∘ exchangeMap c with hu₀def
  set J₀ := J ∘ exchangeMap c
  have hu₀ : ContDiffOn ℝ 3 u₀ thricePuncturedSphereReal :=
    hu.comp (contDiff_exchangeMap c).contDiffOn hΦ
  have hu₀r : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → u₀ (positiveEndChart q ζ) = y q ζ.2 :=
    comp_exchangeMap_positiveEndChart_eq hur hur_inf
  have hJ₀r : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J₀ (positiveEndChart q ζ) = Je q ζ.2 :=
    comp_exchangeMap_positiveEndChart_eq hJr hJr_inf
  have hJ₀ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J₀ p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u₀ z) :=
    contDiffAt_comp_exchangeMap_prod (n := 1) (hJ _ (hΦ z hz) (u₀ z))
  have hKs₀ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u₀ z) 1
  have hKt₀ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (u₀ z) I
  -- Its pair-of-pants operator has the index of the formula.
  have hind₀ :=
    (isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub hH hHs
    hX hy hyp hnd (R := T) hJ₀ (fun _ _ ↦ hJt _ _) hJe hJ₀r (fun z hz ↦ hJc _ (hΦ z hz) _)
    (hu₀.of_le (by norm_num)) hu₀r hKs₀ hKt₀ (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)).2
  obtain ⟨hF₀, hux₀, hδ₀⟩ :=
    isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq hH hHs₂
      hy h2T hJ₀r (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
      (fun z hz ↦ (hu₀.differentiableOn (by norm_num) z hz).differentiableAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hu₀r
  -- Near the input ends `u₀` is `u`, and far out on the output end it is `u` translated by `c`.
  have huu (q : Puncture) (hq : q ≠ inf) (z : ℝ × ℝ) (_ : z ∈ thricePuncturedSphereReal)
      (hz : T + 1 ≤ (positiveEndCoord q z).1) : u z = u₀ z := by
    rw [hu₀def, comp_apply, exchangeMap_eq_self_of_pos hq (by linarith)]
  have huu_inf (z : ℝ × ℝ) (hz : T + 1 ≤ (positiveEndCoord inf z).1) :
      u (z + (c, 0)) = u₀ z := by
    rw [hu₀def, comp_apply, (exchangeMap_eventuallyEq_add_of_one_lt (by linarith)).eq_of_nhds]
  -- So the operator along the member `c` has the index of that pair of pants.
  have hind := index_floerConformalSobolevOperator_exchangePerturbation_eq_of_translate
    (imInnerSymplecticForm F) imInnerSymplecticForm_apply hH hHs hc₀ hc₁ hX hy hyp hnd
    hJe (compatible_of_comp_positiveEndChart_eq hcabs (fun z hz ↦ hJc z hz (u z)) hJr hJr_inf hur
      hur_inf) hJx (R₁ := T + 1) (fun q ζ hζ ↦ hJ₀r q ζ (by linarith)) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    hJ₀ hKs₀ hKt₀ (fun _ _ ↦ hJt _ _)
    (fun z hz ↦ hu₀.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    (fun z hz ↦ hJc _ (hΦ z hz) _) hF₀ hux₀ hδ₀ (fun q hq ζ hζ ↦ hJr q hq ζ (by linarith))
    (fun ζ hζ ↦ hJr_inf ζ (by linarith)) hJ hJt hJc
    (fun z hz ↦ hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) huu huu_inf
  rwa [hind]

end TauCeti.SymplecticForm
