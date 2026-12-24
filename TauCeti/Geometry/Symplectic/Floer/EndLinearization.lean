/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Estimate
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator on a cylindrical end

Let $`(V, \omega)` be a symplectic vector space, $`H_t` a time-dependent Hamiltonian and $`J_t(y)` a
family of almost complex structures. On a cylindrical end of a punctured Floer domain the
perturbation is $`K = H_t dt`, and the linearized Floer operator along a map $`u` is

$`D_u \xi = \partial s \xi + J_t(u) (\partial t \xi - dX_{H_t}(u) \xi) + (dJ_t(u) \xi) (\partial t u - X_{H_t}(u))`

({name}`TauCeti.SymplecticForm.floerLinearization` with $`Ks = 0`, $`Kt = H_t`). At the stationary
cylinder over an orbit $`x` this is the translation-invariant operator
$`D_x \xi = \partial s \xi + J_t(x) (\partial t \xi - dX_{H_t}(x) \xi)`, which is $`\partial s + A`
for the asymptotic operator $`A` ({name}`TauCeti.Floer.stationaryCylinderOperator`). This file shows
that along a map $`u` whose loops converge to a loop $`x` while the slice defect
$`\partial t u - X_{H_t}(u)` tends to zero, $`D_u` converges to $`D_x`, with coefficients converging
uniformly in $`t` on compact sets: for every $`\varepsilon > 0`, eventually along the end

$`\|D_u \xi (s, t) - D_x \xi (s, t)\| \le \varepsilon (\|\partial t \xi (s, t)\| + \|\xi (s, t)\|)`

for every $`\xi`
({forward}`TauCeti.SymplecticForm.eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`).
Thus on a far enough end, $`D_u` is $`D_x` plus an operator that is small relative to the $`W^{1,p}`
norm. The same holds for the weighted operators: on maps $`e^{-\delta s} \xi` the operator $`D_u`
acts as $`D_u - \delta` ({name}`TauCeti.SymplecticForm.floerLinearization_exp_smul`), and
$`D_u - \delta` converges in the same sense to $`\partial s + A - \delta`, the stationary cylinder
operator of $`dX_{H_t}(x) - \delta J_t(x)`
({forward (full := TauCeti.SymplecticForm.eventually_norm_floerLinearization_sub_smul_sub_stationaryCylinderOperator_le)}`SymplecticForm.eventually_norm_floerLinearization_sub_smul_sub_stationaryCylinderOperator_le`).
This is the form in which the Fredholm theory of operators $`\partial s + A(s)` with invertible
limits applies to the linearized operator at a Floer solution asymptotic to nondegenerate orbits.

The comparison is pointwise
({forward}`TauCeti.SymplecticForm.norm_floerLinearization_sub_stationaryCylinderOperator_le`): the
difference is bounded by the change of $`J`, the change of $`J dX_H`, and the term $`dJ` applied to
the slice defect. No differentiability of $`u` or $`x`, and no periodicity, is needed. The
convergence of the coefficients uses only continuity of $`J`, $`dJ` and $`dX_H` in $`(t, y)`,
uniformly over the compact set of values of $`(t, x(t))`.

For a solution of the Floer equation $`\partial s u + J_t(u)(\partial t u - X_{H_t}(u)) = 0` the
slice defect is $`J_t(u) \partial s u`, so it tends to zero uniformly whenever $`\partial s u` does
({forward}`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero`). If the
loops of $`u` converge to an orbit $`x` of two Hamiltonians $`H` and $`H'`, the slice defects for
$`H` and for $`H'` tend to zero together, since $`X_H` and $`X_{H'}` agree along $`x`
({forward}`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt`).

At a nondegenerate orbit $`x` this gives the $`L^2` estimate of $`D_u` on the far part of the end
({forward}`TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization`):
there is a set $`U` of slices, a neighbourhood of the end, and a constant $`C` such that every
$`C^2` map $`\xi` of period one in $`t` vanishing on two slices $`s = a`, $`s = b` with
$`[a, b] \subseteq U` satisfies

$`\int (|\partial s \xi|^2 + |\partial t \xi - S \xi|^2 + |\xi|^2) \le C \int |D_u \xi|^2`

over $`[a, b] \times [0, 1]`, in the norms $`g_t = \omega(\cdot, J_t(x(t)) \cdot)`, uniformly in
$`a`, $`b` and $`\xi`. It follows from the estimate of the stationary cylinder operator
({name}`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`),
which survives perturbations that are small relative to $`\|\partial t \xi\| + \|\xi\|`. Since the
$`g_t` are uniformly equivalent to the norm of $`V` and
$`\|\partial t \xi\|^2 \le 2 \|\partial t \xi - S \xi\|^2 + 2 \|S\|^2 \|\xi\|^2`, the same estimate
holds for $`\int (\|\partial s \xi\|^2 + \|\partial t \xi\|^2 + \|\xi\|^2) \le C \int \|D_u \xi\|^2`
in the norm of $`V`
({forward (full := TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq)}`SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq`).
Together with an interior estimate on the compact part of the domain, this is the estimate on the
ends behind the Fredholm property of $`D_u`; the Sobolev completion and the Fredholm property itself
are not treated here.

The same holds in the $`L^2` norms with exponential weight $`e^{\delta s}`, for every $`\delta`
close enough to $`0`. The weighted stationary operator $`\partial s + A - \delta` is the stationary
cylinder operator of $`S_t - \delta J_t`, which stays nondegenerate for small $`\delta`, so its
finite-strip estimate
({name}`TauCeti.SymplecticForm.eventually_exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul`)
again survives the passage to $`D_u - \delta`
({forward (full := TauCeti.SymplecticForm.eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul)}`eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`;
the unweighted estimate is its case $`\delta = 0`). More generally the estimate of $`D_u - \delta`
holds at every fixed weight $`\delta` for which $`S_t - \delta J_t` has a nondegenerate return map,
however large $`\delta` is; for one-periodic data this says that $`\delta` is not an eigenvalue of
the asymptotic operator
({forward (full := TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul)}`exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`,
and
{forward (full := TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq)}`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`
in the norm of $`V`). Undoing the conjugation by $`e^{\delta s}`
({name}`TauCeti.Floer.setIntegral_exp_mul_associatedBilinForm_le`) gives the weighted estimate

$`\int e^{2 \delta s} (|\partial s \eta|^2 + |\partial t \eta - S \eta|^2 + |\eta|^2) \le C \int e^{2 \delta s} |D_u \eta|^2`

on the far part of the end, uniformly in the window $`[a, b]`, at every such fixed weight
({forward (full := TauCeti.SymplecticForm.exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization)}`exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization`),
and so for every $`\delta` close enough to $`0` at a nondegenerate orbit
({forward (full := TauCeti.SymplecticForm.eventually_exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization)}`eventually_exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization`).
For $`\delta > 0` on a positive end, or $`\delta < 0` on a negative end, the weight penalizes maps
that do not decay like $`e^{-|\delta s|}` along the end; these weighted norms are the ones in which
the Fredholm and gluing theory of the linearized operator at a Floer solution between nondegenerate
orbits is set.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the linearized operator $`\partial s + J \partial t + S(s, t)`
  with $`S(s, t) \to S^{\pm}(t)` along a Floer trajectory.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 3.1 on the
  linearized operator, and the chapter on Floer homology.
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped Manifold NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *Pointwise comparison with the stationary cylinder operator.* At a point $`z = (s, t)`, the
linearized Floer operator along {lean}`u` for the cylindrical datum $`K = H_t dt` differs from the
stationary cylinder operator of a loop {lean}`x` by at most

$`\|J_t(u) - J_t(x)\| \|\partial t \xi\| + (\|J_t(u) dX_{H_t}(u) - J_t(x) dX_{H_t}(x)\| + \|dJ_t(u)\| \|\delta\|) \|\xi\|`,

where all coefficients are evaluated at $`u(z)` and $`x(t)`, and
$`\delta = \partial t u - X_{H_t}(u)` is the slice defect of {lean}`u` at {lean}`z`. -/
theorem norm_floerLinearization_sub_stationaryCylinderOperator_le (ω : SymplecticForm V)
    (J : ℝ → V → AlmostComplexStructure V) (H : ℝ → V → ℝ) (u ξ : ℝ × ℝ → V) (x : ℝ → V)
    (z : ℝ × ℝ) :
    ‖ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
        Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z‖ ≤
      ‖(J z.2 (u z)).toLinearMap.toContinuousLinearMap -
          (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap‖ *
          ‖fderiv ℝ ξ z stdComplexLineImag‖ +
        (‖(J z.2 (u z)).toLinearMap.toContinuousLinearMap ∘L
              fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (u z) -
            (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap ∘L
              fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2)‖ +
          ‖fderiv ℝ (fun y ↦ (J z.2 y).toLinearMap.toContinuousLinearMap) (u z)‖ *
            ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z‖) * ‖ξ z‖ := by
  set Ju := (J z.2 (u z)).toLinearMap.toContinuousLinearMap
  set Jx := (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap
  set Su := fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (u z)
  set Sx := fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2)
  set dJ := fderiv ℝ (fun y ↦ (J z.2 y).toLinearMap.toContinuousLinearMap) (u z)
  set δ := sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u z
  set b := fderiv ℝ ξ z stdComplexLineImag
  -- The difference splits into a first-order term, a zeroth-order term and the defect term.
  have hdiff : ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
      Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z =
      (Ju - Jx) b - (Ju ∘L Su - Jx ∘L Sx) (ξ z) + dJ (ξ z) δ := by
    simp only [Ju, Jx, Su, Sx, dJ, δ, b, floerLinearization_def,
      Floer.stationaryCylinderOperator_def, sliceDefect_def, hamiltonianVectorField_const,
      fderiv_zero, Pi.zero_apply, zero_apply, sub_zero, ← stdComplexLineImag_eq, sub_apply,
      comp_apply, map_sub, LinearMap.coe_toContinuousLinearMap']
    abel
  rw [hdiff]
  calc ‖(Ju - Jx) b - (Ju ∘L Su - Jx ∘L Sx) (ξ z) + dJ (ξ z) δ‖
      ≤ ‖(Ju - Jx) b‖ + ‖(Ju ∘L Su - Jx ∘L Sx) (ξ z)‖ + ‖dJ (ξ z) δ‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ ‖Ju - Jx‖ * ‖b‖ + ‖Ju ∘L Su - Jx ∘L Sx‖ * ‖ξ z‖ + ‖dJ‖ * ‖ξ z‖ * ‖δ‖ := by
        gcongr
        · exact le_opNorm _ _
        · exact le_opNorm _ _
        · exact le_opNorm₂ _ _ _
    _ = _ := by ring

/-- *The linearized Floer operator on an end converges to the stationary cylinder operator.* Let
$`J_t(y)` be a $`C^1` family of almost complex structures and $`H_t(y)` a $`C^2` Hamiltonian, and
let {lean}`u` be a map whose loops $`u(s, \cdot)` converge uniformly on a compact set {lean}`T` of
times, along a filter {lean}`l` of $`s` such as {name}`atTop` for a positive end, to a loop
{lean}`x` continuous on {lean}`T`, while the slice defect $`\partial t u - X_{H_t}(u)` converges
uniformly to zero on {lean}`T`. Then for every $`\varepsilon > 0`, eventually along {lean}`l`, at
every $`t \in T` and for every $`\xi`, the linearized Floer operator along {lean}`u` for the datum
$`K = H_t dt` differs from the stationary cylinder operator
$`\partial s + J_t(x) (\partial t - dX_{H_t}(x))` by at most
$`\varepsilon (\|\partial t \xi\| + \|\xi\|)`. -/
theorem eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le
    (ω : SymplecticForm V) {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {T : Set ℝ} (hT : IsCompact T) {x : ℝ → V}
    (hx : ContinuousOn x T) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l T)
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ T, ∀ ξ : ℝ × ℝ → V,
      ‖ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ (s, t) -
          Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ (s, t)‖ ≤
        ε * (‖fderiv ℝ ξ (s, t) stdComplexLineImag‖ + ‖ξ (s, t)‖) := by
  set Jc : ℝ × V → V →L[ℝ] V := fun p ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap
  -- The three coefficient fields `J`, `J dX_H` and `dJ` are continuous in `(t, y)`.
  have hdJ := continuous_fderiv_slice_right (f := fun t y ↦ Jc (t, y)) hJ
  have hdX := continuous_fderiv_slice_right (f := fun t ↦ ω.hamiltonianVectorField (H t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH)
  -- The coefficients along `u` converge uniformly on `T` to those along `x`.
  have hK := hT.image_of_continuousOn ((continuousOn_id' T).prodMk hx)
  have hpair := hu.graph
  have h₁ := Metric.tendstoUniformlyOn_iff.1
    (hK.comp_tendstoUniformlyOn (fun _ _ ↦ hJ.continuous.continuousAt) hpair) ε hε
  have h₂ := Metric.tendstoUniformlyOn_iff.1
    (hK.comp_tendstoUniformlyOn (fun _ _ ↦ (hJ.continuous.clm_comp hdX).continuousAt) hpair)
    (ε / 2) (half_pos hε)
  -- `dJ` is eventually bounded along `u`.
  obtain ⟨C, hC⟩ := hT.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx hdJ hu
  have h₄ := Metric.tendstoUniformlyOn_iff.1 hδ (ε / 2 / (|C| + 1)) (by positivity)
  filter_upwards [h₁, h₂, hC, h₄] with s hs₁ hs₂ hsC hs₄ t ht ξ
  refine (norm_floerLinearization_sub_stationaryCylinderOperator_le ω J H u ξ x (s, t)).trans ?_
  have e₁ := hs₁ t ht
  have e₂ := hs₂ t ht
  have e₄ := hs₄ t ht
  simp only [dist_eq_norm', Pi.zero_apply, sub_zero, Jc] at e₁ e₂ e₄
  have hdJu : ‖fderiv ℝ (fun y ↦ (J t y).toLinearMap.toContinuousLinearMap) (u (s, t))‖ ≤
      |C| + 1 :=
    (hsC t ht).trans (by linarith [le_abs_self C])
  have hdef : ‖fderiv ℝ (fun y ↦ (J t y).toLinearMap.toContinuousLinearMap) (u (s, t))‖ *
      ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)‖ ≤ ε / 2 := by
    calc _ ≤ (|C| + 1) * (ε / 2 / (|C| + 1)) := by gcongr
      _ = ε / 2 := by field_simp
  nlinarith [norm_nonneg (fderiv ℝ ξ (s, t) stdComplexLineImag), norm_nonneg (ξ (s, t))]

/-- *The weighted linearized operator on an end.* Under the hypotheses of
{name}`eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le`, the operator
$`D_u - \delta`, which is $`D_u` conjugated by the weight $`e^{\delta s}`
({name}`floerLinearization_exp_smul`), differs eventually by at most
$`\varepsilon (\|\partial t \xi\| + \|\xi\|)` from the stationary cylinder operator
$`\partial s + A - \delta` of the linearized field $`dX_{H_t}(x) - \delta J_t(x)`. -/
theorem eventually_norm_floerLinearization_sub_smul_sub_stationaryCylinderOperator_le
    (ω : SymplecticForm V) {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {T : Set ℝ} (hT : IsCompact T) {x : ℝ → V}
    (hx : ContinuousOn x T) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l T)
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l T)
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ T, ∀ ξ : ℝ × ℝ → V,
      ‖ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ (s, t) - δ • ξ (s, t) -
          Floer.stationaryCylinderOperator (fun t ↦ J t (x t))
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
              δ • (J t (x t)).toLinearMap.toContinuousLinearMap) ξ (s, t)‖ ≤
        ε * (‖fderiv ℝ ξ (s, t) stdComplexLineImag‖ + ‖ξ (s, t)‖) := by
  filter_upwards [eventually_norm_floerLinearization_sub_stationaryCylinderOperator_le ω hJ hH
    hT hx hu hδ hε] with s hs t ht ξ
  rw [Floer.stationaryCylinderOperator_sub_smul, sub_sub_sub_cancel_right]
  exact hs t ht ξ

/-- *The slice defect of a Floer solution.* On a cylindrical end with datum $`K = H_t dt`, a
solution of $`\partial s u + J_t(u) (\partial t u - X_{H_t}(u)) = 0` has slice defect
$`\partial t u - X_{H_t}(u) = J_t(u) \partial s u`. Hence, if its loops converge uniformly on a
compact set {lean}`T` of times to a loop continuous on {lean}`T`, and $`\partial s u` converges
uniformly to zero on {lean}`T`, then so does the slice defect. -/
theorem tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero (ω : SymplecticForm V)
    {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ}
    (hJ : Continuous fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {T : Set ℝ} (hT : IsCompact T) {x : ℝ → V} (hx : ContinuousOn x T) {l : Filter ℝ}
    {u : ℝ × ℝ → V} (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l T)
    (hF : ∀ᶠ s in l, ∀ t ∈ T,
      ω.floerOperator (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u (s, t) = 0)
    (hs : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) stdComplexLineReal) 0 l T) :
    TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l T := by
  obtain ⟨C, hC⟩ := hT.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hx hJ hu
  have hM : 0 < |C| + 1 := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hs ⊢
  intro ε hε
  filter_upwards [hF, hC, hs (ε / (|C| + 1)) (by positivity)] with s hsF hsC hs₂ t ht
  have e₂ := hs₂ t ht
  simp only [dist_eq_norm', Pi.zero_apply, sub_zero] at e₂ ⊢
  have hJu : ‖(J t (u (s, t))).toLinearMap.toContinuousLinearMap‖ ≤ |C| + 1 :=
    (hsC t ht).trans (by linarith [le_abs_self C])
  -- Applying `J` to the equation `∂s u + J δ = 0` gives `δ = J ∂s u`.
  have hδ : sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t) =
      (J t (u (s, t))).toLinearMap.toContinuousLinearMap
        (fderiv ℝ u (s, t) stdComplexLineReal) := by
    have h := congrArg (J t (u (s, t))) (hsF t ht)
    simp only [floerOperator_def, hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
      LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.apply_add,
      AlmostComplexStructure.apply_apply, AlmostComplexStructure.apply_zero] at h
    simp only [sliceDefect_def, ← stdComplexLineImag_eq, LinearMap.coe_toContinuousLinearMap']
    exact (add_neg_eq_zero.mp h).symm
  rw [hδ]
  calc _ ≤ ‖(J t (u (s, t))).toLinearMap.toContinuousLinearMap‖ *
        ‖fderiv ℝ u (s, t) stdComplexLineReal‖ := le_opNorm _ _
    _ ≤ (|C| + 1) * ‖fderiv ℝ u (s, t) stdComplexLineReal‖ := by gcongr
    _ < (|C| + 1) * (ε / (|C| + 1)) := by gcongr
    _ = ε := by field_simp

/-- If a loop {lean}`x` is an orbit of two time-dependent Hamiltonians {lean}`H` and {lean}`H'` with
jointly $`C^1` Hamiltonians, the loops of {lean}`u` converge uniformly to {lean}`x` and the slice
defect $`\partial t u - X_{H_t}(u)` tends uniformly to zero, then so does the slice defect
$`\partial t u - X_{H'_t}(u)`: the vector fields $`X_H` and $`X_{H'}` agree along {lean}`x`. -/
theorem tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt
    (ω : SymplecticForm V) {H H' : ℝ → V → ℝ} (hH : ContDiff ℝ 1 (Function.uncurry H))
    (hH' : ContDiff ℝ 1 (Function.uncurry H')) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hx' : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H' t) (x t)) t) {u : ℝ × ℝ → V}
    {l : Filter ℝ} (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H' t)) u (s, t)) 0 l
        (Icc 0 1) :=
  tendstoUniformlyOn_sliceDefect_of_apply_eq
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH)).continuous
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hH')).continuous
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
    (fun t ↦ (hx' t).unique (hx t)) hux hδ

/-- The linearized Hamiltonian vector field $`S_t = dX_{H_t}(x(t))` along a continuous loop
{lean}`x`, shifted by a weight to $`S_t - \delta J_t(x(t))`, is continuous in $`t`. -/
private theorem continuous_fderiv_hamiltonianVectorField_sub_smul (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V} (hxc : Continuous x)
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (δ : ℝ) :
    Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
      δ • (J t (x t)).toLinearMap.toContinuousLinearMap :=
  (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc).sub
    ((hJ.continuous.comp (continuous_id.prodMk hxc)).const_smul δ)

/-- The weighted linearized operator $`D_u \xi - \delta \xi` of the datum $`K = H_t dt` is
continuous at {lean}`z` when {lean}`u` is $`C^1` at {lean}`z` and {lean}`ξ` is $`C^2`. -/
private theorem continuousAt_floerLinearization_sub_smul (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {u ξ : ℝ × ℝ → V} {z : ℝ × ℝ} (hu : ContDiffAt ℝ 1 u z) (hξ : ContDiff ℝ 2 ξ) (δ : ℝ) :
    ContinuousAt (fun z ↦ ω.floerLinearization
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
        δ • ξ z) z :=
  (ω.continuousAt_floerLinearization
    (J := fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ H w.2) (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
    contDiffAt_const (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
    hu (hξ.contDiffAt.of_le one_le_two)).sub (hξ.continuous.continuousAt.const_smul δ)

/-- *The weighted $`L^2` estimate of the linearized operator on an end, at a fixed weight.* Let
{lean}`x` be a continuous loop, {lean}`H` a jointly $`C^2` Hamiltonian and $`J_t(y)` a $`C^1` family
of almost complex structures that are {lean}`ω`-compatible along {lean}`x`, and let {lean}`δ` be a
weight for which the shifted field $`S_{\delta} = dX_{H_t}(x(t)) - \delta J_t(x(t))` has a
nondegenerate return map: $`\zeta' = S_{\delta} \zeta` has no nonzero solution with
$`\zeta(1) = \zeta(0)`. Let {lean}`u` be a map that is $`C^1` on the slices $`s` eventually along a
filter {lean}`l`, whose loops converge uniformly to {lean}`x` along {lean}`l` while its slice defect
$`\partial t u - X_{H_t}(u)` tends uniformly to zero. Then there are a constant $`C \ge 0` and a set
$`U \in l` of slices such that every $`C^2` map $`\xi` of period one in $`t`, vanishing on the
slices $`s = a` and $`s = b` with $`[a, b] \subseteq U`, satisfies

$`\int (g(\partial s \xi, \partial s \xi) + g(\partial t \xi - S_{\delta} \xi, \partial t \xi - S_{\delta} \xi) + g(\xi, \xi)) \le C \int g(D_u \xi - \delta \xi, D_u \xi - \delta \xi)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`
and $`g_t = \omega(\cdot, J_t(x(t)) \cdot)`. The weight need not be small. When {lean}`H`, {lean}`J`
and {lean}`x` are one-periodic in $`t`, the hypothesis says that {lean}`δ` is not an eigenvalue of
the asymptotic operator {name}`TauCeti.Floer.asymptoticOperator` at {lean}`x`
({name}`TauCeti.Floer.exists_ne_zero_asymptoticOperator_eq_zero_iff_det_eq_zero`). -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hxc : Continuous x) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (J t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    {l : Filter ℝ} {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z)
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z) := by
  have hJxc : Continuous fun p : ℝ × V ↦ J p.1 (x p.1) p.2 :=
    ((hJ.continuous.comp (continuous_id.prodMk hxc)).comp continuous_fst).clm_apply continuous_snd
  have hSδc := ω.continuous_fderiv_hamiltonianVectorField_sub_smul hH hxc hJ δ
  -- The stationary estimate for the field `S_δ`, and its stability under small perturbations.
  obtain ⟨C₀, hC₀, hest⟩ :=
    Floer.exists_forall_setIntegral_le_mul_setIntegral_stationaryCylinderOperator hJx hJxc
      (fun t ↦ Floer.sub_smul_apply_add_apply_eq_zero (hJx t).invariant
        (ω.apply_fderiv_hamiltonianVectorField_add
          (hH.comp (contDiff_prodMk_right t)).contDiffAt) δ) hSδc hdet
  obtain ⟨ε, hε, C, hC, hpert⟩ :=
    Floer.exists_pos_forall_setIntegral_le_mul_setIntegral_of_norm_sub_le
      (fun t ↦ (hJx t).tames) hJxc hSδc hC₀
  -- Eventually along the end, `D_u - δ` is within `ε (‖∂t ξ‖ + ‖ξ‖)` of `∂s + A - δ`.
  refine ⟨C, hC, _,
    (eventually_norm_floerLinearization_sub_smul_sub_stationaryCylinderOperator_le ω hJ hH
      isCompact_Icc hxc.continuousOn hux hδ δ hε).and hu,
    fun ξ hξ hper a b hab hU ha hb ↦ hpert (hξ.of_le one_le_two) (hest hξ hper hab ha hb)
      (fun z hz ↦ ?_) fun z hz ↦ (hU hz.1).1 z.2 hz.2 ξ⟩
  -- `D_u ξ - δ ξ` is continuous where `u` is `C¹`.
  exact (ω.continuousAt_floerLinearization_sub_smul hH hJ ((hU hz.1).2 z.2 hz.2) hξ
    δ).continuousWithinAt

/-- *The weighted $`L^2` estimate of the linearized operator on an end, conjugated form.* Let
{lean}`x` be an orbit of a jointly $`C^2` Hamiltonian {lean}`H` whose suspended vector field is
globally Lipschitz, with $`x(0)` a nondegenerate fixed point of the time-one map, as for a
nondegenerate one-periodic orbit of a one-periodic Hamiltonian; let $`J_t(y)` be a $`C^1` family of
almost complex structures that are {lean}`ω`-compatible along {lean}`x`, and let {lean}`u` be a map
that is $`C^1` on the slices $`s` eventually along a filter {lean}`l`, whose loops converge
uniformly to {lean}`x` along {lean}`l` while its slice defect $`\partial t u - X_{H_t}(u)` tends
uniformly to zero, as for a Floer solution on a positive end ({lean}`l = atTop`) or a negative end
({lean}`l = atBot`) asymptotic to {lean}`x`. Then for every weight $`\delta` close enough to $`0`
there are a constant $`C \ge 0` and a set $`U \in l` of slices such that every $`C^2` map $`\xi` of
period one in $`t`, vanishing on the slices $`s = a` and $`s = b` with $`[a, b] \subseteq U`,
satisfies

$`\int (g(\partial s \xi, \partial s \xi) + g(\partial t \xi - S_{\delta} \xi, \partial t \xi - S_{\delta} \xi) + g(\xi, \xi)) \le C \int g(D_u \xi - \delta \xi, D_u \xi - \delta \xi)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`,
$`S_{\delta} = dX_{H_t}(x(t)) - \delta J_t(x(t))` and $`g_t = \omega(\cdot, J_t(x(t)) \cdot)`. By
{name}`floerLinearization_exp_smul`, $`D_u - \delta` is $`D_u` conjugated by the weight
$`e^{\delta s}`. The constant does not depend on $`a`, $`b` or $`\xi`. -/
theorem eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ}
    {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  (fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) -
                    δ • (J z.2 (x z.2)).toLinearMap.toContinuousLinearMap) (ξ z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z)
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- The return map of `S_t - δ J_t` stays nondegenerate for `δ` close to `0`.
  filter_upwards
    [ω.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero_of_isNondegenerateFixedPt hX hH hx
      hnd (AlmostComplexStructure.continuous_iff.2 (hJ.continuous.comp (continuous_id.prodMk hxc)))]
    with δ hdet
  exact ω.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul hH hxc hJ hJx
    hdet hu hux hδ

/-- *The $`L^2` estimate of the linearized operator on an end.* Under the hypotheses of
{name}`eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`, as
for a Floer solution on an end asymptotic to a nondegenerate orbit {lean}`x`, there are a constant
$`C \ge 0` and a set $`U \in l` of slices such that every $`C^2` map $`\xi` of period one in $`t`,
vanishing on the slices $`s = a` and $`s = b` with $`[a, b] \subseteq U`, satisfies

$`\int (g(\partial s \xi, \partial s \xi) + g(\partial t \xi - S \xi, \partial t \xi - S \xi) + g(\xi, \xi)) \le C \int g(D_u \xi, D_u \xi)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`,
$`S_t = dX_{H_t}(x(t))` and $`g_t = \omega(\cdot, J_t(x(t)) \cdot)`. The constant does not depend on
$`a`, $`b` or $`\xi`. This is the case $`\delta = 0` of the weighted estimate. -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1,
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineReal)
                (fderiv ℝ ξ z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ ξ z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (ξ z))
                (fderiv ℝ ξ z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (ξ z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (ξ z) (ξ z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z)
            (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z) := by
  simpa only [zero_smul, sub_zero] using
    (eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul ω hX hH
      hx hnd hJ hJx hu hux hδ).self_of_nhds

/-- *The weighted $`L^2` estimate of the linearized operator on an end, at a fixed weight.* Under
the hypotheses of
{name}`exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul` (a continuous
loop {lean}`x`, $`J_t` compatible along {lean}`x`, and a weight {lean}`δ` for which
$`S_{\delta} = dX_{H_t}(x(t)) - \delta J_t(x(t))` has a nondegenerate return map), there are a
constant $`C \ge 0` and a set $`U \in l` of slices such that every $`C^2` map $`\eta` of period one
in $`t`, vanishing on the slices $`s = a` and $`s = b` with $`[a, b] \subseteq U`, satisfies

$`\int e^{2 \delta s} (g(\partial s \eta, \partial s \eta) + g(\partial t \eta - S \eta, \partial t \eta - S \eta) + g(\eta, \eta)) \le C \int e^{2 \delta s} g(D_u \eta, D_u \eta)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`,
$`S_t = dX_{H_t}(x(t))` and $`g_t = \omega(\cdot, J_t(x(t)) \cdot)`. This is the estimate of $`D_u`
in the $`L^2` norm with weight $`e^{\delta s}`; the weight need not be small. For $`\delta > 0` on a
positive end ({lean}`l = atTop`), or $`\delta < 0` on a negative end ({lean}`l = atBot`), the weight
forces exponential decay. The constant does not depend on $`a`, $`b` or $`\eta`. -/
theorem exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hxc : Continuous x) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (J t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    {l : Filter ℝ} {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃η : ℝ × ℝ → V⦄, ContDiff ℝ 2 η →
      (∀ s t, η (s, t + 1) = η (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, η (a, t) = 0) → (∀ t, η (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineReal)
                (fderiv ℝ η z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))
                (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (η z) (η z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ω.associatedBilinForm (J z.2 (x z.2))
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z)
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z) := by
  obtain ⟨C, hC, U, hU, hest⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul hH hxc hJ hJx
      hdet hu hux hδ
  refine ⟨(2 + 4 * δ ^ 2) * C, by positivity, U, hU, fun η hη hper a b hab hUab ha hb ↦ ?_⟩
  -- Apply the conjugated estimate to `ξ = e^{δ s} η`.
  set ξ : ℝ × ℝ → V := fun w ↦ Real.exp (δ * w.1) • η w
  have hξ : ContDiff ℝ 2 ξ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul hη
  have h := hest hξ (fun s t ↦ by simp only [ξ, hper]) hab hUab (fun t ↦ by simp [ξ, ha])
    (fun t ↦ by simp [ξ, hb])
  set D : (ℝ × ℝ → V) → ℝ × ℝ → V :=
    ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u with hDdef
  -- `D_u ξ - δ ξ = e^{δ s} D_u η`, by conjugating `D_u` with the weight.
  have hη' : (fun w ↦ Real.exp (-(δ * w.1)) • ξ w) = η := funext fun w ↦ by
    simp only [ξ, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hD (z : ℝ × ℝ) : D ξ z - δ • ξ z = Real.exp (δ * z.1) • D η z := by
    have hc := ω.floerLinearization_exp_smul
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ
      δ (hξ.differentiable two_ne_zero z)
    rw [hη', ← hDdef] at hc
    simp only [hc, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hR : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  -- `g(D_u ξ - δ ξ, D_u ξ - δ ξ) = e^{2 δ s} g(D_u η, D_u η)`.
  have hRHS : ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
      (D ξ z - δ • ξ z) (D ξ z - δ • ξ z) = ∫ z in Icc a b ×ˢ Icc 0 1,
        Real.exp (2 * δ * z.1) * ω.associatedBilinForm (J z.2 (x z.2)) (D η z) (D η z) := by
    refine setIntegral_congr_fun hR.measurableSet fun z _ ↦ ?_
    have hexp : Real.exp (2 * δ * z.1) = Real.exp (δ * z.1) * Real.exp (δ * z.1) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hD z, map_smul, LinearMap.smul_apply, smul_eq_mul, hexp]
    ring
  -- The weighted energy of `η` is controlled by the energy of `ξ`.
  have hJxc : Continuous fun p : ℝ × V ↦ J p.1 (x p.1) p.2 :=
    ((hJ.continuous.comp (continuous_id.prodMk hxc)).comp continuous_fst).clm_apply continuous_snd
  calc _ ≤ _ := Floer.setIntegral_exp_mul_associatedBilinForm_le hJx hJxc
        (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc) δ (hη.of_le one_le_two) hR
    _ ≤ (2 + 4 * δ ^ 2) * (C * ∫ z in Icc a b ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2 (x z.2))
        (D ξ z - δ • ξ z) (D ξ z - δ • ξ z)) := by gcongr
    _ = _ := by rw [hRHS, mul_assoc]

/-- *The weighted $`L^2` estimate of the linearized operator on an end.* Under the hypotheses of
{name}`eventually_exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul`, for
every weight $`\delta` close enough to $`0` there are a constant $`C \ge 0` and a set $`U \in l` of
slices such that every $`C^2` map $`\eta` of period one in $`t`, vanishing on the slices $`s = a`
and $`s = b` with $`[a, b] \subseteq U`, satisfies

$`\int e^{2 \delta s} (g(\partial s \eta, \partial s \eta) + g(\partial t \eta - S \eta, \partial t \eta - S \eta) + g(\eta, \eta)) \le C \int e^{2 \delta s} g(D_u \eta, D_u \eta)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`,
$`S_t = dX_{H_t}(x(t))` and $`g_t = \omega(\cdot, J_t(x(t)) \cdot)`. This is the estimate of $`D_u`
in the $`L^2` norm with weight $`e^{\delta s}`; for $`\delta > 0` on a positive end
({lean}`l = atTop`), or $`\delta < 0` on a negative end ({lean}`l = atBot`), the weight forces
exponential decay. The constant does not depend on $`a`, $`b` or $`\eta`. This is
{name}`exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization` at the weights
$`\delta` near $`0`, where the return map of $`S_t - \delta J_t` stays nondegenerate. -/
theorem eventually_exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ}
    {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃η : ℝ × ℝ → V⦄, ContDiff ℝ 2 η →
      (∀ s t, η (s, t + 1) = η (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, η (a, t) = 0) → (∀ t, η (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ((ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineReal)
                (fderiv ℝ η z stdComplexLineReal) +
              ω.associatedBilinForm (J z.2 (x z.2)) (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))
                (fderiv ℝ η z stdComplexLineImag -
                  fderiv ℝ (ω.hamiltonianVectorField (H z.2)) (x z.2) (η z))) +
              ω.associatedBilinForm (J z.2 (x z.2)) (η z) (η z)) ≤
          C * ∫ z in Icc a b ×ˢ Icc 0 1, Real.exp (2 * δ * z.1) *
            ω.associatedBilinForm (J z.2 (x z.2))
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z)
              (ω.floerLinearization (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
                (fun _ _ ↦ 0) (fun w ↦ H w.2) u η z) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- The return map of `S_t - δ J_t` stays nondegenerate for `δ` close to `0`.
  filter_upwards
    [ω.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero_of_isNondegenerateFixedPt hX hH hx
      hnd (AlmostComplexStructure.continuous_iff.2 (hJ.continuous.comp (continuous_id.prodMk hxc)))]
    with δ hdet
  exact ω.exists_mem_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization hH hxc hJ hJx
    hdet hu hux hδ

open MeasureTheory in
/-- *The weighted end estimate in the norm of {lean}`V`.* Under the hypotheses of
{name}`exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul` (a continuous
loop {lean}`x`, $`J_t` compatible along {lean}`x`, and a weight {lean}`δ` for which
$`S_{\delta} = dX_{H_t}(x(t)) - \delta J_t(x(t))` has a nondegenerate return map), there are a
constant $`C \ge 0` and a set $`U \in l` of slices such that every $`C^2` map $`\xi` of period one
in $`t`, vanishing on the slices $`s = a` and $`s = b` with $`[a, b] \subseteq U`, satisfies

$`\int (\|\partial s \xi\|^2 + \|\partial t \xi\|^2 + \|\xi\|^2) \le C \int \|D_u \xi - \delta \xi\|^2`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`.
-/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hxc : Continuous x) {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {δ : ℝ}
    (hdet : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) -
        δ • (J t (x t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    {l : Filter ℝ} {u : ℝ × ℝ → V} (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u ξ z - δ • ξ z‖ ^ 2 := by
  obtain ⟨C₁, hC₁, U, hU, hest⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul hH hxc hJ hJx
      hdet hu hux hδ
  -- The estimate `hest` is in the inner products `g_t = ω(·, J_t(x(t)) ·)`.
  obtain ⟨k, hk, hconv⟩ := ω.exists_forall_setIntegral_le_mul_mul_setIntegral_norm_sq_of_le
    (J₀ := fun t ↦ J t (x t)) (fun t ↦ (hJx t).tames)
    (hJ.continuous.comp (continuous_id.prodMk hxc))
    (ω.continuous_fderiv_hamiltonianVectorField_sub_smul hH hxc hJ δ)
  refine ⟨k * C₁, by positivity, U ∩ {s | ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t)},
    inter_mem hU hu, fun ξ hξ hper a b hab hUab ha hb ↦ ?_⟩
  -- `D_u ξ - δ ξ` is continuous on the rectangle, where `u` is `C¹`.
  have hD : ContinuousOn (fun z ↦ ω.floerLinearization
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z -
        δ • ξ z) (Icc a b ×ˢ Icc (0 : ℝ) 1) := fun z hz ↦
    (ω.continuousAt_floerLinearization_sub_smul hH hJ ((hUab hz.1).2 z.2 hz.2) hξ
      δ).continuousWithinAt
  exact hconv (hξ.of_le one_le_two) hD hC₁ (hest hξ hper hab (fun s hs ↦ (hUab hs).1) ha hb)

/-- *The end estimate in the norm of {lean}`V`.* Let {lean}`x` be an orbit of a jointly $`C^2`
Hamiltonian {lean}`H` whose suspended vector field is globally Lipschitz, with $`x(0)` a
nondegenerate fixed point of the time-one map, as for a nondegenerate one-periodic orbit of a
one-periodic Hamiltonian; let $`J_t(y)` be a $`C^1` family of almost complex structures that are
{lean}`ω`-compatible along {lean}`x`, and let {lean}`u` be a map that is $`C^1` on the slices $`s`
eventually along a filter {lean}`l`, whose loops converge uniformly to {lean}`x` along {lean}`l`
while its slice defect $`\partial t u - X_{H_t}(u)` tends uniformly to zero. Then there are a
constant $`C \ge 0` and a set $`U \in l` of slices such that every $`C^2` map $`\xi` of period one
in $`t`, vanishing on the slices $`s = a` and $`s = b` with $`[a, b] \subseteq U`, satisfies

$`\int (\|\partial s \xi\|^2 + \|\partial t \xi\|^2 + \|\xi\|^2) \le C \int \|D_u \xi\|^2`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`.
This is the case $`\delta = 0` of
{name}`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`. -/
theorem exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJx : ∀ t, ω.Compatible (J t (x t))) {l : Filter ℝ} {u : ℝ × ℝ → V}
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hδ : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ l, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U →
      (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u ξ z‖ ^ 2 := by
  simpa only [zero_smul, sub_zero] using
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq hH
      (δ := 0) (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hJ hJx
      (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hX hH hx hnd _)
      hu hux hδ

end TauCeti.SymplecticForm
