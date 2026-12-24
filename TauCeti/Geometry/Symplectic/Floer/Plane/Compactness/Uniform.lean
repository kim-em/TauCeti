/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Uniform
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# PSS planes converge uniformly along their end when no energy escapes

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold, and let $`\mathfrak{K}` be the perturbation of a PSS plane $`p` given by a period-one
Hamiltonian $`H` whose one-periodic orbits are isolated, as nondegenerate orbits are
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq)}`IsNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`).
Let the almost complex structures be cylindrical on the end:
$`J(\varphi(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`, where $`\varphi` is the end lift of the
positive plane in real coordinates.

Gromov–Floer compactness for PSS planes in a closed manifold
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Closed`) gives a subsequence
of the solutions $`u_k` converging to a limit $`v` locally uniformly off a finite set of bubbling
points. Along the end of the plane this is only local: energy may escape to the end, and Floer
cylinders then break off between the $`u_k` and $`v`. This file treats the other side of that
dichotomy. Suppose that no energy escapes along the end: for every $`\delta > 0` the energy of
$`u_k` on the part $`\|w\| > \exp(2\pi R)` of the plane is less than $`\delta` for some $`R` and all
large $`k`. Read through the end lift, the ends of the $`u_k` are then Floer half-cylinders without
escaping energy ({module}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Uniform`), so:

* if the $`u_k` converge to $`v` locally uniformly on the part $`\|w\| > \exp(2\pi R_0)` of the
  plane, and the loops of $`v` along the end converge to a one-periodic orbit, as they do for every
  limit of PSS planes
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_finset`
  in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed`), then the $`u_k`
  converge to $`v` uniformly on the whole part $`\|w\| \ge \exp(2\pi R)` of the plane for every
  $`R > R_0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation)}`tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation`);
* if moreover the loops of each $`u_k` along the end converge to an orbit $`y_k`, and those of $`v`
  to an orbit $`y`, then $`y_k = y` for all large $`k`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.eventually_eq_of_floer_pssPlanePerturbation)}`eventually_eq_of_floer_pssPlanePerturbation`):
  no Floer cylinder breaks off at the end, and the solutions have the asymptotic orbit of their
  limit.

Both theorems are in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate` and hold for planes
of either sign: the negative plane is the positive plane for the reversed Hamiltonian $`-H(-t)`
({name}`TauCeti.Floer.PSSPlane.perturbation_negative`), whose orbits are those of $`H` run
backwards. Sizes in $`M` are measured through a $`C^1` map $`e : M \to F` into a finite-dimensional
normed space, injective and with injective differential, such as a Whitney embedding of $`M`, with
respect to which the end structures are uniformly tame:
$`c \|d e(v)\|^2 \le \omega(v, J_{\infty}(t, x) v)` with $`c > 0`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation)}`tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation`:
  without escaping energy, PSS planes converge uniformly on the whole end.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.eventually_eq_of_floer_pssPlanePerturbation)}`eventually_eq_of_floer_pssPlanePerturbation`:
  without escaping energy, PSS planes eventually have the asymptotic orbit of their limit.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and their asymptotics.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the compactness of the moduli spaces of Floer trajectories up
  to breaking.
-/

public section

open Set Real Function MeasureTheory Filter
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {e : M → F}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}

/-- Loops along the end of the positive plane, read in the coordinates $`(s, t)` of its end lift
({name}`TauCeti.Floer.PSSPlane.tendstoUniformly_comp_realChart_positive` for the positive plane). -/
private theorem tendstoUniformlyOn_comp_realChart_positive {X : Type*} [UniformSpace X]
    {f : ℝ × ℝ → X} {g : ℝ → X}
    (h : TendstoUniformly (fun R (t : ℝ) ↦ f (Complex.equivRealProdCLM
      (positive.cylindricalEndLift (↑(positive.endSign * R) + ↑t * Complex.I)))) g atTop) :
    TendstoUniformlyOn (fun s t ↦ f (realChart positive.cylindricalEndLift (s, t))) g atTop
      (Icc 0 1) :=
  TendstoUniformly.tendstoUniformlyOn <| by
    simpa only [comp_def, endSign_positive, one_mul] using
      positive.tendstoUniformly_comp_realChart_positive h

/-- The loops along the end of the negative plane are those along the end of the positive plane,
run backwards, so their limits are the limits for the positive plane, run backwards
({name}`TauCeti.Floer.PSSPlane.tendstoUniformly_comp_realChart_positive` for the negative plane). -/
private theorem tendstoUniformly_positive_of_negative {X : Type*} [UniformSpace X]
    {f : ℝ × ℝ → X} {g : ℝ → X}
    (h : TendstoUniformly (fun R (t : ℝ) ↦ f (Complex.equivRealProdCLM
      (negative.cylindricalEndLift (↑(negative.endSign * R) + ↑t * Complex.I)))) g atTop) :
    TendstoUniformly (fun R (t : ℝ) ↦ f (Complex.equivRealProdCLM
      (positive.cylindricalEndLift (↑(positive.endSign * R) + ↑t * Complex.I))))
      (fun t ↦ g (-t)) atTop := by
  simpa only [comp_def, TauCeti.Complex.realChart_mk, endSign_positive, endSign_negative, one_mul,
    neg_one_mul] using negative.tendstoUniformly_comp_realChart_positive h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The data of a sequence of solutions on the end of the positive plane, read through its end lift
$`\varphi`: beyond some height $`a`, the ends $`u_k \circ \varphi` are $`C^3` Floer half-cylinders
for the cylindrical datum $`H(t)\,dt` and the end structures $`J_{\infty}`, and if no energy escapes
along the end of the plane, none escapes along these half-cylinders. -/
private theorem exists_halfCylinder_comp_realChart_positive_of_floer (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    {r : ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z) < ENNReal.ofReal δ) :
    ∃ a : ℝ, (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k ∘ realChart positive.cylindricalEndLift)
        (Ioi a ×ˢ univ) ∧
      (∀ s ∈ Ioi a, Periodic (fun t ↦ (u k ∘ realChart positive.cylindricalEndLift) (s, t)) 1) ∧
      ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 ((u k ∘ realChart positive.cylindricalEndLift) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (u k ∘ realChart positive.cylindricalEndLift) z).toLinearMap) ∧
      ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi R ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (u k ∘ realChart positive.cylindricalEndLift) z) < ENNReal.ofReal δ := by
  -- Beyond a height `a ≥ max 2 T₀` the datum and the structures are cylindrical, and the end lies
  -- in the domain of the solutions.
  obtain ⟨a, ha, hsub⟩ := exists_le_exp_lt_norm_subset (max 2 T₀) r
  have ha2 : 2 ≤ a := (le_max_left _ _).trans ha
  have haT : T₀ ≤ a := (le_max_right _ _).trans ha
  have hud (k : ℕ) := ((hu k).mono hsub).mdifferentiableOn (by norm_num)
  refine ⟨a, fun k ↦ ⟨((hu k).mono hsub).comp
      (contDiff_realChart positive.contDiff_cylindricalEndLift).contMDiff.contMDiffOn
      fun z hz ↦ exp_lt_norm_realChart_positive hz.1,
    fun s _ ↦ periodic_comp_realChart_cylindricalEndLift _ (u k) s, fun z hz ↦ ?_⟩,
    fun δ hδ ↦ ?_⟩
  · have hmem := exp_lt_norm_realChart_positive (a := a) hz.1
    have hJz : J (realChart positive.cylindricalEndLift z) = Jend z.2 :=
      funext fun x ↦ hJe z.1 z.2 x (haT.trans hz.1.le)
    have h := ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive hH hHs
      (ha2.trans hz.1.le) ((hud k).mdifferentiableAt
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hmem)) (hfloer k _ (hsub hmem))
    rwa [hJz] at h
  · -- The energy of the half-cylinder beyond `max R a` is at most that of the plane there.
    obtain ⟨R, hR⟩ := hE δ hδ
    have hsub' : {z : ℝ × ℝ | Real.exp (2 * π * max R a) < ‖Complex.equivRealProdCLM.symm z‖} ⊆
        {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} ∩
          {z | Real.exp (2 * π * a) < ‖Complex.equivRealProdCLM.symm z‖} := fun z hz ↦
      ⟨(Real.exp_le_exp.2 (by gcongr; exact le_max_left _ _)).trans_lt hz,
        (Real.exp_le_exp.2 (by gcongr; exact le_max_right _ _)).trans_lt hz⟩
    refine ⟨max R a, hR.mono fun k hk ↦ lt_of_le_of_lt ?_ hk⟩
    exact (ω.setLIntegral_floerEnergyDensity_comp_realChart_positive_le hH hHs
      (ha2.trans (le_max_right _ _)) ((hud k).mono fun z hz ↦ (hsub' hz).2)).trans
      (lintegral_mono_set fun z hz ↦ (hsub' hz).1)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The reversed Hamiltonian $`-H(-t)`, whose perturbation of the positive plane is that of
{lean}`H` for the negative plane ({name}`TauCeti.Floer.PSSPlane.perturbation_negative`), is
period-one and $`C^3` with isolated one-periodic orbits when {lean}`H` is: its orbits are those of
{lean}`H` run backwards. -/
private theorem periodic_contMDiff_isolated_reverse (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x) :
    Periodic (fun t x ↦ -H (-t) x) 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry fun t x ↦ -H (-t) x) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H (-t) y)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H (-t) y)) 1, x' 0 = y → x' = x := by
  have hiso' := ω.forall_mem_periodicSolutions_hamiltonianVectorField_neg_eventually_eq H
    (K := univ) fun x hx _ ↦ (hiso x hx).mono fun _ hp x' hx' _ ↦ hp x' hx'
  exact ⟨hH.comp_neg.comp Neg.neg,
    (hHs.comp ((contDiff_neg.contMDiff (n := 3)).prodMap contMDiff_id)).neg,
    fun x hx ↦ (hiso' x hx fun _ ↦ mem_univ _).mono fun _ hp x' hx' ↦
      hp x' hx' fun _ ↦ mem_univ _⟩

/-- {forward}`IsNondegenerate.tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation`
for the positive plane and an arbitrary Hamiltonian; the negative plane is reduced to it. -/
private theorem tendstoUniformlyOn_setOf_exp_le_norm_of_floer_positive [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {r : ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {V : Set (ℝ × ℝ)}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop V)
    {R₀ : ℝ} (hV : ∀ z, Real.exp (2 * π * R₀) < ‖Complex.equivRealProdCLM.symm z‖ → z ∈ V)
    {y : ℝ → M}
    (hv : TendstoUniformly (fun R t ↦ e (v (Complex.equivRealProdCLM
      (positive.cylindricalEndLift (↑(positive.endSign * R) + ↑t * Complex.I))))) (e ∘ y) atTop)
    {R : ℝ} (hR : R₀ < R) :
    TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      {z | Real.exp (2 * π * R) ≤ ‖Complex.equivRealProdCLM.symm z‖} := by
  obtain ⟨a, hhalf, hE'⟩ := exists_halfCylinder_comp_realChart_positive_of_floer hH
    (hHs.of_le (by norm_num)) hJe hu hfloer hE
  -- Read through the end lift, the ends converge uniformly on every half-cylinder `s ≥ R'` with
  -- `R₀ < R'`; take `R'` strictly between `R₀` and `R`.
  have h := tendstoUniformlyOn_Ici_of_floer hω (hHs.of_le (by norm_num)) hH hJend
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd (n := 2) hHs) he he_inj hde hc hJc hiso
    (fun k ↦ (hhalf k).1) (fun k ↦ (hhalf k).2.1) (fun k ↦ (hhalf k).2.2) hE'
    (hloc.comp (realChart positive.cylindricalEndLift)
      (fun ζ hζ ↦ hV _ (exp_lt_norm_realChart_positive hζ.1))
      (contDiff_realChart positive.contDiff_cylindricalEndLift (n := 0)).continuous.continuousOn)
    (tendstoUniformlyOn_comp_realChart_positive (f := fun z ↦ e (v z)) hv)
    (left_lt_add_div_two.2 hR)
  -- Every point of the part `‖w‖ ≥ exp (2πR)` of the plane is the image of a point of
  -- `(R', ∞) × [0, 1)` under the end lift.
  intro U hU
  filter_upwards [h U hU] with k hk z hz
  obtain ⟨ζ, hζ, hζt, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq
    (T := (R₀ + R) / 2) ((Real.exp_lt_exp.2 (by gcongr; linarith)).trans_le hz)
  rw [endSign_positive, one_mul] at hζ
  exact hk ζ ⟨hζ.le, Ico_subset_Icc_self hζt⟩

/-- *Without energy escaping along the end, PSS planes converge uniformly along it.* Let {lean}`ω`
be a nondegenerate two-form on a compact boundaryless manifold {lean}`M`, and let $`\mathfrak{K}` be
the perturbation of a PSS plane {lean}`p` given by a period-one $`C^3` Hamiltonian {lean}`H` all of
whose one-periodic orbits $`x` are isolated at $`t = 0`, as nondegenerate orbits are
({name}`IsNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`). Let the
structures $`J(z, x)` be cylindrical on the end, $`J(\varphi(s, t), x) = J_{\infty}(t, x)` for
$`s \ge T_0`, where $`\varphi` is the end lift of the positive plane in real coordinates, with
$`J_{\infty}` of class $`C^2` in the charts of {lean}`M` and uniformly tame with respect to a $`C^1`
injective map $`e : M \to F` with injective differential into a finite-dimensional normed space,
$`c \|d e(v)\|^2 \le \omega(v, J_{\infty}(t, x) v)` with $`c > 0`.

Let $`u_k` be $`C^3` solutions of $`(du - X_{\mathfrak{K}})^{0,1} = 0` for $`J(z, u)` on a part
$`\|w\| > r` of the plane, such that no energy escapes along the end: for every $`\delta > 0` there
is {lean}`R` such that the energy of $`u_k` over the part $`\|w\| > \exp(2\pi R)` is less than
$`\delta` for all large $`k`. Suppose that the maps $`e \circ u_k` converge locally uniformly to
$`e \circ v` on a set {lean}`V` containing the part $`\|w\| > \exp(2\pi R_0)` of the plane, as the
solutions of Gromov–Floer compactness do off their bubbling points, and that the loops
$`t \mapsto e(v(\varphi_p(\varepsilon s + i t)))` of {lean}`v` along the end converge uniformly as
$`s \to \infty`, as they do for every limit of PSS planes
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_finset`),
where $`\varphi_p` is the end lift {lean}`p.cylindricalEndLift` and $`\varepsilon` =
{lean}`p.endSign`. Then for every $`R > R_0` the maps $`e \circ u_k` converge to $`e \circ v`
uniformly on the whole part $`\|w\| \ge \exp(2\pi R)` of the plane. -/
theorem tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {r : ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {V : Set (ℝ × ℝ)}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop V)
    {R₀ : ℝ} (hV : ∀ z, Real.exp (2 * π * R₀) < ‖Complex.equivRealProdCLM.symm z‖ → z ∈ V)
    {y : ℝ → M}
    (hv : TendstoUniformly (fun R t ↦ e (v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ y) atTop)
    {R : ℝ} (hR : R₀ < R) :
    TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      {z | Real.exp (2 * π * R) ≤ ‖Complex.equivRealProdCLM.symm z‖} := by
  cases p
  · exact tendstoUniformlyOn_setOf_exp_le_norm_of_floer_positive hω hH hHs hJe hJend he he_inj hde
      hc hJc hiso hu hfloer hE hloc hV hv hR
  -- The negative plane is the positive plane for the reversed Hamiltonian `-H(-t)`, whose orbits
  -- are those of `H` run backwards, so they are isolated as well.
  rw [perturbation_negative] at hfloer hE
  obtain ⟨hH', hHs', hiso'⟩ := periodic_contMDiff_isolated_reverse hH hHs hiso
  exact tendstoUniformlyOn_setOf_exp_le_norm_of_floer_positive hω hH' hHs' hJe hJend he he_inj hde
    hc hJc hiso' hu hfloer hE hloc hV
    (tendstoUniformly_positive_of_negative (f := fun z ↦ e (v z)) hv) hR

/-- {forward}`IsNondegenerate.eventually_eq_of_floer_pssPlanePerturbation` for the positive plane
and an arbitrary Hamiltonian; the negative plane is reduced to it. -/
private theorem eventually_eq_of_floer_positive [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {r : ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {V : Set (ℝ × ℝ)}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop V)
    {R₀ : ℝ} (hV : ∀ z, Real.exp (2 * π * R₀) < ‖Complex.equivRealProdCLM.symm z‖ → z ∈ V)
    {y : ℝ → M} (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hv : TendstoUniformly (fun R t ↦ e (v (Complex.equivRealProdCLM
      (positive.cylindricalEndLift (↑(positive.endSign * R) + ↑t * Complex.I))))) (e ∘ y) atTop)
    {y' : ℕ → ℝ → M}
    (hy' : ∀ k, y' k ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (huy : ∀ k, TendstoUniformly (fun R t ↦ e (u k (Complex.equivRealProdCLM
      (positive.cylindricalEndLift (↑(positive.endSign * R) + ↑t * Complex.I))))) (e ∘ y' k)
      atTop) :
    ∀ᶠ k in atTop, y' k = y := by
  obtain ⟨a, hhalf, hE'⟩ := exists_halfCylinder_comp_realChart_positive_of_floer hH
    (hHs.of_le (by norm_num)) hJe hu hfloer hE
  -- Beyond `R₀` the loops of `e ∘ u_k ∘ φ` converge to those of `e ∘ v ∘ φ` at each height.
  have hloc' : TendstoLocallyUniformlyOn
      (fun k z ↦ e ((u k ∘ realChart positive.cylindricalEndLift) z))
      (fun z ↦ e ((v ∘ realChart positive.cylindricalEndLift) z)) atTop (Ioi R₀ ×ˢ univ) :=
    hloc.comp (realChart positive.cylindricalEndLift)
      (fun ζ hζ ↦ hV _ (exp_lt_norm_realChart_positive hζ.1))
      (contDiff_realChart positive.contDiff_cylindricalEndLift (n := 0)).continuous.continuousOn
  have hconv : ∃ᶠ s in atTop,
      TendstoUniformlyOn (fun k t ↦ e ((u k ∘ realChart positive.cylindricalEndLift) (s, t)))
        (fun t ↦ e ((v ∘ realChart positive.cylindricalEndLift) (s, t))) atTop (Icc 0 1) :=
    ((eventually_gt_atTop R₀).mono fun s hs ↦
      hloc'.tendstoUniformlyOn_slice_right isCompact_Icc fun t _ ↦ ⟨hs, mem_univ t⟩).frequently
  exact eventually_eq_of_floer_atTop hω (hHs.of_le (by norm_num)) hH hJend
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd (n := 2) hHs) he he_inj hde hc hJc hiso
    (fun k ↦ (hhalf k).1) (fun k ↦ (hhalf k).2.1) (fun k ↦ (hhalf k).2.2) hE' hconv hy
    (tendstoUniformlyOn_comp_realChart_positive (f := fun z ↦ e (v z)) hv) hy'
    fun k ↦ tendstoUniformlyOn_comp_realChart_positive (f := fun z ↦ e (u k z)) (huy k)

/-- *Without energy escaping along the end, PSS planes eventually have the asymptotic orbit of their
limit.* Under the hypotheses of
{name}`IsNondegenerate.tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation`, let the
loops of the limit {lean}`v` along the end converge to a one-periodic orbit {lean}`y` of {lean}`H`,
and let the loops $`t \mapsto u_k(\varphi_p(\varepsilon s + i t))` of each solution converge, as
$`s \to \infty`, to a one-periodic orbit $`y_k` of {lean}`H`, uniformly after applying {lean}`e`,
where $`\varphi_p` is the end lift {lean}`p.cylindricalEndLift` and $`\varepsilon` =
{lean}`p.endSign`. Then $`y_k = y` for all large $`k`: when no energy escapes along the end, no
Floer cylinder breaks off there, and the solutions have the same asymptotic orbit as their limit. -/
theorem eventually_eq_of_floer_pssPlanePerturbation [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ q, Injective (mvfderiv I e q)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {r : ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hfloer : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in {z | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (u k) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {V : Set (ℝ × ℝ)}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop V)
    {R₀ : ℝ} (hV : ∀ z, Real.exp (2 * π * R₀) < ‖Complex.equivRealProdCLM.symm z‖ → z ∈ V)
    {y : ℝ → M} (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hv : TendstoUniformly (fun R t ↦ e (v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ y) atTop)
    {y' : ℕ → ℝ → M}
    (hy' : ∀ k, y' k ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (huy : ∀ k, TendstoUniformly (fun R t ↦ e (u k (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ y' k) atTop) :
    ∀ᶠ k in atTop, y' k = y := by
  cases p
  · exact eventually_eq_of_floer_positive hω hH hHs hJe hJend he he_inj hde hc hJc hiso hu hfloer
      hE hloc hV hy hv hy' huy
  -- The negative plane is the positive plane for the reversed Hamiltonian `-H(-t)`, whose orbits
  -- are those of `H` run backwards: the orbits `y_k` and `y`, run backwards, are its orbits.
  rw [perturbation_negative] at hfloer hE
  obtain ⟨hH', hHs', hiso'⟩ := periodic_contMDiff_isolated_reverse hH hHs hiso
  have hrev {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
      (fun t ↦ x (-t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H (-t) y)) 1 :=
    (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω H).1 (by simpa only [neg_neg])
  have h := eventually_eq_of_floer_positive hω hH' hHs' hJe hJend he he_inj hde hc hJc hiso' hu
    hfloer hE hloc hV (hrev hy)
    (tendstoUniformly_positive_of_negative (f := fun z ↦ e (v z)) hv) (fun k ↦ hrev (hy' k))
    fun k ↦ tendstoUniformly_positive_of_negative (f := fun z ↦ e (u k z)) (huy k)
  exact h.mono fun k hk ↦ funext fun t ↦ by simpa only [neg_neg] using congrFun hk (-t)

end TauCeti.SmoothTwoForm.IsNondegenerate
