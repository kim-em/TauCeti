/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential convergence of the ends of a Floer pair of pants in a manifold

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M`, such as a closed
symplectic manifold, let $`K` be a Hamiltonian perturbation on the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` equal to $`H_q(t) dt` beyond some height $`T_0` on each end
$`q`, for $`1`-periodic Hamiltonians $`H_q` on $`M`, and let $`u` be a finite-energy solution of the
Floer equation $`(du - X_K)^{0,1} = 0`. On a manifold the ends of $`u` converge to $`1`-periodic
orbits ({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold`). This file
shows that, at a nondegenerate orbit lying in a symplectic chart and for almost complex structures
that are cylindrical on the end, the convergence is exponentially fast in $`C^1`, as it is for a
symplectic vector space target
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay`).

The chart is a smooth partial diffeomorphism $`\varphi` from $`M` onto an open subset of a
finite-dimensional inner product space $`V` with a constant symplectic form $`\omega_0`, pulling
$`\omega_0` back to $`\omega` at the points of a compact set $`B` contained in the source of
$`\varphi` which contains the end of $`u`; a Darboux chart
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Darboux")}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`)
has this property on its whole source. The Hamiltonian of the end is read in the chart through a
Hamiltonian $`F_q` on $`V` (the argument $`H'(q)` of the theorems below), with
$`H_q(t) = F_q(t) \circ \varphi` near every point of $`B`, and the cylindrical structure
$`J(\varphi_q(\pm s, t)) = J_q(t, u(\varphi_q(\pm s, t)))` through structures $`J'_q(t)` on $`V`
with $`d\varphi \circ J_q(t) = J'_q(t) \circ d\varphi`. If every $`1`-periodic orbit of $`F_q` in
$`\varphi(B)` is nondegenerate, then the end converges to the stationary cylinder of such an orbit
$`y`:

$`\|\varphi(u(\varphi_q(\pm s, t))) - y(t)\| + \|d(\varphi \circ u \circ \varphi_q)(\pm s, t) - dt \otimes X_{F_q(t)}(y(t))\| \le C \exp (-\kappa s)`

for all large $`s` and all $`t`, as soon as the end lies in an open set on which $`u` solves the
Floer equation
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). When all three ends are cylindrical
and lie in such charts, one rate $`\kappa` and one constant $`C` serve for all of them
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical)}`exists_pos_forall_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical`,
in the same namespace). These are the asymptotic conditions under which an end of a pair of pants in
a manifold lies in the exponentially weighted spaces of the linearized operator, read in the chart,
and can be pre-glued to a Floer cylinder. When the Hamiltonian read in the chart is smooth, the
limiting orbit is a smooth $`1`-periodic loop in the target of the chart, as a limit of points of
the image of the compact set $`B`, and the end eventually lies in the source of the chart and
converges to it in $`C^1`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart)}`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`,
in the same namespace): the form in which the energy identity of a pair of pants at cap classes of
its asymptotic orbits asks for the convergence of the input ends
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_add_action_sub_action`,
in the same namespace); for the output end the identity asks for this convergence read in the
reflected chart $`(s, t) \mapsto \varphi_{\infty}(-s, t)`, which follows from it. For a Floer
solution on $`S` these two readings are
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf)}`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf`
and
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_inf)}`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_inf`.

*Proof.* In the positive end chart $`\varphi'_q(s, t) = \varphi_q(\pm s, \pm t)` the end is a
finite-energy Floer half-cylinder for the end Hamiltonian $`H'_q(t, x) = \pm H_q(\pm t, x)`
({name}`TauCeti.Floer.positiveEndHamiltonian`) with the cylindrical structure $`J_q(\pm t)`
({name (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart)}`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart`),
read in the chart by $`J'_q(\pm t)` and the end Hamiltonian of $`F_q`. A $`1`-periodic orbit $`x` of
the latter gives the orbit $`t \mapsto x(\pm t)` of $`F_q`, so it is isolated
({name (full := TauCeti.SymplecticForm.exists_pos_forall_eq_of_isNondegenerateFixedPt_positiveEndHamiltonian)}`SymplecticForm.exists_pos_forall_eq_of_isNondegenerateFixedPt_positiveEndHamiltonian`)
and its return map fixes no nonzero vector
({name (full := TauCeti.SymplecticForm.eq_zero_of_dysonSeriesLeft_positiveEndHamiltonian_apply_eq_self)}`SymplecticForm.eq_zero_of_dysonSeriesLeft_positiveEndHamiltonian_apply_eq_self`).
The $`C^1` decay of Floer half-cylinders in a symplectic chart,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp)}`SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`,
then applies, and the reflection between the two end charts
({name (full := TauCeti.SymplecticForm.norm_fderiv_comp_endChart_sub_smulRight)}`SymplecticForm.norm_fderiv_comp_endChart_sub_smulRight`)
turns its estimate into the one above.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the asymptotics of the pair-of-pants product.
-/

public section

open Set Filter Topology Function TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {u : ℝ × ℝ → M}
  {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : Puncture → ℝ → V → ℝ}

/-- If every $`1`-periodic orbit of $`F_q` in {lean}`S` starts at a nondegenerate fixed point of the
time-one map, then so does every $`1`-periodic orbit {lean}`x` of the positive end Hamiltonian
$`\pm F_q(\pm t)` in {lean}`S`: $`t \mapsto x(\pm t)` is an orbit of $`F_q` in {lean}`S` starting at
$`x(0)`. -/
private theorem isNondegenerateFixedPt_of_positiveEndHamiltonian {q : Puncture} {S : Set V}
    {L : ℝ≥0} {hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension (H' q))}
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) → (∀ t, x t ∈ S) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) hL 0 1) (x 0))
    {x : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (positiveEndHamiltonian H' q t) (x t)) t)
    (hxS : ∀ t, x t ∈ S) :
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) hL 0 1) (x 0) := by
  simpa only [mul_zero] using hnd (fun t ↦ x (q.endSign * t)) (periodic_comp_endSign_mul hxper)
    (SymplecticForm.hasDerivAt_comp_endSign_mul hx) fun t ↦ hxS _

/-- *The end of a Floer pair of pants in a manifold converges exponentially in $`C^1`.* Let
{lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, for a $`1`-periodic
$`C^1` Hamiltonian $`H_q`, and let {lean}`u` be $`C^3` on an open set {lean}`U`, solving the Floer
equation $`(du - X_K)^{0,1} = 0` there with finite energy, where {lean}`U` contains the part
$`\pm s > a` of the end {lean}`q` for some $`a \ge T_0`. Suppose that beyond {lean}`a` the end lies
in a compact set {lean}`B` and the structure is cylindrical,
$`J(\varphi_q(\pm s, t)) = J_q(t, u(\varphi_q(\pm s, t)))` with $`J_q(t, y)` tamed by {lean}`ω` on
{lean}`B`. Let {lean}`φ` be a smooth partial diffeomorphism from {lean}`M` to {lean}`V` with
{lean}`B ⊆ φ.source`, pulling {lean}`ω₀` back to {lean}`ω` on {lean}`B`, which reads $`H_q` as a
$`1`-periodic $`C^3` Hamiltonian $`F_q` on {lean}`V` ($`H_q(t) = F_q(t) \circ \varphi` near
{lean}`B`) and $`J_q` as a $`1`-periodic family $`J'_q` on {lean}`V`, $`C^2` on an open set
$`W \supseteq \mathbb{R} \times \varphi(B)`. If the suspended Hamiltonian vector field of $`F_q` is
globally Lipschitz and every $`1`-periodic orbit of $`F_q` in $`\varphi(B)` starts at a
nondegenerate fixed point of the time-one map, then, read in the chart, the end converges
exponentially fast in $`C^1` to the stationary cylinder of a $`1`-periodic orbit $`y` of $`F_q`: for
some $`\kappa > 0` and $`C`, eventually

$`\|\varphi(u(\varphi_q(\pm s, t))) - y(t)\| + \|d(\varphi \circ u \circ \varphi_q)(\pm s, t) - dt \otimes X_{F_q(t)}(y(t))\| \le C \exp (-\kappa s)`

for every $`t`.

Only the part of {lean}`U` along the end matters, so this applies to the ends of other punctured
spheres built from $`S`, such as plumbed four-punctured spheres. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen
    (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haT : T₀ ≤ a) (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    {B : Set M} (hB : IsCompact B) (huB : ∀ ζ : ℝ × ℝ, a < ζ.1 → u (positiveEndChart q ζ) ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, a < s →
      J (endChart q (q.endSign * s, t)) = Jq t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H q t =ᶠ[𝓝 y] H' q t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry (H' q)))
    (hH'per : Periodic (H' q) 1) {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) hL 0 1) (x 0)) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' q t) (y t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (endChart q (q.endSign * s, t))) - y t‖ +
            ‖fderiv ℝ ((φ ∘ u) ∘ endChart q) (q.endSign * s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' q t) (y t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  have hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t) := fun t ↦
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  -- In the positive end chart the structure is `J_q(±t)`, read in the chart as `J'_q(±t)`.
  have hJz : ∀ z : ℝ × ℝ, a < z.1 →
      J (positiveEndChart q z) = Jq (q.endSign * z.2) ((u ∘ positiveEndChart q) z) := by
    rintro ⟨s, t⟩ hs
    rw [comp_apply, positiveEndChart_mk]
    exact hJ s _ hs
  set g : ℝ × V → ℝ × V := fun p ↦ (q.endSign * p.1, p.2)
  have hg : ContDiff ℝ 2 g := (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  obtain ⟨x, hxper, hx, κ, hκ, C, hdecay⟩ :=
    hω.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp (a := a)
      (H := positiveEndHamiltonian H q) (H' := positiveEndHamiltonian H' q)
      (u := u ∘ positiveEndChart q) (J := fun t y ↦ Jq (q.endSign * t) y)
      (J' := fun t v ↦ J' (q.endSign * t) v) (W := g ⁻¹' W) φ hφ
      (fun t y hy ↦ (hHH' (q.endSign * t) y hy).mono fun x hx ↦ by
        simp only [positiveEndHamiltonian_apply, comp_apply] at hx ⊢
        rw [hx])
      (contDiff_uncurry_positiveEndHamiltonian hH') (periodic_positiveEndHamiltonian hH'per)
      (fun t y hy ↦ hJJ' _ y hy) (hW.preimage hg.continuous)
      (hJ'.comp hg.contDiffOn (mapsTo_preimage g W)) (periodic_comp_endSign_mul hJ'per) hB hBφ
      (fun p hp ↦ hBW ⟨mem_univ _, hp.2⟩) (fun t y hy ↦ hJt _ y hy)
      (hu.comp (contDiff_positiveEndChart q 3).contMDiff.contMDiffOn fun z hz ↦ haU z hz.1)
      (fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
      (fun s hs t ↦ huB (s, t) hs)
      (fun z hz ↦ hJz z hz.1 ▸ isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH
        hHd (haT.trans hz.1.le)
        ((hu.contMDiffAt (hU.mem_nhds (haU _ hz.1))).mdifferentiableAt (by norm_num))
        (hfloer _ (haU _ hz.1)))
      (ne_top_of_le_ne_top hE (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen
        q hKH hH hHd hU (hu.mdifferentiableOn (by norm_num)) haT haU))
      -- The orbits of the end Hamiltonian of the positive end chart are isolated and nondegenerate.
      (fun x hxper hx hxB ↦
        SymplecticForm.exists_pos_forall_eq_of_isNondegenerateFixedPt_positiveEndHamiltonian hL hx
          (isNondegenerateFixedPt_of_positiveEndHamiltonian hnd hxper hx hxB))
      (fun x hxper hx hxB v hv ↦
        SymplecticForm.eq_zero_of_dysonSeriesLeft_positiveEndHamiltonian_apply_eq_self hL
          (hH'.of_le (by norm_num)) hH'per (SymplecticForm.hasDerivAt_comp_endSign_mul hx)
          (periodic_comp_endSign_mul hxper)
          (by simpa only [mul_zero] using
            isNondegenerateFixedPt_of_positiveEndHamiltonian hnd hxper hx hxB)
          (by simpa only [endSign_mul_endSign_mul] using hv))
  -- Read the orbit `x` of the positive end chart with the time `±t` of the end.
  refine ⟨fun t ↦ x (q.endSign * t), periodic_comp_endSign_mul hxper,
    SymplecticForm.hasDerivAt_comp_endSign_mul hx, κ, hκ, C, hdecay.mono fun s hs t ↦ ?_⟩
  have h := hs (q.endSign * t)
  beta_reduce
  rw [SymplecticForm.norm_fderiv_comp_endChart_sub_smulRight (ω := ω₀) (H := H') q (φ ∘ u)
    (fun t ↦ x (q.endSign * t)) s t, endChart_eq_positiveEndChart]
  simpa only [comp_apply, comp_assoc, endSign_mul_endSign_mul] using h

/-- *One exponential $`C^1` rate for the three ends of a Floer pair of pants in a manifold.* Let
{lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on each end $`q`, for $`1`-periodic $`C^1`
Hamiltonians $`H_q`, and let {lean}`u` be $`C^3` on $`S`, solving the Floer equation
$`(du - X_K)^{0,1} = 0` on $`S` with finite energy. Suppose that on each end $`q`, beyond some
$`a \ge T_0`, the end lies in a compact set $`B_q` and the structure is cylindrical,
$`J(\varphi_q(\pm s, t)) = J_q(t, u(\varphi_q(\pm s, t)))` with $`J_q(t, y)` tamed by {lean}`ω` on
$`B_q`, and that $`B_q` lies in the source of a symplectic chart $`\psi_q` reading $`H_q` as a
$`1`-periodic $`C^3` Hamiltonian $`F_q` and $`J_q` as a $`1`-periodic family $`J'_q`, $`C^2` on an
open set $`W_q \supseteq \mathbb{R} \times \psi_q(B_q)`. If the suspended Hamiltonian vector field
of each $`F_q` is globally Lipschitz and every $`1`-periodic orbit of $`F_q` in $`\psi_q(B_q)`
starts at a nondegenerate fixed point of the time-one map, then there are $`1`-periodic orbits
$`y_q` of the $`F_q`, a rate $`\kappa > 0` and a constant $`C` such that for all large $`s`, every
end $`q` and every $`t`,

$`\|\psi_q(u(\varphi_q(\pm s, t))) - y_q(t)\| + \|d(\psi_q \circ u \circ \varphi_q)(\pm s, t) - dt \otimes X_{F_q(t)}(y_q(t))\|`

is at most $`C \exp(-\kappa s)`, where $`\psi_q` is the symplectic chart and $`\varphi_q` the end
chart.
-/
theorem exists_pos_forall_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical
    (hω : ω.IsNondegenerate)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haT : T₀ ≤ a) {B : Puncture → Set M} (hB : ∀ q, IsCompact (B q))
    (huB : ∀ q, ∀ ζ : ℝ × ℝ, a < ζ.1 → u (positiveEndChart q ζ) ∈ B q)
    {Jq : Puncture → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ q s t, a < s →
      J (endChart q (q.endSign * s, t)) = Jq q t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ q t, ∀ y ∈ B q, (hω.symplecticFormAt y).Tames (Jq q t y))
    (φ : Puncture → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ q, B q ⊆ (φ q).source)
    (hφ : ∀ q, ∀ y ∈ B q, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ q) y v) (mvfderiv I (φ q) y w))
    (hHH' : ∀ q t, ∀ y ∈ B q, H q t =ᶠ[𝓝 y] H' q t ∘ φ q)
    (hH' : ∀ q, ContDiff ℝ 3 (uncurry (H' q))) (hH'per : ∀ q, Periodic (H' q) 1)
    {J' : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ q t, ∀ y ∈ B q,
      IsComplexLinearMap (Jq q t y) (J' q t (φ q y)) (mvfderiv I (φ q) y).toLinearMap)
    {W : Puncture → Set (ℝ × V)} (hW : ∀ q, IsOpen (W q))
    (hJ' : ∀ q, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' q p.1 p.2).toLinearMap.toContinuousLinearMap) (W q))
    (hJ'per : ∀ q, Periodic (J' q) 1) (hBW : ∀ q, univ ×ˢ (φ q '' B q) ⊆ W q)
    {L : Puncture → ℝ≥0}
    (hL : ∀ q, LipschitzWith (L q) (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ q (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) →
      (∀ t, x t ∈ φ q '' B q) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) (hL q) 0 1) (x 0)) :
    ∃ y : Puncture → ℝ → V, (∀ q, Periodic (y q) 1 ∧
        ∀ t, HasDerivAt (y q) (ω₀.hamiltonianVectorField (H' q t) (y q t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ q t,
        ‖φ q (u (endChart q (q.endSign * s, t))) - y q t‖ +
            ‖fderiv ℝ ((φ q ∘ u) ∘ endChart q) (q.endSign * s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' q t) (y q t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  -- Beyond `max a 0` every end lies in `S`; apply the estimate end by end.
  have haT' : T₀ ≤ max a 0 := haT.trans (le_max_left _ _)
  choose y hyper hy hdecay using fun q ↦
    hω.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen q
      (hKH q) (hH q) (hHs q) isOpen_thricePuncturedSphereReal hu hfloer hE haT'
      (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal
        ((le_max_right _ _).trans_lt hζ))
      (hB q) (fun ζ hζ ↦ huB q ζ ((le_max_left _ _).trans_lt hζ))
      (fun s t hs ↦ hJ q s t ((le_max_left _ _).trans_lt hs)) (hJt q) (φ q) (hBφ q) (hφ q)
      (hHH' q) (hH' q) (hH'per q) (hJJ' q) (hW q) (hJ' q) (hJ'per q) (hBW q) (hL q) (hnd q)
  exact ⟨y, fun q ↦ ⟨hyper q, hy q⟩, exists_pos_eventually_forall_le_mul_exp hdecay⟩

/-- *The end of a Floer pair of pants at a nondegenerate orbit has a smooth $`C^1` limit in a
chart.* Under the hypotheses of
{name}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen`,
with the end Hamiltonian read in the chart {lean}`φ` as a smooth Hamiltonian $`H'_q`, there is a
smooth $`1`-periodic loop $`\xi` in the target of {lean}`φ` such that the end of {lean}`u`
eventually lies in the source of {lean}`φ` and converges to the stationary cylinder of $`\xi` in
$`C^1`: for every $`\varepsilon > 0`, eventually

$`\|\varphi(u(\varphi_q(\pm s, t))) - \xi(t)\| + \|d(\varphi \circ u \circ \varphi_q)(\pm s, t) - dt \otimes \xi'(t)\| \le \varepsilon`

for every $`t`. For the input ends these are the end hypotheses of the energy identity of a pair of
pants at cap classes,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_add_action_sub_action`;
for the output end that identity reads the convergence in the reflected chart
$`(s, t) \mapsto \varphi_{\infty}(-s, t)`, which follows from this one. The loop $`\xi` is an orbit
of $`H'_q`, smooth since $`H'_q` is, and lies in the image of {lean}`B`, hence in the target of
{lean}`φ`. -/
theorem exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart
    (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haT : T₀ ≤ a) (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    {B : Set M} (hB : IsCompact B) (huB : ∀ ζ : ℝ × ℝ, a < ζ.1 → u (positiveEndChart q ζ) ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, a < s →
      J (endChart q (q.endSign * s, t)) = Jq t (u (endChart q (q.endSign * s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H q t =ᶠ[𝓝 y] H' q t ∘ φ)
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H' q)))
    (hH'per : Periodic (H' q) 1) {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension (H' q)))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' q t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' q) hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧
      (∀ t, HasDerivAt ξ (ω₀.hamiltonianVectorField (H' q t) (ξ t)) t) ∧ (∀ t, ξ t ∈ φ '' B) ∧
      (∀ t, ξ t ∈ φ.target) ∧
      (∀ᶠ s in atTop, ∀ t, u (endChart q (q.endSign * s, t)) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (endChart q (q.endSign * s, t))) - ξ t‖ +
          ‖fderiv ℝ ((φ ∘ u) ∘ endChart q) (q.endSign * s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  obtain ⟨y, hyper, hy, κ, hκ, C, hdecay⟩ :=
    hω.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen
      q hKH hH hHs hU hu hfloer hE haT haU hB huB hJ hJt φ hBφ hφ hHH'
      (hH'.of_le (by simp)) hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  -- Beyond `a` the end lies in `B`.
  have hmemB : ∀ᶠ s in atTop, ∀ t, u (endChart q (q.endSign * s, t)) ∈ B := by
    filter_upwards [eventually_gt_atTop a] with s hs t
    simpa only [positiveEndChart_mk, endSign_mul_endSign_mul] using huB (s, q.endSign * t) hs
  obtain ⟨hyC, hyB, hyφ, hsrc, hconv⟩ :=
    ω₀.contDiff_and_forall_eventually_norm_sub_add_norm_sub_le_of_le_exp φ hB hBφ hH' hy
      (f := fun z ↦ u (endChart q (q.endSign * z.1, z.2))) hmemB
      (D := fun z ↦ fderiv ℝ ((φ ∘ u) ∘ endChart q) (q.endSign * z.1, z.2)) hκ hdecay
  exact ⟨y, hyC, hyper, hy, hyB, hyφ, hsrc, hconv⟩

/-- *An input end of a Floer solution on $`S` at a nondegenerate orbit has a smooth $`C^1` limit in
a chart.* The reading of {name}`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`
on an input end $`r \ne \infty`, for a Floer solution on the whole of $`S`, whose end coordinates
$`(\pm s, t)` are $`(s, t)`: there is a smooth $`1`-periodic orbit $`\xi` of {lean}`F` in the target
of {lean}`φ` such that the end eventually lies in the source of {lean}`φ` and, for every
$`\varepsilon > 0`, eventually

$`\|\varphi(u(\varphi_r(s, t))) - \xi(t)\| + \|d(\varphi \circ u \circ \varphi_r)(s, t) - dt \otimes \xi'(t)\| \le \varepsilon`

for every $`t`. These are the input end hypotheses of the energy identity of a pair of pants at cap
classes,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_add_action_sub_action`.
-/
theorem exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_of_ne_inf
    (hω : ω.IsNondegenerate) {r : Puncture} (hr : r ≠ inf) {Hr : ℝ → M → ℝ}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = Hr (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic Hr 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hr))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart r ζ) ∈ B)
    {Jr : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, s₀ < s → J (endChart r (s, t)) = Jr t (u (endChart r (s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jr t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {F : ℝ → V → ℝ} (hHF : ∀ t, ∀ y ∈ B, Hr t =ᶠ[𝓝 y] F t ∘ φ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F)) (hFper : Periodic F 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jr t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension F))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow F hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧
      (∀ t, HasDerivAt ξ (ω₀.hamiltonianVectorField (F t) (ξ t)) t) ∧ (∀ t, ξ t ∈ φ '' B) ∧
      (∀ t, ξ t ∈ φ.target) ∧ (∀ᶠ s in atTop, ∀ t, u (endChart r (s, t)) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (u (endChart r (s, t))) - ξ t‖ +
        ‖fderiv ℝ (φ ∘ u ∘ endChart r) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  have h1 := endSign_eq_one hr
  -- Beyond `max s₀ 0` the end lies in `S`.
  obtain ⟨ξ, hξ, hper, hy, hyB, ht, hsrc, hconv⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart (H := fun _ ↦ Hr)
      (H' := fun _ ↦ F) r hKH hH hHs isOpen_thricePuncturedSphereReal hu hfloer hE
      (hs₀.trans (le_max_left _ _))
      (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ))
      hB (fun ζ hζ ↦ huB ζ ((le_max_left _ _).trans_lt hζ))
      (fun s t hs ↦ by rw [h1, one_mul]; exact hJ s t ((le_max_left _ _).trans_lt hs)) hJt φ hBφ
      hφ hHF hF hFper hJJ' hW hJ' hJ'per hBW hL hnd
  simp only [h1, one_mul] at hsrc hconv
  exact ⟨ξ, hξ, hper, hy, hyB, ht, hsrc, hconv⟩

/-- *The output end of a Floer solution on $`S` at a nondegenerate orbit has a smooth $`C^1` limit
in a chart.* The reading of
{name}`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart` on the output end, for a
Floer solution on the whole of $`S`, in the reflected end coordinates
$`(s, t) \mapsto \varphi_{\infty}(-s, t)`: there is a smooth $`1`-periodic orbit $`\xi` of {lean}`F`
in the target of {lean}`φ` such that the end eventually lies in the source of {lean}`φ` and, for
every $`\varepsilon > 0`, eventually

$`\|\varphi(u(\varphi_{\infty}(-s, t))) - \xi(t)\| + \|d(\varphi \circ u \circ \varphi_{\infty} \circ (-\cdot, \cdot))(s, t) - dt \otimes \xi'(t)\| \le \varepsilon`

for every $`t`. Reversing the height does not change the distance of the derivative to that of a
stationary cylinder ({name}`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`). These are the
output end hypotheses of the energy identity of a pair of pants at cap classes,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_add_action_sub_action`.
-/
theorem exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart_inf
    (hω : ω.IsNondegenerate) {Hr : ℝ → M → ℝ}
    (hKH : ∀ w x, T₀ ≤ inf.endSign * (inf.endCoord w).re →
      K w x = Hr (inf.endCoord w).im x • inf.endAngularForm w)
    (hH : Periodic Hr 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hr))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ B)
    {Jr : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, s₀ < s → J (endChart inf (-s, t)) = Jr t (u (endChart inf (-s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jr t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {F : ℝ → V → ℝ} (hHF : ∀ t, ∀ y ∈ B, Hr t =ᶠ[𝓝 y] F t ∘ φ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F)) (hFper : Periodic F 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jr t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension F))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow F hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧
      (∀ t, HasDerivAt ξ (ω₀.hamiltonianVectorField (F t) (ξ t)) t) ∧ (∀ t, ξ t ∈ φ '' B) ∧
      (∀ t, ξ t ∈ φ.target) ∧ (∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (u (endChart inf (-s, t))) - ξ t‖ +
        ‖fderiv ℝ (fun z : ℝ × ℝ ↦ φ (u (endChart inf (-z.1, z.2)))) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  -- Beyond `max s₀ 0` the end lies in `S`.
  obtain ⟨ξ, hξ, hper, hy, hyB, ht, hsrc, hconv⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart (H := fun _ ↦ Hr)
      (H' := fun _ ↦ F) inf hKH hH hHs isOpen_thricePuncturedSphereReal hu hfloer hE
      (hs₀.trans (le_max_left _ _))
      (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ))
      hB (fun ζ hζ ↦ huB ζ ((le_max_left _ _).trans_lt hζ))
      (fun s t hs ↦ by
        rw [endSign_inf, neg_one_mul]; exact hJ s t ((le_max_left _ _).trans_lt hs))
      hJt φ hBφ hφ hHF hF hFper hJJ' hW hJ' hJ'per hBW hL hnd
  simp only [endSign_inf, neg_one_mul] at hsrc hconv
  refine ⟨ξ, hξ, hper, hy, hyB, ht, hsrc, fun ε hε ↦ (hconv ε hε).mono fun s hs t ↦ ?_⟩
  -- Reversing the height does not change the distance of the derivative to that of a stationary
  -- cylinder.
  have h := norm_fderiv_comp_neg_fst_sub_snd_smulRight (u := φ ∘ u ∘ endChart inf)
    (z := (s, t)) (deriv ξ t)
  simp only [comp_apply] at h
  rw [h]
  exact hs t

end TauCeti.SmoothTwoForm.IsNondegenerate

end
