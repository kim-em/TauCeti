/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Topology.Separation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential convergence at the ends of spheres with moving input ends in a manifold

A sphere with moving input ends is the plane minus the centres $`c_i` of its input ends, with
nonzero scales $`a_i`, read through their end lifts $`z \mapsto c i + a i \varphi_0(z)`, and an
output end at $`\infty`, read through $`\varphi_{\infty}`. It is the domain of the associativity
family of the pair-of-pants product. On a closed manifold $`M`, a finite-energy Floer solution along
one of these ends converges to a $`1`-periodic orbit when the orbits of the end Hamiltonian are
nondegenerate
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds.Closed`). This file
shows that, at a nondegenerate orbit lying in a symplectic chart and for almost complex structures
that are cylindrical on the end, the convergence is exponentially fast in $`C^1`, as it is at the
ends of a pair of pants
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold`).

The chart is a smooth partial diffeomorphism $`\varphi` from $`M` onto an open subset of a
finite-dimensional inner product space $`V` with a constant symplectic form $`\omega_0`, pulling
$`\omega_0` back to $`\omega` on a compact set $`B \subseteq` the source of $`\varphi` that contains
the end, and reading the end Hamiltonian as a Hamiltonian $`F` on $`V` and the end structures as a
$`C^2` family $`J'` on $`V`. If every $`1`-periodic orbit of $`F` in $`\varphi(B)` is nondegenerate,
then for an input end of centre $`c` and scale $`a`

$`\|\varphi(u(c + a \varphi_0(s + i t))) - y(t)\| + \|d(\varphi \circ u \circ (c + a \varphi_0))(s, t) - dt \otimes X_{F(t)}(y(t))\|`

is at most $`C \exp(-\kappa s)` for a $`1`-periodic orbit $`y` of $`F`, some $`\kappa > 0` and $`C`,
all large $`s` and all $`t`; at the output end the same holds for $`u(\varphi_{\infty}(-s + i t))`.
These are the asymptotic conditions under which the ends of a member of the associativity family lie
in the exponentially weighted spaces of its linearized operator, read in the chart, and can be
pre-glued to Floer cylinders.

*Proof.* Every end is the end of a puncture $`q` of the pair of pants read through an affine map
$`A(w) = c + a w`: $`q = 0` and $`A(w) = c_i + a_i w` on the input end $`i`
({name}`TauCeti.Floer.realChart_add_mul_endChart_zero`), and $`q = \infty` and
$`A = \operatorname{id}` on the output end. Read through $`A`, a solution $`u` on an open set
containing the end is a solution $`u \circ A` on the part $`s > T` of the end of $`q`, for the datum
$`w \mapsto K(A w) \circ (a \cdot)`
({name}`TauCeti.Floer.mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul`,
{name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`), whose
energy there is that of $`u` on the image
({name}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_realChart_add_mul`). The
exponential decay at an end of a pair of pants, which only uses the solution along the end
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen`),
then applies to $`u \circ A`. Far out, every end lies in the plane minus the centres and any finite
set ({name}`TauCeti.Floer.exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff`), and the
rates of the finitely many ends combine into one
({name}`TauCeti.exists_pos_eventually_forall_le_mul_exp`).

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart`:
  the end of a puncture $`q` read through an affine map $`A(w) = c + a w`, $`a \ne 0`, converges
  exponentially in $`C^1` to a nondegenerate orbit.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_cylindricalEndLift)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_cylindricalEndLift`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_inf)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_inf`:
  the same along an input end, respectively the output end, of a sphere with moving input ends.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_movingEnds)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_movingEnds`:
  on a sphere with moving input ends minus a finite set, one exponential rate and one constant serve
  for all the ends.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on spheres with moving input ends and the associativity of the pair-of-pants
  product.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped NNReal Manifold
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {u : ℝ × ℝ → M}
  {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V}

/-- *An end read through an affine map converges exponentially in $`C^1`.* Let $`A(w) = c + a w`,
$`a \ne 0`, let the datum $`w \mapsto K(A w) \circ (a \cdot)` be $`H(t)\, dt` beyond {lean}`T` on
the end of the puncture {lean}`q`, for a $`1`-periodic $`C^1` Hamiltonian {lean}`H`, and let $`A`
send the part $`s > T` of the positive end chart of {lean}`q` into an open set {lean}`U`. Let
{lean}`u` be $`C^3` on {lean}`U`, solving the Floer equation $`(du - X_K)^{0,1} = 0` there with
finite energy on {lean}`U`. Suppose that beyond {lean}`T` the end read through $`A` lies in a
compact set {lean}`B` and the structure is cylindrical,
$`J(A(\varphi_q(\pm s, t))) = J_q(t, u(A(\varphi_q(\pm s, t))))` with $`J_q(t, y)` tamed by
{lean}`ω` on {lean}`B`. Let {lean}`φ` be a smooth partial diffeomorphism from {lean}`M` to {lean}`V`
with {lean}`B ⊆ φ.source`, pulling {lean}`ω₀` back to {lean}`ω` on {lean}`B`, which reads {lean}`H`
as a $`1`-periodic $`C^3` Hamiltonian $`F` on {lean}`V` ($`H(t) = F(t) \circ \varphi` near
{lean}`B`) and $`J_q` as a $`1`-periodic family {lean}`J'` on {lean}`V`, $`C^2` on an open set
$`W \supseteq \mathbb{R} \times \varphi(B)`. If the suspended Hamiltonian vector field of $`F` is
globally Lipschitz and every $`1`-periodic orbit of $`F` in $`\varphi(B)` starts at a nondegenerate
fixed point of the time-one map, then, read in the chart, the end converges exponentially fast in
$`C^1` to the stationary cylinder of a $`1`-periodic orbit $`y` of $`F`: for some $`\kappa > 0` and
$`C`, eventually

$`\|\varphi(u(A(\varphi_q(\pm s, t)))) - y(t)\| + \|d(\varphi \circ u \circ A \circ \varphi_q)(\pm s, t) - dt \otimes X_{F(t)}(y(t))\| \le C \exp (-\kappa s)`

for every $`t`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, T < ζ.1 → u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) ∈ B)
    {Jq : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, T < s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) =
        Jq t (u (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t)))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jq t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {H' : ℝ → V → ℝ} (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 3 (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jq t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t)))) - y t‖ +
            ‖fderiv ℝ (φ ∘ u ∘ realChart (fun w ↦ c + a * w) ∘ endChart q) (q.endSign * s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' t) (y t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  set A := realChart fun w ↦ c + a * w
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  -- Read through `A`, the solution is a solution on the part `s > T` of the end of `q`.
  obtain ⟨hmaps, hd, hcomp⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq
      (by norm_num) hu
  refine exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical_of_isOpen
    hω (K := fun w x ↦ (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a)) (H := fun _ ↦ H)
    (H' := fun _ ↦ H') (u := u ∘ A) (J := fun z ↦ J (A z)) q hKH hH hHs (isOpen_endRegion q T) hcomp
    (fun z hz ↦ ?_) ?_ le_rfl (fun ζ hζ ↦ positiveEndChart_mem_endRegion q hζ) hB huB hJ hJt φ
    hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  · -- On the end the reading solves the Floer equation for the datum read through `A`.
    obtain ⟨hvz, hK1, hKI⟩ := hd _ (mem_image_of_mem _ hz)
    have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) z
    exact isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hvz
      (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI) (hfloer _ (hmaps hz))
  · -- The reading has the energy of `u` on its image, at most that on `U`.
    rw [setLIntegral_floerEnergyDensity_comp_realChart_add_mul ha
      (isOpen_endRegion q T).measurableSet hd]
    exact ne_top_of_le_ne_top hE (lintegral_mono_set hmaps.image_subset)

/-- *An input end of a sphere with moving input ends converges exponentially in $`C^1`.* Let the
datum {lean}`K` be $`H(t)\, dt` beyond {lean}`T₀` on the input end with centre {lean}`c` and scale
$`a \ne 0`, read through its end lift $`z \mapsto c + a \varphi_0(z)`, for a $`1`-periodic $`C^1`
Hamiltonian {lean}`H`. Let {lean}`u` be $`C^3` on an open set {lean}`U` containing the part $`s > T`
of that end, solving the Floer equation $`(du - X_K)^{0,1} = 0` on {lean}`U` with finite energy
there. Suppose that beyond {lean}`T` the end lies in a compact set {lean}`B` and the structure is
cylindrical, $`J(c + a \varphi_0(s + i t)) = J_{\mathrm{in}}(t, u(c + a \varphi_0(s + i t)))` with
$`J_{\mathrm{in}}(t, y)` tamed by {lean}`ω` on {lean}`B`, and that {lean}`B` lies in the source of a
symplectic chart {lean}`φ` reading {lean}`H` and $`J_{\mathrm{in}}` as in
{name}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart`. If
every $`1`-periodic orbit of the Hamiltonian $`F` read in the chart in $`\varphi(B)` is
nondegenerate, then there are a $`1`-periodic orbit $`y` of $`F`, $`\kappa > 0` and $`C` such that,
eventually,

$`\|\varphi(u(c + a \varphi_0(s + i t))) - y(t)\| + \|d(\varphi \circ u \circ (c + a \varphi_0))(s, t) - dt \otimes X_{F(t)}(y(t))\|`

is at most $`C \exp(-\kappa s)` for every $`t`. -/
theorem
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_cylindricalEndLift
    (hω : ω.IsNondegenerate) {c a : ℂ} (ha : a ≠ 0) {T₀ : ℝ} {H : ℝ → M → ℝ}
    (hKH : ∀ z x v, T₀ ≤ z.re →
      K (c + a * Puncture.zero.cylindricalEndLift z) x
          (a * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H z.im x)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      u (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ) ∈ B)
    {Jin : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, T < s →
      J (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)) =
        Jin t (u (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jin t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {H' : ℝ → V → ℝ} (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 3 (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jin t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t))) - y t‖ +
            ‖fderiv ℝ (φ ∘ u ∘ realChart fun z ↦ c + a * Puncture.zero.cylindricalEndLift z)
                (s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' t) (y t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  set T' := max (max T₀ T) 1
  have hT₀ : T₀ ≤ T' := (le_max_left T₀ T).trans (le_max_left _ 1)
  have hT : T ≤ T' := (le_max_right T₀ T).trans (le_max_left _ 1)
  -- The end lift `z ↦ c + a φ₀(z)` is the end chart of `0` moved by `w ↦ c + a w`.
  have hA : (realChart fun w ↦ c + a * w) ∘ endChart .zero =
      realChart fun z ↦ c + a * Puncture.zero.cylindricalEndLift z :=
    funext (realChart_add_mul_endChart_zero c a)
  obtain ⟨y, hyper, hy, κ, hκ, C, hdecay⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart hω
      (q := .zero) ha (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_zero hKH
        (zero_lt_one.trans_le (le_max_right _ 1)) hT₀ hw x)
      hH hHs hU
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hUT ζ (hT.trans_lt hζ))
      hu hfloer hE hB
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact huB ζ (hT.trans_lt hζ))
      (fun s t hs ↦ by
        rw [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero]
        exact hJ s t (hT.trans_lt hs))
      hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  refine ⟨y, hyper, hy, κ, hκ, C, hdecay.mono fun s hs t ↦ ?_⟩
  have h := hs t
  rwa [hA, Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero] at h

/-- *The output end of a sphere with moving input ends converges exponentially in $`C^1`.* Let the
datum {lean}`K` be $`H(t)\, dt` beyond {lean}`T₀` on the output end, read through its end lift
$`\varphi_{\infty}`, for a $`1`-periodic $`C^1` Hamiltonian {lean}`H`. Let {lean}`u` be $`C^3` on an
open set {lean}`U` containing the part $`s > T` of the output end, solving the Floer equation
$`(du - X_K)^{0,1} = 0` on {lean}`U` with finite energy there. Suppose that beyond {lean}`T` the end
lies in a compact set {lean}`B` and the structure is cylindrical,
$`J(\varphi_{\infty}(-s + i t)) = J_{\mathrm{out}}(t, u(\varphi_{\infty}(-s + i t)))` with
$`J_{\mathrm{out}}(t, y)` tamed by {lean}`ω` on {lean}`B`, and that {lean}`B` lies in the source of
a symplectic chart {lean}`φ` reading {lean}`H` and $`J_{\mathrm{out}}` as in
{name}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart`. If
every $`1`-periodic orbit of the Hamiltonian $`F` read in the chart in $`\varphi(B)` is
nondegenerate, then there are a $`1`-periodic orbit $`y` of $`F`, $`\kappa > 0` and $`C` such that,
eventually,

$`\|\varphi(u(\varphi_{\infty}(-s + i t))) - y(t)\| + \|d(\varphi \circ u \circ \varphi_{\infty})(-s, t) - dt \otimes X_{F(t)}(y(t))\| \le C \exp (-\kappa s)`

for every $`t`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_inf
    (hω : ω.IsNondegenerate) {T₀ : ℝ} {H : ℝ → M → ℝ}
    (hKH : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * H z.im x)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ} (hUT : ∀ s t, T < s → endChart .inf (-s, t) ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {B : Set M} (hB : IsCompact B) (huB : ∀ s t, T < s → u (endChart .inf (-s, t)) ∈ B)
    {Jout : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, T < s → J (endChart .inf (-s, t)) = Jout t (u (endChart .inf (-s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jout t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {H' : ℝ → V → ℝ} (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ)
    (hH' : ContDiff ℝ 3 (uncurry H')) (hH'per : Periodic H' 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jout t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {L : ℝ≥0} (hL : LipschitzWith L (ω₀.timeDependentHamiltonianSuspension H'))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow H' hL 0 1) (x 0)) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (endChart .inf (-s, t))) - y t‖ +
            ‖fderiv ℝ (φ ∘ u ∘ endChart .inf) (-s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' t) (y t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  set T' := max (max T₀ T) 1
  have hT₀ : T₀ ≤ T' := (le_max_left T₀ T).trans (le_max_left _ 1)
  have hT : T ≤ T' := (le_max_right T₀ T).trans (le_max_left _ 1)
  -- The output end is the end of `∞` read through the identity `w ↦ 0 + 1 w`.
  have hA : (realChart fun w ↦ 0 + 1 * w) ∘ endChart .inf = endChart .inf :=
    funext fun z ↦ realChart_zero_add_one_mul _
  obtain ⟨y, hyper, hy, κ, hκ, C, hdecay⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_endChart hω
      (q := .inf) (c := 0) (a := 1) one_ne_zero (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_inf hKH
        (zero_lt_one.trans_le (le_max_right _ 1)) hT₀ hw x)
      hH hHs hU
      (fun ⟨s, t⟩ hζ ↦ by
        rw [realChart_zero_add_one_mul, positiveEndChart_inf]
        exact hUT _ _ (hT.trans_lt hζ))
      hu hfloer hE hB
      (fun ⟨s, t⟩ hζ ↦ by
        rw [realChart_zero_add_one_mul, positiveEndChart_inf]
        exact huB _ _ (hT.trans_lt hζ))
      (fun s t hs ↦ by
        rw [realChart_zero_add_one_mul, Puncture.endSign_inf, neg_one_mul]
        exact hJ s t (hT.trans_lt hs))
      hJt φ hBφ hφ hHH' hH' hH'per hJJ' hW hJ' hJ'per hBW hL hnd
  refine ⟨y, hyper, hy, κ, hκ, C, hdecay.mono fun s hs t ↦ ?_⟩
  have h := hs t
  rwa [hA, Puncture.endSign_inf, neg_one_mul, realChart_zero_add_one_mul] at h

/-- *One exponential $`C^1` rate for all the ends of a sphere with moving input ends.* Let {lean}`ω`
be a nondegenerate two-form on a finite-dimensional manifold {lean}`M`, and let {lean}`K` and
{lean}`J` be a perturbation datum and structures on a sphere with finitely many input ends of
centres $`c_i` and nonzero scales $`a_i` and its output end at $`\infty`: beyond {lean}`T₀` on the
input end $`i`, read through its end lift $`z \mapsto c i + a i \varphi_0(z)`, {lean}`K` is
$`H_i(t) dt`, and beyond {lean}`T₀` on the output end, read through $`\varphi_{\infty}`, {lean}`K`
is $`H_{\infty}(t) dt`, for $`1`-periodic $`C^1` Hamiltonians $`H_i` and $`H_{\infty}`. Let
{lean}`Z` be a finite set, such as the bubbling points of a limit of Floer solutions, and let
{lean}`u` be $`C^3` on the plane minus the centres and {lean}`Z`, solving the Floer equation
$`(du - X_K)^{0,1} = 0` there with finite energy. Index the ends by {lean}`Option ι`, with
{name}`none` the output end. Suppose that beyond some height {lean}`T` each end $`e` lies in a
compact set $`B_e` and the structure is cylindrical, equal to $`J_e(t, \cdot)` along it with
$`J_e(t, y)` tamed by {lean}`ω` on $`B_e`, and that $`B_e` lies in the source of a symplectic chart
$`\varphi_e` reading the Hamiltonian of the end as a $`1`-periodic $`C^3` Hamiltonian $`F_e` on
{lean}`V` and $`J_e` as a $`1`-periodic family $`J'_e`, $`C^2` on an open set
$`W_e \supseteq \mathbb{R} \times \varphi_e(B_e)`. If the suspended Hamiltonian vector field of each
$`F_e` is globally Lipschitz and every $`1`-periodic orbit of $`F_e` in $`\varphi_e(B_e)` starts at
a nondegenerate fixed point of the time-one map, then there are $`1`-periodic orbits $`y_e` of the
$`F_e`, a rate $`\kappa > 0` and a constant $`C` such that for all large $`s`, every input end $`j`,
with end lift $`A_j = c_j + a_j \varphi_0`, and every $`t`,

$`\|\varphi_j(u(A_j(s + i t))) - y_j(t)\| + \|d(\varphi_j \circ u \circ A_j)(s, t) - dt \otimes X_{F_j(t)}(y_j(t))\|`

is at most $`C \exp(-\kappa s)`, and so is

$`\|\varphi_{\infty}(u(\varphi_{\infty}(-s + i t))) - y_{\infty}(t)\| + \|d(\varphi_{\infty} \circ u \circ \varphi_{\infty})(-s, t) - dt \otimes X_{F_{\infty}(t)}(y_{\infty}(t))\|`

at the output end, where the inner $`\varphi_{\infty}` is the end lift and the outer one the chart.
-/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_movingEnds {ι : Type*}
    [Finite ι] (hω : ω.IsNondegenerate) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0) {T₀ : ℝ}
    {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * Puncture.zero.cylindricalEndLift z) x
          (a i * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hout))
    {Z : Finset (ℝ × ℝ)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      ENNReal.ofReal (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {T : ℝ} {B : Option ι → Set M} (hB : ∀ e, IsCompact (B e))
    (huB : ∀ i (ζ : ℝ × ℝ), T < ζ.1 →
      u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) ζ) ∈ B (some i))
    (huB' : ∀ s t, T < s → u (endChart .inf (-s, t)) ∈ B none)
    {Je : Option ι → ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ i s t, T < s →
      J (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t)) =
        Je (some i) t
          (u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t))))
    (hJ' : ∀ s t, T < s → J (endChart .inf (-s, t)) = Je none t (u (endChart .inf (-s, t))))
    (hJt : ∀ e t, ∀ y ∈ B e, (hω.symplecticFormAt y).Tames (Je e t y))
    (φ : Option ι → PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : ∀ e, B e ⊆ (φ e).source)
    (hφ : ∀ e, ∀ y ∈ B e, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I (φ e) y v) (mvfderiv I (φ e) y w))
    {H' : Option ι → ℝ → V → ℝ} (hHH' : ∀ e t, ∀ y ∈ B e, e.elim Hout H t =ᶠ[𝓝 y] H' e t ∘ φ e)
    (hH' : ∀ e, ContDiff ℝ 3 (uncurry (H' e))) (hH'per : ∀ e, Periodic (H' e) 1)
    {J' : Option ι → ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ e t, ∀ y ∈ B e,
      IsComplexLinearMap (Je e t y) (J' e t (φ e y)) (mvfderiv I (φ e) y).toLinearMap)
    {W : Option ι → Set (ℝ × V)} (hW : ∀ e, IsOpen (W e))
    (hJ'' : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J' e p.1 p.2).toLinearMap.toContinuousLinearMap) (W e))
    (hJ'per : ∀ e, Periodic (J' e) 1) (hBW : ∀ e, univ ×ˢ (φ e '' B e) ⊆ W e)
    {L : Option ι → ℝ≥0}
    (hL : ∀ e, LipschitzWith (L e) (ω₀.timeDependentHamiltonianSuspension (H' e)))
    (hnd : ∀ e (x : ℝ → V), Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' e t) (x t)) t) →
      (∀ t, x t ∈ φ e '' B e) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow (H' e) (hL e) 0 1) (x 0)) :
    ∃ y : Option ι → ℝ → V, (∀ e, Periodic (y e) 1 ∧
        ∀ t, HasDerivAt (y e) (ω₀.hamiltonianVectorField (H' e t) (y e t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop,
        (∀ i t,
          ‖φ (some i) (u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z)
              (s, t))) - y (some i) t‖ +
            ‖fderiv ℝ (φ (some i) ∘ u ∘
                realChart fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' (some i) t) (y (some i) t))‖ ≤
            C * Real.exp (-(κ * s))) ∧
        ∀ t, ‖φ none (u (endChart .inf (-s, t))) - y none t‖ +
            ‖fderiv ℝ (φ none ∘ u ∘ endChart .inf) (-s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (ω₀.hamiltonianVectorField (H' none t) (y none t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  have hS : IsOpen ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z) :=
    (isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  -- Far out, every end lies in the plane minus the centres and `Z`.
  choose b hb using fun i ↦
    exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .zero (ha i) c Z
  obtain ⟨b', hb'⟩ :=
    exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .inf (c' := 0) one_ne_zero c Z
  choose yi hyiper hyi κi hκi Ci hCi using fun i ↦
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_realChart_add_mul_cylindricalEndLift
      hω (ha i) (hKH i) (hH i) (hHs i) hS (T := max T (b i))
      (fun ζ hζ ↦ by
        simpa only [realChart_add_mul_positiveEndChart_zero] using
          hb i ζ ((le_max_right T (b i)).trans_lt hζ))
      hu hfloer hE (hB (some i)) (fun ζ hζ ↦ huB i ζ ((le_max_left T (b i)).trans_lt hζ))
      (fun s t hs ↦ hJ i s t ((le_max_left T (b i)).trans_lt hs)) (hJt (some i)) (φ (some i))
      (hBφ (some i)) (hφ (some i)) (hHH' (some i)) (hH' (some i)) (hH'per (some i))
      (hJJ' (some i)) (hW (some i)) (hJ'' (some i)) (hJ'per (some i)) (hBW (some i)) (hL (some i))
      (hnd (some i))
  obtain ⟨yo, hyoper, hyo, κo, hκo, Co, hCo⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_inf hω hKH' hHout
      hHouts hS (T := max T b')
      (fun s t hs ↦ by
        simpa only [realChart_zero_add_one_mul, positiveEndChart_inf, neg_neg] using
          hb' (s, -t) ((le_max_right T b').trans_lt hs))
      hu hfloer hE (hB none) (fun s t hs ↦ huB' s t ((le_max_left T b').trans_lt hs))
      (fun s t hs ↦ hJ' s t ((le_max_left T b').trans_lt hs)) (hJt none) (φ none) (hBφ none)
      (hφ none) (hHH' none) (hH' none) (hH'per none) (hJJ' none) (hW none) (hJ'' none)
      (hJ'per none) (hBW none) (hL none) (hnd none)
  -- The finitely many rates combine into one.
  obtain ⟨κ, hκ, C, hC⟩ := exists_pos_eventually_forall_le_mul_exp (ι := Option ι)
    (f := fun e s t ↦ e.elim
      (‖φ none (u (endChart .inf (-s, t))) - yo t‖ +
        ‖fderiv ℝ (φ none ∘ u ∘ endChart .inf) (-s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ω₀.hamiltonianVectorField (H' none t) (yo t))‖)
      fun i ↦
        ‖φ (some i) (u (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z)
            (s, t))) - yi i t‖ +
          ‖fderiv ℝ (φ (some i) ∘ u ∘
              realChart fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω₀.hamiltonianVectorField (H' (some i) t) (yi i t))‖)
    fun e ↦ e.rec ⟨κo, hκo, Co, hCo⟩ fun i ↦ ⟨κi i, hκi i, Ci i, hCi i⟩
  exact ⟨fun e ↦ e.elim yo yi, fun e ↦ e.rec ⟨hyoper, hyo⟩ fun i ↦ ⟨hyiper i, hyi i⟩, κ, hκ, C,
    hC.mono fun s hs ↦ ⟨fun i t ↦ hs (some i) t, fun t ↦ hs none t⟩⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

end
