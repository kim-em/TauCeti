/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Fixed
public import TauCeti.Analysis.PDE.Vortex.Multiplier
public import TauCeti.Analysis.PDE.Vortex.WindingPhase
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Sobolev.BesselPotential.SmoothMultiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The plane vortex equation on the Sobolev scale

The framed degree-$`m` plane vortex fields form the affine space
$`A_m^{k+1} = (a_m, \alpha_m) + H^{k+1}(\mathbb{C}; iT^*\mathbb{C} \oplus \mathbb{C})`
({name}`TauCeti.Vortex.framedFieldSpace`), centered at a smooth reference pair which equals
$`(-i m \, d\theta, \exp(i m \theta))` outside a disc. This file shows that the vortex equation
$`\bar\partial_a \alpha = 0`, $`*iF_a = (1 - |\alpha|^2) / 8` and its deformation complex are maps
between the expected Sobolev spaces, for every integer $`k \ge 1`:

* the equation defect {forward_lean}`TauCeti.Vortex.equation x` of a $`C^1` field $`x \in A_m^{k+1}`
  has its three real components in $`H^k(\mathbb{C})`
  ({forward (full := TauCeti.Vortex.equation_apply_mem_realSobolevFunctions)}`equation_apply_mem_realSobolevFunctions`);
* at every $`x \in A_m^{k+1}`, the linearized equation
  {forward_lean}`d₁ = TauCeti.Vortex.linearizedEquation x` maps $`C^1` variations in $`H^{k+1}` to
  $`H^k`
  ({forward (full := TauCeti.Vortex.linearizedEquation_apply_mem_realSobolevFunctions)}`linearizedEquation_apply_mem_realSobolevFunctions`);
* at every $`x \in A_m^{k+1}`, the infinitesimal gauge action
  {forward_lean}`d₀ = TauCeti.Vortex.gaugeDirection x` maps $`C^1` phases in $`H^{k+2}` to
  $`H^{k+1}`
  ({forward (full := TauCeti.Vortex.gaugeDirection_mem_sobolevFields)}`gaugeDirection_mem_sobolevFields`);
* at every $`x \in A_m^{k+1}`, the gauge-fixed operator $`L_x = d_0^* \oplus d_1`
  ({forward_lean}`TauCeti.Vortex.gaugeFixedOperator x`) and its formal adjoint $`L_x^*`
  ({forward_lean}`TauCeti.Vortex.gaugeFixedAdjoint x`) map $`C^1` fields in $`H^{k+1}` to $`H^k`
  ({forward (full := TauCeti.Vortex.gaugeFixedOperator_mem_sobolevFields)}`gaugeFixedOperator_mem_sobolevFields`,
  {forward (full := TauCeti.Vortex.gaugeFixedAdjoint_mem_sobolevFields)}`gaugeFixedAdjoint_mem_sobolevFields`);
* at every $`x \in A_m^n`, $`n \ge 2`, the difference $`L_x - L_0` with the vacuum operator, which
  is multiplication by the coordinates of {forward_lean (ns := TauCeti.Vortex)}`x - vacuumField`,
  maps all fields in $`H^n` to $`H^n`
  ({forward (full := TauCeti.Vortex.gaugeFixedOperator_sub_mem_sobolevFields)}`gaugeFixedOperator_sub_mem_sobolevFields`).

The reference field is an exact vortex outside the cutoff disc
({name (full := TauCeti.Vortex.equation_referenceField_eq_zero)}`equation_referenceField_eq_zero`).
Its equation defect is therefore smooth with compact support, and lies in every $`H^s`. The exact
quadratic expansion
$`\operatorname{equation}(x_m + y) = \operatorname{equation}(x_m) + d_1(y) + \operatorname{quadraticTerm}(y)`
about the reference field ({name}`TauCeti.Vortex.equation_add_smul`) then reduces the equation map
to three kinds of terms: first derivatives of $`H^{k+1}` functions, which lie in $`H^k`; products of
a reference coordinate, which is smooth with bounded derivatives, with an $`H^{k+1}` function; and
products of two $`H^{k+1}` functions, which lie in $`H^{k+1}` because $`H^{k+1}(\mathbb{C})` is an
algebra for $`k \ge 1`
({name (full := TauCeti.Vortex.mul_mem_realSobolevFunctions_of_mem_framedFieldSpace)}`mul_mem_realSobolevFunctions_of_mem_framedFieldSpace`).

The fields are pointwise representatives and the operators are classical differential expressions,
so these membership statements assume $`C^1` regularity of the field, variation or phase.

*The equation map between Hilbert spaces.* The second part of the file realizes the equation, in the
affine chart $`y \mapsto x_m + y` of $`A_m^{k+1}`, as a smooth map of Hilbert spaces. Its
coordinates are the complexified coordinates of the variation, elements of Mathlib's
Bessel-potential space $`H^{k+1}(\mathbb{C}) = H^{k+1,2}(\mathbb{C}, \mathbb{C})`, on which the
vortex equation is a polynomial map. For $`k \ge 1`:

* $`\operatorname{sobolevEquation}(f, m, hk) : (\operatorname{Fin} 4 \to H^{k+1}(\mathbb{C})) \to (\operatorname{Fin} 3 \to H^k(\mathbb{C}))`
  is the sum of the reference defect
  {forward (full := TauCeti.Vortex.sobolevReferenceDefect)}`sobolevReferenceDefect`, the linearized
  equation $`\operatorname{sobolevLinearizedEquation}(f, m, hk, 0)` at the reference field, and the
  quadratic term {forward (full := TauCeti.Vortex.sobolevQuadraticTerm)}`sobolevQuadraticTerm`. It
  is analytic
  ({forward (full := TauCeti.Vortex.contDiff_sobolevEquation)}`contDiff_sobolevEquation`, from
  {forward (full := TauCeti.Vortex.contDiff_sobolevQuadraticTerm)}`contDiff_sobolevQuadraticTerm`),
  and its derivative at $`y` is the complexified linearized equation
  $`\operatorname{sobolevLinearizedEquation}(f, m, hk, y)` at $`x_m + y`
  ({forward (full := TauCeti.Vortex.hasFDerivAt_sobolevEquation)}`hasFDerivAt_sobolevEquation`). The
  derivatives in it are {name}`BesselPotentialSpace.lineDerivCLM`, the coefficients of the reference
  field act by {forward (full := TauCeti.Vortex.referenceMulCLM)}`referenceMulCLM`, and those of
  $`x_m + y` by {forward (full := TauCeti.Vortex.fieldMulCLM)}`fieldMulCLM`, which is the
  order-preserving multiplication
  {forward (full := TauCeti.Vortex.fieldMulOrderPreservingCLM)}`fieldMulOrderPreservingCLM` on
  $`H^{k+1}(\mathbb{C})` followed by the inclusion into $`H^k(\mathbb{C})`. The linearized equation
  depends analytically on $`y`
  ({forward (full := TauCeti.Vortex.contDiff_sobolevLinearizedEquation)}`contDiff_sobolevLinearizedEquation`),
  and its variation in $`y` is the polarization of the quadratic term
  ({forward (full := TauCeti.Vortex.sobolevQuadraticTerm_add)}`sobolevQuadraticTerm_add`).
* A real field $`y` lies in {forward_lean (ns := TauCeti.Vortex)}`sobolevFields s` exactly when its
  coordinates are, almost everywhere, the $`L^2` functions of some
  $`u : \operatorname{Fin} 4 \to H^s(\mathbb{C})`
  ({name (full := TauCeti.Vortex.mem_sobolevFields_iff_exists_inclusionLp_ae_eq)}`mem_sobolevFields_iff_exists_inclusionLp_ae_eq`).
  For such $`u` and $`C^1` fields, the Sobolev maps compute the pointwise ones:
  {forward (full := TauCeti.Vortex.sobolevEquation)}`sobolevEquation` (with $`f`, $`m` and hk) at
  $`u` is almost everywhere $`\operatorname{equation}(x_m + y)`
  ({forward (full := TauCeti.Vortex.coeFn_inclusionLp_sobolevEquation_ae_eq)}`coeFn_inclusionLp_sobolevEquation_ae_eq`),
  and similarly for the linearized equation and the quadratic term. In particular, for a real $`C^1`
  field $`x \in A_m^{k+1}` whose difference with $`x_m` has coordinates $`u`, $`x` is a vortex
  exactly when {forward (full := TauCeti.Vortex.sobolevEquation)}`sobolevEquation` (with $`f`, $`m`
  and hk) vanishes at $`u`
  ({forward (full := TauCeti.Vortex.sobolevEquation_eq_zero_iff)}`sobolevEquation_eq_zero_iff`).
  Only these real zeros, at coordinates of real fields, are vortices: the complexified map can also
  vanish at non-real $`u`, which corresponds to no field. For $`k \ge 2`, its restriction to the
  real subspace, whose zeros are exactly the vortices, is
  {name (scope := "TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart")}`TauCeti.Vortex.realSobolevEquation`
  in {module -checked}`TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart`.

The gauge-fixed operator $`L_x` on the Sobolev scale and the Coulomb slice are in
{module -checked}`TauCeti.Analysis.PDE.Vortex.FramedGauge.LocalModuli`, and the Fredholm property of
$`L_x` there and the Coulomb slice chart modelled on $`\mathbb{R}^{2m}` in
{module -checked}`TauCeti.Analysis.PDE.Vortex.FramedGauge.SliceChart`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

namespace TauCeti.Vortex

open Complex Filter Metric TemperedDistribution
open scoped Topology ContDiff

/-! ### The equation of the reference field -/

/-- Each component of the equation defect of the reference field lies in every Sobolev space. -/
theorem equation_referenceField_apply_mem_realSobolevFunctions (f : ContDiffBump (0 : ℝ))
    (m : ℕ) (s : ℝ) (i : Fin 3) :
    (fun z ↦ equation (referenceField f m) z i) ∈ realSobolevFunctions ℂ s 2 :=
  mem_realSobolevFunctions_of_hasCompactSupport
    (contDiff_euclidean.1 (contDiff_equation (contDiff_referenceField f m)
      ENat.coe_top_add_one.le) i)
    ((hasCompactSupport_equation_referenceField f m).comp_left
      (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) rfl) s

/-! ### The deformation complex and the equation map -/

/-- A first directional derivative of a coordinate of a $`C^1` variation in $`H^{k+1}` lies in
$`H^k`. -/
theorem fderiv_apply_mem_realSobolevFunctions_of_mem_sobolevFields {k : ℕ}
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields (k + 1)) (hyc : ContDiff ℝ 1 y)
    (b : Fin 4) (v : ℂ) :
    (fun z ↦ fderiv ℝ (fun w ↦ y w b) z v) ∈ realSobolevFunctions ℂ k 2 :=
  fderiv_apply_mem_realSobolevFunctions (by norm_num) (by norm_num) k.cast_nonneg
    (contDiff_euclidean.1 hyc b) (mem_sobolevFields.1 hy b) v

/-- For $`k \ge 1`, a coordinate of a field of $`A_m^{k+1}` times a coordinate of a variation in
$`H^{k+1}` lies in $`H^k`. -/
private theorem mul_apply_mem_of_mem_framedFieldSpace {f : ContDiffBump (0 : ℝ)} {m k : ℕ}
    (hk : 1 ≤ k) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m (k + 1))
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields (k + 1)) (a b : Fin 4) :
    (fun z ↦ x z a * y z b) ∈ realSobolevFunctions ℂ k 2 := by
  have hcast : ((k + 1 : ℕ) : ℝ) = k + 1 := Nat.cast_succ k
  rw [← hcast] at hx hy
  exact realSobolevFunctions_mono (by norm_num) (by norm_num) (by rw [hcast]; linarith)
    (mul_mem_realSobolevFunctions_of_mem_framedFieldSpace (by omega) hx a
      (mem_sobolevFields.1 hy b))

/-- *The linearized equation on the Sobolev scale.* For an integer $`k \ge 1` and any field
$`x \in A_m^{k+1}`, the linearized vortex equation {forward_lean}`d₁ = linearizedEquation x` maps a
$`C^1` variation in $`H^{k+1}` to a defect with components in $`H^k`. -/
theorem linearizedEquation_apply_mem_realSobolevFunctions {f : ContDiffBump (0 : ℝ)} {m k : ℕ}
    (hk : 1 ≤ k) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m (k + 1))
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields (k + 1)) (hyc : ContDiff ℝ 1 y)
    (i : Fin 3) :
    (fun z ↦ linearizedEquation x y z i) ∈ realSobolevFunctions ℂ k 2 := by
  have hd := fderiv_apply_mem_realSobolevFunctions_of_mem_sobolevFields hy hyc
  have hp := mul_apply_mem_of_mem_framedFieldSpace hk hx hy
  fin_cases i
  · convert add_mem (add_mem (sub_mem (hd 0 I) (hd 1 1)) (hp 2 2)) (hp 3 3) using 1
    ext z
    simp
  · convert sub_mem (sub_mem (sub_mem (sub_mem (sub_mem (hd 2 1) (hd 3 I)) (hp 0 3)) (hp 3 0))
      (hp 1 2)) (hp 2 1) using 1
    ext z
    simp only [Fin.reduceFinMk, Fin.isValue, linearizedEquation_apply_one, Pi.sub_apply]
    ring
  · convert sub_mem (sub_mem (add_mem (add_mem (add_mem (hd 3 1) (hd 2 I)) (hp 0 2)) (hp 2 0))
      (hp 1 3)) (hp 3 1) using 1
    ext z
    simp only [Fin.reduceFinMk, Fin.isValue, linearizedEquation_apply_two, Pi.add_apply,
      Pi.sub_apply]
    ring

/-- The gauge-fixing row $`d_0^* y = \partial_1 y_0 + \partial_2 y_1 + p y_3 - q y_2` at a field
$`x \in A_m^{k+1}`, $`k \ge 1`, maps a $`C^1` variation in $`H^{k+1}` to $`H^k`. -/
theorem gaugeAdjoint_mem_realSobolevFunctions {f : ContDiffBump (0 : ℝ)} {m k : ℕ}
    (hk : 1 ≤ k) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m (k + 1))
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields (k + 1)) (hyc : ContDiff ℝ 1 y) :
    gaugeAdjoint x y ∈ realSobolevFunctions ℂ k 2 := by
  have hd := fderiv_apply_mem_realSobolevFunctions_of_mem_sobolevFields hy hyc
  have hp := mul_apply_mem_of_mem_framedFieldSpace hk hx hy
  convert sub_mem (add_mem (add_mem (hd 0 1) (hd 1 I)) (hp 2 3)) (hp 3 2) using 1
  ext z
  simp

/-- *The gauge-fixed operator on the Sobolev scale.* For an integer $`k \ge 1` and any field
$`x \in A_m^{k+1}`, the gauge-fixed operator $`L_x = d_0^* \oplus d_1` maps a $`C^1` variation in
$`H^{k+1}` to $`H^k(\mathbb{C}; \mathbb{R} \oplus \mathbb{R} \oplus \mathbb{C})`. -/
theorem gaugeFixedOperator_mem_sobolevFields {f : ContDiffBump (0 : ℝ)} {m k : ℕ}
    (hk : 1 ≤ k) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m (k + 1))
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields (k + 1)) (hyc : ContDiff ℝ 1 y) :
    gaugeFixedOperator x y ∈ sobolevFields k := by
  refine mem_sobolevFields.2 fun i ↦ ?_
  fin_cases i
  · simpa [-gaugeAdjoint_def] using gaugeAdjoint_mem_realSobolevFunctions hk hx hy hyc
  · simpa using linearizedEquation_apply_mem_realSobolevFunctions hk hx hy hyc 0
  · simpa using linearizedEquation_apply_mem_realSobolevFunctions hk hx hy hyc 1
  · simpa using linearizedEquation_apply_mem_realSobolevFunctions hk hx hy hyc 2

/-- *The adjoint gauge-fixed operator on the Sobolev scale.* For an integer $`k \ge 1` and any field
$`x \in A_m^{k+1}`, the formal adjoint $`L_x^*` maps a $`C^1` field in
$`H^{k+1}(\mathbb{C}; \mathbb{R} \oplus \mathbb{R} \oplus \mathbb{C})` to a variation in $`H^k`. -/
theorem gaugeFixedAdjoint_mem_sobolevFields {f : ContDiffBump (0 : ℝ)} {m k : ℕ}
    (hk : 1 ≤ k) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m (k + 1))
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : η ∈ sobolevFields (k + 1)) (hηc : ContDiff ℝ 1 η) :
    gaugeFixedAdjoint x η ∈ sobolevFields k := by
  have hd := fderiv_apply_mem_realSobolevFunctions_of_mem_sobolevFields hη hηc
  have hp := mul_apply_mem_of_mem_framedFieldSpace hk hx hη
  refine mem_sobolevFields.2 fun i ↦ ?_
  fin_cases i
  · convert sub_mem (add_mem (sub_mem (neg_mem (hd 0 1)) (hd 1 I)) (hp 2 3)) (hp 3 2) using 1
    ext z
    simp only [Fin.zero_eta, Fin.isValue, gaugeFixedAdjoint_apply_zero, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply]
  · convert sub_mem (sub_mem (add_mem (neg_mem (hd 0 I)) (hd 1 1)) (hp 2 2)) (hp 3 3) using 1
    ext z
    simp only [Fin.mk_one, Fin.isValue, gaugeFixedAdjoint_apply_one, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply]
  · convert add_mem (sub_mem (add_mem (sub_mem (sub_mem (neg_mem (hd 2 1)) (hd 3 I)) (hp 1 2))
      (hp 0 3)) (hp 3 0)) (hp 2 1) using 1
    ext z
    simp only [Fin.reduceFinMk, Fin.isValue, gaugeFixedAdjoint_apply_two, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]
  · convert add_mem (add_mem (sub_mem (sub_mem (add_mem (neg_mem (hd 3 1)) (hd 2 I)) (hp 0 2))
      (hp 1 3)) (hp 2 0)) (hp 3 1) using 1
    ext z
    simp only [Fin.reduceFinMk, Fin.isValue, gaugeFixedAdjoint_apply_three, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply]

/-- *$`L_x - L_0` has order zero.* For a field $`x \in A_m^n`, $`n \ge 2`, the gauge-fixed operators
at {lean}`x` and at the vacuum differ on $`y \in H^n` by a field in $`H^n`: their difference is
multiplication of {lean}`y` by the coordinates of {lean}`x - vacuumField`. -/
theorem gaugeFixedOperator_sub_mem_sobolevFields {f : ContDiffBump (0 : ℝ)} {m n : ℕ}
    (hn : 1 < n) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m n)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields n) :
    gaugeFixedOperator x y - gaugeFixedOperator vacuumField y ∈ sobolevFields n := by
  have hp (a b : Fin 4) : (fun z ↦ x z a * y z b) ∈ realSobolevFunctions ℂ n 2 :=
    mul_mem_realSobolevFunctions_of_mem_framedFieldSpace hn hx a (mem_sobolevFields.1 hy b)
  have hc (b : Fin 4) : (fun z ↦ (1 / 2 : ℝ) * y z b) ∈ realSobolevFunctions ℂ n 2 :=
    Submodule.smul_mem _ (1 / 2 : ℝ) (mem_sobolevFields.1 hy b)
  refine mem_sobolevFields.2 fun i ↦ ?_
  fin_cases i
  · convert sub_mem (sub_mem (hp 2 3) (hp 3 2)) (hc 3) using 1
    ext z
    simp [gaugeAdjoint_def, vacuumField_apply]
    ring
  · convert sub_mem (add_mem (hp 2 2) (hp 3 3)) (hc 2) using 1
    ext z
    simp [vacuumField_apply]
    ring
  · convert add_mem (neg_mem (add_mem (add_mem (add_mem (hp 0 3) (hp 3 0)) (hp 1 2)) (hp 2 1)))
      (hc 1) using 1
    ext z
    simp [vacuumField_apply]
    ring
  · convert sub_mem (sub_mem (sub_mem (add_mem (hp 0 2) (hp 2 0)) (hp 1 3)) (hp 3 1)) (hc 0)
      using 1
    ext z
    simp [vacuumField_apply]
    ring

/-- The quadratic remainder of the vortex equation maps $`H^s` fields, $`s > 1`, to $`H^s`. -/
theorem quadraticTerm_apply_mem_realSobolevFunctions {s : ℝ} (hs : 1 < s)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ sobolevFields s) (i : Fin 3) :
    (fun z ↦ quadraticTerm y z i) ∈ realSobolevFunctions ℂ s 2 := by
  have hp (a b : Fin 4) : (fun z ↦ y z a * y z b) ∈ realSobolevFunctions ℂ s 2 :=
    mul_mem_realSobolevFunctions (finrank_real_complex_lt_two_mul hs) (mem_sobolevFields.1 hy a)
      (mem_sobolevFields.1 hy b)
  fin_cases i
  · convert Submodule.smul_mem _ (1 / 2 : ℝ) (add_mem (hp 2 2) (hp 3 3)) using 1
    ext z
    simp only [Fin.zero_eta, Fin.isValue, quadraticTerm_apply_zero, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    ring
  · convert neg_mem (add_mem (hp 0 3) (hp 1 2)) using 1
    ext z
    simp only [Fin.mk_one, Fin.isValue, quadraticTerm_apply_one, Pi.neg_apply, Pi.add_apply]
    ring
  · convert sub_mem (hp 0 2) (hp 1 3) using 1
    ext z
    simp

/-- *The vortex equation map on the Sobolev scale.* For an integer $`k \ge 1`, the equation defect
$`(*iF_a - (1 - |\alpha|^2) / 8, \operatorname{Re} \bar\partial_a \alpha, \operatorname{Im} \bar\partial_a \alpha)`
of a $`C^1` field $`x \in A_m^{k+1}` has its three components in $`H^k`. -/
theorem equation_apply_mem_realSobolevFunctions {f : ContDiffBump (0 : ℝ)} {m k : ℕ}
    (hk : 1 ≤ k) {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m (k + 1))
    (hxc : ContDiff ℝ 1 x) (i : Fin 3) :
    (fun z ↦ equation x z i) ∈ realSobolevFunctions ℂ k 2 := by
  set y := x - referenceField f m
  have hy : y ∈ sobolevFields (k + 1) := mem_framedFieldSpace.1 hx
  have hyc : ContDiff ℝ 1 y := hxc.sub ((contDiff_referenceField f m).of_le (by simp))
  -- Expand the equation exactly about the reference field.
  have hexp (z : ℂ) : equation x z = equation (referenceField f m) z +
      linearizedEquation (referenceField f m) y z + quadraticTerm y z := by
    have h := equation_add_smul (z := z)
      (fun j ↦ (contDiff_euclidean.1 (contDiff_referenceField f m) j).differentiable
        (by simp) z)
      (fun j ↦ (contDiff_euclidean.1 hyc j).differentiable one_ne_zero z) 1
    simpa only [one_smul, one_pow, y, add_sub_cancel] using h
  have hq := realSobolevFunctions_mono (p := 2) (by norm_num) (by norm_num)
    (by linarith : (k : ℝ) ≤ k + 1)
    (quadraticTerm_apply_mem_realSobolevFunctions (by norm_cast; omega) hy i)
  convert add_mem (add_mem (equation_referenceField_apply_mem_realSobolevFunctions f m k i)
    (linearizedEquation_apply_mem_realSobolevFunctions hk
      (referenceField_mem_framedFieldSpace f m _) hy hyc i)) hq using 1
  ext z
  simp [hexp z]

/-- *The infinitesimal gauge action on the Sobolev scale.* For an integer $`k \ge 1` and any field
$`x \in A_m^{k+1}`, the infinitesimal gauge action {forward_lean}`d₀ = gaugeDirection x` maps a
$`C^1` phase in $`H^{k+2}` to a variation in $`H^{k+1}`. -/
theorem gaugeDirection_mem_sobolevFields {f : ContDiffBump (0 : ℝ)} {m k : ℕ} (hk : 1 ≤ k)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : x ∈ framedFieldSpace f m (k + 1)) {g : ℂ → ℝ}
    (hg : g ∈ realSobolevFunctions ℂ (k + 2) 2) (hgc : ContDiff ℝ 1 g) :
    gaugeDirection x g ∈ sobolevFields (k + 1) := by
  have hcast : ((k + 1 : ℕ) : ℝ) = k + 1 := Nat.cast_succ k
  have hd (v : ℂ) : (fun z ↦ fderiv ℝ g z v) ∈ realSobolevFunctions ℂ (k + 1) 2 :=
    fderiv_apply_mem_realSobolevFunctions (by norm_num) (by norm_num) (by positivity) hgc
      (by convert hg using 2; ring) v
  have hx' : x ∈ framedFieldSpace f m ((k + 1 : ℕ) : ℝ) := by rwa [hcast]
  have hg' : g ∈ realSobolevFunctions ℂ ((k + 1 : ℕ) : ℝ) 2 :=
    realSobolevFunctions_mono (by norm_num) (by norm_num) (by rw [hcast]; linarith) hg
  have hp (a : Fin 4) : (fun z ↦ x z a * g z) ∈ realSobolevFunctions ℂ (k + 1) 2 :=
    hcast ▸ mul_mem_realSobolevFunctions_of_mem_framedFieldSpace (by omega) hx' a hg'
  refine mem_sobolevFields.2 fun i ↦ ?_
  fin_cases i
  · convert neg_mem (hd 1) using 1
    ext z
    simp
  · convert neg_mem (hd I) using 1
    ext z
    simp
  · convert neg_mem (hp 3) using 1
    ext z
    simp [mul_comm]
  · convert hp 2 using 1
    ext z
    simp [mul_comm]

/-! ### The equation map between Sobolev spaces -/

noncomputable section Smooth

open BesselPotentialSpace ContinuousLinearMap MeasureTheory
open scoped BesselPotentialSpace

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ}

/-- For $`k \ge 1`, $`H^{k+1}(\mathbb{C})` is an algebra: the Sobolev order exceeds half the real
dimension of $`\mathbb{C}`. This is the hypothesis of {name}`BesselPotentialSpace.mulCLM` at order
$`k + 1`. -/
private theorem finrank_lt_two_mul_natCast_add_one (hk : 1 ≤ k) :
    (Module.finrank ℝ ℂ : ℝ) < 2 * ((k : ℝ) + 1) :=
  finrank_real_complex_lt_two_mul (by linarith [show (1 : ℝ) ≤ k from mod_cast hk])

variable (f m k) in
/-- Multiplication by the coordinate {lean}`a` of the reference field $`x_m`, as a bounded operator
on $`H^k(\mathbb{C})`. The coordinates of $`x_m` are smooth with bounded derivatives, so they
multiply every integer-order Sobolev space into itself. -/
def referenceMulCLM (a : Fin 4) : H^{(k : ℝ)}(ℂ) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
  BesselPotentialSpace.smulLeftCLMOfNormIteratedFDerivLe (by norm_num) (by norm_num)
    fun n _ ↦ exists_norm_iteratedFDeriv_ofReal_referenceField_apply_le f m a n

/-- {lean}`referenceMulCLM f m k a` multiplies the underlying tempered distribution by the
coordinate {lean}`a` of the reference field. -/
@[simp]
theorem toDistr_referenceMulCLM (a : Fin 4) (u : H^{(k : ℝ)}(ℂ)) :
    (referenceMulCLM f m k a u).toDistr =
      TemperedDistribution.smulLeftCLM ℂ (fun z ↦ (referenceField f m z a : ℂ)) u.toDistr :=
  toDistr_smulLeftCLMOfNormIteratedFDerivLe _ _ _ u

/-- The $`L^2` function of $`x_m,a u` is the pointwise product. -/
theorem coeFn_inclusionLp_referenceMulCLM_ae_eq (a : Fin 4) (u : H^{(k : ℝ)}(ℂ)) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (referenceMulCLM f m k a u)) =ᵐ[volume]
      fun z ↦ (referenceField f m z a : ℂ) * inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) u z := by
  simpa only [referenceMulCLM, smul_eq_mul] using
    coeFn_inclusionLp_smulLeftCLMOfNormIteratedFDerivLe_ae_eq _ _ _
      (hasTemperateGrowth_ofReal_referenceField_apply f m a) u

variable (f m) in
/-- Multiplication by the coordinate {lean}`a` of $`x_m + y`, for complexified coordinates
$`y \in H^{k+1}(\mathbb{C})^4` of a variation, as a bounded operator on $`H^{k+1}(\mathbb{C})`. It
keeps the order: the reference coordinate is smooth with bounded derivatives, and
$`H^{k+1}(\mathbb{C})` is an algebra for $`k \ge 1`. Followed by the inclusion into
$`H^k(\mathbb{C})` it is {forward}`fieldMulCLM`. -/
def fieldMulOrderPreservingCLM (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) (a : Fin 4) :
    H^{(k : ℝ) + 1}(ℂ) →L[ℂ] H^{(k : ℝ) + 1}(ℂ) :=
  (inclusion (Nat.cast_succ k).ge).comp
      ((referenceMulCLM f m (k + 1) a).comp (inclusion (Nat.cast_succ k).le)) +
    mulCLM (finrank_lt_two_mul_natCast_add_one hk) (y a)

/-- {name}`fieldMulOrderPreservingCLM` is the sum of the multiplications by the reference coordinate
and by $`y_a`; {lean}`hs` is any proof that $`H^{k+1}(\mathbb{C})` is an algebra. -/
theorem fieldMulOrderPreservingCLM_apply (hk : 1 ≤ k)
    (hs : (Module.finrank ℝ ℂ : ℝ) < 2 * ((k : ℝ) + 1))
    (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) (a : Fin 4) (v : H^{(k : ℝ) + 1}(ℂ)) :
    fieldMulOrderPreservingCLM f m hk y a v =
      inclusion (Nat.cast_succ k).ge (referenceMulCLM f m (k + 1) a
        (inclusion (Nat.cast_succ k).le v)) + mulCLM hs (y a) v :=
  (rfl)

variable (f m) in
/-- Multiplication by the coordinate {lean}`a` of $`x_m + y`, for complexified coordinates
$`y \in H^{k+1}(\mathbb{C})^4` of a variation, as a bounded operator
$`H^{k+1}(\mathbb{C}) \to H^k(\mathbb{C})`: the order-preserving multiplication
{name}`fieldMulOrderPreservingCLM` followed by the inclusion
$`H^{k+1}(\mathbb{C}) \subseteq H^k(\mathbb{C})`. -/
def fieldMulCLM (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) (a : Fin 4) :
    H^{(k : ℝ) + 1}(ℂ) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
  (inclusion (lt_add_one _).le).comp (fieldMulOrderPreservingCLM f m hk y a)

/-- {name}`fieldMulCLM` is the sum of the multiplications by the reference coordinate and by $`y_a`;
{lean}`hs` is any proof that $`H^{k+1}(\mathbb{C})` is an algebra. -/
theorem fieldMulCLM_apply (hk : 1 ≤ k) (hs : (Module.finrank ℝ ℂ : ℝ) < 2 * ((k : ℝ) + 1))
    (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) (a : Fin 4) (v : H^{(k : ℝ) + 1}(ℂ)) :
    fieldMulCLM f m hk y a v = referenceMulCLM f m k a (inclusion (lt_add_one _).le v) +
      inclusion (lt_add_one _).le (mulCLM hs (y a) v) := by
  refine BesselPotentialSpace.ext ?_
  simp [fieldMulCLM, fieldMulOrderPreservingCLM_apply hk hs]

variable (f m) in
/-- *The linearized vortex equation between Sobolev spaces.* For $`k \ge 1` and complexified
coordinates $`y \in H^{k+1}(\mathbb{C})^4`, the complexified linearized equation $`d_1`
({name}`TauCeti.Vortex.linearizedEquation`) at $`x_m + y`, as a bounded operator
$`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`. When {lean}`y` holds the coordinates of a real
variation, it computes the linearized equation at the field $`x_m + y` of $`A_m^{k+1}`
({forward}`coeFn_inclusionLp_sobolevLinearizedEquation_ae_eq`). Its rows are those of
{name}`linearizedEquation`, with the classical derivatives replaced by {name}`lineDerivCLM` and the
coefficients of $`x_m + y` by {name}`fieldMulCLM`. -/
def sobolevLinearizedEquation (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] (Fin 3 → H^{(k : ℝ)}(ℂ)) :=
  let D (v : ℂ) (b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v).comp (proj b)
  let X (a b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (fieldMulCLM f m hk y a).comp (proj b)
  pi ![D I 0 - D 1 1 + X 2 2 + X 3 3,
    D 1 2 - D I 3 - X 0 3 - X 3 0 - X 1 2 - X 2 1,
    D 1 3 + D I 2 + X 0 2 + X 2 0 - X 1 3 - X 3 1]

section apply

variable (hk : 1 ≤ k) (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ))

/-- The first row of {name}`sobolevLinearizedEquation`, the linearized curvature equation. -/
theorem sobolevLinearizedEquation_apply_zero :
    sobolevLinearizedEquation f m hk y h 0 =
      lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (h 0) -
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (h 1) +
        fieldMulCLM f m hk y 2 (h 2) + fieldMulCLM f m hk y 3 (h 3) :=
  (rfl)

/-- The second row of {name}`sobolevLinearizedEquation`, the real part of the linearized
$`\bar\partial_a \alpha`.
-/
theorem sobolevLinearizedEquation_apply_one :
    sobolevLinearizedEquation f m hk y h 1 =
      lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (h 2) -
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (h 3) -
        fieldMulCLM f m hk y 0 (h 3) - fieldMulCLM f m hk y 3 (h 0) -
        fieldMulCLM f m hk y 1 (h 2) - fieldMulCLM f m hk y 2 (h 1) :=
  (rfl)

/-- The third row of {name}`sobolevLinearizedEquation`, the imaginary part of the linearized
$`\bar\partial_a \alpha`. -/
theorem sobolevLinearizedEquation_apply_two :
    sobolevLinearizedEquation f m hk y h 2 =
      lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (h 3) +
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (h 2) +
        fieldMulCLM f m hk y 0 (h 2) + fieldMulCLM f m hk y 2 (h 0) -
        fieldMulCLM f m hk y 1 (h 3) - fieldMulCLM f m hk y 3 (h 1) :=
  (rfl)

end apply

/-- *The quadratic remainder between Sobolev spaces.* The quadratic term of the vortex equation
({name}`TauCeti.Vortex.quadraticTerm`) on complexified coordinates $`y \in H^{k+1}(\mathbb{C})^4`,
$`k \ge 1`, with values in $`H^k(\mathbb{C})^3`. -/
def sobolevQuadraticTerm (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    Fin 3 → H^{(k : ℝ)}(ℂ) :=
  let μ := mulCLM (finrank_lt_two_mul_natCast_add_one hk)
  ![inclusion (lt_add_one _).le ((1 / 2 : ℂ) • (μ (y 2) (y 2) + μ (y 3) (y 3))),
    inclusion (lt_add_one _).le (-μ (y 0) (y 3) - μ (y 1) (y 2)),
    inclusion (lt_add_one _).le (μ (y 0) (y 2) - μ (y 1) (y 3))]

section apply

variable (hk : 1 ≤ k) (hs : (Module.finrank ℝ ℂ : ℝ) < 2 * ((k : ℝ) + 1))
  (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ))

/-- The first row of {name}`sobolevQuadraticTerm`; {lean}`hs` is any proof that
$`H^{k+1}(\mathbb{C})` is an algebra. -/
theorem sobolevQuadraticTerm_apply_zero :
    sobolevQuadraticTerm hk y 0 =
      inclusion (lt_add_one _).le ((1 / 2 : ℂ) • (mulCLM hs (y 2) (y 2) + mulCLM hs (y 3) (y 3))) :=
  (rfl)

/-- The second row of {name}`sobolevQuadraticTerm`. -/
theorem sobolevQuadraticTerm_apply_one :
    sobolevQuadraticTerm hk y 1 =
      inclusion (lt_add_one _).le (-mulCLM hs (y 0) (y 3) - mulCLM hs (y 1) (y 2)) :=
  (rfl)

/-- The third row of {name}`sobolevQuadraticTerm`. -/
theorem sobolevQuadraticTerm_apply_two :
    sobolevQuadraticTerm hk y 2 =
      inclusion (lt_add_one _).le (mulCLM hs (y 0) (y 2) - mulCLM hs (y 1) (y 3)) :=
  (rfl)

end apply

variable (f m k) in
/-- The equation defect of the reference field $`x_m`, as an element of $`H^k(\mathbb{C})^3`. The
reference field is an exact vortex outside a disc, so its defect is smooth with compact support. -/
def sobolevReferenceDefect (i : Fin 3) : H^{(k : ℝ)}(ℂ) :=
  SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
    ((hasCompactSupport_ofReal_equation_referenceField_apply f m i).toSchwartzMap
      (contDiff_ofReal_equation_referenceField_apply f m i))

variable (f m) in
/-- *The vortex equation between Sobolev spaces.* For $`k \ge 1`, the vortex equation
({name}`TauCeti.Vortex.equation`) in the affine chart $`y \mapsto x_m + y` of $`A_m^{k+1}` centred
at the reference field, on complexified coordinates: a map
$`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`. It is the exact expansion
$`\operatorname{equation}(x_m + y) = \operatorname{equation}(x_m) + d_1(y) + \operatorname{quadraticTerm}(y)`
about the reference field ({name}`TauCeti.Vortex.equation_add_smul`), so it is a polynomial of
degree two. -/
def sobolevEquation (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) : Fin 3 → H^{(k : ℝ)}(ℂ) :=
  sobolevReferenceDefect f m k + sobolevLinearizedEquation f m hk 0 y + sobolevQuadraticTerm hk y

/-- {name}`sobolevEquation` is the exact expansion about the reference field. -/
theorem sobolevEquation_def (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevEquation f m hk y =
      sobolevReferenceDefect f m k + sobolevLinearizedEquation f m hk 0 y +
        sobolevQuadraticTerm hk y :=
  (rfl)

/-! #### Smoothness and the derivative -/

/-- *The polarization of the quadratic term.* As a quadratic form, the quadratic term expands as
$`Q(y + v) = Q(y) + (d_1(y) - d_1(0)) v + Q(v)`, where $`d_1(y)` is the linearized equation at
$`x_m + y`: the variation of the linearization is the polarization $`Q(y + v) - Q(y) - Q(v)`, twice
the polar form of $`Q`. -/
theorem sobolevQuadraticTerm_add (hk : 1 ≤ k) (y v : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevQuadraticTerm hk (y + v) = sobolevQuadraticTerm hk y +
      (sobolevLinearizedEquation f m hk y v - sobolevLinearizedEquation f m hk 0 v) +
        sobolevQuadraticTerm hk v := by
  have hs := finrank_lt_two_mul_natCast_add_one hk
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.sub_apply, sobolevQuadraticTerm_apply_zero hk hs,
      sobolevLinearizedEquation_apply_zero, fieldMulCLM_apply hk hs, map_add, add_apply,
      Pi.zero_apply, map_zero, zero_apply, map_smul, mulCLM_comm hs (v 2) (y 2),
      mulCLM_comm hs (v 3) (y 3)]
    module
  · simp only [Fin.mk_one, Pi.add_apply, Pi.sub_apply, sobolevQuadraticTerm_apply_one hk hs,
      sobolevLinearizedEquation_apply_one, fieldMulCLM_apply hk hs, map_add, add_apply,
      Pi.zero_apply, map_zero, zero_apply, map_sub, map_neg, mulCLM_comm hs (v 0) (y 3),
      mulCLM_comm hs (v 1) (y 2)]
    abel
  · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.sub_apply, sobolevQuadraticTerm_apply_two hk hs,
      sobolevLinearizedEquation_apply_two, fieldMulCLM_apply hk hs, map_add, add_apply,
      Pi.zero_apply, map_zero, zero_apply, map_sub, mulCLM_comm hs (v 0) (y 2),
      mulCLM_comm hs (v 1) (y 3)]
    abel

/-- The quadratic term $`Q` has derivative $`d_1(y) - d_1(0)` at {lean}`y`, the difference of the
linearizations at $`x_m + y` and at $`x_m`; it is the polarization
$`h \mapsto Q(y + h) - Q(y) - Q(h)` ({name}`TauCeti.Vortex.sobolevQuadraticTerm_add`). -/
theorem hasFDerivAt_sobolevQuadraticTerm (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    HasFDerivAt (sobolevQuadraticTerm hk)
      (sobolevLinearizedEquation f m hk y - sobolevLinearizedEquation f m hk 0) y := by
  set μ := mulCLM (finrank_lt_two_mul_natCast_add_one hk)
  set ι : H^{(k : ℝ) + 1}(ℂ) →L[ℂ] H^{(k : ℝ)}(ℂ) := inclusion (lt_add_one _).le
  -- The derivative of `y ↦ y_a y_b` at `y` is `h ↦ y_a h_b + h_a y_b`.
  have hP (a b : Fin 4) : HasFDerivAt (fun y : Fin 4 → H^{(k : ℝ) + 1}(ℂ) ↦ μ (y a) (y b))
      (μ.precompR _ (y a) (proj b) + μ.precompL _ (proj a) (y b)) y :=
    μ.hasFDerivAt_of_bilinear (hasFDerivAt_apply a y) (hasFDerivAt_apply b y)
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · refine (ι.hasFDerivAt.comp y (((hP 2 2).add (hP 3 3)).const_smul (1 / 2 : ℂ))).congr_fderiv ?_
    ext1 h
    simp [sobolevLinearizedEquation_apply_zero, fieldMulCLM_apply hk
      (finrank_lt_two_mul_natCast_add_one hk), ι, μ, mulCLM_comm _ (h 2), mulCLM_comm _ (h 3)]
    module
  · refine (ι.hasFDerivAt.comp y ((hP 0 3).neg.sub (hP 1 2))).congr_fderiv ?_
    ext1 h
    simp [sobolevLinearizedEquation_apply_one, fieldMulCLM_apply hk
      (finrank_lt_two_mul_natCast_add_one hk), ι, μ, mulCLM_comm _ (h 0), mulCLM_comm _ (h 1)]
    abel
  · refine (ι.hasFDerivAt.comp y ((hP 0 2).sub (hP 1 3))).congr_fderiv ?_
    ext1 h
    simp [sobolevLinearizedEquation_apply_two, fieldMulCLM_apply hk
      (finrank_lt_two_mul_natCast_add_one hk), ι, μ, mulCLM_comm _ (h 0), mulCLM_comm _ (h 1)]
    abel

/-- *The derivative of the vortex equation map.* The derivative of {name}`sobolevEquation` at
{lean}`y` is the complexified linearized equation at $`x_m + y`. -/
theorem hasFDerivAt_sobolevEquation (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    HasFDerivAt (sobolevEquation f m hk) (sobolevLinearizedEquation f m hk y) y := by
  have h := ((hasFDerivAt_const (sobolevReferenceDefect f m k) y).add
    (sobolevLinearizedEquation f m hk 0).hasFDerivAt).add
      (hasFDerivAt_sobolevQuadraticTerm (f := f) (m := m) hk y)
  exact h.congr_fderiv (by abel)

/-- The derivative of {name}`sobolevEquation` at {lean}`y` is the linearized equation at $`x_m + y`.
-/
theorem fderiv_sobolevEquation (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    fderiv ℂ (sobolevEquation f m hk) y = sobolevLinearizedEquation f m hk y :=
  (hasFDerivAt_sobolevEquation hk y).fderiv

/-- *The quadratic term is smooth.* As a quadratic polynomial in the coordinates, built from the
bounded bilinear multiplication of $`H^{k+1}(\mathbb{C})`, {name}`sobolevQuadraticTerm` is analytic.
-/
theorem contDiff_sobolevQuadraticTerm (hk : 1 ≤ k) : ContDiff ℂ ω (sobolevQuadraticTerm hk) := by
  set μ := mulCLM (finrank_lt_two_mul_natCast_add_one hk)
  have hP (a b : Fin 4) :
      ContDiff ℂ ω fun y : Fin 4 → H^{(k : ℝ) + 1}(ℂ) ↦ μ (y a) (y b) :=
    ((μ.comp (proj (R := ℂ) (φ := fun _ : Fin 4 ↦ H^{(k : ℝ) + 1}(ℂ)) a)).contDiff).clm_apply
      (contDiff_apply ℂ (fun _ : Fin 4 ↦ H^{(k : ℝ) + 1}(ℂ)) b)
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact (inclusion _).contDiff.comp (((hP 2 2).add (hP 3 3)).const_smul _)
  · exact (inclusion _).contDiff.comp ((hP 0 3).neg.sub (hP 1 2))
  · exact (inclusion _).contDiff.comp ((hP 0 2).sub (hP 1 3))

/-- *The vortex equation map is smooth.* As a polynomial map of degree two between the Hilbert
spaces $`H^{k+1}(\mathbb{C})^4` and $`H^k(\mathbb{C})^3`, {name}`sobolevEquation` is analytic. -/
theorem contDiff_sobolevEquation (hk : 1 ≤ k) : ContDiff ℂ ω (sobolevEquation f m hk) :=
  (contDiff_const.add (sobolevLinearizedEquation f m hk 0).contDiff).add
    (contDiff_sobolevQuadraticTerm hk)

/-- *The linearized equation depends analytically on the field.* As a map from the coordinates
$`y \in H^{k+1}(\mathbb{C})^4` of $`x_m + y` to the bounded operators
$`H^{k+1}(\mathbb{C})^4 \to H^k(\mathbb{C})^3`, {name}`sobolevLinearizedEquation` is analytic: it is
the derivative of {name}`sobolevEquation`. -/
theorem contDiff_sobolevLinearizedEquation (hk : 1 ≤ k) :
    ContDiff ℂ ω (sobolevLinearizedEquation f m hk) := by
  rw [← funext (fderiv_sobolevEquation (f := f) (m := m) hk)]
  exact (contDiff_sobolevEquation hk).fderiv_right (by simp)

/-- Multiplication by the coordinate {lean}`a` of $`x_m + y`, as an operator on
$`H^{k+1}(\mathbb{C})`, depends analytically on the coordinates $`y`: it is affine in them. -/
theorem contDiff_fieldMulOrderPreservingCLM (hk : 1 ≤ k) (a : Fin 4) :
    ContDiff ℂ ω fun y : Fin 4 → H^{(k : ℝ) + 1}(ℂ) ↦ fieldMulOrderPreservingCLM f m hk y a :=
  contDiff_const.add ((mulCLM (finrank_lt_two_mul_natCast_add_one hk)).comp
    (proj (R := ℂ) (φ := fun _ : Fin 4 ↦ H^{(k : ℝ) + 1}(ℂ)) a)).contDiff

/-- Multiplication by the coordinate {lean}`a` of $`x_m + y`, as an operator
$`H^{k+1}(\mathbb{C}) \to H^k(\mathbb{C})`, depends analytically on the coordinates $`y`: it is
affine in them. -/
theorem contDiff_fieldMulCLM (hk : 1 ≤ k) (a : Fin 4) :
    ContDiff ℂ ω fun y : Fin 4 → H^{(k : ℝ) + 1}(ℂ) ↦ fieldMulCLM f m hk y a :=
  contDiff_const.clm_comp (contDiff_fieldMulOrderPreservingCLM hk a)

/-! #### Comparison with the pointwise equation

For $`s \ge 0` an element $`u` of $`H^s(\mathbb{C})` is an $`L^2` function ({name}`inclusionLp`). A
real field $`y : \mathbb{C} \to \mathbb{R}^4` lies in {forward_lean}`sobolevFields s` exactly when
its coordinates are, almost everywhere, the $`L^2` functions of some
$`u : \operatorname{Fin} 4 \to H^s(\mathbb{C})`; this $`u` is unique. The theorems below compute the
Sobolev maps on such $`u` through the pointwise expressions of the vortex equations. -/

/-- The coordinates of the zero element of $`H^s(\mathbb{C})^4` are almost everywhere those of the
zero field. -/
theorem coeFn_inclusionLp_zero_field_ae_eq {s : ℝ} (hs : 0 ≤ s) (a : Fin 4) :
    ⇑(inclusionLp hs ((0 : Fin 4 → H^{s}(ℂ)) a)) =ᵐ[volume]
      fun z ↦ (((0 : ℂ → EuclideanSpace ℝ (Fin 4)) z a : ℝ) : ℂ) := by
  rw [Pi.zero_apply, map_zero]
  exact (Lp.coeFn_zero _ _ _).trans (.of_forall fun _ ↦ by simp)

/-- An element {lean}`v` of $`H^k(\mathbb{C})^3` whose coordinates are almost everywhere those of a
continuous real field {lean}`e` vanishes exactly when {lean}`e` does: the coordinatewise form of
{name}`BesselPotentialSpace.eq_zero_iff_of_inclusionLp_ae_eq`. -/
theorem eq_zero_iff_of_coeFn_inclusionLp_ae_eq {v : Fin 3 → H^{(k : ℝ)}(ℂ)}
    {e : ℂ → EuclideanSpace ℝ (Fin 3)} (he : Continuous e)
    (hv : ∀ i, ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (v i)) =ᵐ[volume]
      fun z ↦ (e z i : ℂ)) :
    v = 0 ↔ e = 0 := by
  have hc (i : Fin 3) : Continuous fun z ↦ (e z i : ℂ) :=
    continuous_ofReal.comp
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp he)
  simp only [funext_iff, Pi.zero_apply,
    fun i ↦ eq_zero_iff_of_inclusionLp_ae_eq k.cast_nonneg (hc i) (hv i)]
  exact ⟨fun h z ↦ by ext i; simpa using h i z, fun h i z ↦ by simp [h z]⟩

/-- The equation defect of the reference field is, as an $`L^2` function, the pointwise defect
$`\operatorname{equation}(x_m)`. -/
theorem coeFn_inclusionLp_sobolevReferenceDefect_ae_eq (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevReferenceDefect f m k i)) =ᵐ[volume]
      fun z ↦ (equation (referenceField f m) z i : ℂ) := by
  rw [sobolevReferenceDefect, inclusionLp_toBesselPotentialSpaceCLM]
  exact SchwartzMap.coeFn_toLp _ two_ne_zero volume

/-- If the coordinates of {lean}`u` are almost everywhere those of the real field {lean}`y`, then
{lean}`fieldMulOrderPreservingCLM f m hk u a v` is almost everywhere the product of $`(x_m + y)_a`
with the $`L^2` function of {lean}`v`. -/
theorem coeFn_inclusionLp_fieldMulOrderPreservingCLM_ae_eq_mul (hk : 1 ≤ k)
    {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) (a : Fin 4)
    (v : H^{(k : ℝ) + 1}(ℂ)) :
    ⇑(inclusionLp (by positivity) (fieldMulOrderPreservingCLM f m hk u a v)) =ᵐ[volume]
      fun z ↦ ((referenceField f m + y) z a : ℂ) * inclusionLp (by positivity) v z := by
  have hs := finrank_lt_two_mul_natCast_add_one hk
  have h₀ : (0 : ℝ) ≤ k + 1 := by positivity
  have hr := coeFn_inclusionLp_referenceMulCLM_ae_eq (f := f) (m := m) (k := k + 1) a
    (inclusion (Nat.cast_succ k).le v)
  rw [inclusionLp_inclusion] at hr
  rw [fieldMulOrderPreservingCLM_apply hk hs, map_add, inclusionLp_inclusion]
  filter_upwards [Lp.coeFn_add (inclusionLp _ (referenceMulCLM f m (k + 1) a
    (inclusion (Nat.cast_succ k).le v))) (inclusionLp h₀ (mulCLM hs (u a) v)), hr,
    coeFn_toLp_inclusion_mulCLM hs h₀ (u a) v, hu a] with z h₁ h₂ h₃ h₄
  simp only [toLp_inclusion] at h₃
  rw [h₁, Pi.add_apply, h₂, h₃, h₄]
  simp only [PiLp.add_apply, Pi.add_apply, Complex.ofReal_add]
  ring

/-- If the coordinates of {lean}`u` are almost everywhere those of the real field {lean}`y`, and
{lean}`v` is almost everywhere the real function {lean}`g`, then
{lean}`fieldMulOrderPreservingCLM f m hk u a v` is almost everywhere the product $`(x_m + y)_a g`.
-/
theorem coeFn_inclusionLp_fieldMulOrderPreservingCLM_ae_eq (hk : 1 ≤ k)
    {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) (a : Fin 4)
    {v : H^{(k : ℝ) + 1}(ℂ)} {g : ℂ → ℝ}
    (hv : ⇑(inclusionLp (by positivity) v) =ᵐ[volume] fun z ↦ (g z : ℂ)) :
    ⇑(inclusionLp (by positivity) (fieldMulOrderPreservingCLM f m hk u a v)) =ᵐ[volume]
      fun z ↦ ((referenceField f m + y) z a * g z : ℝ) := by
  filter_upwards [coeFn_inclusionLp_fieldMulOrderPreservingCLM_ae_eq_mul hk hu a v, hv]
    with z h₁ h₂
  rw [h₁, h₂, Complex.ofReal_mul]

/-- If the coordinates of {lean}`u` are almost everywhere those of the real field {lean}`y`, then
{lean}`fieldMulCLM f m hk u a v` is almost everywhere the product of $`(x_m + y)_a` with the $`L^2`
function of {lean}`v`. -/
theorem coeFn_inclusionLp_fieldMulCLM_ae_eq_mul (hk : 1 ≤ k) {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) (a : Fin 4)
    (v : H^{(k : ℝ) + 1}(ℂ)) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (fieldMulCLM f m hk u a v)) =ᵐ[volume]
      fun z ↦ ((referenceField f m + y) z a : ℂ) * inclusionLp (by positivity) v z := by
  rw [fieldMulCLM, comp_apply, inclusionLp_inclusion]
  exact coeFn_inclusionLp_fieldMulOrderPreservingCLM_ae_eq_mul hk hu a v

/-- If the coordinates of {lean}`u` are almost everywhere those of the real field {lean}`y`, and
{lean}`v` is almost everywhere the real function {lean}`g`, then {lean}`fieldMulCLM f m hk u a v` is
almost everywhere the product $`(x_m + y)_a g`. -/
theorem coeFn_inclusionLp_fieldMulCLM_ae_eq (hk : 1 ≤ k) {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) (a : Fin 4)
    {v : H^{(k : ℝ) + 1}(ℂ)} {g : ℂ → ℝ}
    (hv : ⇑(inclusionLp (by positivity) v) =ᵐ[volume] fun z ↦ (g z : ℂ)) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (fieldMulCLM f m hk u a v)) =ᵐ[volume]
      fun z ↦ ((referenceField f m + y) z a * g z : ℝ) := by
  rw [fieldMulCLM, comp_apply, inclusionLp_inclusion]
  exact coeFn_inclusionLp_fieldMulOrderPreservingCLM_ae_eq hk hu a hv

/-- *Multiplication by a real coordinate of the field is self-adjoint.* If the coordinates of
{lean}`u` are almost everywhere those of the real field {lean}`y`, then multiplication by the
coordinate {lean}`a` of $`x_m + y` is symmetric for the $`L^2` inner product:
$`\langle v, (x_m + y)_a w \rangle_{L^2} = \langle (x_m + y)_a v, w \rangle_{L^2}` for
$`v, w \in H^{k+1}(\mathbb{C})`. -/
theorem inner_inclusionLp_fieldMulCLM_right_eq_left (hk : 1 ≤ k)
    {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ)) (a : Fin 4)
    (v w : H^{(k : ℝ) + 1}(ℂ)) :
    inner ℂ (inclusionLp (by positivity) v)
        (inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (fieldMulCLM f m hk u a w)) =
      inner ℂ (inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (fieldMulCLM f m hk u a v))
        (inclusionLp (by positivity) w) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_inclusionLp_fieldMulCLM_ae_eq_mul (f := f) (m := m) hk hu a v,
    coeFn_inclusionLp_fieldMulCLM_ae_eq_mul (f := f) (m := m) hk hu a w] with z hv hw
  rw [hv, hw]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- *The Sobolev linearized equation computes the pointwise one.* If the coordinates of {lean}`u`
and {lean}`w` are almost everywhere those of the real fields {lean}`y` and {lean}`h`, with {lean}`h`
of class $`C^1`, then {lean}`sobolevLinearizedEquation f m hk u w` is almost everywhere the
linearized equation $`\operatorname{linearizedEquation}(x_m + y, h)`. -/
theorem coeFn_inclusionLp_sobolevLinearizedEquation_ae_eq (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y h : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (h z a : ℂ))
    (hh : ContDiff ℝ 1 h) (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevLinearizedEquation f m hk u w i))
      =ᵐ[volume] fun z ↦ (linearizedEquation (referenceField f m + y) h z i : ℂ) := by
  have hd (b : Fin 4) (v : ℂ) := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top k.cast_nonneg (contDiff_euclidean.1 hh b) (hw b) v
  have hX (a b : Fin 4) := coeFn_inclusionLp_fieldMulCLM_ae_eq (f := f) (m := m) hk hu a (hw b)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sobolevLinearizedEquation_apply_zero, map_add, map_sub]
    filter_upwards [Lp.coeFn_add_ae_eq_of_ae_eq (Lp.coeFn_add_ae_eq_of_ae_eq
      (Lp.coeFn_sub_ae_eq_of_ae_eq (hd 0 I) (hd 1 1)) (hX 2 2)) (hX 3 3)] with z hz
    rw [hz]
    simp only [Pi.add_apply, Pi.sub_apply, Fin.isValue, linearizedEquation_apply_zero,
      Complex.ofReal_add, Complex.ofReal_sub]
  · simp only [Fin.mk_one, Fin.isValue, sobolevLinearizedEquation_apply_one, map_sub]
    filter_upwards [Lp.coeFn_sub_ae_eq_of_ae_eq (Lp.coeFn_sub_ae_eq_of_ae_eq
      (Lp.coeFn_sub_ae_eq_of_ae_eq (Lp.coeFn_sub_ae_eq_of_ae_eq
        (Lp.coeFn_sub_ae_eq_of_ae_eq (hd 2 1) (hd 3 I)) (hX 0 3)) (hX 3 0)) (hX 1 2)) (hX 2 1)]
      with z hz
    rw [hz]
    simp only [Pi.sub_apply, Fin.isValue, linearizedEquation_apply_one,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sobolevLinearizedEquation_apply_two, map_add,
      map_sub]
    filter_upwards [Lp.coeFn_sub_ae_eq_of_ae_eq (Lp.coeFn_sub_ae_eq_of_ae_eq
      (Lp.coeFn_add_ae_eq_of_ae_eq (Lp.coeFn_add_ae_eq_of_ae_eq
        (Lp.coeFn_add_ae_eq_of_ae_eq (hd 3 1) (hd 2 I)) (hX 0 2)) (hX 2 0)) (hX 1 3)) (hX 3 1)]
      with z hz
    rw [hz]
    simp only [Pi.add_apply, Pi.sub_apply, Fin.isValue, linearizedEquation_apply_two,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    ring

/-- *The Sobolev quadratic term computes the pointwise one.* If the coordinates of {lean}`u` are
almost everywhere those of the real field {lean}`y`, then {lean}`sobolevQuadraticTerm hk u` is
almost everywhere {lean}`quadraticTerm y`. -/
theorem coeFn_inclusionLp_sobolevQuadraticTerm_ae_eq (hk : 1 ≤ k)
    {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevQuadraticTerm hk u i)) =ᵐ[volume]
      fun z ↦ (quadraticTerm y z i : ℂ) := by
  have hs := finrank_lt_two_mul_natCast_add_one hk
  have h₀ : (0 : ℝ) ≤ k + 1 := by positivity
  have hP (a b : Fin 4) : ⇑(inclusionLp h₀ (mulCLM hs (u a) (u b))) =ᵐ[volume]
      fun z ↦ (y z a : ℂ) * y z b := by
    filter_upwards [coeFn_toLp_inclusion_mulCLM hs h₀ (u a) (u b), hu a, hu b]
      with z h₁ h₂ h₃
    simp only [toLp_inclusion] at h₁
    rw [h₁, h₂, h₃]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sobolevQuadraticTerm_apply_zero hk hs,
      inclusionLp_inclusion, map_smul, map_add]
    filter_upwards [Lp.coeFn_smul_ae_eq_of_ae_eq (1 / 2 : ℂ)
      (Lp.coeFn_add_ae_eq_of_ae_eq (hP 2 2) (hP 3 3))] with z hz
    rw [hz]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, quadraticTerm_apply_zero]
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.isValue, sobolevQuadraticTerm_apply_one hk hs,
      inclusionLp_inclusion, map_sub, map_neg]
    filter_upwards [Lp.coeFn_sub_ae_eq_of_ae_eq (Lp.coeFn_neg_ae_eq_of_ae_eq (hP 0 3)) (hP 1 2)]
      with z hz
    rw [hz]
    simp only [Pi.sub_apply, Pi.neg_apply, quadraticTerm_apply_one]
    push_cast
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sobolevQuadraticTerm_apply_two hk hs,
      inclusionLp_inclusion, map_sub]
    filter_upwards [Lp.coeFn_sub_ae_eq_of_ae_eq (hP 0 2) (hP 1 3)] with z hz
    rw [hz]
    simp only [Pi.sub_apply, quadraticTerm_apply_two]
    push_cast
    ring

/-- *The Sobolev equation map computes the vortex equation.* For $`k \ge 1`, if the coordinates of
{lean}`(u : Fin 4 → H^{(k : ℝ) + 1}(ℂ))` are almost everywhere those of a real $`C^1` field
{lean}`y`, then {lean}`sobolevEquation f m hk u` is almost everywhere the vortex defect
$`\operatorname{equation}(x_m + y)` of the field $`x_m + y \in A_m^{k+1}`. -/
theorem coeFn_inclusionLp_sobolevEquation_ae_eq (hk : 1 ≤ k) {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hy : ContDiff ℝ 1 y) (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevEquation f m hk u i)) =ᵐ[volume]
      fun z ↦ (equation (referenceField f m + y) z i : ℂ) := by
  rw [sobolevEquation_def, Pi.add_apply, Pi.add_apply, map_add, map_add]
  filter_upwards [Lp.coeFn_add_ae_eq_of_ae_eq (Lp.coeFn_add_ae_eq_of_ae_eq
    (coeFn_inclusionLp_sobolevReferenceDefect_ae_eq i)
    (coeFn_inclusionLp_sobolevLinearizedEquation_ae_eq hk
      (coeFn_inclusionLp_zero_field_ae_eq (by positivity)) hu hy i))
    (coeFn_inclusionLp_sobolevQuadraticTerm_ae_eq hk hu i)] with z hz
  rw [hz]
  -- Expand the equation exactly about the reference field.
  have hexp := equation_add_smul (z := z) (t := 1)
    (fun j ↦ (contDiff_euclidean.1 (contDiff_referenceField f m) j).differentiable (by simp) z)
    (fun j ↦ (contDiff_euclidean.1 hy j).differentiable one_ne_zero z)
  simp only [one_smul, one_pow] at hexp
  simp [hexp]

/-- *Vortices are the zeros of the Sobolev equation map.* Let $`k \ge 1` and let {lean}`x` be a
$`C^1` field whose difference with the reference field has coordinates almost everywhere those of
{lean}`(u : Fin 4 → H^{(k : ℝ) + 1}(ℂ))`, so that $`x \in A_m^{k+1}`. Then {lean}`x` solves the
vortex equation exactly when {lean}`sobolevEquation f m hk u = 0`. -/
theorem sobolevEquation_eq_zero_iff (hk : 1 ≤ k) {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
      fun z ↦ ((x - referenceField f m) z a : ℂ))
    (hx : ContDiff ℝ 1 x) : sobolevEquation f m hk u = 0 ↔ equation x = 0 := by
  have hy : ContDiff ℝ 1 (x - referenceField f m) :=
    hx.sub ((contDiff_referenceField f m).of_le (by simp))
  have he (i : Fin 3) := coeFn_inclusionLp_sobolevEquation_ae_eq (f := f) (m := m) hk hu hy i
  simp only [add_sub_cancel] at he
  exact eq_zero_iff_of_coeFn_inclusionLp_ae_eq (contDiff_equation (m := 0) hx (by simp)).continuous
    he

end Smooth

end TauCeti.Vortex
