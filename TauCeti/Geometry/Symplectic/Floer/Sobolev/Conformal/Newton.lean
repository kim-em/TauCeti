/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer solutions near an approximate solution for a conformal metric

Let $`(V, \omega)` be a finite-dimensional symplectic vector space,
$`U \subseteq \mathbb{R} \times \mathbb{R}` open and $`\rho` a conformal weight of bounded geometry
on $`U`, the conformal factor of a metric $`\rho (ds^2 + dt^2)` such as the cylindrical metric of
the pair of pants or of a PSS plane. Let $`w` be a map that approximately solves the Floer equation
$`F(u) = \partial s u + J(z, u) \partial t u + G(z, u) = 0`, with $`G = -X_{K_s} - J X_{K_t}`
({name}`TauCeti.SymplecticForm.floerOperator`, {name}`TauCeti.SymplecticForm.floerZerothOrder`): its
defect $`\rho^{-1/2} F(w)`, the Floer operator in the orthonormal frame of the metric, is small in
$`L^p(U, \rho ds dt)`, $`2 < p < \infty`. If the realization
$`D_w : W^{1,p}_0(U, V) \to L^p(U, \rho ds dt; V)` of the linearized operator along $`w`
({name}`TauCeti.SymplecticForm.floerConformalW1pOperator`) has a bounded right inverse $`Q`, the
Newton iteration finds an actual solution nearby. This is the analytic step of gluing on surfaces
with cylindrical ends: applied to a pre-glued map, a small defect and a right inverse bounded
independently of the gluing parameter give a glued solution.

Throughout, $`e`, given by {name}`TauCeti.ConformalSobolev.continuousValue` applied to $`p` and the
bounded-geometry hypothesis hρ, is the Sobolev embedding $`W^{1,p}_0(U, V) \to C^0_b`, and
$`\Lambda = \|e\| (2 K + M B + N)` is built from a bound $`B` on $`\rho^{-1/2} \partial t w`, a
bound $`K` and a Lipschitz constant $`M` of the derivative $`J'` of $`J` in the target point, and a
Lipschitz constant $`N` of the derivative $`G'` of the zeroth-order term $`\rho^{-1/2} G` in the
orthonormal frame ({name}`TauCeti.SymplecticForm.floerConformalZerothOrder`).

* *Zeros of the conformal Floer section.* For $`c \in L^p` with $`2 \|Q\|^2 \Lambda \|c\| < 1`,
  $`c + S` has a zero in the range of $`Q` of norm at most $`2 \|Q\| \|c\|`, for the conformal Floer
  section $`S` around $`w` ({name}`TauCeti.SymplecticForm.floerConformalSection`,
  {forward}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerConformalSection_eq_zero`). Two
  such zeros in the range of $`Q` of norm at most $`r`, with $`\|Q\| \Lambda r < 1`, coincide
  ({forward}`TauCeti.SymplecticForm.eq_of_add_floerConformalSection_eq_zero`).
* *Regularity of the zeros.* At every $`x` with $`2 \|Q\| \Lambda \|x\| \le 1` the derivative of the
  conformal Floer section has a right inverse of norm at most $`2 \|Q\|`
  ({forward}`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le`),
  so every zero in that ball is a regular zero.
* *Solutions in jet form.* With $`c` representing $`\rho^{-1/2} F(w)`, the zeros of $`c + S` are the
  $`\xi` for which $`w + \xi` solves the Floer equation in jet form, read in the orthonormal frame
  ({name}`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`):
  $`\rho^{-1/2} \partial s w + \xi_s + J(w + \xi) (\rho^{-1/2} \partial t w + \xi_t) + \rho^{-1/2} G(w + \xi) = 0`
  almost everywhere, with $`\partial s w`, $`\partial t w` the pointwise derivative
  $`\operatorname{fderiv}(\mathbb{R}, w)` and $`\xi_s`, $`\xi_t` the orthonormal jet components of
  $`\xi`. Without any integrability of the defect, these are the $`\xi` at which the section is
  $`-\rho^{-1/2} F(w)` ({name}`TauCeti.SymplecticForm.floerConformalSection_ae_eq_neg_iff`). If
  $`2 \|Q\|^2 \Lambda \|\rho^{-1/2} F(w)\| < 1`, some $`\xi` in the range of $`Q` of norm at most
  $`2 \|Q\| \|\rho^{-1/2} F(w)\|` makes $`w + \xi` a solution in jet form
  ({forward}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`). No regularity
  of $`w` beyond measurability is assumed, so the jet form is an identity of these components; it
  makes $`w + \xi` a weak solution of the Floer equation when
  $`\operatorname{fderiv}(\mathbb{R}, w)` is the weak derivative of $`w`, for instance for $`w`
  continuously differentiable on $`U`, as for a pre-glued map.
* *All solutions in jet form near $`w`.* Two solutions $`w + \xi`, $`w + \eta` with
  $`\|\xi\|, \|\eta\| \le r` satisfy
  $`(1 - \|Q\| \Lambda r) \|\xi - \eta\| \le \|(\xi - Q (D_w \xi)) - (\eta - Q (D_w \eta))\|`, with
  no smallness of the defect
  ({forward}`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add`),
  and every $`k \in \ker D_w` with $`\|k\| \le \kappa` is the kernel component $`\xi - Q (D_w \xi)`
  of a solution $`w + \xi` with $`\|\xi - k\| \le r`, as soon as
  $`2 \|Q\| \Lambda (\kappa + r) \le 1` and
  $`2 \|Q\| \|\rho^{-1/2} F(w)\| + \|Q\| \Lambda \kappa^2 \le r`
  ({forward}`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq`).
  Near an approximate solution the solutions in jet form thus form a Lipschitz graph over a ball in
  $`\ker D_w`.

Each statement is the corresponding statement for the quasilinear section of
{module}`TauCeti.Analysis.Sobolev.QuasilinearSection.Newton` for the coefficients of the conformal
Floer section, whose linearization at $`0` is $`D_w`
({name}`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerConformalW1pOperator`). For the
flat cylinder, the three results on the zeros of the section and their regularity are those of
{module}`TauCeti.Geometry.Symplectic.Floer.Sobolev.Section`
({name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero`,
{name}`TauCeti.SymplecticForm.eq_of_add_floerSection_eq_zero`,
{name}`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerSection_of_mul_norm_le`), and the
three results on solutions in jet form are those of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton")}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton")}`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton")}`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floer_add_and_sub_apply_eq`).

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.5
  and Chapter 10, on the zeros of the nonlinear Cauchy–Riemann section near an approximate solution
  and on gluing.
-/

public section

open MeasureTheory Set Function ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-! ### Zeros of the conformal Floer section near an approximate solution -/

/-- *Zeros of the conformal Floer section near an approximate solution.* Let $`2 < p < \infty`, let
{lean}`ρ` have bounded geometry on {lean}`U`, let $`\rho^{-1/2} \partial t w` be bounded by
{lean}`B`, let {lean}`J` be bounded, and let {lean}`J` and the zeroth-order term $`\rho^{-1/2} G` in
the orthonormal frame be differentiable in $`y`, with {lean}`J`, $`\rho^{-1/2} G` and their
derivatives {lean}`J'`, {lean}`G'` continuous in $`(z, y)` on $`U \times V`, {lean}`J'` bounded by
{lean}`K` and {lean}`M`-Lipschitz in $`y`, {lean}`G'` bounded and {lean}`N`-Lipschitz in $`y`,
uniformly in $`z`; let the Hamiltonian vector fields be differentiable at the values of {lean}`w`.
Let {lean}`Q` be a right inverse of the realization $`D_w` of the linearized Floer operator on
$`W^{1,p}_0(U, V)`, and let $`c \in L^p` satisfy $`2 \|Q\|^2 \Lambda \|c\| < 1`, where
$`\Lambda = \|e\| (2 K + M B + N)` with $`e` the Sobolev embedding. Then $`c + S` has a zero $`x` in
the range of {lean}`Q` with $`\|x\| \le 2 \|Q\| \|c\|`, for the conformal Floer section $`S` around
{lean}`w`. For {lean}`c` representing $`\rho^{-1/2} F(w)`, such a zero is a solution of the Floer
equation in jet form near {lean}`w`
({name}`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`). -/
theorem exists_mem_range_norm_le_add_floerConformalSection_eq_zero (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p (areaMeasure U ρ)}
    (hc : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * ‖c‖ < 1) :
    ∃ x ∈ range Q, ‖x‖ ≤ 2 * ‖Q‖ * ‖c‖ ∧
      c + ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0 := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at hQ
  simp only [floerConformalSection_def]
  exact exists_mem_range_norm_le_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc hJ'c hG'c hw (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _)
    hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ hc

/-- *Uniqueness of the zeros of the conformal Floer section near an approximate solution.* Under the
hypotheses of
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerConformalSection_eq_zero`, without
the smallness of {lean}`c`, two zeros of $`c + S` in the range of the right inverse {lean}`Q` of
$`D_w`, both of norm at most {lean}`r` with $`\|Q\| \Lambda r < 1`, where
$`\Lambda = \|e\| (2 K + M B + N)`, coincide. -/
theorem eq_of_add_floerConformalSection_eq_zero (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p (areaMeasure U ρ)} {r : ℝ}
    (hr : ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * r < 1)
    {x y : W1p V U ρ p} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxQ : x ∈ range Q)
    (hxc : c + ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0)
    (hyQ : y ∈ range Q)
    (hyc : c + ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w y = 0) : x = y := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at hQ
  rw [floerConformalSection_def] at hxc hyc
  exact eq_of_add_quasilinearSection_eq_zero (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _) hwB hJC hJ hJ'K hJ'L
    hG hG'K hG'L hQ hr hx hy hxQ hxc hyQ hyc

/-- *The derivative of the conformal Floer section is onto near the reference map.* Under the
hypotheses of
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerConformalSection_eq_zero`, let
{lean}`Q` be a right inverse of the realization $`D_w` of the linearized Floer operator on
$`W^{1,p}_0(U, V)`. At every $`x \in W^{1,p}_0(U, V)` with $`2 \|Q\| \Lambda \|x\| \le 1`, where
$`\Lambda = \|e\| (2 K + M B + N)` with $`e` the Sobolev embedding, the derivative of the conformal
Floer section around {lean}`w` has a bounded linear right inverse of norm at most $`2 \|Q\|`. In
particular every zero of the section in that ball is a regular zero. -/
theorem exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {x : W1p V U ρ p}
    (hx : 2 * ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * ‖x‖ ≤ 1) :
    ∃ Q' : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w) x).comp Q' =
        ContinuousLinearMap.id ℝ _ ∧ ‖Q'‖ ≤ 2 * ‖Q‖ := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at hQ
  -- `J` is `K`-Lipschitz in `y`, as its derivative is bounded by `K`.
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  rw [(hasStrictFDerivAt_floerConformalSection (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c
    hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K (LipschitzWith.uniformEquicontinuous J' M hJ'L)
    hG hG'K (LipschitzWith.uniformEquicontinuous G' N hG'L) x).hasFDerivAt.fderiv]
  exact exists_rightInverse_quasilinearLinearization_of_mul_norm_le
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hJ'c hG'c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _) hwB hJC hJL hJ'K hJ'L
    hG'K hG'L hQ (by rwa [← two_mul])

/-! ### Solutions in jet form near an approximate solution -/

/-- *Floer solutions near an approximate solution for a conformal metric.* Let $`2 < p < \infty`,
let {lean}`ρ` have bounded geometry on {lean}`U`, let $`\rho^{-1/2} \partial t w` be bounded by
{lean}`B`, let {lean}`J` be bounded, and let {lean}`J` and the zeroth-order term $`\rho^{-1/2} G` in
the orthonormal frame be differentiable in $`y`, with {lean}`J`, $`\rho^{-1/2} G` and their
derivatives {lean}`J'`, {lean}`G'` continuous in $`(z, y)` on $`U \times V`, {lean}`J'` bounded by
{lean}`K` and {lean}`M`-Lipschitz in $`y`, {lean}`G'` bounded and {lean}`N`-Lipschitz in $`y`,
uniformly in $`z`; let the Hamiltonian vector fields be differentiable along {lean}`w`. Let
{lean}`Q` be a right inverse of the realization $`D_w` of the linearized Floer operator on
$`W^{1,p}_0(U, V)`, and let the defect $`\rho^{-1/2} F(w)` lie in $`L^p(U, \rho ds dt)` with
$`2 \|Q\|^2 \Lambda \|\rho^{-1/2} F(w)\| < 1`, where $`\Lambda = \|e\| (2 K + M B + N)` with $`e`
the Sobolev embedding. Then some $`\xi` in the range of {lean}`Q`, of norm at most
$`2 \|Q\| \|\rho^{-1/2} F(w)\|`, makes $`w + \xi` a solution of the Floer equation in jet form: with
the continuous value of $`\xi` and its orthonormal jet components $`\xi_s`, $`\xi_t`, almost
everywhere on {lean}`U`,
$`\rho^{-1/2} \partial s w + \xi_s + J(w + \xi) (\rho^{-1/2} \partial t w + \xi_t) + \rho^{-1/2} G(w + \xi) = 0`,
with $`\partial s w`, $`\partial t w` the pointwise derivative {lean}`fderiv ℝ w`. This is a weak
solution when {lean}`fderiv ℝ w` is the weak derivative of {lean}`w`, for instance for {lean}`w`
continuously differentiable on {lean}`U`. -/
theorem exists_mem_range_norm_le_ae_floerConformal_add (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ))
    (hsmall : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) *
      (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal < 1) :
    ∃ ξ ∈ range Q,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal ∧
      ∀ᵐ z ∂(areaMeasure U ρ),
        (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (w z + continuousValue p hρ ξ z)
              ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0 := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  obtain ⟨ξ, hξQ, hξn, hξc⟩ := exists_mem_range_norm_le_add_floerConformalSection_eq_zero hρ hp hpt
    hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ (c := hF.toLp)
    (by rwa [Lp.norm_toLp])
  -- The zero of `ρ^(-1/2) F(w) + S ξ` is the Floer equation for `w + ξ` in jet form.
  exact ⟨ξ, hξQ, by rwa [Lp.norm_toLp] at hξn,
    (add_floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt)
      (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hρ.isWeight.aemeasurable hw hwB
      hJC hJL hGL hF.coeFn_toLp ξ).1 hξc⟩

/-- *Floer solutions near an approximate solution for a conformal metric are determined by their
kernel components.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, let {lean}`Q` be any
bounded linear map $`L^p \to W^{1,p}_0(U, V)`, typically a right inverse of $`D_w`, and let
$`\Lambda = \|e\| (2 K + M B + N)`. If $`w + \xi` and $`w + \eta` solve the Floer equation in jet
form in the orthonormal frame with $`\|\xi\|, \|\eta\| \le r`, then
$`(1 - \|Q\| \Lambda r) \|\xi - \eta\| \le \|(\xi - Q (D_w \xi)) - (\eta - Q (D_w \eta))\|`. When
{lean}`Q` is a right inverse of $`D_w`, $`\xi - Q (D_w \xi)` is the component of {lean}`ξ` in the
kernel of $`D_w`, so for $`\|Q\| \Lambda r < 1` a solution $`w + \xi` with $`\|\xi\| \le r` is
determined by it, Lipschitz in it. No smallness of the defect is assumed. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p) {r : ℝ} {ξ η : W1p V U ρ p}
    (hξ : ‖ξ‖ ≤ r) (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ ξ z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0)
    (hηF : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ η z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ η z) = 0) :
    (1 - ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * r) * ‖ξ - η‖ ≤
      ‖(ξ - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w ξ)) -
        (η - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w η))‖ := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- Both sections equal `-ρ^(-1/2) F(w)`, so `ξ` and `η` are zeros of `-S ξ + S`.
  have hS : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w ξ =
      ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w η :=
    Lp.ext (((floerConformalSection_ae_eq_neg_iff (fst_ae_eq_continuousValue hρ hp hpt)
      (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hρ.isWeight.aemeasurable hw hwB
      hJC hJL hGL ξ).2 hξF).trans ((floerConformalSection_ae_eq_neg_iff
        (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
        hJc hGc hρ.isWeight.aemeasurable hw hwB hJC hJL hGL η).2 hηF).symm)
  have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc hJ'c hG'c hw (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _)
    hwB hJC hJ hJ'K hJ'L hG hG'K hG'L Q
    (c := -ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w ξ) hξ hη
    (by rw [← floerConformalSection_def]; exact neg_add_cancel _)
    (by rw [← floerConformalSection_def, hS]; exact neg_add_cancel _)
  rwa [quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at h

/-- *A Floer solution near an approximate solution with a prescribed kernel component, for a
conformal metric.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, let {lean}`Q` be a
right inverse of $`D_w`, let $`\Lambda = \|e\| (2 K + M B + N)`, and let {lean}`k` lie in the kernel
of $`D_w` with $`\|k\| \le \kappa`. If $`2 \|Q\| \Lambda (\kappa + r) \le 1` and
$`2 \|Q\| \|\rho^{-1/2} F(w)\| + \|Q\| \Lambda \kappa^2 \le r`, then some $`\xi \in W^{1,p}_0(U, V)`
with $`\|\xi - k\| \le r` and kernel component $`\xi - Q (D_w \xi) = k` makes $`w + \xi` a solution
of the Floer equation in jet form in the orthonormal frame. -/
theorem exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ))
    {k : W1p V U ρ p} (hk : ω.floerConformalW1pOperator U ρ p J Ks Kt w k = 0) {κ r : ℝ}
    (hkκ : ‖k‖ ≤ κ)
    (hκr : 2 * ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * (κ + r) ≤ 1)
    (hr : 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal +
      ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * B + N)) * κ ^ 2 ≤ r) :
    ∃ ξ : W1p V U ρ p, ‖ξ - k‖ ≤ r ∧
      (∀ᵐ z ∂(areaMeasure U ρ),
        (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (w z + continuousValue p hρ ξ z)
              ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0) ∧
      ξ - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w ξ) = k := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  -- `D_w` is the linearization of the conformal Floer section at `0`.
  have hD := quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw
    hwB hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt
  rw [← hD] at hQ hk ⊢
  obtain ⟨ξ, hξk, hξc, hξ⟩ := exists_norm_sub_le_add_quasilinearSection_eq_zero_and_sub_apply_eq
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc hJ'c hG'c hw (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w _)
    hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ (c := hF.toLp) hk hkκ hκr (by rwa [Lp.norm_toLp])
  exact ⟨ξ, hξk, (add_floerConformalSection_eq_zero_iff
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc
    hGc hρ.isWeight.aemeasurable hw hwB hJC hJL hGL hF.coeFn_toLp ξ).1
      (by rwa [floerConformalSection_def]), hξ⟩

end TauCeti.SymplecticForm
