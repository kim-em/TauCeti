/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing broken Floer cylinders

Let $`(V, \omega)` be a finite-dimensional symplectic vector space, $`H_t` a Hamiltonian and
$`J_t(y)` a family of endomorphisms, both of period one in $`t`, and let $`x` be a one-periodic
orbit of $`X_{H_t}`. Let $`u` and $`v` be Floer cylinders of the datum $`K = H_t dt`, solving

$`F(w) = \partial s w + J_t(w) (\partial t w - X_{H_t}(w)) = 0`

({name}`TauCeti.SymplecticForm.floerOperator`), whose loops converge to $`x` in $`C^1` at the rate
$`e^{-\kappa |s|}`, $`u` as $`s \to +\infty` and $`v` as $`s \to -\infty`: a Floer trajectory broken
once at $`x`. Suppose that the pair is regular: the realizations $`D_u` and $`D_v` of the linearized
operators from $`W^{1,p}(\mathbb{R} \times S^1, V)` to $`L^p(\mathbb{R} \times S^1, V)`,
$`2 < p < \infty`, have bounded right inverses. This file proves that the broken trajectory is a
limit of actual solutions: for every large gluing parameter $`R` there is a solution of the Floer
equation within $`O(e^{-\kappa R})` in $`W^{1,p}` of the pre-glued map

$`w_R(s, t) = x(t) + \rho(s) (u(s + R, t) - x(t)) + \rho(-s) (v(s - R, t) - x(t))`

({name}`TauCeti.Floer.preglue`).

The argument is the Newton iteration near an approximate solution,
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floer_add`, applied to $`w_R`. Its inputs
are uniform in $`R`:

* *a small defect*: $`F(w_R)` is $`O(e^{-\kappa R})` in $`L^p` ({name}`TauCeti.SymplecticForm`.
  {name (full := TauCeti.SymplecticForm.exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero)}`exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`);
* *uniformly bounded right inverses*: $`D_{w_R}` has a right inverse of norm at most
  $`8 (\|Q_u\| + \|Q_v\|)`
  ({name}`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`);
* *uniform coefficient bounds*: $`J_t` is bounded, with a bounded, Lipschitz derivative in the
  target point, the zeroth-order term $`-J_t X_{H_t}` has a bounded, Lipschitz derivative, and
  $`\partial t w_R` is bounded independently of $`R` when $`\partial t u` and $`\partial t v` are
  bounded ({name}`TauCeti.SymplecticForm.exists_forall_norm_fderiv_preglue_apply_le`).

The results below are the case of the cylindrical datum, the same at every point of the domain, of
the gluing theorems for domain-dependent Floer data in
{module}`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing`, and are derived from
them. The main results are:

* {forward}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`: for every
  large $`R` there is $`\xi \in W^{1,p}` of norm at most $`C e^{-\kappa R}` such that $`w_R + \xi`
  solves the Floer equation weakly, with the weak derivatives of $`\xi`;
* {forward}`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue`: if
  moreover the data are $`C^{\mathcal{l}}`, $`J_t` is an almost complex structure, and $`u` and $`v`
  have period one in $`t`, then $`w_R + \xi` is a $`C^{\mathcal{l}}` cylinder solving the Floer
  equation, within $`C e^{-\kappa R}` of $`w_R` at every point;
* {name}`TauCeti.SymplecticForm`.
  {forward (full := TauCeti.SymplecticForm.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue)}`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue`:
  the glued solutions are transversal. There is $`r > 0`, independent of $`R`, such that for every
  large $`R` the derivative of the Floer section around $`w_R`
  ({name}`TauCeti.SymplecticForm.floerSection`) at every $`y \in W^{1,p}` with $`\|y\| \le r` has a
  right inverse of norm at most $`16 (\|Q_u\| + \|Q_v\|)`, and the correction $`\xi` lies in that
  ball. This is the persistence of right inverses of the derivative of the Floer section near the
  reference map,
  {name}`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerSection_of_mul_norm_le`, applied to
  the right inverses of $`D_{w_R}`.
* {name}`TauCeti.SymplecticForm`.
  {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq)}`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`:
  near $`w_R` the Floer cylinders form a graph over the kernel of $`D_{w_R}`, uniformly in $`R`.
  There is $`r > 0`, independent of $`R`, such that for every large $`R` and some right inverse $`Q`
  of $`D_{w_R}` of norm at most $`8 (\|Q_u\| + \|Q_v\|)`, the weak solutions $`w_R + \xi` with
  $`\|\xi\| \le r` are determined by their kernel components $`\xi - Q (D_{w_R} \xi)`, with
  Lipschitz constant $`2`, and every element of $`\ker D_{w_R}` of norm at most $`r / 2` is the
  kernel component of one of them. This is
  {name}`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floer_add` and
  {name}`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floer_add_and_sub_apply_eq` applied to $`w_R`.
* {name}`TauCeti.SymplecticForm`.
  {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue)}`exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue`:
  the same for classical Floer cylinders. With $`u` and $`v` of period one in $`t`, two
  differentiable Floer cylinders $`u_1`, $`u_2` of period one in $`t` whose differences $`u_i - w_R`
  have jets $`\xi_i \in W^{1,p}` of norm at most $`r`, with equal kernel components, are equal. Such
  cylinders are weak solutions $`w_R + \xi_i`
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity")}`TauCeti.SymplecticForm.ae_floer_add_of_floerOperator_eq_zero`).
  When $`u_i - w_R` is $`C^2`, for instance when $`x`, $`u`, $`v` and $`u_i` are $`C^2`
  ({name}`TauCeti.Floer.contDiff_preglue`), pointwise bounds on the jets of $`u_i - w_R` bound
  $`\|\xi_i\|`
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity")}`TauCeti.SymplecticForm.exists_norm_le_ae_floer_add_of_floerOperator_eq_zero`).

The bounds on $`J`, its derivative and the derivative of $`-J X_H` are global in the target point,
since the Newton iteration evaluates the coefficients at every value of $`w_R + \xi`; they hold, for
instance, for a constant $`J` and a Hamiltonian whose vector field has a bounded, Lipschitz
derivative. The uniqueness of the zero in the range of a right inverse is the abstract
{name}`TauCeti.eq_of_add_quasilinearSection_eq_zero`. The graph over
the kernel is the local part of the surjectivity of the gluing map: every Floer cylinder within
$`r` of $`w_R` in $`W^{1,p}` is determined by its kernel component, and every one whose kernel
component has norm at most $`r / 2` is reached by prescribing it. The a priori estimate placing
every solution close to the broken trajectory within $`r` of some $`w_R`, with kernel component of
norm at most $`r / 2`, the identification of the kernel directions with the gluing parameter and
the translations, and the boundary of the one-dimensional moduli spaces are not treated here.

The inputs on the ends are exponential rates of $`C^1` convergence to $`x`;
{name (scope := "TauCeti.Topology.UniformSpace.UniformConvergence.Rate")}`TauCeti.tendstoUniformly_ends_of_exp`
turns them into the uniform convergence in $`t` that the linear estimates of
{name}`TauCeti.SymplecticForm` take.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.5
  and Chapter 10, on the Newton iteration near an approximate solution and on gluing.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Floer cylinders near a broken trajectory, weakly.* Let $`2 < p < \infty`. Let {lean}`J` be a
$`C^1` family of endomorphisms and {lean}`H` a $`C^2` Hamiltonian, both of period one in $`t`, and
let {lean}`x` be an orbit of $`X_{H_t}` of period one. Let {lean}`u` and {lean}`v` be $`C^1`
solutions of the Floer equation of the datum $`K = H_t dt` on the strip $`\mathbb{R} \times [0, 1]`
converging to {lean}`x` in $`C^1` at the rate $`e^{-\kappa |s|}`, {lean}`u` as $`s \to +\infty` and
{lean}`v` as $`s \to -\infty`, whose linearized operators
$`D_u, D_v : W^{1,p}(\mathbb{R} \times S^1, V) \to L^p(\mathbb{R} \times S^1, V)` have bounded right
inverses, and whose $`t`-derivatives are bounded. Suppose that $`J_t` is bounded, with derivative
$`J'_t` in the target point bounded and Lipschitz, and that $`-J_t X_{H_t}` has a derivative $`G'_t`
in the target point that is bounded and Lipschitz, all uniformly in $`t`. Then there is {lean}`C`
such that for every large $`R` some $`\xi \in W^{1,p}` of norm at most $`C e^{-\kappa R}` makes
$`w_R + \xi`, with $`w_R` the pre-glued map, a weak solution of the Floer equation: with the
continuous value of $`\xi` and its weak derivatives $`\xi_s`, $`\xi_t`, almost everywhere on the
strip, $`\partial s w_R + \xi_s + J_t(w_R + \xi) (\partial t w_R + \xi_t - X_{H_t}(w_R + \xi)) = 0`.
This is the case of data $`(J_t, 0, H_t)` at every point of
{name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`.
-/
theorem exists_eventually_exists_norm_le_ae_floer_preglue_add (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
          0 := by
  -- The cylindrical datum is the domain-dependent datum that is cylindrical everywhere.
  have hJz : ContDiff ℝ 1 (uncurry fun z : ℝ × ℝ ↦ J z.2) :=
    hJ.uncurry_comp_snd
  have hHz : ContDiff ℝ 2 (uncurry fun z : ℝ × ℝ ↦ H z.2) :=
    hH.uncurry_comp_snd
  obtain ⟨hJ'K', hJ'L', hG'K', hG'L'⟩ :=
    norm_fderiv_floerZerothOrder_cylindrical_le_and_lipschitzWith ω hJ' hJ'K hJ'L hG' hG'K hG'L
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq
    (J := J) (H := H) (Ksu := fun _ _ ↦ 0) (Ksv := fun _ _ ↦ 0) (Jg := fun _ z ↦ J z.2)
    (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ z ↦ H z.2) hp hpt hJp hHp hx hxp hu hv hκ hux hdux hvx
    hdvx hJz contDiff_const hHz hJz contDiff_const hHz (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ by simp)
    (.of_forall fun _ _ _ ↦ by simp) huF hvF hQu hQv huB hvB (fun z y ↦ hJC z.2 y)
    (fun z y ↦ hJC z.2 y) hJ'K' hJ'K' hJ'L' hJ'L' hG'K' hG'K' hG'L' hG'L'
  exact ⟨C', hC'.mono fun R ⟨ξ, hξn, hξ⟩ ↦
    ⟨ξ, hξn, hξ.mono fun z hz ↦ by simpa [hamiltonianVectorField_const] using hz⟩⟩

/-- *Gluing a broken Floer trajectory.* Let $`2 < p < \infty` and $`1 \le \mathcal{l}`. Let
{lean}`J` be a $`C^{\mathcal{l}}` family of almost complex structures and {lean}`H` a
$`C^{\mathcal{l}+1}` Hamiltonian, both of period one in $`t`, and let {lean}`x` be an orbit of
$`X_{H_t}` of period one. Let {lean}`u` and {lean}`v` be $`C^{\mathcal{l}}` cylinders, of period one
in $`t`, solving the Floer equation of the datum $`K = H_t dt`, converging to {lean}`x` in $`C^1` at
the rate $`e^{-\kappa |s|}`, {lean}`u` as $`s \to +\infty` and {lean}`v` as $`s \to -\infty`, whose
linearized operators
$`D_u, D_v : W^{1,p}(\mathbb{R} \times S^1, V) \to L^p(\mathbb{R} \times S^1, V)` have bounded right
inverses, and whose $`t`-derivatives are bounded. Under the coefficient bounds of
{name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`, there is
{lean}`C` such that for every large $`R` there is a $`C^{\mathcal{l}}` cylinder of period one in
$`t` solving the Floer equation everywhere, within $`C e^{-\kappa R}` at every point of the
pre-glued map $`w_R`. This is the case of data $`(J_t, 0, H_t)` at every point of
{name}`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq`.
-/
theorem exists_eventually_exists_floerOperator_eq_zero_preglue (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ ℓ (uncurry J)) (hH : ContDiff ℝ (ℓ + 1) (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hJ2 : ∀ t y, J t y * J t y = -1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v)
    (hup : ∀ s t, u (s, t + 1) = u (s, t)) (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiff ℝ ℓ w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      (∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w z = 0) ∧
      ∀ z, ‖w z - preglue x u v R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  -- The cylindrical datum is the domain-dependent datum that is cylindrical everywhere.
  have hJz : ContDiff ℝ ℓ (uncurry fun z : ℝ × ℝ ↦ J z.2) :=
    hJ.uncurry_comp_snd
  have hHz : ContDiff ℝ (ℓ + 1) (uncurry fun z : ℝ × ℝ ↦ H z.2) :=
    hH.uncurry_comp_snd
  obtain ⟨hJ'K', hJ'L', hG'K', hG'L'⟩ :=
    norm_fderiv_floerZerothOrder_cylindrical_le_and_lipschitzWith ω hJ' hJ'K hJ'L hG' hG'K hG'L
  exact ω.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq (J := J) (H := H)
    (Ksu := fun _ _ ↦ 0) (Ksv := fun _ _ ↦ 0) (Jg := fun _ z ↦ J z.2) (Ksg := fun _ _ _ ↦ 0)
    (Ktg := fun _ z ↦ H z.2) hp hpt hℓ hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hJz contDiff_const
    hHz hJz contDiff_const hHz (fun _ t ↦ hJp t) (fun _ _ ↦ rfl) (fun _ t ↦ hHp t)
    (fun _ t ↦ hJp t) (fun _ _ ↦ rfl) (fun _ t ↦ hHp t) (fun z y ↦ hJ2 z.2 y)
    (fun z y ↦ hJ2 z.2 y) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ by simp)
    (.of_forall fun _ _ _ ↦ by simp) huF hvF hQu hQv huB hvB (fun z y ↦ hJC z.2 y)
    (fun z y ↦ hJC z.2 y) hJ'K' hJ'K' hJ'L' hJ'L' hG'K' hG'K' hG'L' hG'L'

/-- *The glued solutions are transversal.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`, there are
constants $`C'` and $`r > 0` such that for every large gluing parameter $`R` the following hold, for
the Floer section $`S_R` around the pre-glued map $`w_R`
({name}`TauCeti.SymplecticForm.floerSection`):

* at every $`y \in W^{1,p}` with $`\|y\| \le r`, the derivative of $`S_R` has a bounded linear right
  inverse of norm at most $`16 (\|Q_u\| + \|Q_v\|)`, so it is onto;
* some $`\xi \in W^{1,p}` with $`\|\xi\| \le C' e^{-\kappa R}` and $`\|\xi\| \le r` makes
  $`w_R + \xi` a weak solution of the Floer equation, as in
  {name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`.

The weak solutions $`w_R + y` near $`w_R` are the zeros of $`y \mapsto F(w_R) + S_R(y)`
({name}`TauCeti.SymplecticForm.add_floerSection_eq_zero_iff`), whose derivative is that of $`S_R`.
So the glued solution $`w_R + \xi` is a transversal zero of this map, and so is every zero within
$`r` of $`0`; the radius $`r` and the bound on the right inverses do not depend on $`R`. Where the
classical $`t`-derivative of $`w_R + y` is essentially bounded, the derivative of $`S_R` at $`y` is
the linearized operator $`D_{w_R + y}`
({name}`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerSobolevOperator`). This is the case
of data $`(J_t, 0, H_t)` at every point of {name}`TauCeti.SymplecticForm`.
{name}`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_of_eventually_eq`.
-/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_preglue
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : CylinderSobolev.W1p V p, ‖y‖ ≤ r →
        ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
          (fderiv ℝ (ω.floerSection (continuousValue p) (fun z ↦ J z.2) (fun _ _ ↦ 0)
              (fun z ↦ H z.2) (preglue x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 16 * (‖Qu‖ + ‖Qv‖)) ∧
      ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
            0 := by
  -- The cylindrical datum is the domain-dependent datum that is cylindrical everywhere.
  have hJz : ContDiff ℝ 1 (uncurry fun z : ℝ × ℝ ↦ J z.2) := hJ.uncurry_comp_snd
  have hHz : ContDiff ℝ 2 (uncurry fun z : ℝ × ℝ ↦ H z.2) := hH.uncurry_comp_snd
  obtain ⟨hJ'K', hJ'L', hG'K', hG'L'⟩ :=
    norm_fderiv_floerZerothOrder_cylindrical_le_and_lipschitzWith ω hJ' hJ'K hJ'L hG' hG'K hG'L
  obtain ⟨C', r, hr, hev⟩ :=
    ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerSection_of_eventually_eq
      (J := J) (H := H) (Ksu := fun _ _ ↦ 0) (Ksv := fun _ _ ↦ 0) (Jg := fun _ z ↦ J z.2)
      (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ z ↦ H z.2) hp hpt hJp hHp hx hxp hu hv hκ hux hdux
      hvx hdvx hJz contDiff_const hHz hJz contDiff_const hHz (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
      (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ by simp)
      (.of_forall fun _ _ _ ↦ by simp) huF hvF hQu hQv huB hvB (fun z y ↦ hJC z.2 y)
      (fun z y ↦ hJC z.2 y) hJ'K' hJ'K' hJ'L' hJ'L' hG'K' hG'K' hG'L' hG'L'
  -- With `K_s = 0`, the weak equations of the two forms agree.
  exact ⟨C', r, hr, hev.mono fun R ⟨hQ, ξ, hξn, hξr, hξ⟩ ↦
    ⟨hQ, ξ, hξn, hξr, hξ.mono fun z hz ↦ by simpa [hamiltonianVectorField_const] using hz⟩⟩

/-- *Near the pre-glued map, Floer cylinders form a graph over the kernel.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`, there is
$`r > 0` such that for every large gluing parameter $`R` the linearized operator $`D_{w_R}` along
the pre-glued map $`w_R` has a right inverse $`Q` of norm at most $`8 (\|Q_u\| + \|Q_v\|)` for which
the weak solutions $`w_R + \xi` of the Floer equation with $`\|\xi\| \le r` are parametrized by
their kernel components $`\xi - Q (D_{w_R} \xi) \in \ker D_{w_R}`:

* two such solutions $`w_R + \xi` and $`w_R + \eta` satisfy
  $`\|\xi - \eta\| \le 2 \|(\xi - Q (D_{w_R} \xi)) - (\eta - Q (D_{w_R} \eta))\|`, so a solution is
  determined by its kernel component;
* every $`k \in \ker D_{w_R}` with $`\|k\| \le r / 2` is the kernel component of such a solution.

The radius $`r` does not depend on $`R`. A solution in the range of $`Q` has kernel component $`0`,
so the solution with kernel component $`0` is the glued solution of the Newton iteration with the
right inverse $`Q`, as in
{name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add`. Every Floer
cylinder within $`r` of $`w_R` in $`W^{1,p}` whose kernel component has norm at most $`r / 2` is
thus reached from the glued one by moving its kernel component in $`\ker D_{w_R}`: this is the local
form of the surjectivity of the gluing map. This is the case of data $`(J_t, 0, H_t)` at every point
of {name}`TauCeti.SymplecticForm`.
{name}`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq`.
-/
theorem exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      (∀ ξ η : CylinderSobolev.W1p V p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
            0) →
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue p η z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p η z)) =
            0) →
        ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) (preglue x u v R) ξ)) -
          (η - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) (preglue x u v R) η))‖) ∧
      ∀ k : CylinderSobolev.W1p V p, ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglue x u v R) k = 0 → ‖k‖ ≤ r / 2 →
        ∃ ξ : CylinderSobolev.W1p V p, ‖ξ‖ ≤ r ∧
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
              J z.2 (preglue x u v R z + continuousValue p ξ z)
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue p ξ z)) =
              0) ∧
          ξ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) ξ) = k := by
  -- The cylindrical datum is the domain-dependent datum that is cylindrical everywhere.
  have hJz : ContDiff ℝ 1 (uncurry fun z : ℝ × ℝ ↦ J z.2) := hJ.uncurry_comp_snd
  have hHz : ContDiff ℝ 2 (uncurry fun z : ℝ × ℝ ↦ H z.2) := hH.uncurry_comp_snd
  obtain ⟨hJ'K', hJ'L', hG'K', hG'L'⟩ :=
    norm_fderiv_floerZerothOrder_cylindrical_le_and_lipschitzWith ω hJ' hJ'K hJ'L hG' hG'K hG'L
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq
      (J := J) (H := H) (Ksu := fun _ _ ↦ 0) (Ksv := fun _ _ ↦ 0) (Jg := fun _ z ↦ J z.2)
      (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ z ↦ H z.2) hp hpt hJp hHp hx hxp hu hv hκ hux hdux
      hvx hdvx hJz contDiff_const hHz hJz contDiff_const hHz (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
      (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ by simp)
      (.of_forall fun _ _ _ ↦ by simp) huF hvF hQu hQv huB hvB (fun z y ↦ hJC z.2 y)
      (fun z y ↦ hJC z.2 y) hJ'K' hJ'K' hJ'L' hJ'L' hG'K' hG'K' hG'L' hG'L'
  -- With `K_s = 0`, the weak equations of the two forms agree.
  refine ⟨r, hr, hev.mono fun R ⟨Q, hQR, hQn, hinj, hsurj⟩ ↦ ⟨Q, hQR, hQn,
    fun ξ η hξ hη hξF hηF ↦ hinj ξ η hξ hη
      (hξF.mono fun z hz ↦ by simpa [hamiltonianVectorField_const] using hz)
      (hηF.mono fun z hz ↦ by simpa [hamiltonianVectorField_const] using hz), fun k hk hkr ↦ ?_⟩⟩
  obtain ⟨ξ, hξr, hξF, hξ⟩ := hsurj k hk hkr
  exact ⟨ξ, hξr, hξF.mono fun z hz ↦ by simpa [hamiltonianVectorField_const] using hz, hξ⟩

/-- *Classical Floer cylinders near the pre-glued map are determined by their kernel components.*
Under the hypotheses of {name}`TauCeti.SymplecticForm`.
{name}`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`, with {lean}`u`
and {lean}`v` of period one in $`t`, there is $`r > 0` such that for every large gluing parameter
$`R` the linearized operator $`D_{w_R}` along the pre-glued map $`w_R` has a right inverse $`Q` of
norm at most $`8 (\|Q_u\| + \|Q_v\|)` with the following property. Let $`u_1` and $`u_2` be
differentiable cylinders of period one in $`t` solving the Floer equation of the datum $`K = H_t dt`
on the strip, and let $`\xi_1, \xi_2 \in W^{1,p}(\mathbb{R} \times S^1, V)` have the jets of
$`u_1 - w_R` and $`u_2 - w_R` almost everywhere, with $`\|\xi_1\|, \|\xi_2\| \le r`. If the kernel
components $`\xi_i - Q (D_{w_R} \xi_i) \in \ker D_{w_R}` agree, then $`u_1 = u_2`. The radius $`r`
does not depend on $`R`. When $`u_i - w_R` is $`C^2`, for instance when {lean}`x`, {lean}`u`,
{lean}`v` and $`u_i` are $`C^2` ({name}`TauCeti.Floer.contDiff_preglue`), the elements $`\xi_i`
exist, with norms controlled by pointwise bounds on the jets of $`u_i - w_R`, by
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity")}`TauCeti.SymplecticForm.exists_norm_le_ae_floer_add_of_floerOperator_eq_zero`.
This is the case of data $`(J_t, 0, H_t)` at every point of {name}`TauCeti.SymplecticForm`.
{name}`exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_of_eventually_eq`.
-/
theorem exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∀ ⦃u₁ u₂ : ℝ × ℝ → V⦄ ⦃ξ₁ ξ₂ : CylinderSobolev.W1p V p⦄, Differentiable ℝ u₁ →
        Differentiable ℝ u₂ → (∀ s t, u₁ (s, t + 1) = u₁ (s, t)) →
        (∀ s t, u₂ (s, t + 1) = u₂ (s, t)) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
          ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u₁ z = 0) →
        (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
          ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u₂ z = 0) →
        (ξ₁ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₁ - preglue x u v R) →
        (ξ₂ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (u₂ - preglue x u v R) →
        ‖ξ₁‖ ≤ r → ‖ξ₂‖ ≤ r →
        ξ₁ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) ξ₁) =
          ξ₂ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R) ξ₂) →
        u₁ = u₂ := by
  -- The cylindrical datum is the domain-dependent datum that is cylindrical everywhere.
  have hJz : ContDiff ℝ 1 (uncurry fun z : ℝ × ℝ ↦ J z.2) := hJ.uncurry_comp_snd
  have hHz : ContDiff ℝ 2 (uncurry fun z : ℝ × ℝ ↦ H z.2) := hH.uncurry_comp_snd
  obtain ⟨hJ'K', hJ'L', hG'K', hG'L'⟩ :=
    norm_fderiv_floerZerothOrder_cylindrical_le_and_lipschitzWith ω hJ' hJ'K hJ'L hG' hG'K hG'L
  exact
    ω.exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_of_eventually_eq
      (J := J) (H := H) (Ksu := fun _ _ ↦ 0) (Ksv := fun _ _ ↦ 0) (Jg := fun _ z ↦ J z.2)
      (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ z ↦ H z.2) hp hpt hJp hHp hx hxp hu hv
      (fun s t ↦ hup s t) (fun s t ↦ hvp s t) hκ hux hdux hvx hdvx hJz contDiff_const hHz hJz
      contDiff_const hHz (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
      (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ by simp)
      (.of_forall fun _ _ _ ↦ by simp) huF hvF hQu hQv huB hvB (fun z y ↦ hJC z.2 y)
      (fun z y ↦ hJC z.2 y) hJ'K' hJ'K' hJ'L' hJ'L' hG'K' hG'K' hG'L' hG'L'

end TauCeti.SymplecticForm
