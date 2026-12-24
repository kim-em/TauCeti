/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Newton iteration along a family of approximate solutions

Gluing corrects a family of approximate solutions $`w_R` of the Floer equation, indexed by a gluing
parameter $`R`, to actual solutions by the Newton iteration for a conformal metric
$`\rho (ds^2 + dt^2)` on an open set $`U \subseteq \mathbb{R} \times \mathbb{R}` with finite
complement, for a weight $`\rho` of bounded geometry on $`U`
({name}`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`, for
$`2 < p < \infty`). Its inputs must be uniform in $`R`, for Floer data $`(J, K_s^R, K_t^R)` whose
Hamiltonians may depend on $`R`:

* *a small defect*: $`\rho^{-1/2} F_R(w_R)` is $`O(e^{-\kappa R})` in $`L^p(U, \rho ds dt)`;
* *a bounded $`t`-derivative in the metric*: $`\rho^{-1/2} \partial t w_R` is bounded on $`U`
  independently of $`R`;
* *uniformly bounded right inverses* of the linearized operator
  $`D_{w_R} : W^{1,p}_0(U) \to L^p(U, \rho ds dt)`
  ({name}`TauCeti.SymplecticForm.floerConformalW1pOperator`).

Under these hypotheses, for every large $`R` some $`\xi \in W^{1,p}_0(U)` of norm at most
$`C' e^{-\kappa R}` makes $`w_R + \xi` a solution of the Floer equation in jet form almost
everywhere on $`U`. By elliptic regularity for the Floer equation in the orthonormal frame
({name}`TauCeti.SymplecticForm.exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal`),
which needs no equation for the reference map $`w_R`, these weak solutions are classical for data of
class $`C^{\mathcal{l}}`, $`1 \le \mathcal{l} \le \infty`, with Hamiltonians of class
$`C^{\mathcal{l}+1}`, and they lie within $`C'' e^{-\kappa R}` of $`w_R` at every point, by the
bound of the continuous representative of $`\xi` by its $`W^{1,p}` norm.

The same uniform inputs make the solutions near $`w_R` transversal and locally unique, with
constants independent of $`R`. There is a radius $`r > 0` such that for every large $`R` the
derivative of the conformal Floer section around $`w_R`
({name}`TauCeti.SymplecticForm.floerConformalSection`) has a right inverse of norm at most $`2 C_1`
on the ball of radius $`r`, which contains the Newton correction; and some right inverse $`Q` of
$`D_{w_R}` of norm at most $`C_1` parametrizes the solutions $`w_R + \xi` with $`\|\xi\| \le r` by
their kernel components $`\xi - Q (D_{w_R} \xi) \in \ker D_{w_R}`, every kernel element of norm at
most $`r / 2` being attained. These are the single-map statements, in the namespace
{name}`TauCeti.SymplecticForm`,
{name (full := TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_finite_compl)}`exists_rightInverse_fderiv_floerConformalSection_of_finite_compl`,
{name (full := TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl)}`one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl`
and
{name (full := TauCeti.SymplecticForm.exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl)}`exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl`,
at a radius chosen once for the whole family.

Solutions converging to the family enter that graph. If $`u_k` are solutions of the data at $`R_k`,
of class $`C^2` on $`U`, with $`R_k \to \infty`, and the orthonormal jets of $`u_k - w_{R_k}` tend
to zero in $`L^p(U, \rho ds dt)`, then eventually the class $`\xi_k \in W^{1,p}_0(U)` of that jet
and its kernel component are as small as we like, and $`\xi_k` is the only solution in the ball of
radius $`r` with its kernel component: $`u_k` is the solution that the gluing construction attaches
to a small kernel element. This is the surjectivity of the gluing construction along the family. It
needs that the classes of these jets lie in $`W^{1,p}_0(U)`, which holds on a domain exhausted by
cutoffs of bounded gradient in the metric
({name}`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`).

This covers the pair of pants $`\mathbb{C} \setminus \{0, 1\}` and the capped surface
$`\mathbb{C} \setminus \{1\}`, each with its cylindrical weight
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p")}`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.W1p")}`TauCeti.Floer.hasBoundedGeometry_cappedCylindricalWeight`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion")}`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Exhaustion")}`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_cappedDomain`).

*Varying domains.* The existence statements hold more generally along a family of domains $`U_R`
with weights $`\rho_R` and almost complex structures $`J_R` that depend on $`R`, provided the norms
of the Sobolev embeddings $`W^{1,p}_0(U_R) \to C^0_b` are bounded independently of $`R`, as they are
for weights with common constants of bounded geometry
({name}`TauCeti.ConformalSobolev.exists_forall_norm_continuousValue_le`): the smallness condition of
the iteration and the pointwise bound on the correction only involve that norm. This covers gluing
two pairs of pants on the plumbed sphere, whose fourth puncture moves with the neck length. The
statements for a fixed domain are derived from these.

## Main results

In the namespace {name}`TauCeti.SymplecticForm`:

* {forward (full := TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry)}`exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry`
  and
  {forward (full := TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_of_forall_hasBoundedGeometry)}`exists_eventually_exists_floerOperator_eq_zero_of_forall_hasBoundedGeometry`:
  the Newton iteration and its classical solutions along a family of domains, weights and
  structures, given uniformly bounded Sobolev embeddings.
* {forward (full := TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add)}`exists_eventually_exists_norm_le_ae_floerConformal_add`:
  given uniformly bounded right inverses, a family of approximate solutions with a bounded
  $`t`-derivative and an exponentially small defect is within $`C' e^{-\kappa R}` of weak solutions.
* {forward (full := TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero)}`exists_eventually_exists_floerOperator_eq_zero`:
  for $`C^{\mathcal{l}}` data and families, it is within $`C' e^{-\kappa R}` of classical
  $`C^{\mathcal{l}}` solutions at every point.
* {forward (full := TauCeti.SymplecticForm.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection)}`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection`:
  the solutions within a fixed radius of $`w_R` are transversal zeros, uniformly in $`R`.
* {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq)}`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`:
  near $`w_R` the solutions form a graph over a ball in $`\ker D_{w_R}`, uniformly in $`R`.
* {forward (full := TauCeti.SymplecticForm.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub)}`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`:
  solutions converging to the family in $`W^{1,p}` are eventually glued solutions.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution and on the surjectivity of the
  gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Real ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- *The Newton iteration along a family of domains.* Let $`U_R` be open sets of the plane with
finite complements and $`\rho_R` weights of bounded geometry on them, for $`R` in a neighbourhood of
$`\infty`, whose Sobolev embeddings $`W^{1,p}_0(U_R) \to C^0_b`
({name}`TauCeti.ConformalSobolev.continuousValue`) have norms at most a constant {lean}`E`
independent of $`R`, as for weights with common constants of bounded geometry
({name}`TauCeti.ConformalSobolev.exists_forall_norm_continuousValue_le`). Let $`w_R` be maps
continuous on $`U_R` whose $`t`-derivatives in the metric $`\rho_R (ds^2 + dt^2)` are bounded on
$`U_R` by a constant {lean}`B'` independent of $`R`, and whose defects $`\rho_R^{-1/2} F_R(w_R)` for
Floer data $`(J_R, K_s^R, K_t^R)` lie in $`L^p(U_R, \rho_R ds dt)` with norm at most
$`CF e^{-\kappa R}`, $`\kappa > 0`. Let $`2 < p < \infty`, and let the data satisfy the bounds of
the Newton iteration {name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`
uniformly in $`R`. Suppose that for every large $`R` the linearized operator
$`D_{w_R} : W^{1,p}_0(U_R) \to L^p(U_R, \rho_R ds dt)` of the data at $`R` has a right inverse of
norm at most {lean}`C₁`. Then for every large $`R` there is $`\xi \in W^{1,p}_0(U_R)` of norm at
most $`C' e^{-\kappa R}` such that $`w_R + \xi` solves the Floer equation of the data at $`R` in jet
form, read in the orthonormal frame of the metric, almost everywhere on $`U_R`. The map pre-glued
from two pairs of pants on the plumbed sphere, whose fourth puncture moves with the neck length,
supplies the embedding bound, the bounded $`t`-derivative and the small defect of such a family. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry
    (ω : SymplecticForm V) {U : ℝ → Set (ℝ × ℝ)} {ρ : ℝ → ℝ × ℝ → ℝ}
    (hρ : ∀ R, HasBoundedGeometry (U R) (ρ R)) (hU : ∀ᶠ R in atTop, (U R)ᶜ.Finite)
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}
    {w : ℝ → ℝ × ℝ → V} {B' CF κ E : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ∞) (hE : ∀ᶠ R in atTop, ‖continuousValue (V := V) p (hρ R)‖ ≤ E)
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) (U R))
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U R, ‖(√(ρ R z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ R z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure (U R) (ρ R)) ∧
        (eLpNorm (fun z ↦ (√(ρ R z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure (U R) (ρ R))).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ∀ᶠ R in atTop, ContinuousOn
      (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (U R ×ˢ univ))
    (hGc : ∀ᶠ R in atTop, ContinuousOn (uncurry (ω.floerConformalZerothOrder (ρ R)
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U R ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R)) (U R ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R)) (U R ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder (ρ R)
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure (U R) (ρ R)) →L[ℝ] W1p V (U R) (ρ R) p,
      (ω.floerConformalW1pOperator (U R) (ρ R) p
        (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V (U R) (ρ R) p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure (U R) (ρ R)),
        (√(ρ R z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure (U R) (ρ R))) z).2.1 +
          (J R z (w R z + continuousValue p (hρ R) ξ z)).toLinearMap
            ((√(ρ R z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure (U R) (ρ R))) z).2.2) +
          ω.floerConformalZerothOrder (ρ R)
            (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
            (w R z + continuousValue p (hρ R) ξ z) = 0 := by
  -- The defect is `O(e^{-κ R})`, and the `t`-derivative and the Sobolev embeddings are bounded
  -- uniformly in `R`, so the smallness condition of the iteration holds for large `R`.
  have hsmall : ∀ᶠ R in atTop,
      2 * C₁ ^ 2 * (max E 0 * (2 * K + M * max B' 0 + N)) * (CF * exp (-(κ * R))) < 1 := by
    have h : Tendsto (fun R ↦ 2 * C₁ ^ 2 * (max E 0 * (2 * K + M * max B' 0 + N)) *
        (CF * exp (-(κ * R)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul CF).const_mul
          (2 * C₁ ^ 2 * (max E 0 * (2 * K + M * max B' 0 + N)))
    exact h.eventually (gt_mem_nhds one_pos)
  refine ⟨2 * C₁ * CF, ?_⟩
  filter_upwards [hU, hE, hw, hwB, hF, hJc, hGc, hJ'c, hG'c, hJC, hJ, hJ'K, hJ'L, hG, hG'K, hG'L,
    hKs, hKt, hQ, hsmall] with R hUR hER hwR hBR ⟨hFm, hFn⟩ hJcR hGcR hJ'cR hG'cR hJCR hJR hJ'KR
    hJ'LR hGR hG'KR hG'LR hKsR hKtR ⟨Q, hQR, hQn⟩ hsm
  -- A map continuous on `U_R` is measurable for the area measure on `U_R`.
  have hwm : AEStronglyMeasurable (w R) (areaMeasure (U R) (ρ R)) :=
    (hwR.aestronglyMeasurable (hρ R).isWeight.isOpen.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous
  have hQ0 : 0 ≤ ‖Q‖ := opNorm_nonneg Q
  have hC₁ : 0 ≤ C₁ := hQ0.trans hQn
  have hcv : ‖continuousValue (V := V) p (hρ R)‖ ≤ max E 0 := hER.trans (le_max_left _ _)
  obtain ⟨ξ, hξn, hξ⟩ := exists_norm_le_ae_floerConformal_add_of_finite_compl (hρ R) hUR hp hpt
    hJcR hGcR hJ'cR hG'cR hwm hBR hJCR hJR hJ'KR hJ'LR hGR hG'KR hG'LR hKsR hKtR hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p (hρ R)‖ *
      (2 * K + M * max B' 0 + N)) * _ ≤ 2 * C₁ ^ 2 * (max E 0 * (2 * K + M * max B' 0 + N)) *
        (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

/-- *Classical solutions near a family of approximate solutions on a family of domains.* Under the
hypotheses of {name}`TauCeti.SymplecticForm`
{name}`exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry`, with
$`1 \le \mathcal{l} \le \infty`, let moreover, for every large $`R`, the map $`w_R` be of class
$`C^{\mathcal{l}}` on $`U_R`, and on $`U_R \times V` the structures $`J_R` of class
$`C^{\mathcal{l}}` and the Hamiltonians $`K_s^R`, $`K_t^R` of class $`C^{\mathcal{l}+1}`. Then for
every large $`R` there is a map {lean}`w`, of class $`C^{\mathcal{l}}` on $`U_R`, which solves the
Floer equation $`\partial s w - X_{K_s^R}(w) + J_R(w) (\partial t w - X_{K_t^R}(w)) = 0` at every
point of $`U_R` and lies within $`C' e^{-\kappa R}` of $`w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_of_forall_hasBoundedGeometry
    (ω : SymplecticForm V) {U : ℝ → Set (ℝ × ℝ)} {ρ : ℝ → ℝ × ℝ → ℝ}
    (hρ : ∀ R, HasBoundedGeometry (U R) (ρ R)) (hU : ∀ᶠ R in atTop, (U R)ᶜ.Finite) {ℓ : ℕ∞}
    (hℓ : 1 ≤ ℓ) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}
    {w : ℝ → ℝ × ℝ → V} {B' CF κ E : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ∞) (hE : ∀ᶠ R in atTop, ‖continuousValue (V := V) p (hρ R)‖ ≤ E)
    (hw : ∀ᶠ R in atTop, ContDiffOn ℝ ℓ (w R) (U R))
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U R, ‖(√(ρ R z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ R z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure (U R) (ρ R)) ∧
        (eLpNorm (fun z ↦ (√(ρ R z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure (U R) (ρ R))).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ∀ᶠ R in atTop, ContDiffOn ℝ ℓ
      (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (U R ×ˢ univ))
    (hKsℓ : ∀ᶠ R in atTop, ContDiffOn ℝ (ℓ + 1) (uncurry (Ks R)) (U R ×ˢ univ))
    (hKtℓ : ∀ᶠ R in atTop, ContDiffOn ℝ (ℓ + 1) (uncurry (Kt R)) (U R ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R)) (U R ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R)) (U R ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder (ρ R)
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure (U R) (ρ R)) →L[ℝ] W1p V (U R) (ρ R) p,
      (ω.floerConformalW1pOperator (U R) (ρ R) p
        (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w' : ℝ × ℝ → V, ContDiffOn ℝ ℓ w' (U R) ∧
      (∀ z ∈ U R, ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R)
        (Kt R) w' z = 0) ∧
      ∀ z, ‖w' z - w R z‖ ≤ C' * exp (-(κ * R)) := by
  -- The continuity hypotheses of the Newton iteration follow from the regularity of the data.
  have hGc : ∀ᶠ R in atTop, ContinuousOn (uncurry (ω.floerConformalZerothOrder (ρ R)
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U R ×ˢ univ) := by
    filter_upwards [hJℓ, hKsℓ, hKtℓ] with R hJR hKsR hKtR
    exact ω.continuousOn_floerConformalZerothOrder (hρ R).isWeight.continuousOn
      (hρ R).isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder (hρ R).isWeight.isOpen hJR hKsR hKtR).continuousOn
  obtain ⟨C', hC'⟩ :=
    ω.exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry hρ hU hκ
      hp hpt hE (hw.mono fun _ h ↦ h.continuousOn) hwB hF (hJℓ.mono fun _ h ↦ h.continuousOn) hGc
      hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  refine ⟨max E 0 * C', ?_⟩
  filter_upwards [hC', hw, hJℓ, hKsℓ, hKtℓ, hE] with R ⟨ξ, hξn, hξ⟩ hwR hJR hKsR hKtR hER
  -- Elliptic regularity: the weak solution `w_R + ξ` is a classical `C^ℓ` solution on `U_R`.
  obtain ⟨w', hw'ℓ, hw'F, hw'n⟩ :=
    exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal (hρ R) hp hpt hℓ hJR
      hKsR hKtR hwR hξn hξ
  refine ⟨w', hw'ℓ, hw'F, fun z ↦ (hw'n z).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (hER.trans (le_max_left _ _)) ((norm_nonneg ξ).trans hξn)

/-- *The Newton iteration along a family of approximate solutions.* Let {lean}`U` be an open set of
the plane with finite complement and {lean}`ρ` a weight of bounded geometry on it, such as the
cylindrical weights of the pair of pants $`S` and of the capped surface
$`\mathbb{C} \setminus \{1\}`. Let $`w_R`, for $`R` in a neighbourhood of $`\infty`, be maps
continuous on {lean}`U` whose $`t`-derivatives in the metric $`\rho (ds^2 + dt^2)` are bounded on
{lean}`U` by a constant {lean}`B'` independent of $`R`, and whose defects $`\rho^{-1/2} F_R(w_R)`
for Floer data $`(J, K_s^R, K_t^R)`, whose Hamiltonians may depend on $`R`, lie in
$`L^p(U, \rho ds dt)` with norm at most $`CF e^{-\kappa R}`, $`\kappa > 0`. Let $`2 < p < \infty`,
and let the data satisfy the bounds of the Newton iteration
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` uniformly in $`R`.
Suppose that for every large $`R` the linearized operator
$`D_{w_R} : W^{1,p}_0(U) \to L^p(U, \rho ds dt)` of the data at $`R` has a right inverse of norm at
most {lean}`C₁`. Then for every large $`R` there is $`\xi \in W^{1,p}_0(U)` of norm at most
$`C' e^{-\kappa R}` such that $`w_R + \xi` solves the Floer equation of the data at $`R` in jet
form, read in the orthonormal frame of the metric, almost everywhere on {lean}`U`. The pre-glued
pair of pants is such a family of approximate solutions, and so are the map pre-glued at the
recentred output end of the input-exchange family and the capped surface pre-glued at its input end.
-/
theorem exists_eventually_exists_norm_le_ae_floerConformal_add (ω : SymplecticForm V)
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ}
    (hκ : 0 < κ) (hw : ∀ᶠ R in atTop, ContinuousOn (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ)).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V U ρ p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure U ρ),
        (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          (J z (w R z + continuousValue p hρ ξ z)).toLinearMap
            ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
            (w R z + continuousValue p hρ ξ z) = 0 :=
  ω.exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry
    (J := fun _ ↦ J) (J' := fun _ ↦ J') (fun _ ↦ hρ) (.of_forall fun _ ↦ hU) hκ hp hpt
    (.of_forall fun _ ↦ le_rfl) hw hwB hF (.of_forall fun _ ↦ hJc) (.of_forall hGc)
    (.of_forall fun _ ↦ hJ'c) (.of_forall hG'c) (.of_forall fun _ ↦ hJC) (.of_forall fun _ ↦ hJ)
    (.of_forall fun _ ↦ hJ'K) (.of_forall fun _ ↦ hJ'L) (.of_forall hG) (.of_forall hG'K)
    (.of_forall hG'L) (.of_forall hKs) (.of_forall hKt) hQ

/-- *Classical solutions near a family of approximate solutions.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`, with
$`1 \le \mathcal{l} \le \infty`, let moreover the maps $`w_R` be of class $`C^{\mathcal{l}}` on
{lean}`U`, and on $`U \times V` the structures {lean}`J` of class $`C^{\mathcal{l}}` and, for every
$`R`, the Hamiltonians $`K_s^R`, $`K_t^R` of class $`C^{\mathcal{l}+1}`. Then for every large $`R`
there is a map {lean}`w`, of class $`C^{\mathcal{l}}` on {lean}`U`, which solves the Floer equation
$`\partial s w - X_{K_s^R}(w) + J(w) (\partial t w - X_{K_t^R}(w)) = 0` at every point of {lean}`U`
and lies within $`C' e^{-\kappa R}` of $`w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero (ω : SymplecticForm V)
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {w : ℝ → ℝ × ℝ → V}
    {B' CF κ : ℝ} (hκ : 0 < κ) (hw : ∀ᶠ R in atTop, ContDiffOn ℝ ℓ (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ)).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ univ))
    (hKsℓ : ∀ R, ContDiffOn ℝ (ℓ + 1) (uncurry (Ks R)) (U ×ˢ univ))
    (hKtℓ : ∀ R, ContDiffOn ℝ (ℓ + 1) (uncurry (Kt R)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w' : ℝ × ℝ → V, ContDiffOn ℝ ℓ w' U ∧
      (∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R)
        (Kt R) w' z = 0) ∧
      ∀ z, ‖w' z - w R z‖ ≤ C' * exp (-(κ * R)) :=
  ω.exists_eventually_exists_floerOperator_eq_zero_of_forall_hasBoundedGeometry
    (J := fun _ ↦ J) (J' := fun _ ↦ J') (fun _ ↦ hρ) (.of_forall fun _ ↦ hU) hℓ hκ hp hpt
    (.of_forall fun _ ↦ le_rfl) hw hwB hF (.of_forall fun _ ↦ hJℓ) (.of_forall hKsℓ)
    (.of_forall hKtℓ) (.of_forall fun _ ↦ hJ'c) (.of_forall hG'c) (.of_forall fun _ ↦ hJC)
    (.of_forall fun _ ↦ hJ) (.of_forall fun _ ↦ hJ'K) (.of_forall fun _ ↦ hJ'L)
    (.of_forall hG) (.of_forall hG'K) (.of_forall hG'L) (.of_forall hKs) (.of_forall hKt) hQ

/-- The radius of the Newton contraction, chosen once for a family: there is $`r > 0` with
$`2 c \Lambda r \le 1` for every $`c \le C_1`, where $`\Lambda = \|e\| (2 K + M \max(B', 0) + N)`
with $`e` the Sobolev embedding. -/
private theorem exists_pos_forall_two_mul_mul_le_one (hρ : HasBoundedGeometry U ρ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (K M N : ℝ≥0) (B' C₁ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ≤ C₁,
      2 * c * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B' 0 + N)) * r ≤ 1 := by
  set Λ := ‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B' 0 + N)
  refine ⟨1 / (2 * max C₁ 0 * Λ + 1), by positivity, fun c hc ↦ ?_⟩
  calc 2 * c * Λ * (1 / (2 * max C₁ 0 * Λ + 1))
      ≤ 2 * max C₁ 0 * Λ * (1 / (2 * max C₁ 0 * Λ + 1)) := by
        gcongr
        exact hc.trans (le_max_left _ _)
    _ ≤ 1 := by
        rw [mul_one_div]
        exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- *Transversality along a family of approximate solutions.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`, for an open
set {lean}`U` of the plane with finite complement and a weight {lean}`ρ` of bounded geometry on it,
there are $`C'` and $`r > 0` such that for every large $`R` the following hold, for the conformal
Floer section $`S_R` of the data at $`R` around $`w_R`
({name}`TauCeti.SymplecticForm.floerConformalSection`):

* at every $`y \in W^{1,p}_0(U)` with $`\|y\| \le r`, the derivative of $`S_R` has a bounded linear
  right inverse of norm at most $`2 C_1`, so it is onto;
* some $`\xi \in W^{1,p}_0(U)` with $`\|\xi\| \le C' e^{-\kappa R}` and $`\|\xi\| \le r` makes
  $`w_R + \xi` a solution of the Floer equation of the data at $`R` in jet form, as in
  {name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`.

The solutions $`w_R + y` in jet form are the zeros of $`y \mapsto c_R + S_R(y)`, with $`c_R` the
defect of $`w_R` ({name}`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`), whose
derivative is that of $`S_R`. So the solution given by the Newton iteration is a transversal zero,
and so is every zero within $`r` of $`0`; the radius $`r` and the bound on the right inverses do not
depend on $`R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) {w : ℝ → ℝ × ℝ → V}
    {B' CF κ : ℝ} (hκ : 0 < κ) (hw : ∀ᶠ R in atTop, ContinuousOn (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ)).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V U ρ p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
          (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)) y).comp
              Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V U ρ p, ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure U ρ),
          (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            (J z (w R z + continuousValue p hρ ξ z)).toLinearMap
              ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
            ω.floerConformalZerothOrder ρ
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
              (w R z + continuousValue p hρ ξ z) = 0 := by
  -- The Newton corrections of norm `O(e^{-κ R})`, and a radius `r` independent of `R`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floerConformal_add hρ hU hκ hw hwB hp
    hpt hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  obtain ⟨r, hr0, hrΛ⟩ := exists_pos_forall_two_mul_mul_le_one (V := V) hρ p K M N B' C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop C' hκ
  refine ⟨C', r, hr0, ?_⟩
  filter_upwards [hC', hQ, hw, hwB, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨ξ, hξn, hξ⟩ ⟨Q, hQR, hQn⟩ hwR hBR hRr
  refine ⟨fun y hy ↦ ?_, ξ, hξn, hξn.trans hRr.le, hξ⟩
  -- `‖y‖ ≤ r` is small against `‖Q‖ ≤ C₁` and the coefficient bounds.
  have hsmall := (mul_le_mul_of_nonneg_left hy (by positivity)).trans (hrΛ ‖Q‖ hQn)
  -- The right inverse `Q` of `D_{w_R}` gives one of the derivative of the section at `y`.
  obtain ⟨Q', hQ', hQ'n⟩ :=
    exists_rightInverse_fderiv_floerConformalSection_of_finite_compl hρ hU hp hpt hJc (hGc R) hJ'c
      (hG'c R)
      ((hwR.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous)
      hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR hsmall
  exact ⟨Q', hQ', hQ'n.trans (by gcongr)⟩

/-- *Near a family of approximate solutions, the solutions form a graph over the kernel.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`,
for an open set {lean}`U` of the plane with finite complement and a weight {lean}`ρ` of bounded
geometry on it, there is $`r > 0` such that for every large $`R` the linearized operator $`D_{w_R}`
of the data at $`R` has a right inverse $`Q` of norm at most {lean}`C₁` for which the solutions
$`w_R + \xi` of the Floer equation of the data at $`R` in jet form with $`\|\xi\| \le r` are
parametrized by their kernel components $`\xi - Q (D_{w_R} \xi) \in \ker D_{w_R}`:

* two such solutions $`w_R + \xi` and $`w_R + \eta` satisfy
  $`\|\xi - \eta\| \le 2 \|(\xi - Q (D_{w_R} \xi)) - (\eta - Q (D_{w_R} \eta))\|`, so a solution is
  determined by its kernel component;
* every $`k \in \ker D_{w_R}` with $`\|k\| \le r / 2` is the kernel component of such a solution.

The radius $`r` does not depend on $`R`. So every solution within $`r` of $`w_R` whose kernel
component has norm at most $`r / 2` is reached from the solution with kernel component $`0` by
moving its kernel component in $`\ker D_{w_R}`: this is the local form of the surjectivity of the
gluing map. -/
theorem exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) {w : ℝ → ℝ × ℝ → V}
    {B' CF κ : ℝ} (hκ : 0 < κ) (hw : ∀ᶠ R in atTop, ContinuousOn (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ)).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
        (ω.floerConformalW1pOperator U ρ p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V U ρ p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure U ρ),
            (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
              (J z (w R z + continuousValue p hρ ξ z)).toLinearMap
                ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
              ω.floerConformalZerothOrder ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hρ ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure U ρ),
            (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
              (J z (w R z + continuousValue p hρ η z)).toLinearMap
                ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
              ω.floerConformalZerothOrder ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p hρ η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator U ρ p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator U ρ p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) η))‖) ∧
        ∀ k : W1p V U ρ p,
          ω.floerConformalW1pOperator U ρ p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V U ρ p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure U ρ),
              (√(ρ z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
                (J z (w R z + continuousValue p hρ ξ z)).toLinearMap
                  ((√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
                ω.floerConformalZerothOrder ρ
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                  (w R z + continuousValue p hρ ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator U ρ p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) ξ) =
              k := by
  -- The radius `r` makes the contraction constant `‖Q‖ Λ r` at most `1 / 2`, and the defect
  -- `O(e^{-κ R})` is eventually small against it.
  obtain ⟨r, hr0, hrΛ⟩ := exists_pos_forall_two_mul_mul_le_one (V := V) hρ p K M N B' C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop (8 * max C₁ 0 * CF) hκ
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hF, hQ, hw, hwB, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨hFm, hFn⟩ ⟨Q, hQR, hQn⟩ hwR hBR hRr
  have hwm : AEStronglyMeasurable (w R) (areaMeasure U ρ) :=
    (hwR.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous
  have hQ₁ : ‖Q‖ ≤ max C₁ 0 := hQn.trans (le_max_left _ _)
  have hQΛ := hrΛ ‖Q‖ hQn
  refine ⟨Q, hQR, hQn, fun ξ η hξ hη hξF hηF ↦ ?_, fun k hk hkr ↦ ?_⟩
  · -- Two solutions in the ball of radius `r` are compared through their kernel components.
    have h := one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl hρ hU
      hp hpt hJc (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R)
      (hKt R) Q hξ hη hξF hηF
    nlinarith [norm_nonneg (ξ - η)]
  · -- The defect is small against `r`, so the kernel element `k` is attained.
    have hc : 8 * ‖Q‖ * (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
          (w R) z) p (areaMeasure U ρ)).toReal ≤ r :=
      calc _ ≤ 8 * max C₁ 0 * (CF * exp (-(κ * R))) := by gcongr
        _ = 8 * max C₁ 0 * CF * exp (-(κ * R)) := by ring
        _ ≤ r := hRr.le
    obtain ⟨ξ, hξk, hξF, hξ⟩ :=
      exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl hρ hU hp hpt hJc
        (hGc R) hJ'c (hG'c R) hwm hBR hJC hJ hJ'K hJ'L (hG R) (hG'K R) (hG'L R) (hKs R) (hKt R) hQR
        hFm hk hkr (r := r / 2) (by linarith) (by nlinarith [norm_nonneg Q])
    refine ⟨ξ, ?_, hξF, hξ⟩
    calc ‖ξ‖ = ‖(ξ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ r := by linarith

/-- The linearized operators along a family of approximate solutions are bounded uniformly in the
gluing parameter, for Floer data $`(J, K_s^R, K_t^R)` whose Hamiltonians may depend on it: their
coefficient fields are bounded by the bounds on {lean}`J`, on the derivatives {lean}`J'` and
$`G'_R`, and on $`\rho^{-1/2} \partial t w_R`. -/
private theorem eventually_norm_floerConformalW1pOperator_apply_le (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {w : ℝ → ℝ × ℝ → V} {B' : ℝ} (hw : ∀ᶠ R in atTop, ContinuousOn (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L)
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) :
    ∀ᶠ R in atTop, ∀ y : W1p V U ρ p,
      ‖ω.floerConformalW1pOperator U ρ p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (Ks R) (Kt R) (w R) y‖ ≤ (1 + max CJ 0 + (K * max B' 0 + L)) * ‖y‖ := by
  have hS := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  filter_upwards [hw, hwB] with R hwR hBR y
  exact ω.norm_floerConformalW1pOperator_apply_le hρ hJc hJ'c (hG'c R)
    ((hwR.aestronglyMeasurable hρ.isOpen.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous)
    (fun z y ↦ (hJC z y).trans (le_max_left _ _)) hJ hJ'K (hG R) (hG'K R) (hKs R) (hKt R)
    (hS.mono fun z hz ↦ (hBR z hz).trans (le_max_left _ _)) y

/-- *Solutions converging to a family of approximate solutions are eventually glued solutions.* Let
{lean}`U` be an open set of the plane with finite complement and {lean}`ρ` a weight of bounded
geometry on it on which every map of class $`C^2` with an orthonormal jet in $`L^p(U, \rho ds dt)`
has the class of that jet in $`W^{1,p}_0(U)`, as for the cylindrical weights of the pair of pants
$`S`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion")}`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal`)
and of the capped surface $`\mathbb{C} \setminus \{1\}`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Exhaustion")}`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_cappedDomain`).
Let $`2 < p < \infty`, and let $`w_R` be a family of approximate solutions of the Floer data
$`(J, K_s^R, K_t^R)` on {lean}`U`, under the hypotheses of
{name}`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`, with $`w_R` of
class $`C^2` on {lean}`U` for every large {lean}`R`. Let $`u_k` be maps of class $`C^2` on {lean}`U`
and $`R_k \to \infty` gluing parameters such that each $`u_k` solves the Floer equation of the data
at $`R_k` on {lean}`U`, and the orthonormal jets of $`u_k - w_{R_k}` eventually lie in
$`L^p(U, \rho ds dt)`, with $`L^p` norms tending to zero.

Then there is $`r > 0`, the radius of the local surjectivity of gluing, such that for every
$`\varepsilon > 0` and every large $`k` the following holds for some right inverse $`Q` of the
linearized operator $`D_{w_{R_k}}` of the data at $`R_k`, of norm at most {lean}`C₁`. The class
$`\xi \in W^{1,p}_0(U)` of the orthonormal jet of $`u_k - w_{R_k}` has norm at most $`\varepsilon`,
its kernel component $`\xi - Q(D_{w_{R_k}}(\xi))` has norm at most $`\varepsilon`, $`w_{R_k} + \xi`
solves the Floer equation of the data at $`R_k` in the orthonormal frame, and $`\xi` is the only
such solution of norm at most $`r` with that kernel component. For $`\varepsilon \le r / 2`, $`u_k`
is thus the solution that the gluing construction attaches to a kernel element of norm at most
$`r / 2`. It uses that $`D_{w_R}` is bounded uniformly in {lean}`R`, by the bound on
$`\rho^{-1/2} \partial t w_R`
({name}`TauCeti.SymplecticForm.norm_floerConformalW1pOperator_apply_le`). -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    (ω : SymplecticForm V) (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpt : p ≠ ∞)
    (hmem : ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 2 ξ U →
      ∀ hj : MemLp (orthonormalJet ρ ξ) p (areaMeasure U ρ),
        hj.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ p)
    {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ) (hw : ∀ᶠ R in atTop, ContDiffOn ℝ 2 (w R) U)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure U ρ)).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (U ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (ω.floerConformalW1pOperator U ρ p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) U)
    (huF : ∀ k, ∀ z ∈ U,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
        (u k) z = 0)
    (huj : ∀ᶠ k in l, MemLp (orthonormalJet ρ (u k - w (R k))) p (areaMeasure U ρ))
    (hulim : Tendsto (fun k ↦ eLpNorm (orthonormalJet ρ (u k - w (R k))) p (areaMeasure U ρ)) l
      (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
        (ω.floerConformalW1pOperator U ρ p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (w (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V U ρ p,
          (ξ : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
            orthonormalJet ρ (u k - w (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator U ρ p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (w (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure U ρ),
            (√(ρ z))⁻¹ • fderiv ℝ (w (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
              (J z (w (R k) z + continuousValue p hρ ξ z)).toLinearMap
                ((√(ρ z))⁻¹ • fderiv ℝ (w (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
              ω.floerConformalZerothOrder ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                (w (R k) z + continuousValue p hρ ξ z) = 0) ∧
          ∀ η : W1p V U ρ p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure U ρ),
              (√(ρ z))⁻¹ • fderiv ℝ (w (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
                (J z (w (R k) z + continuousValue p hρ η z)).toLinearMap
                  ((√(ρ z))⁻¹ • fderiv ℝ (w (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
                ω.floerConformalZerothOrder ρ
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                  (w (R k) z + continuousValue p hρ η z) = 0) →
            η - Q (ω.floerConformalW1pOperator U ρ p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (w (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator U ρ p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (w (R k)) ξ) →
            η = ξ := by
  have hwc : ∀ᶠ R in atTop, ContinuousOn (w R) U := hw.mono fun _ h ↦ h.continuousOn
  -- The radius `r` and the right inverses of the local surjectivity of gluing.
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
      hρ hU hκ hwc hwB hp hpt hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  -- The operators `D_{w_R}` are bounded uniformly in `R`, by `b`.
  have hb := ω.eventually_norm_floerConformalW1pOperator_apply_le hρ.isWeight hwc hwB p hJc hJ'c
    hG'c hJC hJ hJ'K hG hG'K hKs hKt
  set b := 1 + max CJ 0 + (K * max B' 0 + L)
  have hb0 : 0 ≤ b := by positivity
  -- Beyond `R₀` every `w_R` is `C²` on `U`.
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hw
  have hmax : ∀ᶠ k in l, max R₀ (R k) = R k :=
    (hR.eventually (eventually_ge_atTop R₀)).mono fun k hk ↦ max_eq_right hk
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  set c := 1 + max C₁ 0 * b with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [le_max_right C₁ 0]
  set δ := min r (ε / c)
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  -- The classes `ξ_k ∈ W^{1,p}_0(U)` of the jets of `u_k - w_{R_k}` eventually have `‖ξ_k‖ ≤ δ`.
  have hsmall := eventually_exists_ae_eq_orthonormalJet_and_norm_le
    (f := fun k ↦ u k - w (max R₀ (R k)))
    (fun k ↦ hmem _ ((hu k).sub (hR₀ _ (le_max_left _ _))))
    ((huj.and hmax).mono fun k ⟨h, hk⟩ ↦ by simpa only [hk] using h)
    (hulim.congr' (hmax.mono fun k hk ↦ by simp only [hk])) hδ
  filter_upwards [hsmall, hmax, hR.eventually hev, hR.eventually hb] with k ⟨ξk, hkae, hk⟩ hkm
    ⟨Q, hQR, hQn, hinj, _⟩ hbk
  simp only [hkm] at hkae
  -- `u_k` is the solution `w_{R_k} + ξ_k` in the orthonormal frame.
  have hwd (f : ℝ × ℝ → V) (hf : ContDiffOn ℝ 2 f U) : ∀ z ∈ U, DifferentiableAt ℝ f z :=
    fun z hz ↦
    (hf.contDiffAt (hρ.isWeight.isOpen.mem_nhds hz)).differentiableAt two_ne_zero
  have hξF := ae_floerConformal_add_of_floerOperator_eq_zero hρ hp hpt
    (hwd _ (hR₀ _ (hkm ▸ le_max_left _ _))) (hwd _ (hu k)) (huF k) hkae
  refine ⟨Q, hQR, hQn, ξk, hkae, ?_, ?_, hξF, fun η hη hηF hηk ↦ ?_⟩
  · exact hk.trans ((min_le_right _ _).trans (div_le_self hε.le hc1))
  · -- The kernel component is at most `(1 + ‖Q‖ b) ‖ξ_k‖ ≤ c δ ≤ ε`.
    calc _ ≤ c * ‖ξk‖ :=
          norm_sub_apply_le_of_opNorm_le_of_norm_le Q (hQn.trans (le_max_left _ _)) (hbk _)
      _ ≤ c * δ := mul_le_mul_of_nonneg_left hk (by linarith)
      _ ≤ c * (ε / c) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · -- Two solutions in the ball of radius `r` with equal kernel components agree.
    have hle := hinj η ξk hη (hk.trans (min_le_left _ _)) hηF hξF
    rw [hηk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

end TauCeti.SymplecticForm
