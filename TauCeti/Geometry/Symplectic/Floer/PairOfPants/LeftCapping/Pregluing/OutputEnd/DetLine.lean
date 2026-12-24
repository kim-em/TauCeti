/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line along the capped surface pre-glued at its recentred output end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at $`0`, on the capped surface $`\mathbb{C} \setminus \{1\}`
({name}`TauCeti.Floer.cappedDomain`), in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, with the cylindrical weight of the capped surface
({name}`TauCeti.Floer.cappedCylindricalWeight`). For $`0 \le c \le 1` the output end of the member
$`c` is the output end of the pair of pants recentred at $`c`, read in the chart
$`\zeta \mapsto \varphi'_{\infty}(\zeta) + (c, 0)`, and far out there its Floer data are a family
$`J_{\infty}(t)` of almost complex structures and the pair-of-pants datum $`H_{\infty}(t) dt`. At
the boundary of a one-dimensional moduli space of the family, a solution $`u` on the capped surface
breaks off a Floer cylinder $`v` at the recentred output end, and counting these moduli spaces with
signs needs the orientation of the glued solutions near the broken configuration $`(u, v)` to be the
product of the orientations of the pieces. Orientations of moduli spaces are orientations of the
determinant lines of their linearized operators, so the product is an isomorphism

$`\det D_u \otimes \det D_v \simeq \det D_w`

for the realizations
$`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \to L^2(\mathbb{C} \setminus \{1\}, V)` (for the
cylindrical weight of the capped surface), $`D_v : W^{1,2}(\mathbb{R} \times S^1, V) \to L^2` and
$`D_w` along a map $`w` glued from $`u` and $`v` at the recentred output end, such as the pre-glued
map $`w_R = \operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)`
({name}`TauCeti.Floer.preglueAffineEnd`).

* *The isomorphism.* For regular pieces, $`D_u` and $`D_v` onto, it is the gluing isomorphism of
  determinant lines at the end of a band chart,
  {name}`TauCeti.SymplecticForm.preglueEndDetLineEquiv`, for the band chart of the recentred output
  end ({name}`TauCeti.Floer.cappedOutputBandChart`), its far-end transfer
  ({name}`TauCeti.Floer.cappedOutputFarEndTransfer`) and the rotation of the end chart at $`\infty`.
  It takes as a hypothesis that the pregluing of the kernels at the gluing parameter $`R` followed
  by the projection $`p \mapsto p - Q(D_w(p))` along a right inverse $`Q` of $`D_w` is a bijection
  $`\ker D_u \times \ker D_v \simeq \ker D_w`, as it is along $`w_R` for long necks (by the
  bijectivity statement for the kernel gluing maps along the pre-glued map on the capped surface).
  Read through the kernels, it is the exterior product transported along the gluing of kernels
  ({name}`TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueEndDetLineEquiv`), and for a rigid
  $`u` the glued orientation is the exterior product of the glued kernel vectors of the cylinder
  ({name (full := TauCeti.SymplecticForm.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero)}`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero`).
  For an index-one cylinder, $`\ker D_v` is spanned by the infinitesimal translation
  $`\partial s v`, whose glued vector spans $`\ker D_{w_R}`
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Kernel")}`TauCeti.SymplecticForm.exists_forall_eventually_ker_preglueAffineEnd_eq_span_singleton_of_cappedDomain`).
* *Independence of the right inverse*, in the namespace {name}`TauCeti.SymplecticForm`, by
  {forward (full := TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul_of_cappedDomain)}`eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul_of_cappedDomain`
  along $`w_R`: with Floer data on the capped surface equal to the pair-of-pants datum far out on
  the recentred output end and a Floer cylinder $`v` of $`H_{\infty}`, for every bound $`C_1` and
  every large $`R`, the isomorphisms built from two right inverses of $`D_{w_R}` of norm at most
  $`C_1` differ by a positive factor. Since right inverses of norm bounded independently of $`R`
  exist, the glued orientation is well defined for long necks. It follows from the band-chart
  statement
  {name}`TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`
  for {forward_lean}`TauCeti.Floer.cappedOutputBandChart c`, applied to the coefficient fields of
  $`D_u`, of $`D_v` read in the end chart and of $`D_{w_R}`, which satisfy its hypotheses by
  {name (full := TauCeti.SymplecticForm.exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain)}`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`,
  through the zero-stabilizer reduction
  {name}`TauCeti.SymplecticForm.exists_comp_eq_id_coprod_zero_of_comp_eq_id` and
  {name}`TauCeti.SymplecticForm.exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv`.

This is the counterpart for the recentred output end of the statement at the input end of the capped
surface,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd.DetLine")}`TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_cappedDomain`,
and for the capped surface of the statement at the recentred output end of the pair of pants,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.DetLine")}`TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul`.

## Main results

* In {name}`TauCeti.SymplecticForm`, the theorem
  {forward (full := TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul_of_cappedDomain)}`eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul_of_cappedDomain`
  states that for long necks the glued orientation along the capped surface pre-glued at its
  recentred output end does not depend on the right inverse.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *For long necks the glued orientation at the recentred output end of the capped surface does not
depend on the right inverse.* Let $`0 \le c \le 1`. Let {lean}`u` be a $`C^1` map on the capped
surface $`\mathbb{C} \setminus \{1\}` solving, far out on the output end recentred at {lean}`c`, the
Floer equation of Floer data equal there to the pair-of-pants datum with the structures
$`J_{\infty}(t)`, and converging there exponentially to a one-periodic orbit {lean}`x` of
$`H_{\infty}`. Let {lean}`v` be a Floer cylinder of $`H_{\infty}` breaking off at {lean}`x`, and let
$`D_u` and $`D_v` have bounded right inverses $`Q_u` and $`Q_v`, as for regular pieces. Fix a bound
{lean}`C₁`. For every large gluing parameter $`R` and any two right inverses $`Q` and $`Q'` of the
linearized operator $`D_{w_R}` along
$`w_R = \operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` with $`\|Q\| \le C_1` and
$`\|Q'\| \le C_1`, the gluing isomorphisms $`\det D_u \otimes \det D_v \simeq \det D_{w_R}` built
from $`Q` and from $`Q'` ({name}`TauCeti.SymplecticForm.preglueEndDetLineEquiv` for
{lean}`TauCeti.Floer.cappedOutputBandChart c`, {name}`TauCeti.Floer.cappedOutputFarEndTransfer` and
the end $`\infty`) differ by a positive factor, so they carry an orientation of
$`\det D_u \otimes \det D_v` to the same orientation of $`\det D_{w_R}`. Here $`h` and $`h'` are the
bijectivity of the kernel gluing maps along $`Q` and $`Q'`, which the isomorphisms take as
hypotheses; it holds for every large $`R` and every such right inverse (by the bijectivity statement
for the kernel gluing maps along the pre-glued map on the capped surface), and such right inverses
exist for a suitable {lean}`C₁` and every large $`R` (the existence statement for bounded right
inverses of the Floer conformal Sobolev operator with the suffix naming
{name}`TauCeti.Floer.preglueAffineEnd` and {name}`TauCeti.Floer.cappedDomain`). -/
theorem
eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain))
    {Qu : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator cappedDomain
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ a : ℝ, 0 < a ∧ ∀ t,
            preglueEndDetLineEquiv ω inf (cappedOutputBandChart c)
                (cappedOutputFarEndTransfer hc₀ hc₁)
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJe hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ'
                h' t =
              a • preglueEndDetLineEquiv ω inf (cappedOutputBandChart c)
                (cappedOutputFarEndTransfer hc₀ hc₁)
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJe hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ
                h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain ω
      hH hHs hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux'
      hvx' hdvx' hM
  -- The bound on the transfer along the recentred output end.
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (V := V) hc₀ hc₁
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff cappedDomain
    cappedCylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJe hv hvB
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  obtain ⟨⟨_, hQ₁⟩, _, hQ₂⟩ := exists_comp_eq_id_coprod_zero_of_comp_eq_id ω inf
    (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJe hv hvB hQu hQv
  -- The independence of the right inverse at the end of the band chart of the recentred output
  -- end, for the coefficient fields of `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    (cappedOutputBandChart c).exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
    (Tr := cappedOutputFarEndTransfer hc₀ hc₁) (a := 2) (T := 0)
    measurable_cappedCylindricalWeight (contDiff_cappedOutputBandChart_chart c)
    (fun _ _ hK ↦ exists_forall_le_fst_cappedOutputBandChart_chart_notMem c hK)
    (coe_cappedOutputFarEndTransfer hc₀ hc₁)
    (memLp_transferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ le_rfl) (hτ 1 le_rfl)
    (fun _ hζ ↦ transferCoeff_cappedOutputBandChart_endCutoff_of_add_one_le (by linarith))
    (fun _ hζ ↦ one_le_cappedOutputBandChart_scale_mul_sqrt hc₀ hc₁ (by linarith)) hM hN
    (by simpa only [cappedOutputBandChart_chart] using hMG) hNG
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  simp only [cappedOutputBandChart_chart, cappedOutputBandChart_bandCoord,
    endBandCoord_apply] at hR₀
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  exact exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv ω inf _ _ _ hJe hv
    hvB _ _ R hQ hQ' (hR₀ R hR _ hM' hMB hcore hend _ _
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω (cappedOutputBandChart c) R hQ)
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω (cappedOutputBandChart c) R hQ')
      (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])) h h'

end TauCeti.SymplecticForm
