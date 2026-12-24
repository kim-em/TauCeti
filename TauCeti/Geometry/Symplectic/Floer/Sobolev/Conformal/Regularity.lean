/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.ZeroSet
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.RealCoordinates
import TauCeti.Analysis.Sobolev.Conformal.Regularity
import TauCeti.Analysis.Sobolev.Conformal.WeakDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak solutions of the Floer equation for a conformal metric are classical

Let $`(V, \omega)` be a finite-dimensional symplectic vector space,
$`U \subseteq \mathbb{R} \times \mathbb{R}` open with a conformal weight $`\rho` of bounded
geometry, and $`(J, K_s, K_t)` Floer data on $`U`, with Floer operator
$`F(u) = \partial s u - X_{K_s}(u) + J(u) (\partial t u - X_{K_t}(u))`. For the pair of pants
$`\mathbb{C} \setminus \{0, 1\}` and for the plane, with their cylindrical weights, the solutions of
$`F(u) = 0` are the pairs of pants of the pair-of-pants product and the PSS planes. Solutions are
sought as $`u = w + \xi` near a reference map $`w`, with an increment $`x = (\xi, \xi_s, \xi_t)` in
$`W^{1,p}_0(U, V)`, $`2 < p < \infty`, solving the Floer equation in the orthonormal frame of the
metric $`\rho (ds^2 + dt^2)` almost everywhere,

$`\rho^{-1/2} \partial s w + \xi_s + J(u) (\rho^{-1/2} \partial t w + \xi_t) + \rho^{-1/2} G(u) = 0`,
$`G = -X_{K_s} - J X_{K_t}`.

This is the form in which the Newton iteration produces solutions
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton")}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`),
with $`w` an approximate solution such as a pre-glued map. When $`w` is itself a solution, these are
the zeros of the conformal Floer section {name}`TauCeti.SymplecticForm.floerConformalSection` around
$`w` ({name}`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`). This file shows that
they are classical solutions, as regular as the data, as
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet` does for the Floer section of
the cylinder.

* *Regularity.* If $`w` is $`C^1` and $`J` of class $`C^{\mathcal{l}}` and $`K_s`, $`K_t` of class
  $`C^{\mathcal{l}+1}` on $`U`, and $`J(z, u z)^2 = -1`, then every such $`u = w + \xi` is of class
  $`C^{\mathcal{l}}` on $`U`
  ({forward}`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`), in
  particular smooth for smooth data. The weak derivatives of $`\xi` on $`U` are $`\sqrt{\rho} \xi_s`
  and $`\sqrt{\rho} \xi_t` ({name}`TauCeti.ConformalSobolev.hasWeakFDerivOn_continuousValue`),
  locally in $`L^p`, so $`u` is a weak solution of the quasilinear equation
  $`\partial s u + J(z, u) \partial t u + G(z, u) = 0` on $`U`, with $`G` of class
  $`C^{\mathcal{l}}` on $`U \times V`
  ({name}`TauCeti.SymplecticForm.contDiffOn_uncurry_floerZerothOrder`), and interior elliptic
  bootstrapping ({name}`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`) applies. The data
  only need to be regular on $`U`, not at the punctures of the domain, and $`w` need not solve the
  Floer equation: multiplying the equation by $`\sqrt{\rho}` turns it into the weak equation
  ({name}`TauCeti.SymplecticForm.inv_sqrt_smul_floer_eq_zero_iff`), and only the $`C^1` regularity
  of $`w` enters the weak derivative of $`u`.
* *Classical solutions.* Such a map $`u` then solves the Floer equation at every point of $`U`
  ({forward (full := TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal)}`floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal`,
  in the namespace {name}`TauCeti.SymplecticForm`), already for $`C^1` data: its classical
  derivative agrees almost everywhere with its weak one, so the equation holds almost everywhere on
  $`U`, and the Floer operator of a $`C^1` map is continuous. For a family of complex structures and
  an increment of norm at most $`\varepsilon`, this gives a classical solution within
  $`\|\iota\| \varepsilon` of $`w` at every point, $`\iota` the continuous-representative map
  ({forward (full := TauCeti.SymplecticForm.exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal)}`exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal`,
  in the namespace {name}`TauCeti.SymplecticForm`), the form in which the gluing theorems use it.
  Conversely, a classical solution $`u'` differentiable on $`U` is the solution $`w + \xi` in the
  orthonormal frame for the element $`x` of $`W^{1,p}_0(U, V)` represented by the orthonormal jet of
  $`u' - w` ({forward}`TauCeti.SymplecticForm.ae_floerConformal_add_of_floerOperator_eq_zero`), the
  form in which solutions near a pre-glued map are compared with the glued ones.
* *Zeros of the conformal Floer section.* In particular, around a solution $`w` the zeros of
  {name (full := TauCeti.SymplecticForm.floerConformalSection)}`floerConformalSection`, such as
  those in the charts of
  {name}`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_floerConformalSection_eq_zero`,
  are $`C^{\mathcal{l}}` classical Floer solutions
  ({forward}`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero`,
  {forward (full := TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_floerConformalSection_eq_zero)}`floerOperator_add_continuousValue_eq_zero_of_floerConformalSection_eq_zero`),
  not merely weak ones.
* *The kernel of the linearized operator.* An element $`x = (\sqrt{\rho} \xi, \xi_s, \xi_t)` of the
  kernel of the realization $`D : W^{1,2}_0(U, V) \to L^2(U, V)` of the linearized operator
  ({name}`TauCeti.SymplecticForm.floerConformalSobolevOperator`) has a $`C^1` representative of
  $`\xi` solving $`\partial s \xi + J \partial t \xi + C \xi = 0` on $`U` when $`J` is $`C^2` and
  the zeroth-order part $`C` is $`C^1` on $`U`
  ({name}`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`), with
  $`\int_U \rho \|\xi\|^2 = \|\sqrt{\rho} \xi\|^2 < \infty`, and $`x` is determined by $`\xi`. So
  $`D` is injective as soon as such classical solutions vanish
  ({forward}`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_of_eqOn_zero`); this is
  how the kernels of model operators are computed.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B.4, on elliptic bootstrapping for the zeros of Fredholm sections in $`W^{1,p}`.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on the $`W^{1,p}` setting of the Floer equation.
-/

public section

open MeasureTheory Filter Function Set TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-! ### Solutions in the orthonormal frame -/

/-- The Floer equation in the orthonormal frame, almost everywhere for the area measure, is the weak
Floer equation almost everywhere on {lean}`U` for Lebesgue measure, with the weak derivatives
$`\sqrt{\rho} \xi_s`, $`\sqrt{\rho} \xi_t` of the increment. -/
private theorem ae_floer_of_ae_floerConformal (hρ : HasBoundedGeometry U ρ)
    {x : ConformalSobolev.W1p V U ρ p}
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0) :
    ∀ᵐ z ∂volume.restrict U,
      fderiv ℝ w z (1, 0) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p hρ x z) +
        J z (w z + continuousValue p hρ x z)
          (fderiv ℝ w z (0, 1) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p hρ x z)) = 0 := by
  refine hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le ?_
  filter_upwards [h, ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z hz hzU
  rw [floerConformalZerothOrder_def, floerZerothOrder_def] at hz
  exact (inv_sqrt_smul_floer_eq_zero_iff (hρ.isWeight.pos z hzU) _ _ _ _ _ _ _).1 hz

/-- *Classical solutions are solutions in the orthonormal frame.* Let $`2 < p < \infty` and let
{lean}`ρ` have bounded geometry on {lean}`U`. Let {lean}`w` and {lean}`u'` be differentiable at
every point of {lean}`U`, and let {lean}`u'` solve the Floer equation on {lean}`U`. If
$`x \in W^{1,p}_0(U, V)` is represented by the orthonormal jet of $`u' - w`, then $`u' = w + \xi`,
for $`\xi` the continuous representative of {lean}`x`, solves the Floer equation in the orthonormal
frame around {lean}`w`,
$`\rho^{-1/2} \partial s w + \xi_s + J(u') (\rho^{-1/2} \partial t w + \xi_t) + \rho^{-1/2} G(u') = 0`,
almost everywhere for the area measure. This is the converse of
{forward}`TauCeti.SymplecticForm.floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal`. -/
theorem ae_floerConformal_add_of_floerOperator_eq_zero (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) {u' : ℝ × ℝ → V} (hw : ∀ z ∈ U, DifferentiableAt ℝ w z)
    (hu' : ∀ z ∈ U, DifferentiableAt ℝ u' z) (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt u' z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hx : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      orthonormalJet ρ (u' - w)) :
    ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  filter_upwards [hx, fst_ae_eq_continuousValue hρ hp hpt x,
    ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z hz hcv hzU
  -- The continuous representative of `x` at `z` is `u' z - w z`, so `w z + ξ z = u' z`.
  have hu'z : w z + continuousValue p hρ x z = u' z := by
    rw [← hcv, hz, orthonormalJet_apply, Pi.sub_apply, add_sub_cancel]
  have h := hF z hzU
  rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq] at h
  rw [hu'z, hz, orthonormalJet_apply, floerConformalZerothOrder_def, floerZerothOrder_def,
    inv_sqrt_smul_floer_eq_zero_iff (hρ.isWeight.pos z hzU)]
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.isWeight.pos z hzU)).ne'
  simpa only [fderiv_sub (hu' z hzU) (hw z hzU), smul_smul, mul_inv_cancel₀ hs, one_smul,
    sub_apply, add_sub_cancel] using h

/-- *Solutions in the orthonormal frame are as regular as the data.* Let $`2 < p < \infty`, let
{lean}`ρ` have bounded geometry on {lean}`U` and $`\mathcal{l} \le \infty`. Let {lean}`w` be $`C^1`
on {lean}`U`, {lean}`J` of class $`C^{\mathcal{l}}` and $`K_s`, $`K_t` of class $`C^{\mathcal{l}+1}`
jointly on $`U \times V`. If $`u = w + \xi`, for $`x = (\xi, \xi_s, \xi_t) \in W^{1,p}_0(U, V)` with
$`\xi` its continuous representative, satisfies $`J(z, u z)^2 = -1` and solves the Floer equation in
the orthonormal frame,
$`\rho^{-1/2} \partial s w + \xi_s + J(u) (\rho^{-1/2} \partial t w + \xi_t) + \rho^{-1/2} G(u) = 0`,
almost everywhere for the area measure, as the solutions of the Newton iteration
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton")}`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`
do, then $`u` is of class $`C^{\mathcal{l}}` on {lean}`U`. The reference map {lean}`w` need not
solve the Floer equation: it is any $`C^1` map, such as a pre-glued map. -/
theorem contDiffOn_add_continuousValue_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ 1 w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValue p hρ x z) U := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUo := hρ.isWeight.isOpen
  -- The weak derivative of `u = w + ξ` on `U` is `Dw + Dξ`, locally in `Lᵖ`.
  have hDu := (hw.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hUo⟩)).add
    (ConformalSobolev.hasWeakFDerivOn_continuousValue hρ hp hpt x)
  have hDuloc := (hw.continuousOn_fderiv_of_isOpen hUo le_rfl).memLpLoc.add
    (ConformalSobolev.memLpLoc_fst_smulRight_add_snd_smulRight_of_mem_W1p hρ.isWeight x)
  -- The bootstrap takes the coefficient `J` in the unfolded form `fun y ↦ J y.1 y.2`.
  have hJ' : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ J y.1 y.2) (U ×ˢ Set.univ) := by
    rwa [uncurry_def] at hJ
  -- `u` solves `∂s u + J(z, u) ∂t u + G(z, u) = 0` weakly on `U`.
  refine contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero hp (Ω := ⟨U, hUo⟩)
    (hUo.prod isOpen_univ) hJ' (ω.contDiffOn_uncurry_floerZerothOrder hUo hJ hKs hKt)
    (hw.continuousOn.add (continuousValue p hρ x).continuous.continuousOn)
    (fun z hz ↦ ⟨hz, Set.mem_univ _⟩) hDu hDuloc
    (hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le hJ2) ?_
  filter_upwards [ae_floer_of_ae_floerConformal hρ h] with z hz
  rw [← hz, floerZerothOrder_def]
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero,
    zero_add, map_add, map_sub]
  abel

/-- *Solutions in the orthonormal frame are classical solutions.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal` for $`C^1` data,
that is {lean}`J` of class $`C^1` and $`K_s`, $`K_t` of class $`C^2` jointly on $`U \times V`, the
$`C^1` map $`u = w + \xi` solves the Floer equation
$`\partial s u - X_{K_s}(u) + J(z, u) (\partial t u - X_{K_t}(u)) = 0` at every point of {lean}`U`.
-/
theorem floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJ : ContDiffOn ℝ 1 (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ 1 w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p hρ x z) z = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUo := hρ.isWeight.isOpen
  set ξ := continuousValue p hρ x
  set u : ℝ × ℝ → V := fun z ↦ w z + ξ z
  have hu : ContDiffOn ℝ 1 u U :=
    contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hJ hKs hKt hw hJ2 h
  have hξ : ContDiffOn ℝ 1 (ξ : ℝ × ℝ → V) U :=
    (hu.sub hw).congr fun z _ ↦ by simp [u]
  -- The classical derivative of `ξ` is its weak derivative, whose components are `√ρ ξ_s` and
  -- `√ρ ξ_t`, so the Floer equation holds almost everywhere on `U`.
  have hDeq := (hξ.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hUo⟩)).ae_eq
    (ConformalSobolev.hasWeakFDerivOn_continuousValue hρ hp hpt x)
  have hFae : ∀ᵐ z ∂volume.restrict U, ω.floerOperator J Ks Kt u z = 0 := by
    filter_upwards [ae_floer_of_ae_floerConformal hρ h, hDeq,
      ae_restrict_mem hUo.measurableSet]
      with z hz hDz hzU
    rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
      fderiv_fun_add ((hw.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hzU))
        ((hξ.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hzU)),
      add_apply, add_apply, hDz]
    refine Eq.trans ?_ hz
    simp [u, ξ]
  -- The Floer operator of the `C¹` map `u` is continuous on `U`, so it vanishes everywhere there.
  have hd := hu.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hpt' : ContinuousOn (fun z : ℝ × ℝ ↦ (z, u z)) U := continuousOn_id.prodMk hu.continuousOn
  have hmaps : Set.MapsTo (fun z : ℝ × ℝ ↦ (z, u z)) U (U ×ˢ Set.univ) :=
    fun z hz ↦ ⟨hz, Set.mem_univ _⟩
  have hFc : ContinuousOn (ω.floerOperator J Ks Kt u) U :=
    (((hd.clm_apply continuousOn_const).add ((hJ.continuousOn.comp hpt' hmaps).clm_apply
      (hd.clm_apply continuousOn_const))).add
        ((ω.contDiffOn_uncurry_floerZerothOrder hUo hJ hKs hKt).continuousOn.comp hpt' hmaps)).congr
      fun z _ ↦ floerOperator_eq_add_floerZerothOrder ω J Ks Kt u z
  exact Measure.eqOn_open_of_ae_eq hFae hUo hFc continuousOn_const hz

/-- *Small weak solutions give nearby classical solutions.* Let $`2 < p < \infty`, let {lean}`ρ`
have bounded geometry on {lean}`U` and $`1 \le \mathcal{l} \le \infty`, and let {lean}`J` be a
family of complex structures on {lean}`V`, of class $`C^{\mathcal{l}}` jointly on $`U \times V` as
operators, with $`K_s`, $`K_t` of class $`C^{\mathcal{l}+1}` there. Let {lean}`w` be of class
$`C^{\mathcal{l}}` on {lean}`U`. If $`x = (\xi, \xi_s, \xi_t) \in W^{1,p}_0(U, V)` has norm at most
{lean}`ε` and $`w + \xi`, for $`\xi` the continuous representative, solves the Floer equation in the
orthonormal frame almost everywhere for the area measure, then there is a map of class
$`C^{\mathcal{l}}` on {lean}`U` which solves the Floer equation at every point of {lean}`U` and lies
within $`\|\iota\| \varepsilon` of {lean}`w` at every point, where $`\iota` is the
continuous-representative map {name}`TauCeti.ConformalSobolev.continuousValue`. This is the form in
which gluing by the Newton iteration produces classical solutions near a pre-glued map {lean}`w`. -/
theorem exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {x : ConformalSobolev.W1p V U ρ p} {ε : ℝ} (hx : ‖x‖ ≤ ε)
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          (J z (w z + continuousValue p hρ x z)).toLinearMap
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
          (w z + continuousValue p hρ x z) = 0) :
    ∃ u : ℝ × ℝ → V, ContDiffOn ℝ ℓ u U ∧
      (∀ z ∈ U,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0) ∧
      ∀ z, ‖u z - w z‖ ≤ ‖continuousValue (V := V) p hρ‖ * ε := by
  have hJ2 (z : ℝ × ℝ) (y : V) := (J z y).toContinuousLinearMap_mul_self
  -- The regularity theorems apply `J` as a continuous linear map.
  have h' := h.mono fun z hz ↦ by rwa [← LinearMap.coe_toContinuousLinearMap'] at hz
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 (add_le_add_left hℓ 1)
  refine ⟨fun z ↦ w z + continuousValue p hρ x z,
    contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hJ hKs hKt (hw.of_le hℓ')
      (.of_forall fun z ↦ hJ2 z _) h',
    fun z hz ↦ floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal hρ hp hpt
      (hJ.of_le hℓ') (hKs.of_le h2) (hKt.of_le h2) (hw.of_le hℓ') (.of_forall fun z ↦ hJ2 z _) h'
      hz, fun z ↦ ?_⟩
  rw [add_sub_cancel_left]
  exact ((continuousValue p hρ x).norm_coe_le_norm z).trans
    (((continuousValue p hρ).le_opNorm x).trans (by gcongr))


/-! ### Zeros of the conformal Floer section -/

/-- Around a solution {lean}`w`, a zero of the conformal Floer section solves the Floer equation in
the orthonormal frame almost everywhere for the area measure: the statement of
{name}`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff` with the zero defect, for data
continuous on {lean}`U`. -/
private theorem ae_floerConformal_of_floerConformalSection_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContinuousOn w U)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hFw : ∀ᵐ z ∂areaMeasure U ρ, ω.floerOperator J Ks Kt w z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hx : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0) :
    ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0 := by
  have hUm := hρ.isWeight.isOpen.measurableSet
  have hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ) :=
    ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder hρ.isWeight.isOpen hJ hKs hKt).continuousOn
  -- Since `F(w) = 0`, the zero class represents the defect `ρ^(-1/2) F(w)` of the reference map.
  have hc : (0 : Lp V p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z := by
    filter_upwards [Lp.coeFn_zero V p (areaMeasure U ρ), hFw] with z h₁ h₂
    rw [h₁, h₂, smul_zero, Pi.zero_apply]
  refine (add_floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hUm) hJ.continuousOn hGc hρ.isWeight.aemeasurable
    ((hw.aestronglyMeasurable hUm).mono_ac areaMeasure_absolutelyContinuous) hwB hJC hJL hGL hc
    x).1 ?_
  rw [hx, add_zero]

/-- *Zeros of the conformal Floer section are as regular as the data.* Let $`2 < p < \infty`, let
{lean}`ρ` have bounded geometry on {lean}`U` and $`1 \le \mathcal{l} \le \infty`. Let {lean}`w` be
of class $`C^{\mathcal{l}}` on {lean}`U`, {lean}`J` of class $`C^{\mathcal{l}}` and $`K_s`, $`K_t`
of class $`C^{\mathcal{l}+1}` jointly on $`U \times V`, let $`\rho^{-1/2} \partial t w` and
{lean}`J` be bounded, {lean}`J` and the zeroth-order term $`\rho^{-1/2} G` in the orthonormal frame
Lipschitz in $`y` uniformly in $`z`, and let {lean}`w` solve the Floer equation almost everywhere on
{lean}`U`. If the conformal Floer section on $`W^{1,p}_0(U, V)` around {lean}`w` vanishes at
$`x = (\xi, \xi_s, \xi_t)` and $`J(z, u z)^2 = -1` along $`u = w + \xi`, with $`\xi` its continuous
representative, then $`u` is of class $`C^{\mathcal{l}}` on {lean}`U`. -/
theorem contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hFw : ∀ᵐ z ∂areaMeasure U ρ, ω.floerOperator J Ks Kt w z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hx : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValue p hρ x z) U :=
  contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hJ hKs hKt
    (hw.of_le (by exact_mod_cast hℓ)) hJ2
    (ae_floerConformal_of_floerConformalSection_eq_zero hρ hp hpt hJ hKs hKt hw.continuousOn hwB
      hJC hJL hGL hFw hx)

/-- *Zeros of the conformal Floer section are classical solutions.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero`, the
$`C^{\mathcal{l}}` map $`u = w + \xi` solves the Floer equation
$`\partial s u - X_{K_s}(u) + J(z, u) (\partial t u - X_{K_t}(u)) = 0` at every point of {lean}`U`.
-/
theorem floerOperator_add_continuousValue_eq_zero_of_floerConformalSection_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hFw : ∀ᵐ z ∂areaMeasure U ρ, ω.floerOperator J Ks Kt w z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hx : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0) {z : ℝ × ℝ}
    (hz : z ∈ U) :
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p hρ x z) z = 0 := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 (add_le_add_left hℓ 1)
  exact floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal hρ hp hpt (hJ.of_le hℓ')
    (hKs.of_le h2) (hKt.of_le h2) (hw.of_le hℓ') hJ2
    (ae_floerConformal_of_floerConformalSection_eq_zero hρ hp hpt hJ hKs hKt hw.continuousOn hwB
      hJC hJL hGL hFw hx) hz

/-- *Injectivity of the linearized operator from the vanishing of classical solutions.* Let the
complex structure $`J(z, w(z))` along {lean}`w` be $`C^2` on {lean}`U`, with $`J^2 = -1`, and the
zeroth-order part $`C` of the linearized operator $`C^1` on {lean}`U`, with its coefficient field on
conformal jets essentially bounded. If every $`C^1` solution $`\xi` of
$`\partial s \xi + J \partial t \xi + C \xi = 0` on {lean}`U` with $`\int_U \rho \|\xi\|^2 < \infty`
vanishes on {lean}`U`, then the realization $`D : W^{1,2}_0(U, V) \to L^2(U, V)` of the linearized
operator along {lean}`w` is injective: a kernel element $`x = (\sqrt{\rho} \xi, \xi_s, \xi_t)` has
such a representative of $`\xi`
({name}`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`), and $`x` is
determined by its weighted value $`\sqrt{\rho} \xi`
({name}`TauCeti.ConformalSobolev.weightedValueL_injective`). -/
theorem injective_floerConformalSobolevOperator_of_eqOn_zero (hρ : IsWeight U ρ)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt w) ∞ (volume.restrict U))
    (hJ : ContDiffOn ℝ 2 (fun z ↦ J z (w z)) U) (hJ2 : ∀ z ∈ U, J z (w z) * J z (w z) = -1)
    (hC : ContDiffOn ℝ 1 (ω.floerLinearizationCoeff J Ks Kt w) U)
    (h : ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 1 ξ U →
      (∀ z ∈ U, fderiv ℝ ξ z (1, 0) + J z (w z) (fderiv ℝ ξ z (0, 1)) +
        ω.floerLinearizationCoeff J Ks Kt w z (ξ z) = 0) →
      IntegrableOn (fun z ↦ ρ z * ‖ξ z‖ ^ 2) U → EqOn ξ 0 U) :
    Injective (ω.floerConformalSobolevOperator U ρ J Ks Kt w) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  set X : Lp (V × V × V) 2 (volume.restrict U) := x.val
  -- `D x = 0` is the weak equation `ξ_s + J ξ_t + C ξ = 0`.
  have hCR : ∀ᵐ z ∂(volume.restrict U),
      (X z).2.1 + J z (w z) (X z).2.2 + ω.floerLinearizationCoeff J Ks Kt w z
        ((√(ρ z))⁻¹ • (X z).1) = 0 := by
    have hD := ω.coeFn_floerConformalSobolevOperator hM x
    rw [hx] at hD
    filter_upwards [hD.symm.trans (Lp.coeFn_zero V 2 (volume.restrict U))] with z hz
    rw [floerConformalJetCoeff_apply] at hz
    rw [map_smul]
    exact hz
  obtain ⟨ξ, hξ, hξae, hD⟩ := exists_contDiffOn_ae_eq_of_ae_cauchyRiemann hρ x.property le_rfl
    (J := fun z ↦ J z (w z)) hJ hC hJ2 hCR
  -- `x₁ = √ρ ξ` almost everywhere on `U`, so `∫_U ρ ‖ξ‖² = ‖x₁‖² < ∞`.
  have hX1ξ := fst_ae_eq_sqrt_smul_of_ae_eq hρ hξae
  have hX1 : MemLp (fun z ↦ (X z).1) 2 (volume.restrict U) :=
    (ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' (Lp.memLp X)
  have hi : IntegrableOn (fun z ↦ ρ z * ‖ξ z‖ ^ 2) U := by
    refine ((memLp_two_iff_integrable_sq_norm hX1.aestronglyMeasurable).1 hX1).congr ?_
    filter_upwards [hX1ξ, ae_restrict_mem hρ.isOpen.measurableSet] with z hz hzU
    rw [hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hρ.pos z hzU).le]
  have hξ0 := h ξ hξ hD hi
  -- The weighted value of `x` vanishes, hence so does `x`.
  refine weightedValueL_injective hρ ?_
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_weightedValueL x, Lp.coeFn_zero V 2 _, hX1ξ,
    ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ h₃ hzU
  rw [h₁, h₂, h₃, hξ0 hzU]
  simp

end TauCeti.SymplecticForm
