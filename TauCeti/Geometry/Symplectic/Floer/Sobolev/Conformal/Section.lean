/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Analysis.Sobolev.QuasilinearSection
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Floer section on $`W^{1,p}` of a conformal metric

Let $`(V, \omega)` be a finite-dimensional symplectic vector space,
$`U \subseteq \mathbb{R} \times \mathbb{R}` open and $`\rho` a conformal weight on $`U`, the
conformal factor of the metric $`\rho (ds^2 + dt^2)`, such as the cylindrical metric of a PSS plane.
The Floer operator

$`F(u) = \partial s u - X_{K_s}(u) + J(u) (\partial t u - X_{K_t}(u)) = \partial s u + J(u) \partial t u + G(u)`

({name}`TauCeti.SymplecticForm.floerOperator`, with $`G` =
{name}`TauCeti.SymplecticForm.floerZerothOrder`) is a $`(0, 1)`-form, and its pointwise norm in the
metric is that of $`\rho^{-1/2} F(u)`, the operator in the orthonormal frame
$`\rho^{-1/2} \partial s, \rho^{-1/2} \partial t`. The $`W^{1,p}` spaces of the metric,
{name}`TauCeti.ConformalSobolev.W1p` of V, U, ρ and p, consist of the orthonormal jets
$`(\xi, \rho^{-1/2} \partial s \xi, \rho^{-1/2} \partial t \xi)` in $`L^p(U, \rho ds dt)`
({name}`TauCeti.ConformalSobolev.orthonormalJet`, {name}`TauCeti.ConformalSobolev.areaMeasure`). On
such a jet

$`\rho^{-1/2} (F(w + \xi) - F(w)) = \rho^{-1/2} \partial s \xi + J(w + \xi) (\rho^{-1/2} \partial t w + \rho^{-1/2} \partial t \xi) - J(w) \rho^{-1/2} \partial t w + \rho^{-1/2} G(w + \xi) - \rho^{-1/2} G(w)`,

which is the quasilinear section {name}`TauCeti.quasilinearSection` with first-order coefficient
$`J`, zeroth-order coefficient $`\rho^{-1/2} G`
({forward}`TauCeti.SymplecticForm.floerConformalZerothOrder`) and $`b = \rho^{-1/2} \partial t w`.
This file studies this *conformal Floer section*,
{forward}`TauCeti.SymplecticForm.floerConformalSection`, the map to which the implicit function and
Sard–Smale theorems are applied for Floer solutions on surfaces with cylindrical ends.

* *The zeroth-order term.* In the orthonormal frame it is $`\rho^{-1/2} G`
  ({forward}`TauCeti.SymplecticForm.floerConformalZerothOrder`), and like $`G` it is affine in the
  perturbation $`K_s`: a variation $`\delta K` changes it by $`-\rho^{-1/2} X_{\delta K}`
  ({forward}`TauCeti.SymplecticForm.floerConformalZerothOrder_add_apply`,
  {forward}`TauCeti.SymplecticForm.floerConformalZerothOrder_add_sum_mul`).
* *The section.* It is defined on any space $`X` of $`L^p(\mu)` jets whose values have continuous
  representatives $`e`, as {name}`TauCeti.SymplecticForm.floerSection` is, and for the flat weight
  $`\rho = 1` it is that section ({forward}`TauCeti.SymplecticForm.floerConformalSection_one`).
  Under bounds on the coefficients its pointwise formula holds
  ({forward}`TauCeti.SymplecticForm.floerConformalSection_apply_ae`), and on the orthonormal jet of
  a differentiable section $`\xi` it is $`\rho^{-1/2} (F(w + \xi) - F(w))`
  ({forward}`TauCeti.SymplecticForm.floerConformalSection_ae_eq_of_ae_eq_orthonormalJet`). The zeros
  of the section plus a class $`c` of $`\rho^{-1/2} F(w)` are the solutions of the Floer equation in
  jet form, with the pointwise derivative $`\operatorname{fderiv}(\mathbb{R}, w)` of the reference
  map and the jet components of $`\xi`
  ({forward}`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`); without any
  integrability of the defect, they are the points where the section is $`-\rho^{-1/2} F(w)`
  ({forward}`TauCeti.SymplecticForm.floerConformalSection_ae_eq_neg_iff`). These are identities in
  the components only: they make $`w + \xi` a weak solution once
  $`\operatorname{fderiv}(\mathbb{R}, w)` is the weak derivative of $`w`, for instance for $`w`
  continuously differentiable on $`U`, which is not assumed here, and the jet components of $`x` are
  the orthonormal weak derivatives of its value $`e(x)`, as on {name}`TauCeti.ConformalSobolev.W1p`;
  a general $`X` need not consist of such jets. The section only depends on $`w` and $`\partial t w`
  almost everywhere ({forward}`TauCeti.SymplecticForm.floerConformalSection_congr_ae`). Changing
  $`w` on a closed null set, such as the punctures of a pair of pants, leaves both unchanged almost
  everywhere, so it does not change the section.
* *Regularity.* For coefficients with bounded, uniformly continuous derivatives in the value, the
  section is strictly differentiable, with derivative the linearization
  {name}`TauCeti.quasilinearLinearization` of its coefficients
  ({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`), hence $`C^1`; with
  bounded, uniformly continuous second derivatives it is $`C^2`
  ({forward}`TauCeti.SymplecticForm.contDiff_two_floerConformalSection`).
* *Variations.* For a jointly $`C^2` variation $`\delta K` with compact support over $`U`, the
  change $`-\rho^{-1/2} X_{\delta K}` of the zeroth-order term is continuous on $`U \times V`
  ({forward}`TauCeti.SymplecticForm.continuousOn_floerConformalZerothOrder_add`), and its target
  derivative $`-\rho^{-1/2} dX_{\delta K}` is continuous with compact support
  ({forward}`TauCeti.SymplecticForm.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField`), hence
  bounded and uniformly equicontinuous in the target. So the variation keeps the controls on the
  coefficients under which the section is $`C^1`
  ({forward}`TauCeti.SymplecticForm.contDiff_floerConformalSection_add`). For a jointly $`C^3`
  variation the second target derivative $`-\rho^{-1/2} d^2 X_{\delta K}` is continuous with compact
  support as well, so the variation keeps the controls under which the section is $`C^2`
  ({forward}`TauCeti.SymplecticForm.contDiff_two_floerConformalSection_add`).
* *The derivative is the linearized operator.* The $`W^{1,p}` realization of the linearized Floer
  operator $`D_u \xi = \partial s \xi + J(u) \partial t \xi + C \xi` acts on orthonormal jets
  through the same coefficient field $`(a, b, c) \mapsto b + J(u) c + \rho^{-1/2} C a` as the
  $`W^{1,2}` realization on the jets $`(\sqrt{\rho} \xi, \partial s \xi, \partial t \xi)`
  ({name}`TauCeti.SymplecticForm.floerConformalJetCoeff`): on the orthonormal jet of $`\xi` this
  field is $`\rho^{-1/2} D_u \xi`
  ({forward}`TauCeti.SymplecticForm.floerConformalJetCoeff_orthonormalJet`). The realization
  {forward}`TauCeti.SymplecticForm.floerConformalW1pOperator` from $`W^{1,p}_0(U, V)` to
  $`L^p(U, \rho ds dt)` is therefore $`\xi \mapsto \rho^{-1/2} D_u \xi` on test sections
  ({forward}`TauCeti.SymplecticForm.floerConformalW1pOperator_toW1p_ae_eq`), whose norm is the
  $`L^p` norm of $`D_u \xi` in the metric. For $`2 < p < \infty` and a weight of bounded geometry,
  with $`e` the Sobolev embedding {name}`TauCeti.ConformalSobolev.continuousValue`, the
  linearization of the coefficients at $`x_0` is this realization along $`u_0 = w + \xi_0`
  ({forward}`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerConformalW1pOperator`), so it
  is the strict derivative of the conformal Floer section
  ({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator`),
  and at the reference map it is $`D_w`
  ({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`).

The coefficients here are asked to be continuous in $`(z, y)` only on $`U \times V`, for a set $`U`
carrying almost all of the measure, as in {name}`TauCeti.quasilinearSection`. On $`W^{1,p}_0(U, V)`
the area measure is carried by the domain $`U` of the weight
({name}`TauCeti.ConformalSobolev.ae_areaMeasure_mem`), so there nothing is asked of the coefficients
off $`U`. The zeroth-order term $`\rho^{-1/2} G` is continuous on $`U \times V` whenever $`G` is,
since a weight is continuous and positive on $`U`
({forward}`TauCeti.SymplecticForm.continuousOn_floerConformalZerothOrder`). This covers weights that
are not continuous on the whole plane, such as the cylindrical weight of the pair of pants, which
has bounded geometry on $`\mathbb{C} \setminus \{0, 1\}`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p")}`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`)
and takes the junk value of the inverse at the punctures, as well as the cylindrical weight of a PSS
plane
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p")}`TauCeti.Floer.PSSPlane.hasBoundedGeometry_cylindricalWeight`).
The reference map is still asked to have $`\rho^{-1/2} \partial t w` bounded at every point.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Proposition 3.5.3, on the nonlinear Cauchy–Riemann operator as a section in $`W^{1,p}` charts
  and its linearization, and Appendix B, on Sobolev spaces on Riemann surfaces with cylindrical
  ends.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  Fredholm setting of the perturbed planes of the PSS maps.
-/

public section

noncomputable section

open MeasureTheory Function ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The zeroth-order term in the orthonormal frame -/

/-- The zeroth-order term $`\rho(z)^{-1/2} G(z, y)` of the Floer operator in the orthonormal frame
of the conformal metric $`\rho (ds^2 + dt^2)`, where $`G = -X_{K_s} - J X_{K_t}` is
{name}`TauCeti.SymplecticForm.floerZerothOrder`. -/
def floerConformalZerothOrder (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ) (y : V) : V :=
  (√(ρ z))⁻¹ • ω.floerZerothOrder J Ks Kt z y

/-- The definition of the zeroth-order term of the Floer operator in the orthonormal frame. -/
theorem floerConformalZerothOrder_def (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ) (y : V) :
    ω.floerConformalZerothOrder ρ J Ks Kt z y = (√(ρ z))⁻¹ • ω.floerZerothOrder J Ks Kt z y :=
  (rfl)

/-- The derivative in the value of the zeroth-order term in the orthonormal frame is $`\rho^{-1/2}`
times that of $`G = -X_{K_s} - J X_{K_t}`. -/
theorem hasFDerivAt_floerConformalZerothOrder (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ} {y : V} {G' : V →L[ℝ] V}
    (hG : HasFDerivAt (ω.floerZerothOrder J Ks Kt z) G' y) :
    HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) ((√(ρ z))⁻¹ • G') y :=
  hG.const_smul _

/-- For the flat weight $`\rho = 1`, the zeroth-order term in the orthonormal frame is
$`G = -X_{K_s} - J X_{K_t}`. -/
@[simp]
theorem floerConformalZerothOrder_one (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) :
    ω.floerConformalZerothOrder (fun _ ↦ 1) J Ks Kt = ω.floerZerothOrder J Ks Kt := by
  ext z y
  rw [floerConformalZerothOrder_def, Real.sqrt_one, inv_one, one_smul]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- $`\rho^{-1/2}` is continuous on $`U \times V` if {lean}`ρ` is continuous and positive on
{lean}`U`. -/
private theorem continuousOn_inv_sqrt_fst {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hρc : ContinuousOn ρ U) (hρ : ∀ z ∈ U, 0 < ρ z) :
    ContinuousOn (fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹) (U ×ˢ Set.univ) :=
  (hρc.comp continuousOn_fst fun _ (hq : _ ∈ U ×ˢ Set.univ) ↦ hq.1).sqrt.inv₀
    fun _ hq ↦ (Real.sqrt_pos.2 (hρ _ hq.1)).ne'

/-- If the weight {lean}`ρ` is continuous and positive on {lean}`U`, as a conformal weight on
{lean}`U` is, the zeroth-order term $`\rho^{-1/2} G` in the orthonormal frame is continuous in
$`(z, y)` on $`U \times V` whenever $`G = -X_{K_s} - J X_{K_t}` is. -/
theorem continuousOn_floerConformalZerothOrder (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} (hρc : ContinuousOn ρ U) (hρ : ∀ z ∈ U, 0 < ρ z)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hG : ContinuousOn (uncurry (ω.floerZerothOrder J Ks Kt)) (U ×ˢ Set.univ)) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ) := by
  exact ((continuousOn_inv_sqrt_fst hρc hρ).smul hG).congr fun q _ ↦
    ω.floerConformalZerothOrder_def ρ J Ks Kt q.1 q.2

/-- *The derivatives of the data in the target point are continuous.* For a continuous positive
weight {lean}`ρ`, structures {lean}`J` of class $`C^1` and Hamiltonians $`K_s`, $`K_t` of class
$`C^2`, the derivatives {lean}`J'` of {lean}`J` and {lean}`G'` of the zeroth-order term
$`\rho^{-1/2} G` in the orthonormal frame, in the target point, are continuous jointly in the domain
and the target point: {lean}`J'` is the derivative of the $`y`-slices of the $`C^1` map {lean}`J`,
and {lean}`G'` is $`\rho^{-1/2}` times that of the $`C^1` unweighted term $`G`. -/
theorem continuous_fderiv_structure_and_floerConformalZerothOrder (ω : SymplecticForm V)
    {ρ : ℝ × ℝ → ℝ} (hρc : Continuous ρ) (hρ : ∀ z, 0 < ρ z) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} (hJ1 : ContDiff ℝ 1 (uncurry J)) (hKs : ContDiff ℝ 2 (uncurry Ks))
    (hKt : ContDiff ℝ 2 (uncurry Kt)) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y) :
    Continuous (uncurry J') ∧ Continuous (uncurry G') := by
  have hG1 := ω.contDiff_uncurry_floerZerothOrder hJ1 hKs hKt
  refine ⟨(continuous_fderiv_slice_right (f := J) hJ1).congr fun q ↦ (hJ q.1 q.2).fderiv, ?_⟩
  exact (((hρc.comp continuous_fst).sqrt.inv₀ fun q ↦ (Real.sqrt_pos.2 (hρ q.1)).ne').smul
      (continuous_fderiv_slice_right (f := ω.floerZerothOrder J Ks Kt) hG1)).congr fun q ↦
    ((ω.hasFDerivAt_floerConformalZerothOrder ρ
      (hG1.contDiffAt.uncurry_left.differentiableAt one_ne_zero).hasFDerivAt).unique (hG q.1 q.2))

/-- Adding a variation {lean}`δK` to $`K_s` changes the zeroth-order term $`\rho^{-1/2} G` of the
Floer operator in the orthonormal frame by $`-\rho^{-1/2} X_{\delta K}`. -/
theorem floerConformalZerothOrder_add_apply (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks : ℝ × ℝ → V → ℝ} (Kt : ℝ × ℝ → V → ℝ)
    {δK : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ} {y : V} (hKs : DifferentiableAt ℝ (Ks z) y)
    (hδK : DifferentiableAt ℝ (δK z) y) :
    ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z y =
      ω.floerConformalZerothOrder ρ J Ks Kt z y -
        (√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) y := by
  rw [floerConformalZerothOrder_def, floerConformalZerothOrder_def,
    ω.floerZerothOrder_add_apply J Kt hKs hδK, smul_sub]

/-- *The zeroth-order term in the orthonormal frame is affine in the perturbation.* For variations
$`\delta K_i` of $`K_s` and weights $`c_i`, the zeroth-order term $`\rho^{-1/2} G` of the data
$`(J, K_s + \sum c_i \delta K_i, K_t)` is that of $`(J, K_s, K_t)` plus $`\sum c_i` times the
changes caused by the single variations. -/
theorem floerConformalZerothOrder_add_sum_mul {ι : Type*} [Fintype ι] (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks : ℝ × ℝ → V → ℝ} (Kt : ℝ × ℝ → V → ℝ)
    {δK : ι → ℝ × ℝ → V → ℝ} (c : ι → ℝ) {z : ℝ × ℝ} {y : V}
    (hKs : DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i, DifferentiableAt ℝ (δK i z) y) :
    ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z y =
      ω.floerConformalZerothOrder ρ J Ks Kt z y + ∑ i, c i •
        (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z y -
          ω.floerConformalZerothOrder ρ J Ks Kt z y) := by
  simp only [floerConformalZerothOrder_def, ω.floerZerothOrder_add_sum_mul J Kt c hKs hδK,
    smul_add, Finset.smul_sum, ← smul_sub, smul_comm (√(ρ z))⁻¹ (c _)]

/-! ### Variations in the orthonormal frame -/

section Variation

variable {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt δK : ℝ × ℝ → V → ℝ}

/-- *The zeroth-order term of a variation in the orthonormal frame is continuous.* For a conformal
weight {lean}`ρ` on {lean}`U`, if the zeroth-order term $`\rho^{-1/2} G` of $`(J, K_s, K_t)` in the
orthonormal frame is continuous on $`U \times V` and $`K_s(z)` is differentiable, then so is the
zeroth-order term $`\rho^{-1/2} (G - X_{\delta K})` of $`(J, K_s + \delta K, K_t)`, for a jointly
$`C^1` variation {lean}`δK`. -/
theorem continuousOn_floerConformalZerothOrder_add (hρ : IsWeight U ρ)
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 1 (uncurry δK)) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt))
      (U ×ˢ Set.univ) := by
  have hX : Continuous fun q : (ℝ × ℝ) × V ↦ ω.hamiltonianVectorField (δK q.1) q.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hδK)).continuous
  refine (hGc.sub ((continuousOn_inv_sqrt_fst hρ.continuousOn hρ.pos).smul
    hX.continuousOn)).congr fun q _ ↦ ?_
  exact ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs q.1 q.2)
    (((hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) q.2)

/-- *The target derivative of the zeroth-order term of a variation in the orthonormal frame.* If the
zeroth-order term $`\rho^{-1/2} G` of $`(J, K_s, K_t)` in the orthonormal frame has the target
derivative $`G'(y)` at every {lean}`y` and $`K_s(z)` is differentiable, then for a jointly $`C^2`
variation {lean}`δK` the zeroth-order term of $`(J, K_s + \delta K, K_t)` has the target derivative
$`G'(y) - \rho(z)^{-1/2} dX_{\delta K(z)}(y)`. -/
theorem hasFDerivAt_floerConformalZerothOrder_add {G' : V → V →L[ℝ] V} {z : ℝ × ℝ}
    (hG : ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' y) y)
    (hKs : Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 2 (uncurry δK)) (y : V) :
    HasFDerivAt (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z)
      (G' y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y) y := by
  have hX := ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hδK z
  have hδKz : Differentiable ℝ (δK z) :=
    (hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have heq : ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z =
      fun y ↦ ω.floerConformalZerothOrder ρ J Ks Kt z y -
        (√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) y :=
    funext fun y ↦ ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs y) (hδKz y)
  rw [heq]
  exact (hG y).sub ((hX y).hasFDerivAt.const_smul _)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A continuous family {lean}`F` on $`(\mathbb{R} \times \mathbb{R}) \times V` whose support lies
over {lean}`U`, multiplied by $`\rho(z)^{-1/2}` for a conformal weight {lean}`ρ` on {lean}`U`, is
continuous on all of $`(\mathbb{R} \times \mathbb{R}) \times V`: it is continuous over {lean}`U`,
where {lean}`ρ` is positive, and vanishes off the support of {lean}`F`. -/
private theorem continuous_inv_sqrt_smul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hρ : IsWeight U ρ) {F : (ℝ × ℝ) × V → E} (hF : Continuous F)
    (hFU : tsupport F ⊆ U ×ˢ Set.univ) :
    Continuous fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹ • F q :=
  ContinuousOn.continuous_of_tsupport_subset
    ((continuousOn_inv_sqrt_fst hρ.continuousOn hρ.pos).smul hF.continuousOn)
    (hρ.isOpen.prod isOpen_univ) ((tsupport_smul_subset_right _ _).trans hFU)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A continuous family {lean}`F` on $`(\mathbb{R} \times \mathbb{R}) \times V` with compact support
lying over {lean}`U`, multiplied by $`\rho(z)^{-1/2}` for a conformal weight {lean}`ρ` on {lean}`U`,
is bounded uniformly in $`(z, y)`. -/
private theorem exists_bound_inv_sqrt_smul_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : IsWeight U ρ) {F : (ℝ × ℝ) × V → E}
    (hF : Continuous F) (hFc : HasCompactSupport F) (hFU : tsupport F ⊆ U ×ˢ Set.univ) :
    ∃ M : ℝ≥0, ∀ z y, ‖(√(ρ z))⁻¹ • F (z, y)‖ ≤ M := by
  obtain ⟨M, hM⟩ := Continuous.bounded_above_of_compact_support
    (continuous_inv_sqrt_smul_of_tsupport_subset hρ hF hFU)
    (hFc.smul_left (f := fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹))
  exact ⟨M.toNNReal, fun z y ↦ (hM (z, y)).trans (Real.le_coe_toNNReal M)⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A continuous family {lean}`F` on $`(\mathbb{R} \times \mathbb{R}) \times V` with compact support
lying over {lean}`U`, multiplied by $`\rho(z)^{-1/2}` for a conformal weight {lean}`ρ` on {lean}`U`,
is uniformly equicontinuous in $`y` over all $`z`. -/
private theorem uniformEquicontinuous_inv_sqrt_smul_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : IsWeight U ρ) {F : (ℝ × ℝ) × V → E}
    (hF : Continuous F) (hFc : HasCompactSupport F) (hFU : tsupport F ⊆ U ×ˢ Set.univ) :
    UniformEquicontinuous fun z y ↦ (√(ρ z))⁻¹ • F (z, y) :=
  UniformContinuous.uniformEquicontinuous_curry <| HasCompactSupport.uniformContinuous_of_continuous
    (hFc.smul_left (f := fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹))
    (continuous_inv_sqrt_smul_of_tsupport_subset hρ hF hFU)

/-- *The target derivatives of a variation in the orthonormal frame are continuous.* For a conformal
weight {lean}`ρ` on {lean}`U` and a jointly $`C^2` family {lean}`δK` of Hamiltonians whose support
lies over {lean}`U`, the map $`(z, y) \mapsto \rho(z)^{-1/2} dX_{\delta K(z)}(y)` is continuous on
all of $`(\mathbb{R} \times \mathbb{R}) \times V`: it is continuous over {lean}`U`, where {lean}`ρ`
is positive, and vanishes off the support of {lean}`δK`. -/
theorem continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    Continuous fun q : (ℝ × ℝ) × V ↦
      (√(ρ q.1))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK q.1)) q.2 :=
  continuous_inv_sqrt_smul_of_tsupport_subset hρ
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK)
    ((ω.tsupport_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU)

/-- *A uniform bound for variations in the orthonormal frame.* For a conformal weight {lean}`ρ` on
{lean}`U` and a jointly $`C^2` family {lean}`δK` of Hamiltonians with compact support lying over
{lean}`U`, the target derivatives $`\rho(z)^{-1/2} dX_{\delta K(z)}(y)` are bounded uniformly in
$`(z, y)`. -/
theorem exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ∃ M : ℝ≥0, ∀ z y, ‖(√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y‖ ≤ M :=
  exists_bound_inv_sqrt_smul_of_hasCompactSupport hρ
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK)
    (ω.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry hδKc)
    ((ω.tsupport_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU)

/-- *Uniform equicontinuity of variations in the orthonormal frame.* For a conformal weight
{lean}`ρ` on {lean}`U` and a jointly $`C^2` family {lean}`δK` of Hamiltonians with compact support
lying over {lean}`U`, the maps $`y \mapsto \rho(z)^{-1/2} dX_{\delta K(z)}(y)` are uniformly
equicontinuous over all $`z`. -/
theorem uniformEquicontinuous_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    UniformEquicontinuous fun z y ↦ (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y :=
  uniformEquicontinuous_inv_sqrt_smul_of_hasCompactSupport hρ
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK)
    (ω.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry hδKc)
    ((ω.tsupport_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU)

/-- *The zeroth-order term of a variation in the orthonormal frame is Lipschitz.* For a conformal
weight {lean}`ρ` on {lean}`U`, if the zeroth-order term $`\rho^{-1/2} G` of $`(J, K_s, K_t)` in the
orthonormal frame has target derivatives $`G'(z, y)` bounded by {lean}`L` and $`K_s(z)` is
differentiable, then for a jointly $`C^2` variation {lean}`δK` with compact support lying over
{lean}`U` the zeroth-order terms of $`(J, K_s + \delta K, K_t)` are Lipschitz in the target with one
constant for all $`z`. -/
theorem exists_lipschitzWith_floerConformalZerothOrder_add (hρ : IsWeight U ρ)
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {L : ℝ≥0}
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ∃ Lδ : ℝ≥0, ∀ z,
      LipschitzWith Lδ (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z) := by
  obtain ⟨M, hM⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKc hδKU
  exact ⟨L + M, fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le
    (hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK)
    fun y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM z y))⟩

end Variation

/-! ### The section -/

section Section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {U : Set (ℝ × ℝ)}

/-- *The conformal Floer section* around a reference map {lean}`w`, for the conformal metric
$`\rho (ds^2 + dt^2)`, on a space {lean}`X` of $`L^p(\mu)` jets whose values have the continuous
representatives {lean}`e`: the quasilinear section {name}`TauCeti.quasilinearSection` with
coefficients $`A = J` and $`\rho^{-1/2} G`, $`G = -X_{K_s} - J X_{K_t}`, and with
$`b = \rho^{-1/2} \partial t w`. On the orthonormal jet
$`(\xi, \rho^{-1/2} \partial s \xi, \rho^{-1/2} \partial t \xi)` of a differentiable section $`\xi`
it is almost everywhere $`\rho^{-1/2} (F(w + \xi) - F(w))`, under the hypotheses of
{forward}`TauCeti.SymplecticForm.floerConformalSection_ae_eq_of_ae_eq_orthonormalJet`. When the
pointwise expression of the section does not lie in $`L^p`, its value is $`0`. -/
def floerConformalSection (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (x : X) : Lp V p μ :=
  quasilinearSection e J (ω.floerConformalZerothOrder ρ J Ks Kt) w
    (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x

/-- The conformal Floer section is the quasilinear section of the Floer coefficients in the
orthonormal frame. -/
theorem floerConformalSection_def (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) :
    ω.floerConformalSection ρ e J Ks Kt w =
      quasilinearSection e J (ω.floerConformalZerothOrder ρ J Ks Kt) w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) :=
  (rfl)

/-- The conformal Floer section vanishes at the reference map. -/
@[simp]
theorem floerConformalSection_zero (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) :
    ω.floerConformalSection ρ e J Ks Kt w 0 = 0 :=
  quasilinearSection_zero

/-- *The conformal Floer section only sees the reference map almost everywhere.* If $`w = w'` and
$`\partial t w = \partial t w'` almost everywhere, the conformal Floer sections around {lean}`w` and
{lean}`w'` agree. -/
theorem floerConformalSection_congr_ae (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {w w' : ℝ × ℝ → V} (hw : w =ᵐ[μ] w')
    (hdw : ∀ᵐ z ∂μ, fderiv ℝ w z (0, 1) = fderiv ℝ w' z (0, 1)) :
    ω.floerConformalSection ρ e J Ks Kt w = ω.floerConformalSection ρ e J Ks Kt w' := by
  rw [floerConformalSection_def, floerConformalSection_def]
  exact quasilinearSection_congr_ae hw (hdw.mono fun z hz ↦ by simp only [hz])

/-- For the flat weight $`\rho = 1`, the conformal Floer section is the Floer section
{name}`TauCeti.SymplecticForm.floerSection`. -/
@[simp]
theorem floerConformalSection_one (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) :
    ω.floerConformalSection (fun _ ↦ 1) e J Ks Kt w = ω.floerSection e J Ks Kt w := by
  simp only [floerConformalSection_def, floerSection_def, floerConformalZerothOrder_one,
    Real.sqrt_one, inv_one, one_smul]

variable {ω : SymplecticForm V} {ρ : ℝ × ℝ → ℝ} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- *The pointwise formula of the conformal Floer section.* Let {lean}`e` give continuous
representatives of the values of the elements of {lean}`X`, let {lean}`U` carry almost all of
{lean}`μ`, let {lean}`ρ` be almost everywhere measurable and $`\rho^{-1/2} \partial t w` bounded,
and let {lean}`J` and the zeroth-order term $`\rho^{-1/2} G` in the orthonormal frame be continuous
in $`(z, y)` on $`U \times V` and Lipschitz in $`y` uniformly in $`z`, with {lean}`J` bounded. Then
the section at $`x = (\xi, \xi_s, \xi_t)` is almost everywhere
$`\xi_s + J(w + \xi) (\rho^{-1/2} \partial t w + \xi_t) - J(w) \rho^{-1/2} \partial t w + \rho^{-1/2} G(w + \xi) - \rho^{-1/2} G(w)`,
with $`\xi` read through {lean}`e x`. -/
theorem floerConformalSection_apply_ae
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) (x : X) :
    ω.floerConformalSection ρ e J Ks Kt w x =ᵐ[μ] fun z ↦
      ((x : Lp (V × V × V) p μ) z).2.1 +
        (J z (w z + e x z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
            ((x : Lp (V × V × V) p μ) z).2.2) -
          J z (w z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1))) +
        (ω.floerConformalZerothOrder ρ J Ks Kt z (w z + e x z) -
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z)) :=
  quasilinearSection_apply_ae he hU hJc hGc hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwB hJC hJL hGL x

/-- *The conformal Floer section on orthonormal jets is the change of the Floer operator.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.floerConformalSection_apply_ae`, with {lean}`w`
differentiable, if $`x \in X` is almost everywhere the orthonormal jet
$`(\xi, \rho^{-1/2} \partial s \xi, \rho^{-1/2} \partial t \xi)` of a differentiable section
{lean}`ξ`, the conformal Floer section at {lean}`x` is almost everywhere
$`\rho^{-1/2} (F(w + \xi) - F(w))`. -/
theorem floerConformalSection_ae_eq_of_ae_eq_orthonormalJet
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : Differentiable ℝ w) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) {x : X}
    {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ)
    (hx : (x : Lp (V × V × V) p μ) =ᵐ[μ] orthonormalJet ρ ξ) :
    ω.floerConformalSection ρ e J Ks Kt w x =ᵐ[μ] fun z ↦
      (√(ρ z))⁻¹ • (ω.floerOperator J Ks Kt (w + ξ) z - ω.floerOperator J Ks Kt w z) := by
  filter_upwards [floerConformalSection_apply_ae he hU hJc hGc hρ hw.continuous.aestronglyMeasurable
    hwB hJC hJL hGL x, hx, he x] with z hz hj hv
  rw [hz, ← hv, hj, orthonormalJet_apply, floerOperator_eq_add_floerZerothOrder,
    floerOperator_eq_add_floerZerothOrder, fderiv_add (hw z) (hξ z)]
  simp only [floerConformalZerothOrder_def, Pi.add_apply, add_apply, map_add, map_smul, smul_add,
    smul_sub]
  abel

/-- *The conformal Floer section is $`-\rho^{-1/2} F(w)` exactly at the solutions in jet form.*
Under the hypotheses of {name}`TauCeti.SymplecticForm.floerConformalSection_apply_ae`, the conformal
Floer section around {lean}`w` at $`x = (\xi, \xi_s, \xi_t)` is almost everywhere
$`-\rho^{-1/2} F(w)` exactly when $`u = w + \xi`, with $`\xi` read through {lean}`e x`, solves the
Floer equation almost everywhere in the orthonormal frame,
$`\rho^{-1/2} \partial s w + \xi_s + J(u) (\rho^{-1/2} \partial t w + \xi_t) + \rho^{-1/2} G(u) = 0`,
with $`\partial s w`, $`\partial t w` the pointwise derivative {lean}`fderiv ℝ w`. No integrability
of the defect $`\rho^{-1/2} F(w)` and no regularity of {lean}`w` are assumed; this is a weak
solution when {lean}`fderiv ℝ w` is the weak derivative of {lean}`w` and $`\xi_s`, $`\xi_t` are the
orthonormal weak derivatives of {lean}`e x`, as on {name}`TauCeti.ConformalSobolev.W1p`. -/
theorem floerConformalSection_ae_eq_neg_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) (x : X) :
    ω.floerConformalSection ρ e J Ks Kt w x =ᵐ[μ]
        (fun z ↦ -((√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z)) ↔ ∀ᵐ z ∂μ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + e x z) = 0 := by
  refine Filter.eventually_congr ?_
  filter_upwards [floerConformalSection_apply_ae he hU hJc hGc hρ hw hwB hJC hJL hGL x] with z hz
  rw [hz, eq_neg_iff_add_eq_zero]
  refine Eq.congr_left ?_
  rw [floerOperator_eq_add_floerZerothOrder, floerConformalZerothOrder_def,
    floerConformalZerothOrder_def]
  simp only [smul_add, map_smul]
  abel

/-- *The zeros of the conformal Floer section plus the defect solve the Floer equation in jet form.*
Under the hypotheses of {name}`TauCeti.SymplecticForm.floerConformalSection_apply_ae`, let
$`c \in L^p` represent the Floer operator $`\rho^{-1/2} F(w)` of the reference map in the
orthonormal frame. Then $`c + S(x) = 0` for the conformal Floer section $`S` around {lean}`w`
exactly when $`u = w + \xi`, with $`\xi` the value of $`x = (\xi, \xi_s, \xi_t)`, solves the Floer
equation almost everywhere in the orthonormal frame,
$`\rho^{-1/2} \partial s w + \xi_s + J(u) (\rho^{-1/2} \partial t w + \xi_t) + \rho^{-1/2} G(u) = 0`,
with $`\rho^{-1/2} \partial s w + \xi_s` and $`\rho^{-1/2} \partial t w + \xi_t` in place of
$`\rho^{-1/2} \partial s u` and $`\rho^{-1/2} \partial t u`. Here $`\partial s w`, $`\partial t w`
are the pointwise derivative {lean}`fderiv ℝ w`, and no regularity of {lean}`w` is assumed: this is
a weak solution only when {lean}`fderiv ℝ w` is the weak derivative of {lean}`w`, for instance for
{lean}`w` continuously differentiable on {lean}`U`, and $`\xi_s`, $`\xi_t` are the orthonormal weak
derivatives of $`\xi`, as on {name}`TauCeti.ConformalSobolev.W1p`. -/
theorem add_floerConformalSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) {c : Lp V p μ}
    (hc : c =ᵐ[μ] fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) (x : X) :
    c + ω.floerConformalSection ρ e J Ks Kt w x = 0 ↔ ∀ᵐ z ∂μ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + e x z) = 0 := by
  rw [← floerConformalSection_ae_eq_neg_iff he hU hJc hGc hρ hw hwB hJC hJL hGL x,
    add_eq_zero_iff_neg_eq, Lp.ext_iff, Filter.eventuallyEq_comm]
  refine Filter.EventuallyEq.congr_right ?_
  filter_upwards [Lp.coeFn_neg c, hc] with z h₁ h₂
  rw [h₁, Pi.neg_apply, h₂]

/-- *The conformal Floer section is strictly differentiable.* Let {lean}`e` give continuous
representatives of the values of the elements of {lean}`X`, let {lean}`U` carry almost all of
{lean}`μ`, let {lean}`ρ` be almost everywhere measurable and $`\rho^{-1/2} \partial t w` bounded.
Let {lean}`J` and the zeroth-order term $`\rho^{-1/2} G` in the orthonormal frame be differentiable
in $`y`, with derivatives {lean}`J'` and {lean}`G'` that are bounded and uniformly continuous in
$`y` uniformly in $`z`, and let {lean}`J`, {lean}`J'`, $`\rho^{-1/2} G`, {lean}`G'` be continuous in
$`(z, y)` on $`U \times V`, with {lean}`J` bounded. Then the conformal Floer section is strictly
differentiable at every $`x_0 \in X`, with derivative the linearization
{name}`TauCeti.quasilinearLinearization` of its coefficients at {lean}`x₀`. -/
theorem hasStrictFDerivAt_floerConformalSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : X) :
    HasStrictFDerivAt (ω.floerConformalSection ρ e J Ks Kt w)
      (quasilinearLinearization e J J' G' w (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x₀) x₀ :=
  hasStrictFDerivAt_quasilinearSection he hU hJc
    hGc hJ'c hG'c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- *The conformal Floer section is $`C^1`.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`, the conformal Floer section
is strictly differentiable at every point, hence continuously differentiable. -/
theorem contDiff_floerConformalSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') :
    ContDiff ℝ 1 (ω.floerConformalSection ρ e J Ks Kt w) :=
  contDiff_one_of_forall_hasStrictFDerivAt fun x₀ ↦ hasStrictFDerivAt_floerConformalSection he hU
    hJc hGc hJ'c hG'c hρ hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- *The conformal Floer section of a variation is $`C^1`.* Let the data $`(J, K_s, K_t)` satisfy
the hypotheses of {name}`TauCeti.SymplecticForm.contDiff_floerConformalSection`, for a conformal
weight {lean}`ρ` on {lean}`U` and with $`K_s(z)` differentiable. Then for every jointly $`C^2`
variation {lean}`δK` with compact support lying over {lean}`U`, the conformal Floer section of
$`(J, K_s + \delta K, K_t)` around {lean}`w` is $`C^1`: the variation keeps the bounds and the
uniform equicontinuity of the target derivative of the zeroth-order term in the orthonormal frame.
-/
theorem contDiff_floerConformalSection_add (hρU : IsWeight U ρ)
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 2 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ContDiff ℝ 1 (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w) := by
  obtain ⟨M, hM⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK hδKc hδKU
  exact contDiff_floerConformalSection he hU hJc
    (continuousOn_floerConformalZerothOrder_add hρU hGc hKs (hδK.of_le one_le_two)) hJ'c
    (G' := fun z y ↦ G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y)
    (hG'c.sub (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK
      hδKU).continuousOn)
    hρ hw hwB hJC hJ hJ'K hJ'u
    (fun z ↦ hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK)
    (L := L + M) (fun z y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM z y)))
    (hG'u.sub (ω.uniformEquicontinuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK hδKc
      hδKU))

section ContDiffTwo

/- The operator-space shortcuts of `TauCeti.Analysis.Normed.Operator.Trilinear`, under which
instance search finds the norm on the space `V →L[ℝ] V →L[ℝ] V →L[ℝ] V` of second derivatives of
the first-order coefficient. -/
attribute [local instance] instNormedAddCommGroupBilinOp instNormedSpaceBilinOp
  instNormedAddCommGroupTrilinOp instNormedSpaceTrilinOp

/-- *The conformal Floer section is $`C^2`.* Let {lean}`e` give continuous representatives of the
values of the elements of {lean}`X`, let {lean}`U` carry almost all of {lean}`μ`, let {lean}`ρ` be
almost everywhere measurable and $`\rho^{-1/2} \partial t w` bounded. Let {lean}`J` and the
zeroth-order term $`\rho^{-1/2} G` in the orthonormal frame be twice differentiable in $`y`, with
{lean}`J`, its derivative {lean}`J'` and the derivative {lean}`G'` bounded, and with second
derivatives {lean}`J''` and {lean}`G''` that are bounded and uniformly continuous in $`y` uniformly
in $`z`; let all of them be continuous in $`(z, y)` on $`U \times V`. Then the conformal Floer
section is twice continuously differentiable, the regularity the Sard–Smale theorem asks of it for
Fredholm problems of index one. -/
theorem contDiff_two_floerConformalSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hJ''c : ContinuousOn (uncurry J'') (U ×ˢ Set.univ))
    (hG''c : ContinuousOn (uncurry G'') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'') :
    ContDiff ℝ 2 (ω.floerConformalSection ρ e J Ks Kt w) :=
  contDiff_two_quasilinearSection he hU hJc hGc
    hJ'c hG'c hJ''c hG''c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwB hJC hJ hJ'K hJ' hJ''K hJ''u hG
    hG'K hG' hG''K hG''u

/-- *The conformal Floer section of a variation is $`C^2`.* Let the data $`(J, K_s, K_t)` satisfy
the hypotheses of {name}`TauCeti.SymplecticForm.contDiff_two_floerConformalSection`, for a conformal
weight {lean}`ρ` on {lean}`U` and with $`K_s(z)` differentiable. Then for every jointly $`C^3`
variation {lean}`δK` with compact support lying over {lean}`U`, the conformal Floer section of
$`(J, K_s + \delta K, K_t)` around {lean}`w` is $`C^2`: the change $`-\rho^{-1/2} X_{\delta K}` of
the zeroth-order term in the orthonormal frame has first and second target derivatives that are
continuous with compact support over {lean}`U`, so the variation keeps their bounds and the uniform
equicontinuity of the second derivative. -/
theorem contDiff_two_floerConformalSection_add (hρU : IsWeight U ρ)
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hJ''c : ContinuousOn (uncurry J'') (U ×ˢ Set.univ))
    (hG''c : ContinuousOn (uncurry G'') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 3 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ContDiff ℝ 2 (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w) := by
  have hδK₂ : ContDiff ℝ 2 (uncurry δK) := hδK.of_le (by norm_num)
  -- The second target derivatives `d²X_{δK(z)}(y)` are continuous with compact support over `U`.
  have hX₂ := ω.continuous_fderiv_fderiv_hamiltonianVectorField_uncurry hδK
  have hX₂c := ω.hasCompactSupport_fderiv_fderiv_hamiltonianVectorField_uncurry hδKc
  have hX₂U : tsupport (fun q : (ℝ × ℝ) × V ↦
      fderiv ℝ (fderiv ℝ (ω.hamiltonianVectorField (δK q.1))) q.2) ⊆ U ×ˢ Set.univ :=
    (ω.tsupport_fderiv_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU
  obtain ⟨M₁, hM₁⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK₂ hδKc hδKU
  obtain ⟨M₂, hM₂⟩ := exists_bound_inv_sqrt_smul_of_hasCompactSupport hρU hX₂ hX₂c hX₂U
  exact contDiff_two_floerConformalSection he hU hJc
    (continuousOn_floerConformalZerothOrder_add hρU hGc hKs (hδK.of_le (by norm_num))) hJ'c
    (G' := fun z y ↦ G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y)
    (hG'c.sub (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK₂
      hδKU).continuousOn) hJ''c
    (G'' := fun z y ↦
      G'' z y - (√(ρ z))⁻¹ • fderiv ℝ (fderiv ℝ (ω.hamiltonianVectorField (δK z))) y)
    (hG''c.sub (continuous_inv_sqrt_smul_of_tsupport_subset hρU hX₂ hX₂U).continuousOn)
    hρ hw hwB hJC hJ hJ'K hJ' hJ''K hJ''u
    (fun z ↦ hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK₂)
    (L := L + M₁) (fun z y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM₁ z y)))
    (fun z y ↦ (hG' z y).sub
      ((ω.differentiable_fderiv_hamiltonianVectorField_of_contDiff_uncurry hδK z
        y).hasFDerivAt.const_smul (√(ρ z))⁻¹))
    (N := N + M₂) (fun z y ↦ (norm_sub_le _ _).trans (add_le_add (hG''K z y) (hM₂ z y)))
    (hG''u.sub (uniformEquicontinuous_inv_sqrt_smul_of_hasCompactSupport hρU hX₂ hX₂c hX₂U))

end ContDiffTwo

end Section

/-! ### The coefficient field on orthonormal jets -/

/-- *The coefficient field on orthonormal jets.* The coefficient field
$`(a, b, c) \mapsto b + J(z, u z) c + \rho(z)^{-1/2} C(z) a` of the linearized Floer operator on
conformal jets, applied to the orthonormal jet
$`(\xi, \rho^{-1/2} \partial s \xi, \rho^{-1/2} \partial t \xi)` of a section {lean}`ξ`, is
$`\rho^{-1/2} D_u \xi`. -/
@[simp]
theorem floerConformalJetCoeff_orthonormalJet (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z (orthonormalJet ρ ξ z) =
      (√(ρ z))⁻¹ • ω.floerLinearization J Ks Kt u ξ z := by
  rw [floerConformalJetCoeff_apply, orthonormalJet_apply, floerLinearization_eq_add,
    stdComplexLineReal_eq, stdComplexLineImag_eq]
  simp only [map_smul, smul_add]

/-- *The conformal Floer coefficient field in terms of derivatives.* Where $`J(z, \cdot)` and the
zeroth-order term $`\rho^{-1/2} G` in the orthonormal frame have derivatives {lean}`J'₀` and
{lean}`G'₀` at {lean}`u z`, and the Hamiltonian vector fields are differentiable there, the
coefficient field of the linearized Floer operator on conformal jets along {lean}`u` is
$`(J(z, u z), J'_0(\cdot) (\rho^{-1/2} \partial t u) + G'_0)` at {lean}`z`. -/
theorem floerConformalJetCoeff_eq_firstOrderJetCoeff (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    {J'₀ : V →L[ℝ] V →L[ℝ] V} {G'₀ : V →L[ℝ] V} (hJ : HasFDerivAt (J z) J'₀ (u z))
    (hG : HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) G'₀ (u z))
    (hKs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (u z))
    (hKt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (u z)) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z =
      firstOrderJetCoeff (J z (u z))
        (J'₀.flip ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)) + G'₀) := by
  have hG₀ := ω.hasFDerivAt_floerZerothOrder hJ hKs.hasFDerivAt hKt.hasFDerivAt
  rw [hG.unique (ω.hasFDerivAt_floerConformalZerothOrder ρ hG₀), floerConformalJetCoeff_def,
    floerLinearizationCoeff_eq_flip_add_fderiv_floerZerothOrder ω hJ.differentiableAt hKs hKt,
    hJ.fderiv, hG₀.fderiv, smul_add, map_smul]

/-- *The conformal Floer coefficient field is essentially bounded.* Let {lean}`U` carry almost all
of {lean}`μ`, let {lean}`J` be bounded and continuous in $`(z, y)` on $`U \times V`, and let
{lean}`J'`, {lean}`G'` be bounded derivatives in $`y` of {lean}`J` and of the zeroth-order term
$`\rho^{-1/2} G` in the orthonormal frame, continuous in $`(z, y)` on $`U \times V`, along an almost
everywhere strongly measurable map {lean}`u`, the Hamiltonian vector fields being differentiable
along {lean}`u`. If {lean}`ρ` is almost everywhere measurable and $`\rho^{-1/2} \partial t u`
essentially bounded, the coefficient field of the linearized Floer operator on conformal jets along
{lean}`u` is in $`L^{\infty}`. -/
theorem memLp_top_floerConformalJetCoeff (ω : SymplecticForm V) {μ : Measure (ℝ × ℝ)}
    {U : Set (ℝ × ℝ)} (hU : ∀ᵐ z ∂μ, z ∈ U) {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ)) (hρ : AEMeasurable ρ μ)
    {u : ℝ × ℝ → V} (hu : AEStronglyMeasurable u μ) {B C : ℝ} {K L : ℝ≥0}
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (u z)) (u z))
    (hG : ∀ z, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z (u z)) (u z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (u z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (u z))
    (huB : ∀ᵐ z ∂μ, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ μ := by
  have hcoeff (z : ℝ × ℝ) :=
    ω.floerConformalJetCoeff_eq_firstOrderJetCoeff (hJ z) (hG z) (hKs z) (hKt z)
  rw [funext hcoeff]
  exact memLp_top_firstOrderJetCoeff_flip_add hU hJc hJ'c hG'c hu
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ u (0, 1)) hJC hJ'K hG'K huB

/-! ### The $`W^{1,p}` realization of the linearized operator -/

section W1p

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (U ρ p) in
/-- The linearized Floer operator $`D_u` along {lean}`u` in the orthonormal frame of the conformal
metric $`\rho (ds^2 + dt^2)`, as an operator from the Sobolev space $`W^{1,p}_0(U, V)` of the metric
({name}`TauCeti.ConformalSobolev.W1p`) to $`L^p(U, \rho ds dt; V)`: the first-order operator
{name}`TauCeti.jetOperator` of the coefficient field
{name}`TauCeti.SymplecticForm.floerConformalJetCoeff` on orthonormal jets, which on the orthonormal
jet of a test section $`\xi` is $`\rho^{-1/2} D_u \xi`
({forward}`TauCeti.SymplecticForm.floerConformalW1pOperator_toW1p_ae_eq`). It is $`0` by convention
when this field is not essentially bounded for the area measure. -/
def floerConformalW1pOperator (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    W1p V U ρ p →L[ℝ] Lp V p (areaMeasure U ρ) :=
  (jetOperator p (areaMeasure U ρ) (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp
    (W1p V U ρ p).subtypeL

/-- The definition of the $`W^{1,p}` realization of the linearized Floer operator of a conformal
metric. -/
theorem floerConformalW1pOperator_def (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    ω.floerConformalW1pOperator U ρ p J Ks Kt u =
      (jetOperator p (areaMeasure U ρ) (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp
        (W1p V U ρ p).subtypeL :=
  (rfl)

/-- When the coefficient field on conformal jets is essentially bounded for the area measure, the
$`W^{1,p}` realization of the linearized Floer operator of a conformal metric acts pointwise on an
orthonormal $`L^p` jet $`x \in W^{1,p}` by the coefficient field. -/
theorem coeFn_floerConformalW1pOperator (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ)) (x : W1p V U ρ p) :
    ω.floerConformalW1pOperator U ρ p J Ks Kt u x =ᵐ[areaMeasure U ρ]
      fun z ↦ ω.floerConformalJetCoeff ρ J Ks Kt u z
        ((x : Lp (V × V × V) p (areaMeasure U ρ)) z) :=
  coeFn_jetOperator (p := p) hM x

/-- On the orthonormal jet of a test section {lean}`ξ`, the $`W^{1,p}` realization of the linearized
Floer operator of a conformal metric is $`\rho^{-1/2} D_u \xi`, when the coefficient field on
conformal jets is essentially bounded for the area measure. -/
theorem floerConformalW1pOperator_toW1p_ae_eq (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (ξ : testSection V U) :
    ω.floerConformalW1pOperator U ρ p J Ks Kt u (toW1p p hρ ξ) =ᵐ[areaMeasure U ρ]
      fun z ↦ (√(ρ z))⁻¹ • ω.floerLinearization J Ks Kt u ξ z := by
  filter_upwards [ω.coeFn_floerConformalW1pOperator hM (toW1p p hρ ξ), coeFn_jetLp p hρ ξ]
    with z h₁ h₂
  rw [h₁, coe_toW1p, h₂, floerConformalJetCoeff_orthonormalJet]

variable {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {w : ℝ × ℝ → V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- *A bound on the linearized Floer operator of a conformal metric.* Let {lean}`ρ` be a weight on
{lean}`U`, let {lean}`J` be bounded by {lean}`C`, and let {lean}`J'`, {lean}`G'` be derivatives in
{lean}`y` of {lean}`J` and of the zeroth-order term $`\rho^{-1/2} G` in the orthonormal frame,
bounded by {lean}`K` and {lean}`L`, with {lean}`J`, {lean}`J'`, {lean}`G'` continuous in $`(z, y)`
on $`U \times V` and the Hamiltonian vector fields differentiable. Along an almost everywhere
strongly measurable map {lean}`w` with $`\rho^{-1/2} \partial t w` essentially bounded by {lean}`B`,
the realization $`D_w : W^{1,p}_0(U, V) \to L^p(U, \rho ds dt)` of the linearized Floer operator has
norm at most $`1 + C + (K B + L)`. The bound depends on {lean}`w` only through {lean}`B`, so it is
uniform over families of maps, such as pre-glued maps, with a common bound on
$`\rho^{-1/2} \partial t w`. -/
theorem norm_floerConformalW1pOperator_apply_le (hρ : IsWeight U ρ)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    (hwB : ∀ᵐ z ∂areaMeasure U ρ, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (y : W1p V U ρ p) :
    ‖ω.floerConformalW1pOperator U ρ p J Ks Kt w y‖ ≤ (1 + C + (K * B + L)) * ‖y‖ := by
  have hM := ω.memLp_top_floerConformalJetCoeff (ae_areaMeasure_mem hρ.isOpen.measurableSet)
    hJc hJ'c hG'c hρ.aemeasurable hw hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _)
    (fun z ↦ hKs z _) (fun z ↦ hKt z _) hwB
  -- At every point the coefficient field is `(J, J'(·) (ρ^(-1/2) ∂t w) + G')`.
  have hcoeff : ∀ᵐ z ∂areaMeasure U ρ,
      ‖ω.floerConformalJetCoeff ρ J Ks Kt w z‖ ≤ 1 + C + (K * B + L) := by
    filter_upwards [hwB] with z hz
    rw [ω.floerConformalJetCoeff_eq_firstOrderJetCoeff (hJ z _) (hG z _) (hKs z _) (hKt z _)]
    exact norm_firstOrderJetCoeff_flip_add_le (hJC z _) (hJ'K z _) (hG'K z _) hz
  rw [floerConformalW1pOperator_def, ContinuousLinearMap.comp_apply]
  exact norm_jetOperator_apply_le hM hcoeff _

/-- *The linearization of the conformal Floer coefficients is the linearized Floer operator.* Let
$`2 < p < \infty` and let {lean}`ρ` have bounded geometry on {lean}`U`. Let
$`\rho^{-1/2} \partial t w` be bounded, let {lean}`J` be bounded, and let {lean}`J'`, {lean}`G'` be
bounded derivatives in $`y` of {lean}`J` and of the zeroth-order term $`\rho^{-1/2} G` in the
orthonormal frame, with {lean}`J`, {lean}`J'`, {lean}`G'` continuous in $`(z, y)` on $`U \times V`
and the Hamiltonian vector fields differentiable. At a point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)`
of $`W^{1,p}_0(U, V)` whose continuous value $`\xi_0` makes $`u_0 = w + \xi_0` a map with
$`\rho^{-1/2} \partial t u_0 = \rho^{-1/2} \partial t w + {\xi_0}_t` almost everywhere and
$`\rho^{-1/2} \partial t u_0` essentially bounded, the linearization
{name}`TauCeti.quasilinearLinearization` of the conformal Floer coefficients at {lean}`x₀` is the
$`W^{1,p}` realization of the linearized Floer operator along $`u_0`. -/
theorem quasilinearLinearization_eq_floerConformalW1pOperator (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (x₀ : W1p V U ρ p)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z + continuousValue p hρ x₀ z))
      (w z + continuousValue p hρ x₀ z))
    (hG : ∀ z, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z)
      (G' z (w z + continuousValue p hρ x₀ z)) (w z + continuousValue p hρ x₀ z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p hρ x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x₀ z))
    (hx₀ : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
          ((x₀ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hx₀B : ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1)‖ ≤ B') :
    quasilinearLinearization (continuousValue p hρ) J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x₀ =
      ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x₀)) := by
  set u₀ := w + ⇑(continuousValue p hρ x₀)
  -- `u₀ z` unfolds to the point `w z + continuousValue p hρ x₀ z` of the hypotheses
  have hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u₀) ∞ (areaMeasure U ρ) :=
    ω.memLp_top_floerConformalJetCoeff (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc
      hJ'c hG'c hρ.isWeight.aemeasurable
      (hw.add (continuousValue p hρ x₀).continuous.aestronglyMeasurable) hJC hJ'K hG'K hJ hG hKs
      hKt hx₀B
  refine ContinuousLinearMap.ext fun h ↦ Lp.ext ?_
  filter_upwards [quasilinearLinearization_apply_ae (e := continuousValue p hρ)
      (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hJ'c hG'c hw
      (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w (0, 1)) hwB hJC hJ'K
      hG'K x₀ h,
    ω.coeFn_floerConformalW1pOperator hM h, hx₀, fst_ae_eq_continuousValue hρ hp hpt h]
    with z e₁ e₂ e₃ e₄
  rw [e₁, e₂, ω.floerConformalJetCoeff_eq_firstOrderJetCoeff (hJ z) (hG z) (hKs z) (hKt z),
    firstOrderJetCoeff_apply, e₃, ← e₄]
  simp only [u₀, Pi.add_apply, add_apply, flip_apply, map_add]
  abel

/-- *The derivative of the conformal Floer section is the linearized Floer operator.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`, for
$`2 < p < \infty`, a weight of bounded geometry and differentiable Hamiltonian vector fields, at a
point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` of $`W^{1,p}_0(U, V)` for which $`u_0 = w + \xi_0` has
$`\rho^{-1/2} \partial t u_0 = \rho^{-1/2} \partial t w + {\xi_0}_t` almost everywhere and
$`\rho^{-1/2} \partial t u_0` essentially bounded, the strict derivative of the conformal Floer
section is the $`W^{1,p}` realization of the linearized Floer operator along $`u_0`. -/
theorem hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : W1p V U ρ p)
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p hρ x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x₀ z))
    (hx₀ : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
          ((x₀ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hx₀B : ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1)‖ ≤ B') :
    HasStrictFDerivAt (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w)
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x₀))) x₀ := by
  rw [← quasilinearLinearization_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K x₀ (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt hx₀ hx₀B]
  exact hasStrictFDerivAt_floerConformalSection (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable
    hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- *The linearization of the conformal Floer coefficients at the reference map is $`D_w`.* Let
$`2 < p < \infty`, let {lean}`ρ` have bounded geometry on {lean}`U`, let $`\rho^{-1/2} \partial t w`
be bounded, let {lean}`J` be bounded, and let {lean}`J'`, {lean}`G'` be bounded functions which at
the points $`(z, w(z))` are the derivatives in $`y` of {lean}`J` and of the zeroth-order term
$`\rho^{-1/2} G` in the orthonormal frame, with {lean}`J`, {lean}`J'`, {lean}`G'` continuous in
$`(z, y)` on $`U \times V` and the Hamiltonian vector fields differentiable there. Then the
linearization {name}`TauCeti.quasilinearLinearization` of the conformal Floer coefficients at $`0`
is the $`W^{1,p}` realization of the linearized Floer operator along {lean}`w`. -/
theorem quasilinearLinearization_zero_eq_floerConformalW1pOperator (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z)) (w z))
    (hG : ∀ z, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z (w z)) (w z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    quasilinearLinearization (continuousValue p hρ) J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) 0 =
      ω.floerConformalW1pOperator U ρ p J Ks Kt w := by
  have hv : w + ⇑(continuousValue p hρ (0 : W1p V U ρ p)) = w := by simp
  have h := quasilinearLinearization_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (B' := B) 0 (by simpa using hJ) (by simpa using hG) (by simpa using hKs)
    (by simpa using hKt) ?_ ?_
  · rwa [hv] at h
  · filter_upwards [Lp.coeFn_zero (V × V × V) p (areaMeasure U ρ)] with z hz
    simp only [hv, Submodule.coe_zero, hz, Pi.zero_apply, Prod.snd_zero, add_zero]
  · simpa [hv] using Filter.Eventually.of_forall hwB

/-- *The derivative of the conformal Floer section at the reference map is $`D_w`.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`, for
$`2 < p < \infty`, a weight of bounded geometry and Hamiltonian vector fields differentiable along
{lean}`w`, the strict derivative of the conformal Floer section on $`W^{1,p}_0(U, V)` around
{lean}`w` at $`0` is the $`W^{1,p}` realization of the linearized Floer operator along {lean}`w`. -/
theorem hasStrictFDerivAt_floerConformalSection_zero (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasStrictFDerivAt (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w)
      (ω.floerConformalW1pOperator U ρ p J Ks Kt w) 0 := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt]
  exact hasStrictFDerivAt_floerConformalSection (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable
    hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u 0

end W1p

end TauCeti.SymplecticForm
