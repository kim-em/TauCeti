/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator on the Sobolev spaces of the strip with boundary conditions

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and $`F_0`, $`F_1` two subspaces
of $`V`, such as the tangent spaces of two Lagrangians in a trivialization along the boundary of a
strip. The linearized Floer operator along a map $`u` of the strip $`\mathbb{R} \times [0, 1]`,

$`D_u \xi = \partial s \xi + J(u) \partial t \xi + (\text{linearized zeroth-order terms}) \xi`

({name}`TauCeti.SymplecticForm.floerLinearization`), is a first-order operator with coefficient
field {name}`TauCeti.SymplecticForm.floerJetCoeff` on jets. This file realizes it on the Sobolev
space $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` of sections with boundary values in $`F_0` at
$`t = 0` and in $`F_1` at $`t = 1` ({name}`TauCeti.StripSobolev.W1p` applied to $`F_0`, $`F_1`
and $`p`), as the bounded operator

{forward}`TauCeti.SymplecticForm.floerStripSobolevOperator` applied to
$`p, F_0, F_1, J, K_s, K_t, u`, of type $`W^{1,p}_F \to L^p`,

with values in $`L^p(\mathbb{R} \times [0, 1], V)`. It is the strip counterpart of the realization
{name}`TauCeti.SymplecticForm.floerSobolevOperator` on the cylinder. When the coefficients are
essentially bounded it acts pointwise on $`L^p` jets
({forward}`TauCeti.SymplecticForm.coeFn_floerStripSobolevOperator`), and on the jet of a test
section $`\xi` it is $`D_u \xi`
({forward}`TauCeti.SymplecticForm.floerStripSobolevOperator_jetLp_ae_eq`).

*The derivative of the Floer section of the strip.* For $`2 < p < \infty` the elements of
$`W^{1,p}_F` have continuous representatives on the whole plane
({name}`TauCeti.StripSobolev.continuousValueIccExtend`), so the Floer section
{name}`TauCeti.SymplecticForm.floerSection` around a reference map $`w` is defined on $`W^{1,p}_F`.
Its zeros are the strips with boundary on $`w + F_0` and $`w + F_1` near $`w`. At a point
$`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` for which $`u_0 = w + \xi_0` has
$`\partial t u_0 = \partial t w + {\xi_0}_t` almost everywhere, essentially bounded, the
linearization of the Floer coefficients is the realization $`D_{u_0}`
({forward}`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerStripSobolevOperator`), so
$`D_{u_0}` is the strict derivative of the Floer section at $`x_0`
({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_floerStripSobolevOperator`); at the
reference map, $`x_0 = 0`, the linearization is $`D_w`
({forward}`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerStripSobolevOperator`),
which is therefore the strict derivative there
({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero_floerStripSobolevOperator`).
This is how surjectivity and Fredholm properties of $`D_w`, such as the surjectivity of the
universal operator obtained by adding Hamiltonian variations
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective")}`TauCeti.SymplecticForm.range_floerStripSobolevOperator_sup_span_hamiltonianVariations_eq_top`),
become properties of the derivative of the Floer section of the strip, as the implicit function and
Sard–Smale theorems require.

## Main definitions

* {forward}`TauCeti.SymplecticForm.floerStripSobolevOperator`: the linearized Floer operator
  $`W^{1,p}_F(\mathbb{R} \times [0, 1], V) \to L^p(\mathbb{R} \times [0, 1], V)` of the strip with
  boundary values in $`F_0`, $`F_1`.

## Main results

* {forward}`TauCeti.SymplecticForm.floerStripSobolevOperator_jetLp_ae_eq`: on the jet of a test
  section the realization is the linearized Floer operator.
* {forward}`TauCeti.SymplecticForm.memLp_floerJetCoeff_of_floerStripSobolevOperator_comp_eq_id`: a
  realization with a right inverse has essentially bounded coefficients.
* {forward}`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerStripSobolevOperator`,
  {forward}`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerStripSobolevOperator`: the
  linearization of the Floer coefficients is the realization.
* {forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_floerStripSobolevOperator`,
  {forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero_floerStripSobolevOperator`:
  the realization is the strict derivative of the Floer section of the strip.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 (the linearized operator as the derivative of the
  nonlinear section).
* D. Auroux, _A beginner's introduction to Fukaya categories_, in *Contact and Symplectic
  Topology*, Bolyai Soc. Math. Stud. 26 (2014), §1.2, on Floer strips with Lagrangian boundary.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

open StripSobolev (stripMeasure jetLp jetLp_mem_jetClosure coeFn_jetLp testSection W1p
  continuousValueIccExtend fst_ae_eq_continuousValueIccExtend)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : Submodule ℝ V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u w : ℝ × ℝ → V}

/-! ### The Sobolev realization on the strip -/

variable (ω p F₀ F₁ J Ks Kt u) in
/-- The linearized Floer operator $`D_u` along a map {lean}`u` of the strip, as an operator from the
Sobolev space $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` of sections with boundary values in
{lean}`F₀` and {lean}`F₁` ({name}`TauCeti.StripSobolev.W1p`; for $`p = \infty` only the closure of
the test sections, not $`W^{1,\infty}`) to $`L^p(\mathbb{R} \times [0, 1], V)`. It is $`0` by
convention when the coefficients of $`D_u` are not essentially bounded on the strip. -/
def floerStripSobolevOperator : W1p F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  (jetOperator p stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p F₀ F₁ p).subtypeL

variable (ω p F₀ F₁ J Ks Kt u) in
/-- The definition of the Sobolev realization of the linearized Floer operator on the strip: the
first-order operator {name}`TauCeti.jetOperator` of the coefficient field on jets, restricted to
{lean}`TauCeti.StripSobolev.W1p F₀ F₁ p`. -/
theorem floerStripSobolevOperator_def :
    ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u =
      (jetOperator p stripMeasure (ω.floerJetCoeff J Ks Kt u)).comp (W1p F₀ F₁ p).subtypeL :=
  (rfl)

/-- When the coefficients of $`D_u` are essentially bounded on the strip, the Sobolev realization of
the linearized Floer operator acts pointwise on an $`L^p` jet $`x \in W^{1,p}_F` by the coefficient
field. -/
theorem coeFn_floerStripSobolevOperator (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
    (x : W1p F₀ F₁ p) :
    ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u x =ᵐ[stripMeasure]
      fun z ↦ ω.floerJetCoeff J Ks Kt u z ((x : Lp (V × V × V) p stripMeasure) z) :=
  coeFn_jetOperator (p := p) hM x

/-- On the jet of a test section {lean}`ξ` of the strip, the Sobolev realization of the linearized
Floer operator is $`D_u \xi`, when the coefficients of $`D_u` are essentially bounded on the strip.
-/
theorem floerStripSobolevOperator_jetLp_ae_eq
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure) (ξ : testSection F₀ F₁) :
    ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u
        ⟨jetLp p (testSection F₀ F₁) ξ, jetLp_mem_jetClosure ξ⟩ =ᵐ[stripMeasure]
      ω.floerLinearization J Ks Kt u ξ := by
  filter_upwards [coeFn_floerStripSobolevOperator hM
      ⟨jetLp p (testSection F₀ F₁) ξ, jetLp_mem_jetClosure ξ⟩, coeFn_jetLp p ξ] with z h₁ h₂
  rw [h₁, h₂, floerJetCoeff_jet]

/-- A Sobolev realization of the linearized Floer operator on the strip that has a right inverse has
essentially bounded coefficients, as soon as $`L^p(\mathbb{R} \times [0, 1], V)` is nontrivial:
otherwise the realization is $`0` by convention. -/
theorem memLp_floerJetCoeff_of_floerStripSobolevOperator_comp_eq_id
    [Nontrivial (Lp V p stripMeasure)] {Q : Lp V p stripMeasure →L[ℝ] W1p F₀ F₁ p}
    (hQ : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt u).comp Q = ContinuousLinearMap.id ℝ _) :
    MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure :=
  memLp_of_jetOperator_comp_comp_eq_id (by rwa [floerStripSobolevOperator_def] at hQ)

/-! ### The derivative of the Floer section of the strip -/

section Linearization

variable {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- *The linearization of the Floer coefficients on the strip is the linearized Floer operator.* Let
$`2 < p < \infty`, let $`\partial t w` be bounded, let {lean}`J` be bounded and continuous, and let
{lean}`J'`, {lean}`G'` be bounded, continuous derivatives in $`y` of {lean}`J` and of the
zeroth-order term $`G = -X_{K_s} - J X_{K_t}`, the Hamiltonian vector fields being differentiable.
At a point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` of $`W^{1,p}_F` of the strip whose continuous
value $`\xi_0` makes $`u_0 = w + \xi_0` a map with $`\partial t u_0 = \partial t w + {\xi_0}_t`
almost everywhere and $`\partial t u_0` essentially bounded, the linearization
{name}`TauCeti.quasilinearLinearization` of the Floer coefficients at {lean}`x₀` is the Sobolev
realization $`D_{u_0}` of the linearized Floer operator along $`u_0` on the strip. -/
theorem quasilinearLinearization_eq_floerStripSobolevOperator (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J)) (hJ'c : Continuous (Function.uncurry J'))
    (hG'c : Continuous (Function.uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    {B B' C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (x₀ : W1p F₀ F₁ p)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
      (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
    (hG : ∀ z, HasFDerivAt (ω.floerZerothOrder J Ks Kt z)
      (G' z (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
      (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
    (hx₀ : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ (w + ⇑(continuousValueIccExtend F₀ F₁ p x₀)) z (0, 1) =
        fderiv ℝ w z (0, 1) + ((x₀ : Lp (V × V × V) p stripMeasure) z).2.2)
    (hx₀B : ∀ᵐ z ∂stripMeasure,
      ‖fderiv ℝ (w + ⇑(continuousValueIccExtend F₀ F₁ p x₀)) z (0, 1)‖ ≤ B') :
    quasilinearLinearization (continuousValueIccExtend F₀ F₁ p) J J' G' w
        (fun z ↦ fderiv ℝ w z (0, 1)) x₀ =
      ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt
        (w + ⇑(continuousValueIccExtend F₀ F₁ p x₀)) := by
  rw [floerStripSobolevOperator_def]
  exact quasilinearLinearization_eq_jetOperator_floerJetCoeff
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hJ'c hG'c hw hwB hJC hJ'K hG'K x₀ hJ hG hKs hKt
    hx₀ hx₀B

/-- *The linearization of the Floer coefficients on the strip at the reference map is $`D_w`.* Let
$`2 < p < \infty`, let $`\partial t w` be bounded, let {lean}`J` be bounded and continuous, and let
{lean}`J'`, {lean}`G'` be bounded, continuous functions which at the points $`(z, w(z))` are the
derivatives in $`y` of {lean}`J` and of the zeroth-order term $`G = -X_{K_s} - J X_{K_t}`, the
Hamiltonian vector fields being differentiable there. Then the linearization
{name}`TauCeti.quasilinearLinearization` of the Floer coefficients at $`0` is the Sobolev
realization $`D_w` of the linearized Floer operator along {lean}`w` on $`W^{1,p}_F` of the strip. -/
theorem quasilinearLinearization_zero_eq_floerStripSobolevOperator (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J)) (hJ'c : Continuous (Function.uncurry J'))
    (hG'c : Continuous (Function.uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z)) (w z))
    (hG : ∀ z, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z (w z)) (w z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    quasilinearLinearization (continuousValueIccExtend F₀ F₁ p) J J' G' w
        (fun z ↦ fderiv ℝ w z (0, 1)) 0 =
      ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w := by
  rw [floerStripSobolevOperator_def]
  exact quasilinearLinearization_zero_eq_jetOperator_floerJetCoeff
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hJ'c hG'c hw hwB hJC hJ'K hG'K hJ hG hKs hKt

/-- *The derivative of the Floer section of the strip is the linearized Floer operator.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, with differentiable
Hamiltonian vector fields, at a point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` of $`W^{1,p}_F` of the
strip for which $`u_0 = w + \xi_0` has $`\partial t u_0 = \partial t w + {\xi_0}_t` almost
everywhere and $`\partial t u_0` essentially bounded, the strict derivative of the Floer section of
the strip around {lean}`w` is the Sobolev realization $`D_{u_0}` of the linearized Floer operator
along $`u_0`. -/
theorem hasStrictFDerivAt_floerSection_floerStripSobolevOperator (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : W1p F₀ F₁ p)
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValueIccExtend F₀ F₁ p x₀ z))
    (hx₀ : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ (w + ⇑(continuousValueIccExtend F₀ F₁ p x₀)) z (0, 1) =
        fderiv ℝ w z (0, 1) + ((x₀ : Lp (V × V × V) p stripMeasure) z).2.2)
    (hx₀B : ∀ᵐ z ∂stripMeasure,
      ‖fderiv ℝ (w + ⇑(continuousValueIccExtend F₀ F₁ p x₀)) z (0, 1)‖ ≤ B') :
    HasStrictFDerivAt (ω.floerSection (continuousValueIccExtend F₀ F₁ p) J Ks Kt w)
      (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt
        (w + ⇑(continuousValueIccExtend F₀ F₁ p x₀))) x₀ := by
  rw [floerStripSobolevOperator_def]
  exact hasStrictFDerivAt_floerSection_jetOperator_floerJetCoeff
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K
    hG'u x₀ hKs hKt hx₀ hx₀B

/-- *The derivative of the Floer section of the strip at the reference map is $`D_w`.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, with Hamiltonian vector
fields differentiable along {lean}`w`, the strict derivative of the Floer section on $`W^{1,p}_F` of
the strip around {lean}`w` at $`0` is the Sobolev realization $`D_w` of the linearized Floer
operator along {lean}`w`. -/
theorem hasStrictFDerivAt_floerSection_zero_floerStripSobolevOperator (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasStrictFDerivAt (ω.floerSection (continuousValueIccExtend F₀ F₁ p) J Ks Kt w)
      (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w) 0 := by
  rw [floerStripSobolevOperator_def]
  exact hasStrictFDerivAt_floerSection_zero_jetOperator_floerJetCoeff
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K
    hG'u hKs hKt

end Linearization

end TauCeti.SymplecticForm
