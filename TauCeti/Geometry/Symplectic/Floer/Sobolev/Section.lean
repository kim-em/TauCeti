/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.QuasilinearSection.Newton
public import TauCeti.Analysis.Sobolev.QuasilinearSection.Smooth
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# The Floer section on spaces of $`W^{1,p}` jets

Let $`(V, \omega)` be a finite-dimensional symplectic vector space. The Floer operator
({name}`TauCeti.SymplecticForm.floerOperator`)

$`F(u) = \partial s u - X_{K_s}(u) + J(u) (\partial t u - X_{K_t}(u))`

is a quasilinear first-order operator $`\partial s u + A(z, u) \partial t u + G(z, u)` with $`A = J`
and the zeroth-order term $`G = -X_{K_s} - J X_{K_t}`
({name}`TauCeti.SymplecticForm.floerZerothOrder`;
{name}`TauCeti.SymplecticForm.floerOperator_eq_add_floerZerothOrder`). The *Floer section* around a
reference map $`w`, {forward}`TauCeti.SymplecticForm.floerSection`, is therefore the quasilinear
section {name}`TauCeti.quasilinearSection` of these coefficients, with $`b = \partial t w`. It is
defined on any space $`X` of $`L^p(\mu)` jets $`(\xi, \xi_s, \xi_t)` whose values have continuous
representatives $`e`, a continuous $`\mathbb{R}`-linear map from $`X` to the bounded continuous
functions from $`\mathbb{R} \times \mathbb{R}` to $`V`. For $`2 < p < \infty` the Sobolev embedding
supplies them on $`W^{1,p}(\mathbb{R} \times S^1, V)` of the cylinder
({name}`TauCeti.CylinderSobolev.continuousValue`) and on $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)`
of the strip with boundary values in subspaces $`F_0`, $`F_1`
({name}`TauCeti.StripSobolev.continuousValueIccExtend`). For a reference map with $`F(w) = 0`, the
zeros of the section are the weak solutions of the Floer equation near $`w`: cylinders, respectively
strips with boundary on $`w + F_0` and $`w + F_1`, which with $`K_s = 0` and $`K_t = H` solve
$`\partial s u + J(u) (\partial t u - X_H(u)) = 0` weakly, the linear model of the strips of
Lagrangian Floer homology.

When $`J` and $`G` are continuous in $`(z, y)`, $`w` is differentiable, $`\partial t w` and $`J` are
bounded, and $`J` and $`G` are Lipschitz in $`y` uniformly in $`z`, its value at the jet of a
differentiable section $`\xi` is $`F(w + \xi) - F(w)` almost everywhere
({forward}`TauCeti.SymplecticForm.floerSection_ae_eq_of_ae_eq_jet`). If moreover $`J` and $`G` are
differentiable in $`y`, with bounded, jointly continuous derivatives $`J'`, $`G'` that are uniformly
equicontinuous, it is strictly differentiable, with derivative the linearization
{name}`TauCeti.quasilinearLinearization` of these coefficients
({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`), and hence continuously
differentiable ({forward}`TauCeti.SymplecticForm.contDiff_floerSection`). It is $`C^{n+1}` when,
along $`w` and uniformly in $`z`, $`J` is uniformly $`C^{n+1}` in $`y` and $`J'` (paired with
$`\partial t w`) and $`G'` are uniformly $`C^n`, as maps into bounded continuous functions with the
sup norm ({forward}`TauCeti.SymplecticForm.contDiff_floerSection_of_uniformContDiffOn`, from
{name}`TauCeti.contDiff_quasilinearSection`); the Sard–Smale theorem asks for class $`C^k` with $`k`
larger than the Fredholm index. It is also $`C^2` when $`J` and $`G` are twice differentiable in
$`y`, with bounded, continuous, uniformly equicontinuous second derivatives $`J''`, $`G''`
({forward}`TauCeti.SymplecticForm.contDiff_two_floerSection`), the regularity the Sard–Smale theorem
asks of it for problems of index one.

*The derivative is the linearized Floer operator.* The zeroth-order part of the linearized Floer
operator along a map $`u` is $`\eta \mapsto (dJ(z, u) \eta) \partial t u + dG(z, u) \eta`
({name}`TauCeti.SymplecticForm.floerLinearizationCoeff_eq_flip_add_fderiv_floerZerothOrder`), and
the linearization of the Floer coefficients at $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` is
$`h \mapsto h_s + J(u_0) h_t + (J'(u_0) h) (\partial t w + {\xi_0}_t) + G'(u_0) h` with
$`u_0 = w + \xi_0`. On $`W^{1,p}` of the cylinder, when the Hamiltonian vector fields are
differentiable and $`u_0` has the classical derivative $`\partial t u_0 = \partial t w + {\xi_0}_t`
almost everywhere, essentially bounded, the two agree: the linearization is the Sobolev realization
$`D_{u_0}` of the linearized Floer operator ({name}`TauCeti.SymplecticForm.floerSobolevOperator`;
{forward}`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerSobolevOperator`), which is
therefore the strict derivative of the Floer section at $`x_0`
({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_floerSobolevOperator`). At the
reference map, $`x_0 = 0`, the conditions on $`x_0` hold automatically, and the derivative of the
Floer section around $`w` at $`0` is $`D_w`
({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`). These are specializations
of identifications on any space $`X` of jets with continuous representatives $`e`, where the
linearization and the strict derivative are the first-order operator {name}`TauCeti.jetOperator` of
the coefficient field of $`D_{u_0}` restricted to $`X`
({forward}`TauCeti.SymplecticForm.quasilinearLinearization_eq_jetOperator_floerJetCoeff`,
{forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_jetOperator_floerJetCoeff` and their
forms at $`0`); the strip with boundary conditions is the other specialization. Through these
identifications, properties of $`D_w` such as being Fredholm or onto become properties of the
derivative of the Floer section, as the implicit function and Sard–Smale theorems require.

Under the hypotheses of {forward}`TauCeti.SymplecticForm.floerSection_apply_ae` ($`\partial t w` and
$`J` bounded, $`J` and $`G` Lipschitz in $`y` uniformly in $`z`), the Floer section is everywhere
given by its pointwise formula; outside them it may take the junk value $`0`. Under these
hypotheses, with $`w` differentiable, the zeros of the Floer section are the
$`x = (\xi, \xi_s, \xi_t)` in $`X` for which $`u = w + \xi` is a weak solution of $`F(u) = F(w)`:
the equation holds almost everywhere with the weak derivatives $`\xi_s`, $`\xi_t` of $`\xi` in place
of its classical derivatives. Agreement with {name}`TauCeti.SymplecticForm.floerOperator` is proved
only on jets of differentiable sections
({forward}`TauCeti.SymplecticForm.floerSection_ae_eq_of_ae_eq_jet`). When the reference map is
itself a Floer cylinder or strip, $`F(w) = 0`, these zeros are the weak solutions of the Floer
equation near $`w`. By the pointwise formula
{forward}`TauCeti.SymplecticForm.floerSection_apply_ae`, such a zero satisfies the Floer equation
for $`u = w + \xi` almost everywhere. On the cylinder, for periodic $`w`, $`J` of class
$`C^{\mathcal{l}}` and $`K_s`, $`K_t` of class $`C^{\mathcal{l}+1}`, with $`J(z, u z)^2 = -1`,
elliptic regularity makes $`u` of class $`C^{\mathcal{l}}`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity")}`TauCeti.SymplecticForm.contDiff_add_continuousValue_of_ae_floer`);
on the strip, for $`w` of class $`C^{\mathcal{l}}` on the open strip, it makes $`u` of class
$`C^{\mathcal{l}}` on the open strip $`\mathbb{R} \times (0, 1)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity")}`TauCeti.SymplecticForm.contDiffOn_add_continuousValueIccExtend_of_ae_floer`).
The Floer section is the map to which the implicit function theorem and the Sard–Smale theorem are
applied in the transversality theory of Floer cylinders and strips. For a reference map with $`F(w)`
in $`L^p`, such as a pre-glued map, the Floer section plus the constant $`F(w)` agrees with
$`\xi \mapsto F(w + \xi)` on jets of differentiable sections, and has the same derivative. For any
$`c \in L^p` representing $`F(w)`, the zeros of $`c + S` are exactly the $`x` for which $`w + \xi`
is a weak solution of the Floer equation
({forward}`TauCeti.SymplecticForm.add_floerSection_eq_zero_iff`).

*Zeros near an approximate solution.* On $`W^{1,p}` of the cylinder, a right inverse $`Q` of $`D_w`
is a right inverse of the derivative of the Floer section at $`0`
({forward}`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerSobolevOperator`), so the
Newton iteration of {name}`TauCeti.exists_mem_range_norm_le_add_quasilinearSection_eq_zero` applies:
when the coefficients have bounded and Lipschitz derivatives in $`y` and $`\|c\|` is small compared
with $`\|Q\|`, $`c + S` has a zero in the range of $`Q` of norm at most $`2 \|Q\| \|c\|`
({forward}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero`), and it is the
only one in a ball of radius depending only on $`\|Q\|` and the coefficient bounds
({forward}`TauCeti.SymplecticForm.eq_of_add_floerSection_eq_zero`). This is the analytic core of
gluing Floer cylinders, where $`w` is a pre-glued map and $`c = F(w)` its error.

## Main definitions

* {forward}`TauCeti.SymplecticForm.floerSection`: the quasilinear section with $`A = J`, $`G` =
  {name}`TauCeti.SymplecticForm.floerZerothOrder` and $`b = \partial t w`; under the hypotheses of
  {forward}`TauCeti.SymplecticForm.floerSection_ae_eq_of_ae_eq_jet`, on jets of differentiable
  sections it equals $`F(w + \xi) - F(w)` almost everywhere.

## Main results

* {forward}`TauCeti.SymplecticForm.floerSection_apply_ae`: the pointwise formula of the Floer
  section.
* {forward}`TauCeti.SymplecticForm.floerSection_zero`: it vanishes at the reference map.
* {forward}`TauCeti.SymplecticForm.floerSection_ae_eq_of_ae_eq_jet`: under bounds on the
  coefficients, on the jet of a differentiable section $`\xi` the Floer section is
  $`F(w + \xi) - F(w)` almost everywhere.
* {forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`: for coefficients differentiable
  in $`y` with bounded, continuous, uniformly equicontinuous derivatives, the Floer section is
  strictly differentiable, with derivative the linearization of the Floer coefficients.
* {forward}`TauCeti.SymplecticForm.contDiff_floerSection`: under the same hypotheses, the Floer
  section is $`C^1`.
* {forward}`TauCeti.SymplecticForm.contDiff_floerSection_of_uniformContDiffOn`: when $`J` is
  uniformly $`C^{n+1}` and $`J'` (paired with $`\partial t w`) and $`G'` are uniformly $`C^n` in
  $`y` along $`w`, uniformly in $`z`, the Floer section is $`C^{n+1}`.
* {forward}`TauCeti.SymplecticForm.contDiff_two_floerSection`: with bounded, uniformly
  equicontinuous second derivatives of the coefficients, the Floer section is $`C^2`.
* {forward}`TauCeti.SymplecticForm.quasilinearLinearization_eq_jetOperator_floerJetCoeff`,
  {forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_jetOperator_floerJetCoeff`: on any
  space of jets with continuous representatives, at a point whose value has bounded classical
  $`t`-derivative equal to its weak one, the linearization of the Floer coefficients, and so the
  strict derivative of the Floer section, is the first-order operator of the Floer coefficient
  field.
* {forward}`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerSobolevOperator`: at a point
  whose value has bounded classical $`t`-derivative equal to its weak one, the linearization of the
  Floer coefficients is the Sobolev realization of the linearized Floer operator.
* {forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_floerSobolevOperator`: the strict
  derivative of the Floer section at such a point $`x_0` is $`D_{w + \xi_0}`.
* {forward}`TauCeti.SymplecticForm.quasilinearLinearization_zero_eq_floerSobolevOperator`: the
  linearization of the Floer coefficients at the reference map is $`D_w`.
* {forward}`TauCeti.SymplecticForm.add_floerSection_eq_zero_iff`: the zeros of the Floer section
  plus the defect $`F(w)` are the weak solutions of the Floer equation.
* {forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`: the strict derivative of
  the Floer section at the reference map is $`D_w`.
* {forward}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero`,
  {forward}`TauCeti.SymplecticForm.eq_of_add_floerSection_eq_zero`: existence and uniqueness of
  zeros of the Floer section plus a small constant, in the range of a right inverse of $`D_w`.
* {forward}`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerSection_of_mul_norm_le`: a right
  inverse $`Q` of $`D_w` gives a right inverse of norm at most $`2 \|Q\|` of the derivative of the
  Floer section at every point of a ball around $`0` whose radius depends only on $`\|Q\|` and the
  bounds on the coefficients.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, Section 3.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Sections 3.1
  and 3.5 (the latter on the Newton iteration near an approximate solution).
* D. Auroux, _A beginner's introduction to Fukaya categories_, in *Contact and Symplectic
  Topology*, Bolyai Soc. Math. Stud. 26 (2014), §1.2, on Floer strips with Lagrangian boundary.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

open StripSobolev (jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}

/-- *The Floer section* around a reference map {lean}`w`, on a space {lean}`X` of $`L^p(\mu)` jets
whose values have the continuous representatives {lean}`e`: the quasilinear section
{name}`TauCeti.quasilinearSection` from {lean}`X` to $`L^p(\mu)` of the Floer operator, with
coefficients $`A = J` and $`G = -X_{K_s} - J X_{K_t}` and with $`b = \partial t w`. Under the
hypotheses of {forward}`TauCeti.SymplecticForm.floerSection_ae_eq_of_ae_eq_jet` ({lean}`J` and $`G`
continuous in $`(z, y)`, {lean}`w` differentiable, $`\partial t w` and {lean}`J` bounded, {lean}`J`
and $`G` Lipschitz in $`y`), on the jet of a differentiable section $`\xi` it is almost everywhere
$`F(w + \xi) - F(w)`. When the pointwise expression of the section does not lie in $`L^p`, its value
is $`0`. -/
def floerSection (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (x : X) : Lp V p μ :=
  quasilinearSection e J (ω.floerZerothOrder J Ks Kt) w (fun z ↦ fderiv ℝ w z (0, 1)) x

/-- The Floer section is the quasilinear section of the Floer coefficients. -/
theorem floerSection_def (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) :
    ω.floerSection e J Ks Kt w =
      quasilinearSection e J (ω.floerZerothOrder J Ks Kt) w (fun z ↦ fderiv ℝ w z (0, 1)) :=
  (rfl)

/-- The Floer section vanishes at the reference map. -/
@[simp]
theorem floerSection_zero (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) :
    ω.floerSection e J Ks Kt w 0 = 0 :=
  quasilinearSection_zero

variable {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- *The pointwise formula of the Floer section.* Let {lean}`e` give continuous representatives of
the values of the elements of {lean}`X`, let $`\partial t w` be bounded, and let {lean}`J` and the
zeroth-order term $`G = -X_{K_s} - J X_{K_t}` be continuous in $`(z, y)` and Lipschitz in $`y`
uniformly in $`z`, with {lean}`J` bounded. Then the Floer section at $`x = (\xi, \xi_s, \xi_t)` is
almost everywhere
$`\xi_s + J(w + \xi) (\partial t w + \xi_t) - J(w) \partial t w + G(w + \xi) - G(w)`, with $`\xi`
read through {lean}`e x`. -/
theorem floerSection_apply_ae
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (x : X) :
    ω.floerSection e J Ks Kt w x =ᵐ[μ] fun z ↦
      ((x : Lp (V × V × V) p μ) z).2.1 +
        (J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) -
          J z (w z) (fderiv ℝ w z (0, 1))) +
        (ω.floerZerothOrder J Ks Kt z (w z + e x z) - ω.floerZerothOrder J Ks Kt z (w z)) :=
  quasilinearSection_apply_ae he (.of_forall Set.mem_univ) hJc.continuousOn hGc.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1))
    hwB hJC hJL hGL x

/-- *The Floer section on jets of sections is the change of the Floer operator.* Let {lean}`e` give
continuous representatives of the values of the elements of {lean}`X`, let {lean}`w` be
differentiable with $`\partial t w` bounded, and let {lean}`J` and the zeroth-order term
$`G = -X_{K_s} - J X_{K_t}` be continuous in $`(z, y)` and Lipschitz in $`y` uniformly in $`z`, with
{lean}`J` bounded. If $`x \in X` is almost everywhere the jet of a differentiable section {lean}`ξ`,
the Floer section at {lean}`x` is almost everywhere $`F(w + \xi) - F(w)`. -/
theorem floerSection_ae_eq_of_ae_eq_jet
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : Differentiable ℝ w) {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z)) {x : X} {ξ : ℝ × ℝ → V}
    (hξ : Differentiable ℝ ξ) (hx : (x : Lp (V × V × V) p μ) =ᵐ[μ] jet ξ) :
    ω.floerSection e J Ks Kt w x =ᵐ[μ] fun z ↦
      ω.floerOperator J Ks Kt (w + ξ) z - ω.floerOperator J Ks Kt w z := by
  filter_upwards [quasilinearSection_ae_eq_of_ae_eq_jet he (.of_forall Set.mem_univ)
    hJc.continuousOn hGc.continuousOn
    hw.continuous.aestronglyMeasurable (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1))
    hwB hJC hJL hGL hx]
    with z hz
  rw [floerSection_def, hz, floerOperator_eq_add_floerZerothOrder,
    floerOperator_eq_add_floerZerothOrder, fderiv_add (hw z) (hξ z), Pi.add_apply]
  simp only [add_apply, map_add]
  abel

/-- *The zeros of the Floer section plus the defect are the weak solutions.* Let {lean}`e` give
continuous representatives of the values of the elements of {lean}`X`, let $`\partial t w` be
bounded, and let {lean}`J` and the zeroth-order term $`G = -X_{K_s} - J X_{K_t}` be continuous in
$`(z, y)` and Lipschitz in $`y` uniformly in $`z`, with {lean}`J` bounded. Let $`c \in L^p`
represent the Floer operator $`F(w)` of the reference map. Then $`c + S(x) = 0` for the Floer
section $`S` around {lean}`w` exactly when $`u = w + \xi`, with $`\xi` the value of
$`x = (\xi, \xi_s, \xi_t)`, solves the Floer equation almost everywhere with the weak derivatives
$`\partial s w + \xi_s` and $`\partial t w + \xi_t` in place of $`\partial s u` and $`\partial t u`.
-/
theorem add_floerSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    {c : Lp V p μ} (hc : c =ᵐ[μ] ω.floerOperator J Ks Kt w) (x : X) :
    c + ω.floerSection e J Ks Kt w x = 0 ↔ ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0 := by
  have h : ⇑(c + ω.floerSection e J Ks Kt w x) =ᵐ[μ] fun z ↦
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) := by
    filter_upwards [Lp.coeFn_add c (ω.floerSection e J Ks Kt w x), hc,
      floerSection_apply_ae he hJc hGc hw hwB hJC hJL hGL x] with z h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, floerOperator_eq_add_floerZerothOrder]
    simp only [floerZerothOrder_def, map_sub, map_add]
    abel
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨fun h₀ ↦ by filter_upwards [h, h₀] with z h₁ h₂; rwa [← h₁],
    fun h₀ ↦ by filter_upwards [h, h₀] with z h₁ h₂; rwa [h₁]⟩

/-- *The Floer section is strictly differentiable.* Let {lean}`e` give continuous representatives of
the values of the elements of {lean}`X`, and let $`\partial t w` be bounded. Let {lean}`J` and the
zeroth-order term $`G = -X_{K_s} - J X_{K_t}` be differentiable in $`y`, with derivatives {lean}`J'`
and {lean}`G'` that are bounded and uniformly continuous in $`y` uniformly in $`z`, and let
{lean}`J`, {lean}`J'`, $`G`, {lean}`G'` be continuous in $`(z, y)`, with {lean}`J` bounded. Then the
Floer section is strictly differentiable at every $`x_0 \in X`, with derivative the linearization
{name}`TauCeti.quasilinearLinearization` of the Floer coefficients at {lean}`x₀`. -/
theorem hasStrictFDerivAt_floerSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : X) :
    HasStrictFDerivAt (ω.floerSection e J Ks Kt w)
      (quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x₀) x₀ := by
  rw [floerSection_def]
  exact hasStrictFDerivAt_quasilinearSection he (.of_forall Set.mem_univ) hJc.continuousOn
    hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- *The Floer section is $`C^1`.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, the Floer section is strictly
differentiable at every point, hence continuously differentiable. -/
theorem contDiff_floerSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') :
    ContDiff ℝ 1 (ω.floerSection e J Ks Kt w) :=
  contDiff_one_of_forall_hasStrictFDerivAt fun x₀ ↦ hasStrictFDerivAt_floerSection he hJc hGc
    hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- *The Floer section is $`C^{n+1}`.* Let {lean}`e` give continuous representatives of the values
of the elements of {lean}`X`, and let $`\partial t w` be bounded and continuous. Let {lean}`J` and
the zeroth-order term $`G = -X_{K_s} - J X_{K_t}` be differentiable in $`y`, with derivatives
{lean}`J'` and {lean}`G'`, let {lean}`J`, {lean}`J'`, $`G`, {lean}`G'` be continuous in $`(z, y)`,
and let {lean}`J` and {lean}`G'` be bounded. Suppose that, along {lean}`w` and uniformly in $`z`,
{lean}`J` is uniformly $`C^{n+1}` in $`y` and $`(J' \cdot) \partial t w` and {lean}`G'` are
uniformly $`C^n`: as maps into bounded continuous functions with the sup norm,
{lean}`fun y : V ↦ fun z ↦ J z (w z + y)` is uniformly $`C^{n+1}`, and
$`y \mapsto (z \mapsto (J'(z, w(z) + y)\,\cdot\,)(\partial t w(z)))` and
{lean}`fun y : V ↦ fun z ↦ G' z (w z + y)` are Lipschitz and uniformly $`C^n`. Then the Floer
section is $`C^{n+1}`. This is the regularity that the Sard–Smale theorem asks of the Floer section
for moduli spaces of index at most {lean}`n`. -/
theorem contDiff_floerSection_of_uniformContDiffOn
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {b : ℝ × ℝ →ᵇ V} (hb : ⇑b = fun z ↦ fderiv ℝ w z (0, 1))
    {C : ℝ} {L : ℝ≥0} (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) {n : ℕ}
    {JF : V → ℝ × ℝ →ᵇ (V →L[ℝ] V)} (hJF : ∀ y z, JF y z = J z (w z + y))
    (hJFn : UniformContDiffOn ℝ (n + 1) JF Set.univ)
    {J'bF : V → ℝ × ℝ →ᵇ (V →L[ℝ] V)} (hJ'bF : ∀ y z, J'bF y z = (J' z (w z + y)).flip (b z))
    {CJ'b : ℝ≥0} (hJ'bFL : LipschitzWith CJ'b J'bF) (hJ'bFn : UniformContDiffOn ℝ n J'bF Set.univ)
    {G'F : V → ℝ × ℝ →ᵇ (V →L[ℝ] V)} (hG'F : ∀ y z, G'F y z = G' z (w z + y)) {CG' : ℝ≥0}
    (hG'FL : LipschitzWith CG' G'F) (hG'Fn : UniformContDiffOn ℝ n G'F Set.univ) :
    ContDiff ℝ (n + 1) (ω.floerSection e J Ks Kt w) := by
  rw [floerSection_def, ← hb]
  exact contDiff_quasilinearSection he (.of_forall Set.mem_univ) hJc.continuousOn hGc.continuousOn
    hJ'c.continuousOn hG'c.continuousOn hw hJC hJ hG hG'K hJF hJFn hJ'bF hJ'bFL
    hJ'bFn hG'F hG'FL hG'Fn

section ContDiffTwo

/- The operator-space shortcuts of `TauCeti.Analysis.Normed.Operator.Trilinear`, under which
instance search finds the norm on the space `V →L[ℝ] V →L[ℝ] V →L[ℝ] V` of second derivatives of
the first-order coefficient. -/
attribute [local instance] instNormedAddCommGroupBilinOp instNormedSpaceBilinOp
  instNormedAddCommGroupTrilinOp instNormedSpaceTrilinOp

/-- *The Floer section is $`C^2`.* Let {lean}`e` give continuous representatives of the values of
the elements of {lean}`X`, and let $`\partial t w` be bounded. Let {lean}`J` and the zeroth-order
term $`G = -X_{K_s} - J X_{K_t}` be twice differentiable in $`y`, with {lean}`J`, its derivative
{lean}`J'` and the derivative {lean}`G'` of $`G` bounded, and with second derivatives {lean}`J''`
and {lean}`G''` that are bounded and uniformly continuous in $`y` uniformly in $`z`; let {lean}`J`,
$`G` and their derivatives be continuous in $`(z, y)`. Then the Floer section is twice continuously
differentiable. This is the regularity the Sard–Smale theorem asks of the section for Fredholm
problems of index one, such as the Floer cylinders of the differential. -/
theorem contDiff_two_floerSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hJ''c : Continuous (Function.uncurry J'')) (hG''c : Continuous (Function.uncurry G''))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'') :
    ContDiff ℝ 2 (ω.floerSection e J Ks Kt w) := by
  rw [floerSection_def]
  exact contDiff_two_quasilinearSection he (.of_forall Set.mem_univ) hJc.continuousOn
    hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hJ''c.continuousOn hG''c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ hJ'K hJ' hJ''K hJ''u hG hG'K
    hG' hG''K hG''u

end ContDiffTwo

/-! ### The derivative is the linearized Floer operator -/

section Linearization

open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

variable {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- *The linearization of the Floer coefficients is the first-order operator of the Floer
coefficient field.* Let {lean}`e` give continuous representatives of the values of the elements of
{lean}`X`, let $`\partial t w` be bounded, let {lean}`J` be bounded and continuous, and let
{lean}`J'`, {lean}`G'` be bounded, continuous derivatives in $`y` of {lean}`J` and of the
zeroth-order term $`G = -X_{K_s} - J X_{K_t}`, the Hamiltonian vector fields being differentiable.
At a point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` of {lean}`X` whose continuous value $`\xi_0` makes
$`u_0 = w + \xi_0` a map with $`\partial t u_0 = \partial t w + {\xi_0}_t` almost everywhere and
$`\partial t u_0` essentially bounded, the linearization {name}`TauCeti.quasilinearLinearization` of
the Floer coefficients at {lean}`x₀` is the first-order operator {name}`TauCeti.jetOperator` of the
coefficient field {name}`TauCeti.SymplecticForm.floerJetCoeff` of $`D_{u_0}`, restricted to
{lean}`X`. -/
theorem quasilinearLinearization_eq_jetOperator_floerJetCoeff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J)) (hJ'c : Continuous (Function.uncurry J'))
    (hG'c : Continuous (Function.uncurry G')) (hw : AEStronglyMeasurable w μ)
    {B B' C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (x₀ : X)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z + e x₀ z)) (w z + e x₀ z))
    (hG : ∀ z, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z (w z + e x₀ z)) (w z + e x₀ z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z + e x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z + e x₀ z))
    (hx₀ : ∀ᵐ z ∂μ, fderiv ℝ (w + ⇑(e x₀)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x₀ : Lp (V × V × V) p μ) z).2.2)
    (hx₀B : ∀ᵐ z ∂μ, ‖fderiv ℝ (w + ⇑(e x₀)) z (0, 1)‖ ≤ B') :
    quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x₀ =
      (jetOperator p μ (ω.floerJetCoeff J Ks Kt (w + ⇑(e x₀)))).comp X.subtypeL := by
  set u₀ := w + ⇑(e x₀)
  -- `u₀ z` unfolds to the point `w z + e x₀ z` of the hypotheses
  have hM : MemLp (ω.floerJetCoeff J Ks Kt u₀) ∞ μ :=
    ω.memLp_top_floerJetCoeff hJc hJ'c hG'c (hw.add (e x₀).continuous.aestronglyMeasurable) hJC
      hJ'K hG'K hJ hG hKs hKt hx₀B
  refine ContinuousLinearMap.ext fun h ↦ Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  filter_upwards [quasilinearLinearization_apply_ae (e := e) (.of_forall Set.mem_univ)
      hJc.continuousOn hJ'c.continuousOn hG'c.continuousOn hw
      (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ'K hG'K x₀ h,
    coeFn_jetOperator hM (h : Lp (V × V × V) p μ), hx₀, he h] with z e₁ e₂ e₃ e₄
  rw [e₁, e₂, ω.floerJetCoeff_eq_firstOrderJetCoeff (hJ z) (hG z) (hKs z) (hKt z),
    firstOrderJetCoeff_apply, e₃, ← e₄]
  simp only [u₀, Pi.add_apply, add_apply, ContinuousLinearMap.flip_apply, map_add]
  abel

/-- *The linearization of the Floer coefficients at the reference map.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.quasilinearLinearization_eq_jetOperator_floerJetCoeff`, with
{lean}`J'`, {lean}`G'` the derivatives of {lean}`J` and $`G` and the Hamiltonian vector fields
differentiable at the points $`(z, w(z))`, the linearization of the Floer coefficients at $`0` is
the first-order operator of the coefficient field of $`D_w`, restricted to {lean}`X`. -/
theorem quasilinearLinearization_zero_eq_jetOperator_floerJetCoeff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J)) (hJ'c : Continuous (Function.uncurry J'))
    (hG'c : Continuous (Function.uncurry G')) (hw : AEStronglyMeasurable w μ)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z)) (w z))
    (hG : ∀ z, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z (w z)) (w z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 =
      (jetOperator p μ (ω.floerJetCoeff J Ks Kt w)).comp X.subtypeL := by
  have hv : w + ⇑(e 0) = w := by simp
  have h := quasilinearLinearization_eq_jetOperator_floerJetCoeff he hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K (B' := B) 0 (by simpa using hJ) (by simpa using hG) (by simpa using hKs)
    (by simpa using hKt) ?_ ?_
  · rwa [hv] at h
  · filter_upwards [Lp.coeFn_zero (V × V × V) p μ] with z hz
    simp only [hv, Submodule.coe_zero, hz, Pi.zero_apply, Prod.snd_zero, add_zero]
  · simpa [hv] using Filter.Eventually.of_forall hwB

/-- *The derivative of the Floer section is the first-order operator of the Floer coefficient
field.* Under the hypotheses of {name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, with
differentiable Hamiltonian vector fields, at a point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` of
{lean}`X` for which $`u_0 = w + \xi_0` has $`\partial t u_0 = \partial t w + {\xi_0}_t` almost
everywhere and $`\partial t u_0` essentially bounded, the strict derivative of the Floer section is
the first-order operator of the coefficient field of $`D_{u_0}`, restricted to {lean}`X`. -/
theorem hasStrictFDerivAt_floerSection_jetOperator_floerJetCoeff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : X)
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z + e x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z + e x₀ z))
    (hx₀ : ∀ᵐ z ∂μ, fderiv ℝ (w + ⇑(e x₀)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x₀ : Lp (V × V × V) p μ) z).2.2)
    (hx₀B : ∀ᵐ z ∂μ, ‖fderiv ℝ (w + ⇑(e x₀)) z (0, 1)‖ ≤ B') :
    HasStrictFDerivAt (ω.floerSection e J Ks Kt w)
      ((jetOperator p μ (ω.floerJetCoeff J Ks Kt (w + ⇑(e x₀)))).comp X.subtypeL) x₀ := by
  rw [← quasilinearLinearization_eq_jetOperator_floerJetCoeff he hJc hJ'c hG'c hw hwB hJC hJ'K
    hG'K x₀ (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt hx₀ hx₀B]
  exact hasStrictFDerivAt_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- *The derivative of the Floer section at the reference map.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, with Hamiltonian vector fields
differentiable along {lean}`w`, the strict derivative of the Floer section around {lean}`w` at $`0`
is the first-order operator of the coefficient field of $`D_w`, restricted to {lean}`X`. -/
theorem hasStrictFDerivAt_floerSection_zero_jetOperator_floerJetCoeff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasStrictFDerivAt (ω.floerSection e J Ks Kt w)
      ((jetOperator p μ (ω.floerJetCoeff J Ks Kt w)).comp X.subtypeL) 0 := by
  rw [← quasilinearLinearization_zero_eq_jetOperator_floerJetCoeff he hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt]
  exact hasStrictFDerivAt_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u 0

/-- *The linearization of the Floer coefficients is the linearized Floer operator.* Let
$`2 < p < \infty`, let $`\partial t w` be bounded, let {lean}`J` be bounded and continuous, and let
{lean}`J'`, {lean}`G'` be bounded, continuous derivatives in $`y` of {lean}`J` and of the
zeroth-order term $`G = -X_{K_s} - J X_{K_t}`, the Hamiltonian vector fields being differentiable.
At a point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` of $`W^{1,p}` of the cylinder whose continuous
value $`\xi_0` makes $`u_0 = w + \xi_0` a map with $`\partial t u_0 = \partial t w + {\xi_0}_t`
almost everywhere and $`\partial t u_0` essentially bounded, the linearization
{name}`TauCeti.quasilinearLinearization` of the Floer coefficients at {lean}`x₀` is the Sobolev
realization $`D_{u_0}` of the linearized Floer operator along $`u_0`
({name}`TauCeti.SymplecticForm.floerSobolevOperator`). -/
theorem quasilinearLinearization_eq_floerSobolevOperator (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J)) (hJ'c : Continuous (Function.uncurry J'))
    (hG'c : Continuous (Function.uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    {B B' C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (x₀ : W1p V p)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z + continuousValue p x₀ z))
      (w z + continuousValue p x₀ z))
    (hG : ∀ z, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z (w z + continuousValue p x₀ z))
      (w z + continuousValue p x₀ z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p x₀ z))
    (hx₀ : ∀ᵐ z ∂stripMeasure, fderiv ℝ (w + ⇑(continuousValue p x₀)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x₀ : Lp (V × V × V) p stripMeasure) z).2.2)
    (hx₀B : ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (w + ⇑(continuousValue p x₀)) z (0, 1)‖ ≤ B') :
    quasilinearLinearization (continuousValue p) J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x₀ =
      ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x₀)) := by
  rw [floerSobolevOperator_def]
  exact quasilinearLinearization_eq_jetOperator_floerJetCoeff (fst_ae_eq_continuousValue hp hpt)
    hJc hJ'c hG'c hw hwB hJC hJ'K hG'K x₀ hJ hG hKs hKt hx₀ hx₀B

/-- *The derivative of the Floer section is the linearized Floer operator.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, with differentiable Hamiltonian
vector fields, at a point $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` of $`W^{1,p}` of the cylinder for
which $`u_0 = w + \xi_0` has $`\partial t u_0 = \partial t w + {\xi_0}_t` almost everywhere and
$`\partial t u_0` essentially bounded, the strict derivative of the Floer section is the Sobolev
realization $`D_{u_0}` of the linearized Floer operator along $`u_0`. -/
theorem hasStrictFDerivAt_floerSection_floerSobolevOperator (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (x₀ : W1p V p)
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p x₀ z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p x₀ z))
    (hx₀ : ∀ᵐ z ∂stripMeasure, fderiv ℝ (w + ⇑(continuousValue p x₀)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x₀ : Lp (V × V × V) p stripMeasure) z).2.2)
    (hx₀B : ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (w + ⇑(continuousValue p x₀)) z (0, 1)‖ ≤ B') :
    HasStrictFDerivAt (ω.floerSection (continuousValue p) J Ks Kt w)
      (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x₀))) x₀ := by
  rw [floerSobolevOperator_def]
  exact hasStrictFDerivAt_floerSection_jetOperator_floerJetCoeff (fst_ae_eq_continuousValue hp hpt)
    hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀ hKs hKt hx₀ hx₀B

/-- *The linearization of the Floer coefficients at the reference map is $`D_w`.* Let
$`2 < p < \infty`, let $`\partial t w` be bounded, let {lean}`J` be bounded and continuous, and let
{lean}`J'`, {lean}`G'` be bounded, continuous functions which at the points $`(z, w(z))` are the
derivatives in $`y` of {lean}`J` and of the zeroth-order term $`G = -X_{K_s} - J X_{K_t}`, the
Hamiltonian vector fields being differentiable there. Then the linearization
{name}`TauCeti.quasilinearLinearization` of the Floer coefficients at $`0` is the Sobolev
realization $`D_w` of the linearized Floer operator along {lean}`w`. -/
theorem quasilinearLinearization_zero_eq_floerSobolevOperator (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J)) (hJ'c : Continuous (Function.uncurry J'))
    (hG'c : Continuous (Function.uncurry G')) (hw : AEStronglyMeasurable w stripMeasure)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ z, HasFDerivAt (J z) (J' z (w z)) (w z))
    (hG : ∀ z, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z (w z)) (w z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    quasilinearLinearization (continuousValue p) J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 =
      ω.floerSobolevOperator p J Ks Kt w := by
  rw [floerSobolevOperator_def]
  exact quasilinearLinearization_zero_eq_jetOperator_floerJetCoeff
    (fst_ae_eq_continuousValue hp hpt) hJc hJ'c hG'c hw hwB hJC hJ'K hG'K hJ hG hKs hKt

/-- *The derivative of the Floer section at the reference map is $`D_w`.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, with differentiable Hamiltonian
vector fields, the strict derivative of the Floer section on $`W^{1,p}` of the cylinder around
{lean}`w` at $`0` is the Sobolev realization $`D_w` of the linearized Floer operator along
{lean}`w`. -/
theorem hasStrictFDerivAt_floerSection_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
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
    HasStrictFDerivAt (ω.floerSection (continuousValue p) J Ks Kt w)
      (ω.floerSobolevOperator p J Ks Kt w) 0 := by
  rw [floerSobolevOperator_def]
  exact hasStrictFDerivAt_floerSection_zero_jetOperator_floerJetCoeff
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs
    hKt

/-! ### Zeros near an approximate solution -/

/-- *Zeros of the Floer section near an approximate solution.* Let $`2 < p < \infty`, let
$`\partial t w` be bounded by {lean}`B`, let {lean}`J` be bounded and continuous, and let {lean}`J`
and the zeroth-order term $`G = -X_{K_s} - J X_{K_t}` be differentiable in $`y`, with derivatives
{lean}`J'` and {lean}`G'` continuous in $`(z, y)`, {lean}`J'` bounded by {lean}`K` and
{lean}`M`-Lipschitz in $`y`, {lean}`G'` bounded and {lean}`N`-Lipschitz in $`y`, uniformly in $`z`;
let the Hamiltonian vector fields be differentiable at the values of {lean}`w`. Let {lean}`Q` be a
right inverse of the Sobolev realization $`D_w` of the linearized Floer operator along {lean}`w` on
$`W^{1,p}` of the cylinder, and let $`c \in L^p` satisfy $`2 \|Q\|^2 \Lambda \|c\| < 1`, where
$`\Lambda = \|e\| (2 K + M B + N)` with $`e` the Sobolev embedding. Then $`c + S` has a zero $`x` in
the range of {lean}`Q` with $`\|x\| \le 2 \|Q\| \|c\|`, for the Floer section $`S` around {lean}`w`.
For {lean}`c` representing the Floer operator $`F(w)`, such a zero is a weak solution of the Floer
equation near {lean}`w` ({name}`TauCeti.SymplecticForm.add_floerSection_eq_zero_iff`). -/
theorem exists_mem_range_norm_le_add_floerSection_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p stripMeasure}
    (hc : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * ‖c‖ < 1) :
    ∃ x ∈ Set.range Q, ‖x‖ ≤ 2 * ‖Q‖ * ‖c‖ ∧
      c + ω.floerSection (continuousValue p) J Ks Kt w x = 0 := by
  rw [← quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at hQ
  exact exists_mem_range_norm_le_add_quasilinearSection_eq_zero
    (fst_ae_eq_continuousValue hp hpt) (.of_forall Set.mem_univ) hJc.continuousOn hGc.continuousOn
    hJ'c.continuousOn hG'c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ hc

/-- *Uniqueness of the zeros of the Floer section near an approximate solution.* Under the
hypotheses of {name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero`,
without the smallness of {lean}`c`, two zeros of $`c + S` in the range of the right inverse
{lean}`Q` of $`D_w`, both of norm at most {lean}`r` with $`\|Q\| \Lambda r < 1`, where
$`\Lambda = \|e\| (2 K + M B + N)`, coincide. -/
theorem eq_of_add_floerSection_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {c : Lp V p stripMeasure} {r : ℝ}
    (hr : ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * r < 1) {x y : W1p V p}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxQ : x ∈ Set.range Q)
    (hxc : c + ω.floerSection (continuousValue p) J Ks Kt w x = 0) (hyQ : y ∈ Set.range Q)
    (hyc : c + ω.floerSection (continuousValue p) J Ks Kt w y = 0) : x = y := by
  rw [← quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at hQ
  exact eq_of_add_quasilinearSection_eq_zero (fst_ae_eq_continuousValue hp hpt)
    (.of_forall Set.mem_univ) hJc.continuousOn hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn
    hw (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJ hJ'K hJ'L hG hG'K hG'L hQ hr
    hx hy hxQ hxc hyQ hyc

/-- *The derivative of the Floer section is onto near the reference map.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero`, let {lean}`Q` be a
right inverse of the Sobolev realization $`D_w` of the linearized Floer operator along {lean}`w` on
$`W^{1,p}` of the cylinder. At every $`x \in W^{1,p}` with $`2 \|Q\| \Lambda \|x\| \le 1`, where
$`\Lambda = \|e\| (2 K + M B + N)` with $`e` the Sobolev embedding, the derivative of the Floer
section around {lean}`w` has a bounded linear right inverse of norm at most $`2 \|Q\|`. In
particular every zero of the Floer section in that ball is a regular zero. -/
theorem exists_rightInverse_fderiv_floerSection_of_mul_norm_le (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    {Q : Lp V p stripMeasure →L[ℝ] W1p V p}
    (hQ : (ω.floerSobolevOperator p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _) {x : W1p V p}
    (hx : 2 * ‖Q‖ * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * ‖x‖ ≤ 1) :
    ∃ Q' : Lp V p stripMeasure →L[ℝ] W1p V p,
      (fderiv ℝ (ω.floerSection (continuousValue p) J Ks Kt w) x).comp Q' =
        ContinuousLinearMap.id ℝ _ ∧ ‖Q'‖ ≤ 2 * ‖Q‖ := by
  rw [← quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt] at hQ
  -- `J` is `K`-Lipschitz in `y`, as its derivative is bounded by `K`.
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  rw [(hasStrictFDerivAt_floerSection (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB
    hJC hJ hJ'K (LipschitzWith.uniformEquicontinuous J' M hJ'L) hG hG'K
    (LipschitzWith.uniformEquicontinuous G' N hG'L) x).hasFDerivAt.fderiv]
  exact exists_rightInverse_quasilinearLinearization_of_mul_norm_le (.of_forall Set.mem_univ)
    hJc.continuousOn hJ'c.continuousOn hG'c.continuousOn hw
    (aestronglyMeasurable_fderiv_apply_const ℝ w (0, 1)) hwB hJC hJL hJ'K hJ'L hG'K hG'L hQ
    (by rwa [← two_mul])

end Linearization

end TauCeti.SymplecticForm
