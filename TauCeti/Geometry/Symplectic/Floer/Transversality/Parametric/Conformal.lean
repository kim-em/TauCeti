/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod
import scripts.DocRoles

set_option doc.verso true

/-!
# The conformal Floer section over finitely many Hamiltonian variations

Let $`(V, \omega)` be a finite-dimensional symplectic vector space,
$`U \subseteq \mathbb{R} \times \mathbb{R}` open with a conformal weight $`\rho`, such as the pair
of pants $`\mathbb{C} \setminus \{0, 1\}` with its cylindrical weight
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p")}`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`),
and let $`(J, K_s, K_t)` be Floer data and $`w` a reference map on $`U`. The Floer solutions near
$`w` are the zeros of the conformal Floer section
{name}`TauCeti.SymplecticForm.floerConformalSection` around $`w`, defined on the Sobolev space
$`W^{1,p}_0(U, V)` of the metric $`\rho (ds^2 + dt^2)` for $`2 < p < \infty`. On the inhomogeneous
core of a pair of pants the Hamiltonian perturbation is free, and transversality perturbs it: for
finitely many variations $`\delta K_1, \ldots, \delta K_N` and weights $`c \in \mathbb{R}^N`, the
perturbed data are $`(J, K_s + \sum_i c_i \delta K_i, K_t)`. This file studies the perturbed
conformal Floer sections as one map of the increment and the weights together, and proves that for
weights outside a nowhere dense set every zero near $`w` is regular, and that for weights in a
residual set every zero is regular on any set where the universal operator is onto and the
linearized operator Fredholm of index below the regularity of the Floer sections. It extends to
surfaces with cylindrical ends the cylinder file
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric`, which derives its
results on general spaces of increments from the ones here.

*The perturbed section.* For classes $`d_i` in $`L^p(U, \rho ds dt)`, the *perturbed conformal Floer
section* ({forward}`TauCeti.SymplecticForm.perturbedFloerConformalSection`) sends $`(x, c)` to

$`S_c(x) + \sum_i c_i d_i`,

where $`S_c` is the conformal Floer section of the perturbed data around $`w`. When $`w` solves the
Floer equation of the unperturbed data and $`d_i` is the class of the change
$`\rho^{-1/2} (F(J, K_s + \delta K_i, K_t)(w) - F(J, K_s, K_t)(w))` of the Floer operator at $`w`,
read in the orthonormal frame of the metric, then $`\sum_i c_i d_i` is the Floer operator of the
perturbed data at $`w` in that frame. So the zeros of the parametric section at $`c` are the
solutions $`w + \xi` of the perturbed Floer equation in jet form
({forward}`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_zero_iff`). For the flat weight
$`\rho = 1` it is the perturbed Floer section of the cylinder
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric")}`TauCeti.SymplecticForm.perturbedFloerConformalSection_one`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric`).

* *Affine in the weights.* The zeroth-order term $`\rho^{-1/2} G`, $`G = -X_{K_s} - J X_{K_t}`, is
  affine in $`K_s` ({name}`TauCeti.SymplecticForm.floerConformalZerothOrder_add_sum_mul`), and the
  quasilinear section is affine in its zeroth-order term
  ({name}`TauCeti.quasilinearSection_add_sum_smul_sub`). Hence
  $`S_c = S_0 + \sum_i c_i (S_i - S_0)`, where $`S_i` is the conformal Floer section of
  $`(J, K_s + \delta K_i, K_t)`
  ({forward}`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_add_sum`).
* *Regularity.* The parametric section is $`C^n` as soon as $`S_0` and every $`S_i` are
  ({forward}`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection_of_contDiff`), and
  always $`C^1` ({forward}`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection`), since
  each conformal Floer section is ({name}`TauCeti.SymplecticForm.contDiff_floerConformalSection`).
* *The universal operator.* Its derivative in the increment at $`(x, c)` is that of the conformal
  Floer section of the perturbed data
  ({forward}`TauCeti.SymplecticForm.fderiv_perturbedFloerConformalSection_comp_inl`), and in the
  weights it is $`k \mapsto \sum_i k_i (S_i(x) - S(x) + d_i)`
  ({forward}`TauCeti.SymplecticForm.fderiv_perturbedFloerConformalSection_comp_inr`), so the
  universal operator at $`(x, c)` is onto exactly when these directions span $`L^p` together with
  the range of the first
  ({forward}`TauCeti.SymplecticForm.surjective_fderiv_perturbedFloerConformalSection_iff`). When
  $`d_i` represents $`-\rho^{-1/2} X_{\delta K_i}(w)`, the direction at $`x = (\xi, \xi_s, \xi_t)`
  represents $`-\rho^{-1/2} X_{\delta K_i}(w + \xi)`
  ({forward}`TauCeti.SymplecticForm.floerConformalSection_sub_floerConformalSection_add_ae_eq`). On
  $`W^{1,p}_0(U, V)` with $`2 < p < \infty` and a weight of bounded geometry, the strict derivative
  at $`(0, 0)` is $`(h, k) \mapsto D_w h + \sum_i k_i d_i`, with $`D_w` the $`W^{1,p}` realization
  {name}`TauCeti.SymplecticForm.floerConformalW1pOperator` of the linearized operator along $`w`
  ({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerConformalSection_zero`).
* *Local parametric transversality.* If moreover $`D_w` is Fredholm, its range and the $`d_i` span
  $`L^p`, and $`S_0` and every $`S_i` are $`C^n` with $`n > \max(\operatorname{index}(D_w), 0)`,
  there are a neighbourhood $`U'` of $`(0, 0)` and a nowhere dense set $`N` of weights such that,
  for every $`c \notin N`, every zero $`(x, c) \in U'` is regular
  ({forward (full := TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_of_contDiff)}`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_of_contDiff`,
  in the namespace {name}`TauCeti.SymplecticForm`). For index at most $`0` no regularity hypothesis
  is needed
  ({forward (full := TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection)}`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection`,
  in the same namespace): this covers the rigid products, whose index is $`0`.
* *Residual regular weights.* On a complete and second countable space of increments, if at every
  zero $`(x, c)` in a set $`U'` the universal operator is onto and the derivative at $`x` of the
  conformal Floer section of the perturbed data $`(J, K_s + \sum_i c_i \delta K_i, K_t)` is
  Fredholm, of index below the regularity of the sections, then for weights in a residual, hence
  dense, subset of $`\mathbb{R}^N` every zero in $`U'` is regular
  ({forward (full := TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff)}`mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff`,
  in the namespace {name}`TauCeti.SymplecticForm`, and
  {forward}`TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_fderiv_floerConformalSection`
  for index at most $`0`). This is {name}`TauCeti.mem_residual_setOf_isRegularParameterOn` applied
  to the parametric section.

The surjectivity of the universal operator and the Fredholm property of $`D_w` on $`W^{1,p}` are
hypotheses here. On $`W^{1,2}`, smooth variations supported near the graph of $`w` over any nonempty
open subset of a connected $`U` detect the whole cokernel of $`D_w`
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal`).

## Main definitions

* {forward}`TauCeti.SymplecticForm.perturbedFloerConformalSection`: the conformal Floer section of
  the data $`(J, K_s + \sum_i c_i \delta K_i, K_t)` around $`w`, plus $`\sum_i c_i d_i`, as a map of
  $`(x, c)`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.5 (the Sard–Smale theorem), and
  Section 8.1 on perturbed pseudoholomorphic curves.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  transversality of the moduli spaces of the pair-of-pants product.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-! ### The perturbed section -/

section Section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {U : Set (ℝ × ℝ)}

/-- *The perturbed conformal Floer section.* For Floer data $`(J, K_s, K_t)` on a domain with the
conformal metric $`\rho (ds^2 + dt^2)`, variations $`\delta K_i` of $`K_s`, a reference map
{lean}`w` and classes $`d_i \in L^p`, the map sending an increment $`x` and weights $`c` to
$`S_c(x) + \sum_i c_i d_i`, where $`S_c` is the conformal Floer section around {lean}`w` of the data
$`(J, K_s + \sum_i c_i \delta K_i, K_t)`. When {lean}`w` solves the Floer equation of
$`(J, K_s, K_t)` and $`d_i` is the class of
$`\rho^{-1/2} (F(J, K_s + \delta K_i, K_t)(w) - F(J, K_s, K_t)(w))`, the term $`\sum_i c_i d_i` is
the Floer operator of the perturbed data at {lean}`w` in the orthonormal frame, and the zeros at
$`c` are the solutions of the perturbed data near {lean}`w`. -/
def perturbedFloerConformalSection (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (δK : ι → ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (d : ι → Lp V p μ) (xc : X × (ι → ℝ)) :
    Lp V p μ :=
  ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, xc.2 i * δK i z y) Kt w xc.1 +
    ∑ i, xc.2 i • d i

variable {ω : SymplecticForm V} {ρ : ℝ × ℝ → ℝ} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ}
  {w : ℝ × ℝ → V} {d : ι → Lp V p μ}

/-- The perturbed conformal Floer section at $`(x, c)` is the conformal Floer section of the
perturbed data at {lean}`x` plus $`\sum_i c_i d_i`. -/
theorem perturbedFloerConformalSection_apply (x : X) (c : ι → ℝ) :
    ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) =
      ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w x +
        ∑ i, c i • d i :=
  (rfl)

/-- The perturbed conformal Floer section vanishes at the reference map with zero weights. -/
@[simp]
theorem perturbedFloerConformalSection_zero :
    ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d 0 = 0 := by
  simp [perturbedFloerConformalSection]

/-- The perturbed zeroth-order term, as an identity of functions. -/
private theorem floerConformalZerothOrder_add_sum_mul_eq
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) (c : ι → ℝ) :
    ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt =
      fun z y ↦ ω.floerConformalZerothOrder ρ J Ks Kt z y + ∑ i, c i •
        (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z y -
          ω.floerConformalZerothOrder ρ J Ks Kt z y) :=
  funext₂ fun z y ↦ ω.floerConformalZerothOrder_add_sum_mul ρ J Kt c (hKs z y) fun i ↦ hδK i z y

/-- *The perturbed conformal Floer section is affine in the weights.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.floerConformalSection_apply_ae` for the data $`(J, K_s, K_t)` and for
every $`(J, K_s + \delta K_i, K_t)`, and with $`K_s(z)` and $`\delta K_i(z)` differentiable, the
parametric section at $`(x, c)` is $`S(x) + \sum_i c_i (S_i(x) - S(x) + d_i)`, where $`S` and $`S_i`
are the conformal Floer sections of $`(J, K_s, K_t)` and of $`(J, K_s + \delta K_i, K_t)` around
{lean}`w`. -/
theorem perturbedFloerConformalSection_eq_add_sum
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hGsL : ∀ i z, LipschitzWith (Ls i)
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) (x : X)
    (c : ι → ℝ) :
    ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) =
      ω.floerConformalSection ρ e J Ks Kt w x + ∑ i, c i •
        (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerConformalSection ρ e J Ks Kt w x + d i) := by
  rw [perturbedFloerConformalSection_apply, floerConformalSection_def,
    floerConformalZerothOrder_add_sum_mul_eq hKs hδK c,
    quasilinearSection_add_sum_smul_sub he hU hJc hGc hGsc hw
      (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwB hJC hJL hGL hGsL c x]
  simp only [floerConformalSection_def, smul_add, Finset.sum_add_distrib, add_assoc]

/-- *The zeros of the perturbed conformal Floer section are the perturbed Floer solutions.* Under
the hypotheses of {name}`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_add_sum`, let
{lean}`w` solve the Floer equation of $`(J, K_s, K_t)` almost everywhere, and let each $`d_i`
represent the change $`\rho^{-1/2} (F(J, K_s + \delta K_i, K_t)(w) - F(J, K_s, K_t)(w))` of the
Floer operator at {lean}`w` in the orthonormal frame. Then the parametric section vanishes at
$`(x, c)` exactly when $`u = w + \xi`, with $`\xi` the value of $`x = (\xi, \xi_s, \xi_t)`, solves
the Floer equation of the perturbed data $`(J, K_s + \sum_i c_i \delta K_i, K_t)` almost everywhere
in the orthonormal frame, with $`\rho^{-1/2} \partial s w + \xi_s` and
$`\rho^{-1/2} \partial t w + \xi_t` in place of $`\rho^{-1/2} \partial s u` and
$`\rho^{-1/2} \partial t u`. -/
theorem perturbedFloerConformalSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hGsL : ∀ i z, LipschitzWith (Ls i)
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hw₀ : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0)
    (hd : ∀ i, d i =ᵐ[μ] fun z ↦ (√(ρ z))⁻¹ •
      (ω.floerOperator J (fun z y ↦ Ks z y + δK i z y) Kt w z - ω.floerOperator J Ks Kt w z))
    (x : X) (c : ι → ℝ) :
    ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 ↔ ∀ᵐ z ∂μ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) +
        ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z
          (w z + e x z) = 0 := by
  have hG := floerConformalZerothOrder_add_sum_mul_eq (ω := ω) (ρ := ρ) (J := J) (Kt := Kt)
    hKs hδK c
  -- The perturbed zeroth-order term is continuous on `U × V` and Lipschitz in `y`.
  have hGcc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J
      (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt)) (U ×ˢ Set.univ) := by
    rw [hG]
    exact hGc.add (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.smul ((hGsc i).sub hGc))
  have hGcL (z : ℝ × ℝ) : LipschitzWith (L + ∑ i, ‖c i‖₊ * (Ls i + L))
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z) := by
    rw [hG]
    exact (hGL z).add (LipschitzWith.fun_sum fun i _ ↦
      (lipschitzWith_smul (c i)).comp ((hGsL i z).sub (hGL z)))
  -- `∑ cᵢ dᵢ` is the Floer operator of the perturbed data at `w`, in the orthonormal frame.
  have hdc : (∑ i, c i • d i : Lp V p μ) =ᵐ[μ] fun z ↦ (√(ρ z))⁻¹ •
      ω.floerOperator J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w z := by
    filter_upwards [hw₀, ae_all_iff.2 hd, Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ c i • d i,
      ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (d i)] with z h₀ hdz hsum hsmul
    rw [hsum]
    simp only [hsmul, Pi.smul_apply, hdz, floerOperator_eq_add_floerZerothOrder,
      ω.floerZerothOrder_add_sum_mul J Kt c ((hKs z) (w z)) fun i ↦ (hδK i z) (w z),
      add_sub_add_left_eq_sub]
    rw [floerOperator_eq_add_floerZerothOrder] at h₀
    rw [← add_assoc, h₀, zero_add, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [perturbedFloerConformalSection_apply, add_comm]
  exact add_floerConformalSection_eq_zero_iff he hU hJc hGcc hρ hw hwB hJC hJL hGcL hdc x

/-- The affine formula {name}`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_add_sum` as
an identity of maps, with the Lipschitz bounds read off from bounded derivatives. -/
private theorem perturbedFloerConformalSection_eq_fun
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) :
    ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d = fun xc ↦
      ω.floerConformalSection ρ e J Ks Kt w xc.1 + ∑ i, xc.2 i •
        (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w xc.1 -
          ω.floerConformalSection ρ e J Ks Kt w xc.1 + d i) :=
  funext fun xc ↦ perturbedFloerConformalSection_eq_add_sum he hU hJc hGc hGsc hρ hw hwB hJC
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z))
    (fun i z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGs i z) (hGs'K i z)) hKs hδK xc.1 xc.2

/-- *The perturbed conformal Floer section is as regular as the conformal Floer sections.* Let
$`K_s(z)` and $`\delta K_i(z)` be differentiable, and let the data $`(J, K_s, K_t)` and every
$`(J, K_s + \delta K_i, K_t)` satisfy the hypotheses of
{name}`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_add_sum`, with Lipschitz bounds
coming from bounded derivatives {lean}`J'`, {lean}`G'` and $`G_i'` of {lean}`J` and of the
zeroth-order terms in the orthonormal frame. If the conformal Floer sections around {lean}`w` of
$`(J, K_s, K_t)` and of every $`(J, K_s + \delta K_i, K_t)` are $`C^n`, then the perturbed section
is a $`C^n` map of the increment and the weights together. -/
theorem contDiff_perturbedFloerConformalSection_of_contDiff {n : WithTop ℕ∞}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hS : ContDiff ℝ n (ω.floerConformalSection ρ e J Ks Kt w))
    (hSs : ∀ i,
      ContDiff ℝ n (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w)) :
    ContDiff ℝ n (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) := by
  rw [perturbedFloerConformalSection_eq_fun he hU hJc hGc hGsc hρ hw hwB hJC hJ hJ'K hG hG'K hGs
    hGs'K hKs hδK]
  fun_prop

/-- *The perturbed conformal Floer section is $`C^1`.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.contDiff_floerConformalSection` for the data $`(J, K_s, K_t)`, with
zeroth-order derivative {lean}`G'`, and for every $`(J, K_s + \delta K_i, K_t)`, with zeroth-order
derivative $`G_i'`, and with $`K_s(z)` and $`\delta K_i(z)` differentiable, the perturbed conformal
Floer section is a $`C^1` map of the increment and the weights together. -/
theorem contDiff_perturbedFloerConformalSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) :
    ContDiff ℝ 1 (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) :=
  contDiff_perturbedFloerConformalSection_of_contDiff he hU hJc hGc hGsc hρ hw hwB hJC hJ hJ'K hG
    hG'K hGs hGs'K hKs hδK
    (contDiff_floerConformalSection he hU hJc hGc hJ'c hG'c hρ hw hwB hJC hJ hJ'K hJ'u hG hG'K
      hG'u)
    fun i ↦ contDiff_floerConformalSection he hU hJc (hGsc i) hJ'c (hGs'c i) hρ hw hwB hJC hJ hJ'K
      hJ'u (hGs i) (hGs'K i) (hGs'u i)

/-- *The derivative in the increment.* Wherever the perturbed conformal Floer section is
differentiable at $`(x, c)`, its derivative in the increment {lean}`x` is the derivative at
{lean}`x` of the conformal Floer section around {lean}`w` of the perturbed data
$`(J, K_s + \sum_i c_i \delta K_i, K_t)`: at fixed weights the two sections differ by the constant
$`\sum_i c_i d_i`. -/
theorem fderiv_perturbedFloerConformalSection_comp_inl {x : X} {c : ι → ℝ}
    (h : DifferentiableAt ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)) :
    (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)).comp
        (ContinuousLinearMap.inl ℝ X (ι → ℝ)) =
      fderiv ℝ
        (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x := by
  rw [← fderiv_slice_left h]
  simp only [perturbedFloerConformalSection_apply, fderiv_add_const]

/-- *The derivative in the weights.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_add_sum`, wherever the perturbed
conformal Floer section is differentiable at $`(x, c)`, its derivative in the weights is
$`k \mapsto \sum_i k_i (S_i(x) - S(x) + d_i)`, where $`S` and $`S_i` are the conformal Floer
sections around {lean}`w` of $`(J, K_s, K_t)` and of $`(J, K_s + \delta K_i, K_t)`: the section is
affine in the weights. -/
theorem fderiv_perturbedFloerConformalSection_comp_inr
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hGsL : ∀ i z, LipschitzWith (Ls i)
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {x : X}
    {c : ι → ℝ}
    (h : DifferentiableAt ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)) :
    (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)).comp
        (ContinuousLinearMap.inr ℝ X (ι → ℝ)) =
      (Fintype.linearCombination ℝ fun i ↦
        ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerConformalSection ρ e J Ks Kt w x + d i).toContinuousLinearMap := by
  rw [← fderiv_slice_right h]
  have hslice : (fun c' ↦ ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c')) =
      fun c' ↦ ω.floerConformalSection ρ e J Ks Kt w x + (Fintype.linearCombination ℝ fun i ↦
        ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerConformalSection ρ e J Ks Kt w x + d i).toContinuousLinearMap c' := by
    funext c'
    rw [perturbedFloerConformalSection_eq_add_sum he hU hJc hGc hGsc hρ hw hwB hJC hJL hGL hGsL
      hKs hδK]
    simp [Fintype.linearCombination_apply]
  rw [hslice, fderiv_const_add, ContinuousLinearMap.fderiv]

/-- *When the universal operator is onto.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_add_sum`, wherever the perturbed
conformal Floer section is differentiable at $`(x, c)`, its derivative there, the universal
linearized operator $`(h, k) \mapsto D_x h + \sum_i k_i (S_i(x) - S(x) + d_i)`, is onto exactly when
the range of the derivative $`D_x` at {lean}`x` of the conformal Floer section of the perturbed data
$`(J, K_s + \sum_i c_i \delta K_i, K_t)` and the directions $`S_i(x) - S(x) + d_i` together span
$`L^p`. -/
theorem surjective_fderiv_perturbedFloerConformalSection_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hGsL : ∀ i z, LipschitzWith (Ls i)
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {x : X}
    {c : ι → ℝ}
    (h : DifferentiableAt ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)) :
    Surjective (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)) ↔
      LinearMap.range (fderiv ℝ (ω.floerConformalSection ρ e J
          (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x : X →ₗ[ℝ] Lp V p μ) ⊔
        Submodule.span ℝ (Set.range fun i ↦
          ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
            ω.floerConformalSection ρ e J Ks Kt w x + d i) = ⊤ := by
  -- `D (h, k) = D (h, 0) + D (0, k)`, so its range is spanned by its two restrictions.
  rw [← ContinuousLinearMap.coprod_comp_inl_inr
      (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)),
    ContinuousLinearMap.surjective_coprod_iff, fderiv_perturbedFloerConformalSection_comp_inl h,
    fderiv_perturbedFloerConformalSection_comp_inr he hU hJc hGc hGsc hρ hw hwB hJC hJL hGL hGsL
      hKs hδK h,
    LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination]

/-- *The direction of a variation away from the reference map.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.floerConformalSection_apply_ae` for the data $`(J, K_s, K_t)` and
$`(J, K_s + \delta K, K_t)`, with $`K_s(z)` and $`\delta K(z)` differentiable, let {lean}`d`
represent $`-\rho^{-1/2} X_{\delta K}(w)`. Then at every increment $`x = (\xi, \xi_s, \xi_t)` the
direction $`S_{\delta}(x) - S(x) + d` of the variation, with $`S` and $`S_{\delta}` the conformal
Floer sections of the two data around {lean}`w`, represents $`-\rho^{-1/2} X_{\delta K}(w + \xi)`:
the change of the Floer operator at $`w + \xi`, in the orthonormal frame, when $`K_s` is replaced by
$`K_s + \delta K`. -/
theorem floerConformalSection_sub_floerConformalSection_add_ae_eq
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) {δK : ℝ × ℝ → V → ℝ}
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGδc : ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L Lδ : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hGδL : ∀ z,
      LipschitzWith Lδ (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ z, Differentiable ℝ (δK z)) {d : Lp V p μ}
    (hd : d =ᵐ[μ] fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (w z))) (x : X) :
    ⇑(ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w x -
        ω.floerConformalSection ρ e J Ks Kt w x + d) =ᵐ[μ]
      fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) (w z + e x z)) := by
  filter_upwards [Lp.coeFn_add (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w x -
      ω.floerConformalSection ρ e J Ks Kt w x) d,
    Lp.coeFn_sub (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w x)
      (ω.floerConformalSection ρ e J Ks Kt w x),
    floerConformalSection_apply_ae he hU hJc hGδc hρ hw hwB hJC hJL hGδL x,
    floerConformalSection_apply_ae he hU hJc hGc hρ hw hwB hJC hJL hGL x, hd]
    with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, Pi.sub_apply, h₃, h₄, h₅,
    ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs z _) (hδK z _),
    ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs z _) (hδK z _)]
  abel

/-! ### Residual sets of regular weights -/

/-- *Residual regular weights for every index.* Let {lean}`X` be complete and second countable, as
$`W^{1,p}_0(U, V)` is for $`p < \infty`, and let the data satisfy the hypotheses of
{name}`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection_of_contDiff`, with the
conformal Floer sections around {lean}`w` of $`(J, K_s, K_t)` and of every
$`(J, K_s + \delta K_i, K_t)` of class $`C^n`. Let {lean}`U'` be a set of increments and weights
such that at every zero $`(x, c) \in U'` of the perturbed section the universal operator, its
derivative at $`(x, c)`, is onto, and the derivative at $`x` of the conformal Floer section of the
perturbed data $`(J, K_s + \sum_i c_i \delta K_i, K_t)` is Fredholm of index less than {lean}`n`.
Then for all weights $`c` in a residual subset of $`\mathbb{R}^N` every zero $`(x, c) \in U'` is
regular: that derivative is onto. -/
theorem mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {n : ℕ}
    (hS : ContDiff ℝ n (ω.floerConformalSection ρ e J Ks Kt w))
    (hSs : ∀ i,
      ContDiff ℝ n (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w))
    {U' : Set (X × (ι → ℝ))}
    (htotal : ∀ x c, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        Surjective (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)))
    (hFred : ∀ x c, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        (fderiv ℝ (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
          x).IsFredholm)
    (hind : ∀ x c, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        (fderiv ℝ (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
          x).index.toNat < n) :
    {c : ι → ℝ | ∀ x, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        Surjective (fderiv ℝ
          (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x)} ∈
      residual (ι → ℝ) := by
  set f := ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d
  have hf : ContDiff ℝ n f := contDiff_perturbedFloerConformalSection_of_contDiff he hU hJc hGc
    hGsc hρ hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK hS hSs
  -- At a zero in `U'` the order `n` is positive, so `f` is differentiable there, and its
  -- derivative in the increment is that of the conformal Floer section of the perturbed data.
  have hinl : ∀ z ∈ U', f z = 0 → (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X (ι → ℝ)) =
      fderiv ℝ (ω.floerConformalSection ρ e J (fun z' y ↦ Ks z' y + ∑ i, z.2 i * δK i z' y) Kt w)
        z.1 :=
    fun z hz h0 ↦ fderiv_perturbedFloerConformalSection_comp_inl (hf.differentiable
      (by exact_mod_cast (Nat.zero_lt_of_lt (hind z.1 z.2 hz h0)).ne') z)
  refine Filter.mem_of_superset (mem_residual_setOf_isRegularParameterOn (U := U') (c := 0)
    (n := n) (fun _ _ _ ↦ hf.contDiffAt) (fun z hz h0 ↦ ?_) (fun z hz h0 ↦ htotal z.1 z.2 hz h0)
    fun z hz h0 ↦ ?_) fun c hc x hxc h0 ↦ ?_
  · rw [hinl z hz h0]
    exact hFred z.1 z.2 hz h0
  · rw [hinl z hz h0]
    exact_mod_cast hind z.1 z.2 hz h0
  · rw [← hinl (x, c) hxc h0]
    exact isRegularParameterOn_iff.1 hc x hxc h0

/-- *Residual regular weights for index at most $`0`.* Let {lean}`X` be complete and second
countable, as $`W^{1,p}_0(U, V)` is for $`p < \infty`, and let the data satisfy the hypotheses of
{name}`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection`. Let {lean}`U'` be a set of
increments and weights such that at every zero $`(x, c) \in U'` of the perturbed section the
universal operator is onto, and the derivative at $`x` of the conformal Floer section of the
perturbed data $`(J, K_s + \sum_i c_i \delta K_i, K_t)` is Fredholm of index at most $`0`. Then for
all weights $`c` in a residual subset of $`\mathbb{R}^N` every zero $`(x, c) \in U'` is regular:
that derivative is onto.

The conformal Floer sections are $`C^1`, so Smale's threshold $`1 > \max(\operatorname{index}, 0)`
holds with no further regularity hypothesis: this covers the rigid pairs of pants of the product. -/
theorem mem_residual_setOf_forall_surjective_fderiv_floerConformalSection
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    {U' : Set (X × (ι → ℝ))}
    (htotal : ∀ x c, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        Surjective (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) (x, c)))
    (hFred : ∀ x c, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        (fderiv ℝ (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
          x).IsFredholm)
    (hind : ∀ x c, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        (fderiv ℝ (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
          x).index ≤ 0) :
    {c : ι → ℝ | ∀ x, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        Surjective (fderiv ℝ
          (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x)} ∈
      residual (ι → ℝ) :=
  mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff he hU hJc hGc hGsc
    hρ hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK (n := 1)
    (contDiff_floerConformalSection he hU hJc hGc hJ'c hG'c hρ hw hwB hJC hJ hJ'K hJ'u hG hG'K
      hG'u)
    (fun i ↦ contDiff_floerConformalSection he hU hJc (hGsc i) hJ'c (hGs'c i) hρ hw hwB hJC hJ
      hJ'K hJ'u (hGs i) (hGs'K i) (hGs'u i)) htotal hFred fun x c hxc h0 ↦ by
    rw [Int.toNat_eq_zero.2 (hind x c hxc h0)]
    exact Nat.one_pos

end Section

/-! ### The universal operator and local parametric transversality on $`W^{1,p}_0(U, V)` -/

section W1p

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {δK : ι → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {d : ι → Lp V p (areaMeasure U ρ)}

/-- *The derivative of the perturbed conformal Floer section at the reference map is the universal
operator.* Let $`2 < p < \infty` and let {lean}`ρ` have bounded geometry on {lean}`U`. Under the
hypotheses of {name}`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection` on
$`W^{1,p}_0(U, V)`, and with the Hamiltonian vector fields of $`K_s` and $`K_t` differentiable along
{lean}`w`, the perturbed section is strictly differentiable at $`(0, 0)`, with derivative
$`(h, k) \mapsto D_w h + \sum_i k_i d_i`, where $`D_w` is the $`W^{1,p}` realization of the
linearized Floer operator along {lean}`w`. -/
theorem hasStrictFDerivAt_perturbedFloerConformalSection_zero (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasStrictFDerivAt (ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d)
      ((ω.floerConformalW1pOperator U ρ p J Ks Kt w).coprod
        (Fintype.linearCombination ℝ d).toContinuousLinearMap) 0 := by
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  have hρm := hρ.isWeight.aemeasurable
  -- The coefficient `Sᵢ - S + dᵢ` of the weight `cᵢ` is `C¹` and takes the value `dᵢ` at `0`.
  have hS₀ := contDiff_floerConformalSection he hU hJc hGc hJ'c hG'c hρm hw hwB hJC hJ hJ'K hJ'u
    hG hG'K hG'u
  have hT (i : ι) : ContDiff ℝ 1 fun x ↦
      ω.floerConformalSection ρ (continuousValue p hρ) J (fun z y ↦ Ks z y + δK i z y) Kt w x -
        ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x + d i := by
    have := contDiff_floerConformalSection he hU hJc (hGsc i) hJ'c (hGs'c i) hρm hw hwB hJC hJ
      hJ'K hJ'u (hGs i) (hGs'K i) (hGs'u i)
    fun_prop
  rw [perturbedFloerConformalSection_eq_fun he hU hJc hGc hGsc hρm hw hwB hJC hJ hJ'K hG hG'K hGs
    hGs'K hKs hδK]
  convert (hasStrictFDerivAt_floerConformalSection_zero hρ hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ
    hJ'K hJ'u hG hG'K hG'u hXs hXt).add_sum_smul_snd 0 fun i ↦
      (hT i).hasStrictFDerivAt one_ne_zero using 1
  simp

/-- *Local parametric transversality for every index.* Let $`2 < p < \infty`, let {lean}`ρ` have
bounded geometry on {lean}`U`, and let the data satisfy the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerConformalSection_zero`. Suppose that
the linearized Floer operator $`D_w` on $`W^{1,p}_0(U, V)` is Fredholm, that its range together with
the classes $`d_i` spans $`L^p`, and that the conformal Floer sections around {lean}`w` of the data
$`(J, K_s, K_t)` and of every $`(J, K_s + \delta K_i, K_t)` are $`C^n` with
$`n > \max(\operatorname{index}(D_w), 0)`. Then there are a neighbourhood $`U'` of $`(0, 0)` and a
nowhere dense set $`N` of weights such that for every $`c \notin N`, every zero $`x` of the
perturbed section at $`c` with $`(x, c) \in U'` is regular: the derivative at $`x` of the conformal
Floer section around {lean}`w` of the perturbed data $`(J, K_s + \sum_i c_i \delta K_i, K_t)` is
onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_of_contDiff
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).IsFredholm)
    (hd : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).range ⊔ Submodule.span ℝ (Set.range d) =
      ⊤)
    {n : ℕ} (hS : ContDiff ℝ n (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w))
    (hSs : ∀ i, ContDiff ℝ n
      (ω.floerConformalSection ρ (continuousValue p hρ) J (fun z y ↦ Ks z y + δK i z y) Kt w))
    (hind : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).index.toNat < n) :
    ∃ U' ∈ 𝓝 (0 : W1p V U ρ p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U' →
        ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d (x, c) = 0 →
          c ∉ N → Surjective (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  have hf : ContDiff ℝ n
      (ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d) :=
    contDiff_perturbedFloerConformalSection_of_contDiff he hU hJc hGc hGsc
      hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK hS hSs
  -- The universal operator `(h, k) ↦ D_w h + ∑ kᵢ dᵢ` at `(0, 0)` is onto.
  obtain ⟨U', hU', N, hN, hreg⟩ := exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl
    perturbedFloerConformalSection_zero hf.contDiffAt
    (hasStrictFDerivAt_perturbedFloerConformalSection_zero hρ hp hpt hJc hGc hGsc hJ'c hG'c hGs'c
      hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK hXs hXt).hasFDerivAt hFred
    (by rwa [LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination]) hind
  refine ⟨U', hU', N, hN, fun x c hxc hzero hcN ↦ ?_⟩
  -- The derivative of the section in the increment at `(x, c)` is that of the perturbed data.
  rw [← fderiv_perturbedFloerConformalSection_comp_inl
    (hf.differentiable (by exact_mod_cast (Nat.zero_lt_of_lt hind).ne') (x, c))]
  exact hreg x c hxc hzero hcN

/-- *Local parametric transversality for index at most $`0`.* Let $`2 < p < \infty`, let {lean}`ρ`
have bounded geometry on {lean}`U`, and let the data satisfy the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerConformalSection_zero`. Suppose that
the linearized Floer operator $`D_w` on $`W^{1,p}_0(U, V)` is Fredholm of index at most $`0`, and
that its range together with the classes $`d_i` spans $`L^p`. Then there are a neighbourhood $`U'`
of $`(0, 0)` and a nowhere dense set $`N` of weights such that for every $`c \notin N`, every zero
$`x` of the perturbed section at $`c` with $`(x, c) \in U'` is regular: the derivative at $`x` of
the conformal Floer section around {lean}`w` of the perturbed data
$`(J, K_s + \sum_i c_i \delta K_i, K_t)` is onto.

The conformal Floer sections are $`C^1`, so Smale's threshold
$`1 > \max(\operatorname{index}(D_w), 0)` holds with no further regularity hypothesis: this covers
the rigid pairs of pants, of index $`0`. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).IsFredholm)
    (hind : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).index ≤ 0)
    (hd : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).range ⊔ Submodule.span ℝ (Set.range d) =
      ⊤) :
    ∃ U' ∈ 𝓝 (0 : W1p V U ρ p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U' →
        ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d (x, c) = 0 →
          c ∉ N → Surjective (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  refine exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_of_contDiff
    hρ hp hpt hJc hGc hGsc hJ'c hG'c hGs'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u
    hKs hδK hXs hXt hFred hd (n := 1)
    (contDiff_floerConformalSection he hU hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable hw hwB hJC hJ
      hJ'K hJ'u hG hG'K hG'u)
    (fun i ↦ contDiff_floerConformalSection he hU hJc (hGsc i) hJ'c (hGs'c i)
      hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hJ'u (hGs i) (hGs'K i) (hGs'u i)) ?_
  rw [Int.toNat_eq_zero.2 hind]
  exact Nat.one_pos

end W1p

end TauCeti.SymplecticForm
