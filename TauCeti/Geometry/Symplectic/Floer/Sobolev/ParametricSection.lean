/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod
import TauCeti.Topology.UniformSpace.Equicontinuity
import TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.LinearAlgebra.Submodule.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The parametric Floer section over finitely many Hamiltonian variations

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and let
$`F(u) = \partial s u - X_{K_s}(u) + J(u) (\partial t u - X_{K_t}(u))` be the Floer operator of data
$`(J, K_s, K_t)` ({name}`TauCeti.SymplecticForm.floerOperator`). The transversality theory of Floer
cylinders does not perturb a single equation but a family of them: for finitely many variations
$`\delta K_1, \ldots, \delta K_N` of the Hamiltonian $`K_s` and parameters
$`\lambda \in \mathbb{R}^N`, the data $`(J, K_s + \sum \lambda_i \delta K_i, K_t)`. Varying $`K_s`
by $`\delta K` changes the Floer operator by $`-X_{\delta K}(u)`, so around a reference map $`w` the
family is the map

$`(\xi, \lambda) \mapsto F_\lambda(w + \xi) - F(w) = (F(w + \xi) - F(w)) - \sum \lambda_i X_{\delta K_i}(w + \xi)`

on a space $`X` of $`L^p` jets $`x = (\xi, \xi_s, \xi_t)` whose values have continuous
representatives $`e`, a continuous $`\mathbb{R}`-linear map from $`X` to the bounded continuous
functions from $`\mathbb{R} \times \mathbb{R}` to $`V`, such as $`W^{1,p}` of the cylinder for
$`2 < p < \infty`. Its first part is the Floer section {name}`TauCeti.SymplecticForm.floerSection`
around $`w`; this file adds the second.

* *The variation term.* {forward}`TauCeti.SymplecticForm.floerVariationTerm` is the map
  $`x \mapsto -X_{\delta K}(w + \xi)` from $`X` to $`L^p`. When $`X_{\delta K}` is continuous and
  Lipschitz in the value uniformly in the domain point and $`X_{\delta K}(w)` lies in $`L^p`, it is
  given by this formula ({forward}`TauCeti.SymplecticForm.floerVariationTerm_apply_ae`). When
  moreover $`X_{\delta K}` has a bounded, continuous, uniformly equicontinuous derivative $`X'` in
  the value, it is strictly differentiable, with derivative $`h \mapsto -X'(w + \xi_0) \eta` at
  $`x_0` ($`\eta` the value of $`h`;
  {forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerVariationTerm`), hence $`C^1`
  ({forward}`TauCeti.SymplecticForm.contDiff_floerVariationTerm`). This holds for every jointly
  $`C^2` variation of compact support
  ({forward}`TauCeti.SymplecticForm.contDiff_floerVariationTerm_of_hasCompactSupport`), and on
  $`W^{1,p}` of the cylinder its value at $`0` is then the class of the change
  $`F(J, K_s + \delta K, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator at $`w`
  ({forward}`TauCeti.SymplecticForm.floerVariationTerm_zero_ae_eq_floerOperator_add_sub`). When
  $`X'` is itself differentiable in the value, with a bounded, continuous, uniformly equicontinuous
  derivative $`X''`, the variation term is $`C^2`
  ({forward}`TauCeti.SymplecticForm.contDiff_two_floerVariationTerm`), and so is the parametric
  section below whenever the Floer section is. The variation term differs from the quasilinear
  section of the zeroth-order coefficient $`-X_{\delta K}` only by a constant and a continuous
  linear map, so these are the strict differentiability and the $`C^2` regularity of
  {name}`TauCeti.quasilinearSection`.
* *The parametric Floer section.* {forward}`TauCeti.SymplecticForm.parametricFloerSection` is
  $`(x, \lambda) \mapsto S(x) + \sum \lambda_i N_i(x)` on $`X \times \mathbb{R}^N`, with $`S` the
  Floer section and $`N_i` the variation term of $`\delta K_i`. Pointwise it is the Floer section
  minus $`\sum \lambda_i X_{\delta K_i}(w + \xi)`
  ({forward}`TauCeti.SymplecticForm.parametricFloerSection_apply_ae`), which is
  $`F_\lambda(w + \xi) - F(w)` with $`\partial s w + \xi_s` and $`\partial t w + \xi_t` in place of
  $`\partial s u` and $`\partial t u` for $`u = w + \xi`, wherever $`K_s` and the $`\delta K_i` are
  differentiable; here $`\partial s w` and $`\partial t w` are read through {name}`fderiv`. So for
  $`c \in L^p` representing $`F(w)` its zeros $`c + P(x, \lambda) = 0` are exactly the
  $`(x, \lambda)` for which this expression of the Floer equation for
  $`(J, K_s + \sum \lambda_i \delta K_i, K_t)` vanishes almost everywhere
  ({forward}`TauCeti.SymplecticForm.add_parametricFloerSection_eq_zero_iff`). When $`w` is
  differentiable and the slots $`\xi_s, \xi_t` are the weak derivatives of $`\xi`, as on $`W^{1,p}`,
  these are the weak solutions $`w + \xi` of that equation: near a Floer solution $`w` they form the
  universal moduli space of the family. At $`(x_0, \lambda_0)` its strict derivative is
  $`(h, \mu) \mapsto (S' + \sum \lambda_{0,i} N_i') h + \sum \mu_i N_i(x_0)`
  ({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_parametricFloerSection`), which at
  $`\lambda_0 = 0` is the universal linearization $`(h, \mu) \mapsto S' h + \sum \mu_i N_i(x_0)`
  ({forward}`TauCeti.SymplecticForm.hasStrictFDerivAt_parametricFloerSection_mk_zero`), and it is
  $`C^n` when $`S` and the $`N_i` are
  ({forward}`TauCeti.SymplecticForm.contDiff_parametricFloerSection`).
* *The derivative at a solution is onto.* On $`W^{1,p}(\mathbb{R} \times S^1, V)`,
  $`2 < p < \infty`, let $`w` be a map of the cylinder along which the linearized operator $`D_w`
  has closed range of finite codimension, as a Fredholm operator does, and the Floer section around
  $`w` has strict derivative $`D_w` at $`0`
  ({name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`). Then finitely many smooth
  compactly supported variations, supported in any prescribed neighbourhood of the graph of $`w`
  over a nonempty open subset of the open strip, have $`C^1` variation terms and make the strict
  derivative $`(\xi, \mu) \mapsto D_w \xi - \sum \mu_i X_{\delta K_i}(w)` of the parametric Floer
  section at $`(0, 0)` onto
  ({forward}`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_parametricFloerSection_surjective`).
  This combines the surjectivity of the universal operator
  ({name (full := TauCeti.SymplecticForm.exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top)}`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top`,
  in the namespace {name}`TauCeti.SymplecticForm`) with the derivative above. Surjectivity of the
  total derivative at a solution is the transversality hypothesis of the local parametric
  transversality theorem
  {name (scope := "TauCeti.Analysis.Fredholm.LevelSet.Parametric")}`TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl`,
  which also asks for $`D_w` to be Fredholm and for the section to be $`C^k` with $`k` above the
  index of $`D_w`; the section here is $`C^1`, which covers index at most $`0`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.3 (the universal moduli space and
  parametric transversality).
-/

public section

noncomputable section

open MeasureTheory Function Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}

/-! ### The variation term -/

open scoped Classical in
/-- *The variation term* of a variation {lean}`δK` of the Hamiltonian $`K_s`, around a reference map
{lean}`w`, on a space {lean}`X` of $`L^p(\mu)` jets whose values have the continuous representatives
{lean}`e`: the map from {lean}`X` to $`L^p(\mu)` sending $`x = (\xi, \xi_s, \xi_t)` to the class of
$`-X_{\delta K}(w + \xi)`, with $`\xi` read through {lean}`e x`. It is the change of the Floer
operator at $`w + \xi` when $`K_s` is replaced by $`K_s + \delta K`. The expression lies in $`L^p`
under the hypotheses of {forward}`TauCeti.SymplecticForm.floerVariationTerm_apply_ae`; when it does
not, the value is $`0`. -/
def floerVariationTerm (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (δK : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (x : X) : Lp V p μ :=
  if h : MemLp (fun z ↦ -ω.hamiltonianVectorField (δK z) (w z + e x z)) p μ then h.toLp _ else 0

variable {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {δK : ℝ × ℝ → V → ℝ}
  {w : ℝ × ℝ → V} {L : ℝ≥0}

/-- If $`X_{\delta K}` is {lean}`L`-Lipschitz in the value uniformly in the domain point and
$`X_{\delta K}(w)` lies in $`L^p`, then $`-X_{\delta K}(w + \xi)` lies in $`L^p` for the value
$`\xi` of every $`x \in X`: its difference with $`-X_{\delta K}(w)` is bounded by $`L \|\xi\|`. -/
private theorem memLp_neg_hamiltonianVectorField_add
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hXc : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)))
    (hXL : ∀ z, LipschitzWith L (ω.hamiltonianVectorField (δK z)))
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) (x : X) :
    MemLp (fun z ↦ -ω.hamiltonianVectorField (δK z) (w z + e x z)) p μ := by
  have hm : AEStronglyMeasurable (fun z ↦ ω.hamiltonianVectorField (δK z) (w z + e x z)) μ :=
    hXc.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (hw.add (e x).continuous.aestronglyMeasurable))
  have hd : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z + e x z) -
      ω.hamiltonianVectorField (δK z) (w z)) p μ := by
    refine (Lp.memLp (x : Lp (V × V × V) p μ)).of_le_mul (c := L)
      (hm.sub h0.aestronglyMeasurable) ?_
    filter_upwards [he x] with z hz
    calc ‖ω.hamiltonianVectorField (δK z) (w z + e x z) - ω.hamiltonianVectorField (δK z) (w z)‖
        ≤ L * ‖w z + e x z - w z‖ := (hXL z).norm_sub_le _ _
      _ ≤ L * ‖(x : Lp (V × V × V) p μ) z‖ := by
        rw [add_sub_cancel_left, ← hz]
        gcongr
        exact norm_fst_le _
  refine (h0.add hd).neg.congr_norm hm.neg ?_
  filter_upwards with z
  simp

/-- *The pointwise formula of the variation term.* Let {lean}`e` give continuous representatives of
the values of the elements of {lean}`X`, let $`X_{\delta K}` be continuous in $`(z, y)` and
{lean}`L`-Lipschitz in $`y` uniformly in $`z`, and let $`X_{\delta K}(w)` lie in $`L^p`. Then the
variation term at $`x = (\xi, \xi_s, \xi_t)` is almost everywhere $`-X_{\delta K}(w + \xi)`, with
$`\xi` read through {lean}`e x`. -/
theorem floerVariationTerm_apply_ae
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hXc : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)))
    (hXL : ∀ z, LipschitzWith L (ω.hamiltonianVectorField (δK z)))
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) (x : X) :
    ω.floerVariationTerm e δK w x =ᵐ[μ] fun z ↦ -ω.hamiltonianVectorField (δK z) (w z + e x z) := by
  have h := memLp_neg_hamiltonianVectorField_add he hXc hXL hw h0 x
  have he : ω.floerVariationTerm e δK w x = h.toLp _ := by simp [floerVariationTerm, h]
  rw [he]
  exact h.coeFn_toLp

/-- The $`s`-derivative slot $`x = (\xi, \xi_s, \xi_t) \mapsto \xi_s` of the jets in {lean}`X`, as a
continuous linear map to $`L^p`. -/
private def sSlotL (X : Submodule ℝ (Lp (V × V × V) p μ)) : X →L[ℝ] Lp V p μ :=
  (((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p μ).comp
    X.subtypeL

omit [FiniteDimensional ℝ V] in
private theorem sSlotL_apply_ae (x : X) :
    sSlotL X x =ᵐ[μ] fun z ↦ ((x : Lp (V × V × V) p μ) z).2.1 :=
  ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL _

/-- The variation term is the quasilinear section of the zeroth-order coefficient $`-X_{\delta K}`,
with no first-order part, corrected by its value at $`0` and by the $`s`-derivative slot. -/
private theorem floerVariationTerm_eq_add_quasilinearSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hXc : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)))
    (hXL : ∀ z, LipschitzWith L (ω.hamiltonianVectorField (δK z)))
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) (x : X) :
    ω.floerVariationTerm e δK w x = ω.floerVariationTerm e δK w 0 +
      (quasilinearSection e (fun _ _ ↦ 0) (fun z y ↦ -ω.hamiltonianVectorField (δK z) y) w 0 x -
        sSlotL X x) := by
  refine Lp.ext ?_
  filter_upwards [floerVariationTerm_apply_ae he hXc hXL hw h0 x,
    floerVariationTerm_apply_ae he hXc hXL hw h0 0,
    Lp.coeFn_add (ω.floerVariationTerm e δK w 0)
      (quasilinearSection e (fun _ _ ↦ 0) (fun z y ↦ -ω.hamiltonianVectorField (δK z) y) w 0 x -
        sSlotL X x),
    Lp.coeFn_sub
      (quasilinearSection e (fun _ _ ↦ 0) (fun z y ↦ -ω.hamiltonianVectorField (δK z) y) w 0 x)
      (sSlotL X x),
    quasilinearSection_apply_ae (A := fun _ _ ↦ 0)
      (G := fun z y ↦ -ω.hamiltonianVectorField (δK z) y) (b := 0) (B := 0) (C := 0) (K := 0) he
      (.of_forall mem_univ) continuousOn_const (continuous_neg.comp hXc).continuousOn hw
      aestronglyMeasurable_const (fun _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ ↦ LipschitzWith.const' _) (fun z ↦ (hXL z).neg) x,
    sSlotL_apply_ae x] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₃, Pi.add_apply, h₂, h₄, Pi.sub_apply, h₅, h₆]
  simp

variable {X' : ℝ × ℝ → V → V →L[ℝ] V}

/-- The strict derivative of the variation term, as the linearization of the quasilinear section
of $`-X_{\delta K}` minus the $`s`-derivative slot. -/
private theorem hasStrictFDerivAt_floerVariationTerm_aux
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hXc : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)))
    (hX'c : Continuous (uncurry X'))
    (hX : ∀ z y, HasFDerivAt (ω.hamiltonianVectorField (δK z)) (X' z y) y)
    (hX'L : ∀ z y, ‖X' z y‖ ≤ L) (hX'u : UniformEquicontinuous X')
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) (x₀ : X) :
    HasStrictFDerivAt (ω.floerVariationTerm e δK w)
      (quasilinearLinearization e (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun z y ↦ -X' z y) w 0 x₀ -
        sSlotL X) x₀ := by
  have hXL (z : ℝ × ℝ) : LipschitzWith L (ω.hamiltonianVectorField (δK z)) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hX z) (hX'L z)
  have hq := hasStrictFDerivAt_quasilinearSection (A := fun _ _ ↦ 0)
    (G := fun z y ↦ -ω.hamiltonianVectorField (δK z) y) (A' := fun _ _ ↦ 0)
    (G' := fun z y ↦ -X' z y) (b := 0) (B := 0) (C := 0) (K := 0) (L := L) he
    (.of_forall mem_univ) continuousOn_const (continuous_neg.comp hXc).continuousOn
    continuousOn_const (continuous_neg.comp hX'c).continuousOn hw
    aestronglyMeasurable_const (fun _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ hasFDerivAt_const _ _) (fun _ _ ↦ by simp [ContinuousLinearMap.opNorm_zero])
    (uniformEquicontinuous_const (0 : V →L[ℝ] V →L[ℝ] V)) (fun z y ↦ (hX z y).neg)
    (fun z y ↦ by simpa using hX'L z y) (uniformContinuous_neg.comp_uniformEquicontinuous hX'u) x₀
  have hf : ω.floerVariationTerm e δK w = fun x ↦ ω.floerVariationTerm e δK w 0 +
      (quasilinearSection e (fun _ _ ↦ 0) (fun z y ↦ -ω.hamiltonianVectorField (δK z) y) w 0 x -
        sSlotL X x) :=
    funext (floerVariationTerm_eq_add_quasilinearSection he hXc hXL hw h0)
  rw [hf]
  exact (hq.sub (sSlotL X).hasStrictFDerivAt).const_add _

/-- *The variation term is strictly differentiable.* Let {lean}`e` give continuous representatives
of the values of the elements of {lean}`X`, let $`X_{\delta K}` be continuous in $`(z, y)` and
differentiable in $`y`, with a derivative {lean}`X'` that is continuous in $`(z, y)`, bounded and
uniformly continuous in $`y` uniformly in $`z`, and let $`X_{\delta K}(w)` lie in $`L^p`. Then at
every $`x_0 = (\xi_0, {\xi_0}_s, {\xi_0}_t)` the variation term is strictly differentiable, with
derivative the map {lean}`T` sending $`h` to the class of $`-X'(w + \xi_0) \eta`, $`\eta` the value
of $`h`. -/
theorem hasStrictFDerivAt_floerVariationTerm
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hXc : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)))
    (hX'c : Continuous (uncurry X'))
    (hX : ∀ z y, HasFDerivAt (ω.hamiltonianVectorField (δK z)) (X' z y) y)
    (hX'L : ∀ z y, ‖X' z y‖ ≤ L) (hX'u : UniformEquicontinuous X')
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) {x₀ : X}
    {T : X →L[ℝ] Lp V p μ} (hT : ∀ h, T h =ᵐ[μ] fun z ↦ -X' z (w z + e x₀ z) (e h z)) :
    HasStrictFDerivAt (ω.floerVariationTerm e δK w) T x₀ := by
  convert hasStrictFDerivAt_floerVariationTerm_aux he hXc hX'c hX hX'L hX'u hw h0 x₀ using 1
  refine ContinuousLinearMap.ext fun h ↦ Lp.ext ?_
  filter_upwards [hT h, Lp.coeFn_sub
      (quasilinearLinearization e (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun z y ↦ -X' z y) w 0 x₀ h)
      (sSlotL X h),
    quasilinearLinearization_apply_ae (A := fun _ _ ↦ 0) (A' := fun _ _ ↦ 0)
      (G' := fun z y ↦ -X' z y) (b := 0) (B := 0) (C := 0) (K := 0) (L := L) (e := e)
      (.of_forall mem_univ) continuousOn_const continuousOn_const
      (continuous_neg.comp hX'c).continuousOn hw aestronglyMeasurable_const
      (fun _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [ContinuousLinearMap.opNorm_zero])
      (fun z y ↦ by simpa using hX'L z y) x₀ h,
    sSlotL_apply_ae h, he h] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, FunLike.coe_sub, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅]
  simp

/-- *The variation term is $`C^1`.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerVariationTerm`, the variation term is strictly
differentiable at every point, hence continuously differentiable. -/
theorem contDiff_floerVariationTerm
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hXc : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)))
    (hX'c : Continuous (uncurry X'))
    (hX : ∀ z y, HasFDerivAt (ω.hamiltonianVectorField (δK z)) (X' z y) y)
    (hX'L : ∀ z y, ‖X' z y‖ ≤ L) (hX'u : UniformEquicontinuous X')
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) :
    ContDiff ℝ 1 (ω.floerVariationTerm e δK w) :=
  contDiff_one_of_forall_hasStrictFDerivAt fun x₀ ↦
    hasStrictFDerivAt_floerVariationTerm_aux he hXc hX'c hX hX'L hX'u hw h0 x₀

section ContDiffTwo

/- The operator-space shortcuts of `TauCeti.Analysis.Normed.Operator.Trilinear`, under which
instance search finds the norm on the space `V →L[ℝ] V →L[ℝ] V →L[ℝ] V` of second derivatives of
the first-order coefficient. -/
attribute [local instance] instNormedAddCommGroupBilinOp instNormedSpaceBilinOp
  instNormedAddCommGroupTrilinOp instNormedSpaceTrilinOp

/-- *The variation term is $`C^2`.* Let {lean}`e` give continuous representatives of the values of
the elements of {lean}`X`, let $`X_{\delta K}` be continuous in $`(z, y)` and twice differentiable
in $`y`, with a bounded derivative {lean}`X'` and a second derivative {lean}`X''` that is bounded
and uniformly continuous in $`y` uniformly in $`z`, both continuous in $`(z, y)`, and let
$`X_{\delta K}(w)` lie in $`L^p`. Then the variation term is twice continuously differentiable. -/
theorem contDiff_two_floerVariationTerm
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hXc : Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)))
    (hX'c : Continuous (uncurry X')) {X'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hX''c : Continuous (uncurry X''))
    (hX : ∀ z y, HasFDerivAt (ω.hamiltonianVectorField (δK z)) (X' z y) y)
    (hX'L : ∀ z y, ‖X' z y‖ ≤ L) (hX' : ∀ z y, HasFDerivAt (X' z) (X'' z y) y) {N : ℝ≥0}
    (hX''N : ∀ z y, ‖X'' z y‖ ≤ N) (hX''u : UniformEquicontinuous X'')
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) :
    ContDiff ℝ 2 (ω.floerVariationTerm e δK w) := by
  have hXL (z : ℝ × ℝ) : LipschitzWith L (ω.hamiltonianVectorField (δK z)) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hX z) (hX'L z)
  have hq := contDiff_two_quasilinearSection (A := fun _ _ ↦ 0)
    (G := fun z y ↦ -ω.hamiltonianVectorField (δK z) y) (A' := fun _ _ ↦ 0)
    (G' := fun z y ↦ -X' z y) (A'' := fun _ _ ↦ 0) (G'' := fun z y ↦ -X'' z y) (b := 0)
    (B := 0) (C := 0) (K := 0) (L := L) (M := 0) (N := N) he (.of_forall mem_univ)
    continuousOn_const (continuous_neg.comp hXc).continuousOn continuousOn_const
    (continuous_neg.comp hX'c).continuousOn continuousOn_const
    (continuous_neg.comp hX''c).continuousOn hw aestronglyMeasurable_const (fun _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ hasFDerivAt_const _ _) (fun _ _ ↦ by simp)
    (fun _ _ ↦ hasFDerivAt_const _ _) (fun _ _ ↦ by simp)
    (uniformEquicontinuous_const (0 : V →L[ℝ] V →L[ℝ] V →L[ℝ] V)) (fun z y ↦ (hX z y).neg)
    (fun z y ↦ by simpa using hX'L z y) (fun z y ↦ (hX' z y).neg)
    (fun z y ↦ by simpa using hX''N z y)
    (uniformContinuous_neg.comp_uniformEquicontinuous hX''u)
  rw [funext (floerVariationTerm_eq_add_quasilinearSection he hXc hXL hw h0)]
  exact contDiff_const.add (hq.sub (sSlotL X).contDiff)

end ContDiffTwo

/-! ### The parametric Floer section -/

section Parametric

variable {ι : Type*} [Fintype ι]

/-- *The parametric Floer section* around a reference map {lean}`w`, over finitely many variations
$`\delta K_i` of the Hamiltonian $`K_s`, on a space {lean}`X` of $`L^p(\mu)` jets whose values have
the continuous representatives {lean}`e`: the map on $`X \times \mathbb{R}^\iota` sending
$`(x, \lambda)` to $`S(x) + \sum \lambda_i N_i(x)`, with $`S` the Floer section
{name}`TauCeti.SymplecticForm.floerSection` around {lean}`w` and $`N_i` the variation term
{name}`TauCeti.SymplecticForm.floerVariationTerm` of $`\delta K_i`. Pointwise it is the change
$`F_\lambda(w + \xi) - F(w)` of the Floer operator, with $`F_\lambda` the Floer operator of the data
$`(J, K_s + \sum \lambda_i \delta K_i, K_t)` and with $`\partial s w + \xi_s`,
$`\partial t w + \xi_t` in place of the derivatives of $`w + \xi`, wherever $`K_s` and the
$`\delta K_i` are differentiable ({forward}`TauCeti.SymplecticForm.parametricFloerSection_apply_ae`,
{forward}`TauCeti.SymplecticForm.add_parametricFloerSection_eq_zero_iff`). -/
def parametricFloerSection (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) (y : X × (ι → ℝ)) : Lp V p μ :=
  ω.floerSection e J Ks Kt w y.1 + ∑ i, y.2 i • ω.floerVariationTerm e (δK i) w y.1

/-- The parametric Floer section is the Floer section plus the variation terms weighted by the
parameters. -/
theorem parametricFloerSection_def (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) :
    ω.parametricFloerSection e J Ks Kt δK w =
      fun y ↦ ω.floerSection e J Ks Kt w y.1 + ∑ i, y.2 i • ω.floerVariationTerm e (δK i) w y.1 :=
  (rfl)

/-- At the parameter $`0` the parametric Floer section is the Floer section. -/
@[simp]
theorem parametricFloerSection_mk_zero (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) (x : X) :
    ω.parametricFloerSection e J Ks Kt δK w (x, 0) = ω.floerSection e J Ks Kt w x := by
  simp [parametricFloerSection_def]

/-- The parametric Floer section vanishes at $`(0, 0)`. -/
@[simp]
theorem parametricFloerSection_zero (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) : ω.parametricFloerSection e J Ks Kt δK w 0 = 0 :=
  parametricFloerSection_mk_zero ω e J Ks Kt δK w 0 ▸ floerSection_zero ω e J Ks Kt w

variable {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ}

/-- *The pointwise formula of the parametric Floer section.* Let {lean}`e` give continuous
representatives of the values of the elements of {lean}`X`, let $`\partial t w` be bounded, let
{lean}`J` and the zeroth-order term $`G = -X_{K_s} - J X_{K_t}` be continuous in $`(z, y)` and
Lipschitz in {lean}`y` uniformly in $`z`, with {lean}`J` bounded, and let each $`X_{\delta K_i}` be
continuous in $`(z, y)` and {lean}`L`-Lipschitz in {lean}`y` uniformly in $`z`, with
$`X_{\delta K_i}(w)` in $`L^p`. Then at $`(x, \lambda)`, with $`x = (\xi, \xi_s, \xi_t)`, the
parametric Floer section is almost everywhere
$`\xi_s + J(w + \xi) (\partial t w + \xi_t) - J(w) \partial t w + G(w + \xi) - G(w) - \sum \lambda_i X_{\delta K_i}(w + \xi)`.
-/
theorem parametricFloerSection_apply_ae
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J))
    (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L' : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L' (ω.floerZerothOrder J Ks Kt z))
    (hXc : ∀ i, Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK i z)))
    (hXL : ∀ i z, LipschitzWith L (ω.hamiltonianVectorField (δK i z)))
    (h0 : ∀ i, MemLp (fun z ↦ ω.hamiltonianVectorField (δK i z) (w z)) p μ)
    (y : X × (ι → ℝ)) :
    ω.parametricFloerSection e J Ks Kt δK w y =ᵐ[μ] fun z ↦
      ((y.1 : Lp (V × V × V) p μ) z).2.1 +
        (J z (w z + e y.1 z) (fderiv ℝ w z (0, 1) + ((y.1 : Lp (V × V × V) p μ) z).2.2) -
          J z (w z) (fderiv ℝ w z (0, 1))) +
        (ω.floerZerothOrder J Ks Kt z (w z + e y.1 z) - ω.floerZerothOrder J Ks Kt z (w z)) -
        ∑ i, y.2 i • ω.hamiltonianVectorField (δK i z) (w z + e y.1 z) := by
  have hN : ∀ᵐ z ∂μ, ∀ i, (y.2 i • ω.floerVariationTerm e (δK i) w y.1 : Lp V p μ) z =
      -(y.2 i • ω.hamiltonianVectorField (δK i z) (w z + e y.1 z)) := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [Lp.coeFn_smul (y.2 i) (ω.floerVariationTerm e (δK i) w y.1),
      floerVariationTerm_apply_ae he (hXc i) (hXL i) hw (h0 i) y.1] with z h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_neg]
  filter_upwards [floerSection_apply_ae he hJc hGc hw hwB hJC hJL hGL y.1,
    Lp.coeFn_add (ω.floerSection e J Ks Kt w y.1)
      (∑ i, y.2 i • ω.floerVariationTerm e (δK i) w y.1),
    Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ y.2 i • ω.floerVariationTerm e (δK i) w y.1, hN]
    with z h₁ h₂ h₃ h₄
  rw [parametricFloerSection_def, h₂, Pi.add_apply, h₁, h₃]
  simp only [h₄, Finset.sum_neg_distrib]
  abel

/-- *The zeros of the parametric Floer section solve the perturbed equations.* Under the hypotheses
of {name}`TauCeti.SymplecticForm.parametricFloerSection_apply_ae`, let $`c \in L^p` represent the
Floer operator $`F(w)` of the reference map, and let $`K_s` and the $`\delta K_i` be differentiable
at the values of $`u = w + \xi`. Then $`c + P(x, \lambda) = 0` exactly when $`u` solves the Floer
equation of the data $`(J, K_s + \sum \lambda_i \delta K_i, K_t)` almost everywhere, with
$`\operatorname{fderiv}(\mathbb{R}, w, z, (1, 0)) + \xi_s` and
$`\operatorname{fderiv}(\mathbb{R}, w, z, (0, 1)) + \xi_t` in place of $`\partial s u` and
$`\partial t u`. These are the weak derivatives of $`u` only when {lean}`w` is differentiable and
the slots $`\xi_s, \xi_t` are the weak derivatives of $`\xi`, as on $`W^{1,p}`; then the zeros are
the weak solutions $`u`. -/
theorem add_parametricFloerSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J))
    (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L' : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L' (ω.floerZerothOrder J Ks Kt z))
    (hXc : ∀ i, Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK i z)))
    (hXL : ∀ i z, LipschitzWith L (ω.hamiltonianVectorField (δK i z)))
    (h0 : ∀ i, MemLp (fun z ↦ ω.hamiltonianVectorField (δK i z) (w z)) p μ)
    {c : Lp V p μ} (hc : c =ᵐ[μ] ω.floerOperator J Ks Kt w) (y : X × (ι → ℝ))
    (hKs : ∀ z, DifferentiableAt ℝ (Ks z) (w z + e y.1 z))
    (hδK : ∀ i z, DifferentiableAt ℝ (δK i z) (w z + e y.1 z)) :
    c + ω.parametricFloerSection e J Ks Kt δK w y = 0 ↔ ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((y.1 : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (fun v ↦ Ks z v + ∑ i, y.2 i * δK i z v) (w z + e y.1 z) +
        J z (w z + e y.1 z) (fderiv ℝ w z (0, 1) + ((y.1 : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e y.1 z)) = 0 := by
  have h : ⇑(c + ω.parametricFloerSection e J Ks Kt δK w y) =ᵐ[μ] fun z ↦
      fderiv ℝ w z (1, 0) + ((y.1 : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (fun v ↦ Ks z v + ∑ i, y.2 i * δK i z v) (w z + e y.1 z) +
        J z (w z + e y.1 z) (fderiv ℝ w z (0, 1) + ((y.1 : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e y.1 z)) := by
    filter_upwards [Lp.coeFn_add c (ω.parametricFloerSection e J Ks Kt δK w y), hc,
      parametricFloerSection_apply_ae he hJc hGc hw hwB hJC hJL hGL hXc hXL h0 y]
      with z h₁ h₂ h₃
    -- `X` is additive and homogeneous at points where the Hamiltonians are differentiable.
    have hδ : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun v ↦ y.2 i * δK i z v) (w z + e y.1 z) :=
      fun i _ ↦ (hδK i z).const_mul (y.2 i)
    have hX : ω.hamiltonianVectorField (fun v ↦ Ks z v + ∑ i, y.2 i * δK i z v) (w z + e y.1 z) =
        ω.hamiltonianVectorField (Ks z) (w z + e y.1 z) +
          ∑ i, y.2 i • ω.hamiltonianVectorField (δK i z) (w z + e y.1 z) := by
      have hsum : (fun v ↦ Ks z v + ∑ i, y.2 i * δK i z v) =
          Ks z + fun v ↦ ∑ i, y.2 i * δK i z v := by
        ext v
        simp
      rw [hsum, ω.hamiltonianVectorField_add (hKs z) (DifferentiableAt.fun_sum hδ),
        ω.hamiltonianVectorField_fun_sum hδ]
      simp
    rw [h₁, Pi.add_apply, h₂, h₃, floerOperator_eq_add_floerZerothOrder, hX]
    simp only [floerZerothOrder_def, map_sub, map_add]
    abel
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨fun h₀ ↦ by filter_upwards [h, h₀] with z h₁ h₂; rwa [← h₁],
    fun h₀ ↦ by filter_upwards [h, h₀] with z h₁ h₂; rwa [h₁]⟩

/-- *The parametric Floer section is strictly differentiable.* If the Floer section is strictly
differentiable at {lean}`x₀` with derivative {lean}`S'` and each variation term $`N_i` with
derivative $`T_i`, then the parametric Floer section is strictly differentiable at
$`(x_0, \lambda_0)`, with derivative
$`(h, \mu) \mapsto (S' + \sum \lambda_{0,i} T_i) h + \sum \mu_i N_i(x_0)`. The derivatives exist
under the hypotheses of {name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection` and
{name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerVariationTerm`. -/
theorem hasStrictFDerivAt_parametricFloerSection {x₀ : X} {l₀ : ι → ℝ}
    {S' : X →L[ℝ] Lp V p μ} {T : ι → X →L[ℝ] Lp V p μ}
    (hS : HasStrictFDerivAt (ω.floerSection e J Ks Kt w) S' x₀)
    (hN : ∀ i, HasStrictFDerivAt (ω.floerVariationTerm e (δK i) w) (T i) x₀) :
    HasStrictFDerivAt (ω.parametricFloerSection e J Ks Kt δK w)
      ((S' + ∑ i, l₀ i • T i).coprod
        (Fintype.linearCombination ℝ
          fun i ↦ ω.floerVariationTerm e (δK i) w x₀).toContinuousLinearMap) (x₀, l₀) := by
  rw [parametricFloerSection_def]
  exact hS.add_sum_smul_snd l₀ hN

/-- *The derivative of the parametric Floer section at the parameter $`0`.* If the Floer section is
strictly differentiable at {lean}`x₀` with derivative {lean}`S'` and each variation term $`N_i` is
strictly differentiable at {lean}`x₀`, then the parametric Floer section is strictly differentiable
at $`(x_0, 0)`, with derivative $`(h, \mu) \mapsto S' h + \sum \mu_i N_i(x_0)`: the universal
linearization of the family. -/
theorem hasStrictFDerivAt_parametricFloerSection_mk_zero {x₀ : X}
    {S' : X →L[ℝ] Lp V p μ} {T : ι → X →L[ℝ] Lp V p μ}
    (hS : HasStrictFDerivAt (ω.floerSection e J Ks Kt w) S' x₀)
    (hN : ∀ i, HasStrictFDerivAt (ω.floerVariationTerm e (δK i) w) (T i) x₀) :
    HasStrictFDerivAt (ω.parametricFloerSection e J Ks Kt δK w)
      (S'.coprod (Fintype.linearCombination ℝ
        fun i ↦ ω.floerVariationTerm e (δK i) w x₀).toContinuousLinearMap) (x₀, 0) := by
  have h := hasStrictFDerivAt_parametricFloerSection (l₀ := 0) hS hN
  have h0 : ∑ i, (0 : ι → ℝ) i • T i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (congrArg (· • T i) (Pi.zero_apply i)).trans (zero_smul ℝ (T i))
  rwa [h0, add_zero] at h

/-- *The parametric Floer section is $`C^n`* when the Floer section and the variation terms are, for
instance with $`n = 1` under the hypotheses of {name}`TauCeti.SymplecticForm.contDiff_floerSection`
and {name}`TauCeti.SymplecticForm.contDiff_floerVariationTerm`. -/
theorem contDiff_parametricFloerSection {n : WithTop ℕ∞}
    (hS : ContDiff ℝ n (ω.floerSection e J Ks Kt w))
    (hN : ∀ i, ContDiff ℝ n (ω.floerVariationTerm e (δK i) w)) :
    ContDiff ℝ n (ω.parametricFloerSection e J Ks Kt δK w) := by
  rw [parametricFloerSection_def]
  exact hS.add_sum_smul_snd hN

end Parametric

/-! ### The derivative at a solution is onto -/

section Surjective

open CylinderSobolev StripSobolev

/-- The Hamiltonian vector fields of a compactly supported $`C^2` family of Hamiltonians satisfy the
regularity hypotheses of {name}`TauCeti.SymplecticForm.contDiff_floerVariationTerm`: they are
jointly continuous, and their derivatives in the value are jointly continuous, bounded and uniformly
equicontinuous, since they are continuous with compact support. -/
private theorem continuous_and_exists_hasFDerivAt_hamiltonianVectorField {δK : ℝ × ℝ → V → ℝ}
    (hδK : ContDiff ℝ 2 (uncurry δK)) (hc : HasCompactSupport (uncurry δK)) :
    Continuous (uncurry fun z ↦ ω.hamiltonianVectorField (δK z)) ∧
      ∃ (X' : ℝ × ℝ → V → V →L[ℝ] V) (L : ℝ≥0), Continuous (uncurry X') ∧
        (∀ z y, HasFDerivAt (ω.hamiltonianVectorField (δK z)) (X' z y) y) ∧
        (∀ z y, ‖X' z y‖ ≤ L) ∧ UniformEquicontinuous X' := by
  have hΦ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ ω.hamiltonianVectorField (δK q.1) q.2 :=
    ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (by norm_num [hδK])
  obtain ⟨C, hC⟩ := ω.exists_bound_fderiv_hamiltonianVectorField hδK hc
  exact ⟨hΦ.continuous, fun z y ↦ fderiv ℝ (ω.hamiltonianVectorField (δK z)) y, C,
    ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK,
    fun z y ↦ (ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hδK z y).hasFDerivAt, hC,
    ω.uniformEquicontinuous_fderiv_hamiltonianVectorField hδK hc⟩

/-- *The variation term of a compactly supported variation is $`C^1`.* Let {lean}`e` give continuous
representatives of the values of the elements of {lean}`X`, let {lean}`δK` be jointly $`C^2` with
compact support, and let $`X_{\delta K}(w)` lie in $`L^p`. Then the variation term of {lean}`δK`
around {lean}`w` is $`C^1`. -/
theorem contDiff_floerVariationTerm_of_hasCompactSupport
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hδK : ContDiff ℝ 2 (uncurry δK)) (hc : HasCompactSupport (uncurry δK))
    (hw : AEStronglyMeasurable w μ)
    (h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p μ) :
    ContDiff ℝ 1 (ω.floerVariationTerm e δK w) := by
  obtain ⟨hXc, X', L, hX'c, hX, hX'L, hX'u⟩ :=
    continuous_and_exists_hasFDerivAt_hamiltonianVectorField (ω := ω) hδK hc
  exact contDiff_floerVariationTerm he hXc hX'c hX hX'L hX'u hw h0

variable {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- A compactly supported $`C^2` variation {lean}`δK`, supported over a set {lean}`U` on which
$`K_s` is differentiable along {lean}`w`, whose Hamiltonian variation at {lean}`w` is represented by
$`g \in L^p`, has a $`C^1` variation term on $`W^{1,p}`, with value {lean}`g` at $`0`. -/
private theorem contDiff_floerVariationTerm_and_eq_of_ae_eq (hp : 2 < p) (hpt : p ≠ ∞)
    {δK : ℝ × ℝ → V → ℝ} {U : Set (ℝ × ℝ)} (hδK : ContDiff ℝ 2 (uncurry δK))
    (hc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ)
    (hKs : ∀ z ∈ U, DifferentiableAt ℝ (Ks z) (w z)) (hw : AEStronglyMeasurable w stripMeasure)
    {g : Lp V p stripMeasure} (hg : g =ᵐ[stripMeasure] fun z ↦
      ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt w z - ω.floerOperator J Ks Kt w z) :
    ContDiff ℝ 1 (ω.floerVariationTerm (continuousValue p) δK w) ∧
      ω.floerVariationTerm (continuousValue p) δK w 0 = g := by
  have hgX : ⇑g =ᵐ[stripMeasure] fun z ↦ -ω.hamiltonianVectorField (δK z) (w z) := by
    filter_upwards [hg] with z hz
    rw [hz, ω.floerOperator_add_sub_floerOperator_of_tsupport_subset J Ks Kt w hKs
      (hδK.of_le one_le_two) hδKU z]
  have h0 : MemLp (fun z ↦ ω.hamiltonianVectorField (δK z) (w z)) p stripMeasure :=
    memLp_neg_iff.1 ((Lp.memLp g).ae_eq hgX)
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  refine ⟨contDiff_floerVariationTerm_of_hasCompactSupport he hδK hc hw h0, Lp.ext ?_⟩
  obtain ⟨hXc, X', L, -, hX, hX'L, -⟩ :=
    continuous_and_exists_hasFDerivAt_hamiltonianVectorField (ω := ω) hδK hc
  filter_upwards [floerVariationTerm_apply_ae he hXc
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hX z) (hX'L z)) hw h0 0, hgX] with z h₁ h₂
  rw [h₁, h₂, map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero]

/-- *The variation term at the reference map.* For $`2 < p < \infty`, the variation term at $`0` of
a compactly supported $`C^2` variation {lean}`δK`, supported over an open set {lean}`U` on which
{lean}`w` is continuous and $`K_s` is differentiable along {lean}`w`, is the class of the change
$`F(J, K_s + \delta K, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator at {lean}`w`. -/
theorem floerVariationTerm_zero_ae_eq_floerOperator_add_sub (hp : 2 < p) (hpt : p ≠ ∞)
    {δK : ℝ × ℝ → V → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hδK : ContDiff ℝ 2 (uncurry δK))
    (hc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ univ)
    (hKs : ∀ z ∈ U, DifferentiableAt ℝ (Ks z) (w z)) (hwU : ContinuousOn w U)
    (hw : AEStronglyMeasurable w stripMeasure) :
    ω.floerVariationTerm (continuousValue p) δK w 0 =ᵐ[stripMeasure] fun z ↦
      ω.floerOperator J (fun w y ↦ Ks w y + δK w y) Kt w z - ω.floerOperator J Ks Kt w z := by
  have hmem := memLp_floerOperator_add_sub (ω := ω) (J := J) (Kt := Kt) hU hKs hwU
    (hδK.of_le one_le_two) hc hδKU p
  rw [(contDiff_floerVariationTerm_and_eq_of_ae_eq hp hpt hδK hc hδKU hKs hw
    hmem.coeFn_toLp).2]
  exact hmem.coeFn_toLp

/-- *The derivative of the parametric Floer section at a solution is onto.* Let $`2 < p < \infty`
and let {lean}`w` be a map of the cylinder, with Floer data $`(J, K_s, K_t)` of the regularity of
{name}`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top` along
{lean}`w` over the open strip, along which the linearized operator $`D_w` on $`W^{1,p}` has closed
range of finite codimension, as a Fredholm operator does, and the Floer section around {lean}`w` has
strict derivative $`D_w` at $`0`
({name}`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`). Let {lean}`W` be a
neighbourhood of the graph of {lean}`w` over a nonempty open subset {lean}`U` of the open strip.

Then there are finitely many smooth variations $`\delta K_i`, with compact support in {lean}`W`,
whose variation terms are $`C^1` and for which the parametric Floer section around {lean}`w` has at
$`(0, 0)` the strict derivative $`(\xi, \mu) \mapsto D_w \xi + \sum \mu_i N_i(0)`, with
$`N_i(0) = -X_{\delta K_i}(w)`, and this derivative is onto. When {lean}`w` is a Floer solution,
$`(0, 0)` is a zero of the parametric section corrected by $`F(w) = 0`, so this is the surjectivity
of the total linearization at a point of the universal moduli space. -/
theorem exists_hasStrictFDerivAt_parametricFloerSection_surjective [UniformConvexSpace V]
    (hp : 2 < p) (hpt : p ≠ ∞) {U : Set (ℝ × ℝ)} {W : Set ((ℝ × ℝ) × V)}
    (hJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (uncurry J) (z, w z))
    (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (w z) ∘L J z (w z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 w z)
    (hM : MemLp (ω.floerJetCoeff J Ks Kt w) ∞ stripMeasure)
    (hDc : IsClosed ((ω.floerSobolevOperator p J Ks Kt w).range : Set (Lp V p stripMeasure)))
    (hDf : (ω.floerSobolevOperator p J Ks Kt w).range.CoFG)
    (hS : HasStrictFDerivAt (ω.floerSection (continuousValue p) J Ks Kt w)
      (ω.floerSobolevOperator p J Ks Kt w) 0)
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    (hW : ∀ z ∈ U, W ∈ 𝓝 (z, w z)) :
    ∃ (N : ℕ) (δK : Fin N → ℝ × ℝ → V → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W) ∧
      (∀ i, ContDiff ℝ 1 (ω.floerVariationTerm (continuousValue p) (δK i) w)) ∧
      HasStrictFDerivAt (ω.parametricFloerSection (continuousValue p) J Ks Kt δK w)
        ((ω.floerSobolevOperator p J Ks Kt w).coprod (Fintype.linearCombination ℝ
          fun i ↦ ω.floerVariationTerm (continuousValue p) (δK i) w 0).toContinuousLinearMap) 0 ∧
      Surjective ((ω.floerSobolevOperator p J Ks Kt w).coprod (Fintype.linearCombination ℝ
          fun i ↦ ω.floerVariationTerm (continuousValue p) (δK i) w 0).toContinuousLinearMap) := by
  -- Finitely many Hamiltonian variations, supported over `U`, span a complement of `range D_w`.
  have hW' (z : ℝ × ℝ) (hz : z ∈ U) : W ∩ U ×ˢ univ ∈ 𝓝 (z, w z) :=
    inter_mem (hW z hz) (prod_mem_nhds (hU.mem_nhds hz) univ_mem)
  have := hDf
  obtain ⟨N, g, hgV, htop⟩ := Submodule.exists_fin_sup_span_range_eq_top
    (range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top
      ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp) hpt hJ hJJ hKs hKt hw hM hDc hDf hU hUne hUΩ hW')
  choose δK hδK hδKc hδKW hg using fun i ↦ mem_hamiltonianVariations.1 (hgV i)
  -- Each `δKᵢ` has a `C¹` variation term, whose value at `0` is `gᵢ`.
  have hKsd (z : ℝ × ℝ) (hz : z ∈ U) : DifferentiableAt ℝ (Ks z) (w z) :=
    ((hKs z (hUΩ hz)).differentiableAt (by norm_num)).comp (w z)
      ((differentiableAt_const z).prodMk differentiableAt_id)
  have hwm : AEStronglyMeasurable w stripMeasure := by
    rw [stripMeasure_eq_restrict_univ_prod_Ioo]
    exact ContinuousOn.aestronglyMeasurable
      (fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt)
      (MeasurableSet.univ.prod measurableSet_Ioo)
  have hN (i : Fin N) := contDiff_floerVariationTerm_and_eq_of_ae_eq hp hpt
    ((hδK i).of_le (WithTop.coe_le_coe.2 le_top)) (hδKc i) ((hδKW i).trans inter_subset_right)
    hKsd hwm (hg i)
  refine ⟨N, δK, fun i ↦ ⟨hδK i, hδKc i, (hδKW i).trans inter_subset_left⟩,
    fun i ↦ (hN i).1, ?_, ?_⟩
  · exact hasStrictFDerivAt_parametricFloerSection_mk_zero hS fun i ↦
      (hN i).1.contDiffAt.hasStrictFDerivAt ((hN i).1.differentiable one_ne_zero 0).hasFDerivAt
        one_ne_zero
  · rw [ContinuousLinearMap.surjective_coprod_iff, LinearMap.coe_toContinuousLinearMap,
      Fintype.range_linearCombination]
    simpa only [fun i ↦ (hN i).2] using htop

end Surjective

end TauCeti.SymplecticForm
