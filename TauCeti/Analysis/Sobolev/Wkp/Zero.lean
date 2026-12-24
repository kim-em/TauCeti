/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev spaces $`W^{k,p}_0(\Omega)`

This file constructs {forward}`TauCeti.Wkp0` (applied to a measure $`\mu`, an open set $`\Omega`,
an exponent $`p` and an order $`k`), the closure of the smooth compactly supported functions in
the arbitrary-order weak Sobolev space {name}`TauCeti.Wkp` with the same arguments.  It extends the
first-order construction {name}`TauCeti.W1p0`; the equality
{forward}`TauCeti.wkp0Submodule_one` verifies that the two closed subspaces agree at order one.

A test function enters $`W^{k,p}` together with all of its classical derivatives through order $`k`.
The derivative field of index $`j` is the $`(j+1)`-st classical derivative, valued in
{name}`TauCeti.IteratedGradient` $`E` $`j`; index zero is Mathlib's gradient, identified with the
derivative by the real inner product, and every successor is a Fréchet derivative. Each field is
smooth and compactly supported, hence belongs to every $`L^p` space, and a classical derivative is a
weak derivative by {name}`TauCeti.hasWeakFDerivOn_of_differentiableOn`. This produces the injective
linear map {forward}`TauCeti.Wkp.ofTestFunctionₗ`, whose range is then closed to define
{forward}`TauCeti.wkp0Submodule`.

No boundedness or boundary regularity of $`\Omega` is required.  Meyers--Serrin density of smooth
Sobolev functions and density results comparing different domains are not proved here.

## Main declarations

* {forward}`TauCeti.iteratedGradientTestFunction`: the recursively bundled classical derivatives of
  a test function.
* {forward}`TauCeti.Wkp.ofTestFunctionₗ`: the injective linear embedding
  $`C_c^{\infty}(\Omega) \to W^{k,p}(\Omega)`.
* {forward}`TauCeti.Wkp.value_ofTestFunctionₗ_ae`,
  {forward}`TauCeti.Wkp.value_ofTestFunctionₗ_top_ae`: an embedded test function is represented by
  the test function itself.
* {forward}`TauCeti.Wkp.enorm_value_ofTestFunctionₗ`,
  {forward}`TauCeti.Wkp.enorm_iteratedGradient_ofTestFunctionₗ`: the Sobolev components of an
  embedded test function have the $`L^p` norms of its classical derivatives on the whole space.
* {forward}`TauCeti.Wkp.norm_ofTestFunctionₗ_le_sum_lpNorm_iteratedFDeriv`: the $`W^{k,p}(\Omega)`
  norm of an embedded test function is at most the sum of the $`L^p` norms of its classical
  derivatives through order $`k`.
* {forward}`TauCeti.Wkp.norm_iteratedFDeriv_le_norm_ofTestFunctionₗ_top`: the $`i`-th derivative of
  a test function, for $`i \le k`, is bounded pointwise by its $`W^{k,\infty}(\Omega)` norm.
* {forward}`TauCeti.wkp0Submodule` and {forward}`TauCeti.Wkp0`: the closure of the test functions in
  $`W^{k,p}(\Omega)` and its complete normed-space type.
* {forward}`TauCeti.Wkp0.ofTestFunctionₗ` and {forward}`TauCeti.Wkp0.lowerOrderL`: the dense
  test-function inclusion and the lower-order projection with zero-boundary codomains.
* {forward}`TauCeti.wkp0Submodule_subset_of_isClosed`: the closure induction principle used to
  extend a closed property from test functions to $`W^{k,p}_0(\Omega)`.
* {forward}`TauCeti.Wkp.firstOrder_ofExponentLEL_mem_w1p0Submodule`: on a set of finite measure,
  lowering the exponent keeps the first-order part in $`W^{1,p}_0(\Omega)`.

## References

The construction follows L. C. Evans, _Partial Differential Equations_, Section 5.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Omega : Opens E}

/-! ### Test functions and their iterated gradients -/

section TestFunctionIteratedGradient

variable [CompleteSpace E]

/-- The classical derivative fields of a test function, indexed so that index zero is its
gradient and each successor is the Fréchet derivative of the preceding field. -/
noncomputable def iteratedGradientTestFunction (phi : 𝓓(Omega, ℝ)) (k : ℕ) :
    E → IteratedGradient E k :=
  iteratedGradientChain (phi : E → ℝ) k

/-- The derivative fields of a test function are its classical iterated-gradient chain.
This bridge is intentionally not a simp lemma: test-function fields are the normal form used
by the zero, successor, and $`L^p` representative simp lemmas below. -/
theorem iteratedGradientTestFunction_def (phi : 𝓓(Omega, ℝ)) (k : ℕ) :
    iteratedGradientTestFunction phi k = iteratedGradientChain (phi : E → ℝ) k :=
  (rfl)

@[simp]
theorem iteratedGradientTestFunction_zero (phi : 𝓓(Omega, ℝ)) :
    iteratedGradientTestFunction phi 0 = fun x => gradient (phi : E → ℝ) x :=
  by rw [iteratedGradientTestFunction, iteratedGradientChain_zero]

@[simp]
theorem iteratedGradientTestFunction_succ (phi : 𝓓(Omega, ℝ)) (k : ℕ) :
    iteratedGradientTestFunction phi (k + 1) =
      fderiv ℝ (iteratedGradientTestFunction phi k) :=
  by simp only [iteratedGradientTestFunction, iteratedGradientChain_succ]

/-- Every iterated gradient of a test function is smooth. -/
theorem contDiff_iteratedGradientTestFunction (phi : 𝓓(Omega, ℝ)) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedGradientTestFunction phi k) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_iteratedGradientChain phi.contDiff.contDiffAt k (by simp)

/-- Every iterated gradient of a test function has compact support. -/
theorem hasCompactSupport_iteratedGradientTestFunction (phi : 𝓓(Omega, ℝ)) (k : ℕ) :
    HasCompactSupport (iteratedGradientTestFunction phi k) :=
  hasCompactSupport_iteratedGradientChain phi.hasCompactSupport k

variable [MeasurableSpace E] [OpensMeasurableSpace E] {mu : Measure E}
  [IsFiniteMeasureOnCompacts mu]

/-- Every iterated gradient of a test function belongs to $`L^p(\Omega)` for every exponent. -/
theorem memLp_iteratedGradientTestFunction (q : ENNReal) (phi : 𝓓(Omega, ℝ)) (k : ℕ) :
    MemLp (iteratedGradientTestFunction phi k) q (mu.restrict Omega) :=
  (contDiff_iteratedGradientTestFunction phi k).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_iteratedGradientTestFunction phi k)

/-- The index-{lean}`k` derivative field of {lean}`phi`, i.e. its $`(k+1)`-st classical derivative
valued in {lean}`IteratedGradient E k`, as an $`L^p(\Omega)` class. -/
noncomputable def iteratedGradientTestFunctionLp (q : ENNReal) (k : ℕ)
    (phi : 𝓓(Omega, ℝ)) : Lp (IteratedGradient E k) q (mu.restrict Omega) :=
  (memLp_iteratedGradientTestFunction (mu := mu) q phi k).toLp _

@[simp]
theorem iteratedGradientTestFunctionLp_apply_ae (q : ENNReal) (k : ℕ)
    (phi : 𝓓(Omega, ℝ)) :
    ∀ᵐ x ∂mu.restrict Omega,
      iteratedGradientTestFunctionLp (mu := mu) q k phi x =
        iteratedGradientTestFunction phi k x :=
  (memLp_iteratedGradientTestFunction (mu := mu) q phi k).coeFn_toLp

/-- At index zero, the iterated-gradient $`L^p` class is the existing gradient class. -/
@[simp]
theorem iteratedGradientTestFunctionLp_zero (q : ENNReal) (phi : 𝓓(Omega, ℝ)) :
    iteratedGradientTestFunctionLp (mu := mu) q 0 phi = gradientTestFunctionLp q phi :=
  by
    apply Lp.ext
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) q phi,
      iteratedGradientTestFunctionLp_apply_ae (mu := mu) q 0 phi] with x hx hy
    exact hy.trans ((congrFun (iteratedGradientTestFunction_zero phi) x).trans hx.symm)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem iteratedGradientTestFunction_add (k : ℕ) (phi psi : 𝓓(Omega, ℝ)) :
    iteratedGradientTestFunction (phi + psi) k =
      iteratedGradientTestFunction phi k + iteratedGradientTestFunction psi k := by
  induction k with
  | zero =>
      funext x
      simp only [Pi.add_apply]
      rw [congrFun (iteratedGradientTestFunction_zero (phi + psi)) x,
        congrFun (iteratedGradientTestFunction_zero phi) x,
        congrFun (iteratedGradientTestFunction_zero psi) x]
      simpa using gradient_add ((phi.contDiff.differentiable (by simp)) x)
        ((psi.contDiff.differentiable (by simp)) x)
  | succ k ih =>
      rw [iteratedGradientTestFunction_succ, iteratedGradientTestFunction_succ,
        iteratedGradientTestFunction_succ, ih]
      funext x
      exact fderiv_add
        ((contDiff_iteratedGradientTestFunction phi k).differentiable (by simp) x)
        ((contDiff_iteratedGradientTestFunction psi k).differentiable (by simp) x)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem iteratedGradientTestFunction_smul (k : ℕ) (c : ℝ)
    (phi : 𝓓(Omega, ℝ)) :
    iteratedGradientTestFunction (c • phi) k =
      c • iteratedGradientTestFunction phi k := by
  induction k with
  | zero =>
      funext x
      simp only [Pi.smul_apply]
      rw [congrFun (iteratedGradientTestFunction_zero (c • phi)) x,
        congrFun (iteratedGradientTestFunction_zero phi) x]
      simpa using gradient_const_smul (f := (phi : E → ℝ)) (x := x) c
  | succ k ih =>
      rw [iteratedGradientTestFunction_succ, iteratedGradientTestFunction_succ, ih]
      funext x
      exact fderiv_const_smul
        ((contDiff_iteratedGradientTestFunction phi k).differentiable (by simp) x) c

@[simp]
theorem iteratedGradientTestFunctionLp_add (q : ENNReal) (k : ℕ)
    (phi psi : 𝓓(Omega, ℝ)) :
    iteratedGradientTestFunctionLp (mu := mu) q k (phi + psi) =
      iteratedGradientTestFunctionLp (mu := mu) q k phi +
        iteratedGradientTestFunctionLp (mu := mu) q k psi := by
  rw [iteratedGradientTestFunctionLp, iteratedGradientTestFunctionLp,
    iteratedGradientTestFunctionLp, ← MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun x => congrFun (iteratedGradientTestFunction_add k phi psi) x

@[simp]
theorem iteratedGradientTestFunctionLp_smul (q : ENNReal) (k : ℕ) (c : ℝ)
    (phi : 𝓓(Omega, ℝ)) :
    iteratedGradientTestFunctionLp (mu := mu) q k (c • phi) =
      c • iteratedGradientTestFunctionLp (mu := mu) q k phi := by
  rw [iteratedGradientTestFunctionLp, iteratedGradientTestFunctionLp,
    ← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact ae_of_all _ fun x => congrFun (iteratedGradientTestFunction_smul k c phi) x

end TestFunctionIteratedGradient

section WkpZero

variable [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- Consecutive iterated-gradient fields of a test function satisfy the weak derivative
identity. -/
theorem hasWeakFDerivOn_iteratedGradientTestFunctionLp (k : ℕ)
    (phi : 𝓓(Omega, ℝ)) :
    HasWeakFDerivOn mu Omega (iteratedGradientTestFunctionLp (mu := mu) p k phi)
      (iteratedGradientTestFunctionLp (mu := mu) p (k + 1) phi) := by
  have hsmooth := contDiff_iteratedGradientTestFunction phi k
  have hclassical : HasWeakFDerivOn mu Omega (iteratedGradientTestFunction phi k)
      (fderiv ℝ (iteratedGradientTestFunction phi k)) :=
    hasWeakFDerivOn_of_differentiableOn
      (((contDiff_infty_iff_fderiv.mp hsmooth).2.continuous.locallyIntegrable
        (μ := mu)).locallyIntegrableOn (Omega : Set E))
      fun x _ => (hsmooth.differentiable (by simp)) x
  refine (hclassical.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [iteratedGradientTestFunctionLp_apply_ae (mu := mu) p k phi]
      with x hx using hx.symm
  · filter_upwards [iteratedGradientTestFunctionLp_apply_ae (mu := mu) p (k + 1) phi]
      with x hx
    simpa only [iteratedGradientTestFunction_succ] using hx.symm

/-! ### Test functions inside arbitrary-order Sobolev spaces -/

private structure TestFunctionWkpPackage (phi : 𝓓(Omega, ℝ)) (k : ℕ) where
  element : Wkp mu Omega p (k + 1)
  value_eq : Wkp.value (k + 1) element = testFunctionLp p phi
  iteratedGradient_eq : Wkp.iteratedGradient k element =
    iteratedGradientTestFunctionLp (mu := mu) p k phi

private noncomputable def testFunctionWkpPackage (phi : 𝓓(Omega, ℝ)) :
    (k : ℕ) → TestFunctionWkpPackage (mu := mu) (p := p) phi k
  | 0 =>
      -- `Wkp mu Omega p 1` unfolds to `W1p mu Omega p` through the stage definitions.
      { element := W1p.ofTestFunctionₗ mu Omega p phi
        value_eq := by
          exact (Wkp.value_one (W1p.ofTestFunctionₗ mu Omega p phi)).trans
            (W1p.value_ofTestFunctionₗ (mu := mu) (p := p) phi)
        iteratedGradient_eq := by
          rw [Wkp.iteratedGradient_zero (W1p.ofTestFunctionₗ mu Omega p phi),
            W1p.gradient_ofTestFunctionₗ, iteratedGradientTestFunctionLp_zero] }
  | k + 1 =>
      let previous := testFunctionWkpPackage phi k
      let hweak : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient k previous.element)
          (iteratedGradientTestFunctionLp (mu := mu) p (k + 1) phi) := by
        rw [previous.iteratedGradient_eq]
        exact hasWeakFDerivOn_iteratedGradientTestFunctionLp k phi
      { element := Wkp.mk k previous.element
          (iteratedGradientTestFunctionLp (mu := mu) p (k + 1) phi) hweak
        value_eq := by
          rw [Wkp.value_mk]
          exact previous.value_eq
        iteratedGradient_eq := Wkp.iteratedGradient_mk k previous.element _ hweak }

private noncomputable def Wkp.ofTestFunction (k : ℕ) (phi : 𝓓(Omega, ℝ)) : Wkp mu Omega p k :=
  match k with
  | 0 => testFunctionLp p phi
  | k + 1 => (testFunctionWkpPackage (mu := mu) (p := p) phi k).element

private theorem Wkp.value_ofTestFunction (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp.value k (Wkp.ofTestFunction (mu := mu) (p := p) k phi) = testFunctionLp p phi := by
  cases k with
  | zero => simp [Wkp.ofTestFunction]
  | succ k => exact (testFunctionWkpPackage (mu := mu) (p := p) phi k).value_eq

/-- The linear embedding of test functions into $`W^{k,p}(\Omega)`. -/
noncomputable def Wkp.ofTestFunctionₗ (k : ℕ) : 𝓓(Omega, ℝ) →ₗ[ℝ] Wkp mu Omega p k where
  toFun := Wkp.ofTestFunction (mu := mu) (p := p) k
  map_add' phi psi := by
    apply Wkp.ext k
    simp only [← Wkp.valueL_apply, map_add]
    simp only [Wkp.valueL_apply, Wkp.value_ofTestFunction, testFunctionLp_add]
  map_smul' c phi := by
    apply Wkp.ext k
    simp only [RingHom.id_apply, ← Wkp.valueL_apply, map_smul]
    simp only [Wkp.valueL_apply, Wkp.value_ofTestFunction, testFunctionLp_smul]

private theorem Wkp.ofTestFunctionₗ_apply (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi = Wkp.ofTestFunction k phi :=
  rfl

/-- The value component of an embedded test function is its $`L^p` class. -/
@[simp]
theorem Wkp.value_ofTestFunctionₗ (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp.value k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi) = testFunctionLp p phi := by
  rw [Wkp.ofTestFunctionₗ_apply]
  exact Wkp.value_ofTestFunction k phi

/-- The value of an embedded test function agrees almost everywhere on $`\Omega` with the test
function itself. -/
theorem Wkp.value_ofTestFunctionₗ_ae (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp.value k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi) =ᵐ[mu.restrict Omega] phi := by
  rw [Wkp.value_ofTestFunctionₗ]
  exact testFunctionLp_apply_ae p phi

/-- On the whole space, the value of an embedded test function agrees $`\mu`-almost everywhere with
the test function itself. -/
theorem Wkp.value_ofTestFunctionₗ_top_ae (k : ℕ) (phi : 𝓓((⊤ : Opens E), ℝ)) :
    Wkp.value k (Wkp.ofTestFunctionₗ (mu := mu) (Omega := ⊤) (p := p) k phi) =ᵐ[mu] phi := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    Wkp.value_ofTestFunctionₗ_ae (mu := mu) (Omega := ⊤) (p := p) k phi

/-- The highest iterated-gradient component of an embedded test function is its classical
iterated gradient as an $`L^p` class. -/
theorem Wkp.iteratedGradient_ofTestFunctionₗ (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp.iteratedGradient k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) (k + 1) phi) =
      iteratedGradientTestFunctionLp (mu := mu) p k phi :=
  (testFunctionWkpPackage (mu := mu) (p := p) phi k).iteratedGradient_eq

/-- Forgetting the highest derivative of an embedded test function gives its embedding at the
preceding order. This is intentionally not a simp lemma: the dependent index prevents the rule
from matching during simplification, which {name (full := Batteries.Linter.simpNF)}`simpNF`
reports as a rule that will never apply. -/
theorem Wkp.lowerOrder_ofTestFunctionₗ (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp.lowerOrder k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) (k + 1) phi) =
      Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi := by
  apply Wkp.ext k
  rw [← Wkp.value_succ, Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]

/-- The extended norm of the value component of an embedded test function is its
{name (full := MeasureTheory.eLpNorm)}`eLpNorm` for the ambient measure. -/
theorem Wkp.enorm_value_ofTestFunctionₗ (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    ‖Wkp.value k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi)‖ₑ =
      eLpNorm (phi : E → ℝ) p mu := by
  rw [Wkp.value_ofTestFunctionₗ, enorm_testFunctionLp_eq_eLpNorm]

/-- The extended norm of the highest iterated-gradient component of an embedded test function is the
{name (full := MeasureTheory.eLpNorm)}`eLpNorm`, for the ambient measure, of its classical
derivative of the same order. -/
theorem Wkp.enorm_iteratedGradient_ofTestFunctionₗ (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    ‖Wkp.iteratedGradient k (Wkp.ofTestFunctionₗ (mu := mu) (p := p) (k + 1) phi)‖ₑ =
      eLpNorm (iteratedFDeriv ℝ (k + 1) (phi : E → ℝ)) p mu := by
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ (k + 1) (phi : E → ℝ)) mu :=
    (phi.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  -- The restriction is dropped on the pointwise norms, since `phi` vanishes outside `Omega`.
  rw [Wkp.iteratedGradient_ofTestFunctionₗ, Lp.eNorm_def, ← eLpNorm_norm _ hm,
    ← eLpNorm_restrict_eq_of_support_subset (s := Omega) hm.norm
      (by simpa using (support_iteratedFDeriv_subset _).trans phi.tsupport_subset)]
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hm.norm.restrict ?_
  filter_upwards [iteratedGradientTestFunctionLp_apply_ae (mu := mu) p k phi] with x hx
  rw [hx, iteratedGradientTestFunction_def, norm_iteratedGradientChain, norm_norm]

/-- The norm of an embedded test function in $`W^{k,p}(\Omega)` is at most the sum of the $`L^p`
norms, for the ambient measure, of its classical derivatives of orders $`0` through {lean}`k`. -/
theorem Wkp.norm_ofTestFunctionₗ_le_sum_lpNorm_iteratedFDeriv (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    ‖Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi‖ ≤
      ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (phi : E → ℝ)) p mu := by
  refine (Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k _
    (phi.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn ?_).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae p phi
  · -- The restriction is dropped, since `phi` vanishes outside `Omega`.
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_restrict_eq_of_support_subset
      (phi.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      ((support_iteratedFDeriv_subset i).trans phi.tsupport_subset)]

/-- The {lean}`i`-th derivative of a test function on $`\Omega`, for $`i \le k`, is bounded at every
point by its $`W^{k,\infty}(\Omega)` norm. -/
theorem Wkp.norm_iteratedFDeriv_le_norm_ofTestFunctionₗ_top {i k : ℕ} (hi : i ≤ k)
    (phi : 𝓓(Omega, ℝ)) (x : E) :
    ‖iteratedFDeriv ℝ i phi x‖ ≤ ‖Wkp.ofTestFunctionₗ (mu := mu) (p := ⊤) k phi‖ := by
  by_cases hx : x ∈ Omega
  · exact (Wkp.norm_iteratedFDeriv_le_seminorm_exponent_top_of_contDiffOn hi _
      (phi.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
      (Wkp.value_ofTestFunctionₗ_ae k phi) hx).trans (Wkp.seminorm_le_norm hi _)
  · rw [image_eq_zero_of_notMem_tsupport fun h =>
      hx (phi.tsupport_subset (tsupport_iteratedFDeriv_subset i h)), norm_zero]
    exact norm_nonneg _

/-- The test-function embedding into $`W^{k,p}(\Omega)` is injective. -/
theorem Wkp.ofTestFunctionₗ_injective (k : ℕ) :
    Function.Injective (Wkp.ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p) k) := by
  intro phi psi h
  apply testFunctionLp_injective (nu := mu) (U := Omega) p
  simpa only [Wkp.value_ofTestFunctionₗ] using congrArg (Wkp.value k) h

/-- At order one, the arbitrary-order test-function embedding is the existing embedding into
$`W^{1,p}(\Omega)`. -/
@[simp]
theorem Wkp.ofTestFunctionₗ_one :
    Wkp.ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p) 1 =
      W1p.ofTestFunctionₗ mu Omega p := by
  -- The order-one codomain reduces to `W1p`, as in the package base case above.
  apply LinearMap.ext
  intro phi
  apply W1p.ext_value
  have hvalue : W1p.value (Wkp.ofTestFunctionₗ (mu := mu) (p := p) 1 phi) =
      testFunctionLp p phi := by
    simpa only [Wkp.value_one] using
      Wkp.value_ofTestFunctionₗ (mu := mu) (p := p) 1 phi
  exact hvalue.trans (W1p.value_ofTestFunctionₗ (mu := mu) (p := p) phi).symm

/-! ### The spaces $`W^{k,p}_0(\Omega)` -/

/-- The closed subspace $`W^{k,p}_0(\Omega)` of $`W^{k,p}(\Omega)`: the closure of the test
functions $`C_c^{\infty}(\Omega)` in the iterated graph norm. -/
noncomputable def wkp0Submodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ENNReal) [Fact (1 ≤ p)] (k : ℕ) : ClosedSubmodule ℝ (Wkp mu Omega p k) :=
  (LinearMap.range (Wkp.ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p) k)).closure

/-- $`W^{k,p}_0(\Omega)` is the closure of the set of test-function jets. -/
theorem coe_wkp0Submodule (k : ℕ) :
    (wkp0Submodule mu Omega p k : Set (Wkp mu Omega p k)) =
      closure (Set.range (Wkp.ofTestFunctionₗ (mu := mu) (p := p) k)) := by
  rw [wkp0Submodule, Submodule.coe_closure, LinearMap.coe_range]

/-- A test function, viewed in $`W^{k,p}(\Omega)`, lies in $`W^{k,p}_0(\Omega)`. -/
theorem Wkp.ofTestFunctionₗ_mem_wkp0Submodule (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi ∈ wkp0Submodule mu Omega p k :=
  Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨phi, rfl⟩)

/-- A closed set containing every test-function jet contains all of $`W^{k,p}_0(\Omega)`. -/
theorem wkp0Submodule_subset_of_isClosed (k : ℕ) {s : Set (Wkp mu Omega p k)}
    (hs : IsClosed s) (h : ∀ phi, Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi ∈ s) :
    (wkp0Submodule mu Omega p k : Set (Wkp mu Omega p k)) ⊆ s := by
  rw [coe_wkp0Submodule]
  exact closure_minimal (by rintro _ ⟨phi, rfl⟩; exact h phi) hs

/-- At order one, the arbitrary-order zero-boundary subspace is the existing
{name}`TauCeti.w1p0Submodule`. -/
@[simp]
theorem wkp0Submodule_one : wkp0Submodule mu Omega p 1 = w1p0Submodule mu Omega p := by
  -- Both closed submodules have the definitionally equal order-one ambient space noted above.
  apply SetLike.coe_injective
  rw [coe_wkp0Submodule, Wkp.ofTestFunctionₗ_one]
  exact (coe_w1p0Submodule (mu := mu) (Omega := Omega) (p := p)).symm

/-- If the value of $`u \in W^{k+1,p}(\Omega)` agrees almost everywhere on $`\Omega` with that of an
element of $`W^{1,p}_0(\Omega)`, then the first-order part of {lean}`u` lies in
$`W^{1,p}_0(\Omega)`. -/
theorem Wkp.firstOrder_mem_w1p0Submodule_of_value_ae_eq {k : ℕ} {u : Wkp mu Omega p (k + 1)}
    {v : W1p mu Omega p} (hv : v ∈ w1p0Submodule mu Omega p)
    (h : W1p.value v =ᵐ[mu.restrict Omega] Wkp.value (k + 1) u) :
    Wkp.firstOrder k u ∈ w1p0Submodule mu Omega p := by
  have hu : Wkp.firstOrder k u = v := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [Wkp.value_firstOrder]
    exact h.symm
  exact hu ▸ hv

/-- On a set of finite measure, lowering the exponent of $`u \in W^{k+1,q}(\Omega)` to $`p \le q`
keeps the first-order part of {lean}`u` in the zero-boundary space: if it lies in
$`W^{1,q}_0(\Omega)`, then that of the image lies in $`W^{1,p}_0(\Omega)`. -/
theorem Wkp.firstOrder_ofExponentLEL_mem_w1p0Submodule {q : ENNReal} [Fact (1 ≤ q)]
    [IsFiniteMeasure (mu.restrict (Omega : Set E))] (hpq : p ≤ q) {k : ℕ}
    {u : Wkp mu Omega q (k + 1)} (hu : Wkp.firstOrder k u ∈ w1p0Submodule mu Omega q) :
    Wkp.firstOrder k (Wkp.ofExponentLEL hpq (k + 1) u) ∈ w1p0Submodule mu Omega p :=
  Wkp.firstOrder_mem_w1p0Submodule_of_value_ae_eq (W1p.ofExponentLE_mem_w1p0Submodule hpq hu) (by
    rw [W1p.coeFn_value_ofExponentLE, Wkp.value_firstOrder]
    exact (Wkp.value_ofExponentLEL_ae hpq (k + 1) u).symm)

/-- The Sobolev space $`W^{k,p}_0(\Omega)`, the closure of $`C_c^{\infty}(\Omega)` in
$`W^{k,p}(\Omega)`. -/
noncomputable abbrev Wkp0 (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ENNReal) [Fact (1 ≤ p)] (k : ℕ) := (wkp0Submodule mu Omega p k).toSubmodule

/-- The linear inclusion of test functions into the zero-boundary Sobolev space. -/
def Wkp0.ofTestFunctionₗ (k : ℕ) : 𝓓(Omega, ℝ) →ₗ[ℝ] Wkp0 mu Omega p k :=
  (Wkp.ofTestFunctionₗ (mu := mu) (p := p) k).codRestrict
    (wkp0Submodule mu Omega p k).toSubmodule (Wkp.ofTestFunctionₗ_mem_wkp0Submodule k)

/-- Forgetting the zero-boundary condition recovers the usual test-function embedding. -/
@[simp]
theorem Wkp0.coe_ofTestFunctionₗ (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    (Wkp0.ofTestFunctionₗ (mu := mu) (p := p) k phi : Wkp mu Omega p k) =
      Wkp.ofTestFunctionₗ (mu := mu) (p := p) k phi :=
  (rfl)

/-- Test functions are dense in the zero-boundary Sobolev space at every order. -/
theorem Wkp0.denseRange_ofTestFunctionₗ (k : ℕ) :
    DenseRange (Wkp0.ofTestFunctionₗ (mu := mu) (Omega := Omega) (p := p) k) := by
  intro u
  rw [closure_subtype, ← Set.range_comp]
  have hu : (u : Wkp mu Omega p k) ∈
      (wkp0Submodule mu Omega p k : Set (Wkp mu Omega p k)) := u.property
  rw [coe_wkp0Submodule] at hu
  simpa only [Function.comp_def, Wkp0.coe_ofTestFunctionₗ] using hu

/-- Forgetting the highest derivative preserves the zero-boundary condition. -/
theorem Wkp.lowerOrder_mem_wkp0Submodule (k : ℕ) {u : Wkp mu Omega p (k + 1)}
    (hu : u ∈ wkp0Submodule mu Omega p (k + 1)) :
    Wkp.lowerOrder k u ∈ wkp0Submodule mu Omega p k := by
  rw [← Wkp.lowerOrderL_apply]
  refine wkp0Submodule_subset_of_isClosed (k + 1)
    ((wkp0Submodule mu Omega p k).isClosed.preimage (Wkp.lowerOrderL k).continuous)
    (fun phi => ?_) hu
  rw [Set.mem_preimage, Wkp.lowerOrderL_apply k, Wkp.lowerOrder_ofTestFunctionₗ k]
  exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k phi

/-- The continuous lower-order projection on zero-boundary Sobolev spaces. -/
def Wkp0.lowerOrderL (k : ℕ) : Wkp0 mu Omega p (k + 1) →L[ℝ] Wkp0 mu Omega p k :=
  ((Wkp.lowerOrderL k).comp (wkp0Submodule mu Omega p (k + 1)).toSubmodule.subtypeL).codRestrict
    (wkp0Submodule mu Omega p k).toSubmodule
    (fun u => by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Wkp.lowerOrderL_apply k]
      exact Wkp.lowerOrder_mem_wkp0Submodule k u.property)

/-- The zero-boundary lower-order projection is the usual Sobolev projection. -/
-- The dependent successor index prevents this rule from matching in `simp`.
theorem Wkp0.coe_lowerOrderL (k : ℕ) (u : Wkp0 mu Omega p (k + 1)) :
    (Wkp0.lowerOrderL k u : Wkp mu Omega p k) =
      Wkp.lowerOrder k (u : Wkp mu Omega p (k + 1)) :=
  Wkp.lowerOrderL_apply k (u : Wkp mu Omega p (k + 1))

/-- Forgetting the highest derivative of a zero-boundary test function gives its embedding
at the preceding order. -/
-- The dependent successor index prevents this rule from matching in `simp`.
theorem Wkp0.lowerOrderL_ofTestFunctionₗ (k : ℕ) (phi : 𝓓(Omega, ℝ)) :
    Wkp0.lowerOrderL k (Wkp0.ofTestFunctionₗ (mu := mu) (p := p) (k + 1) phi) =
      Wkp0.ofTestFunctionₗ (mu := mu) (p := p) k phi := by
  apply Subtype.ext
  rw [Wkp0.coe_lowerOrderL, Wkp0.coe_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ,
    Wkp.lowerOrder_ofTestFunctionₗ]

/-- $`W^{k,p}_0(\Omega)` is complete in the iterated graph norm. -/
instance (k : ℕ) : CompleteSpace (Wkp0 mu Omega p k) :=
  (wkp0Submodule mu Omega p k).isClosed.completeSpace_coe

end WkpZero

end TauCeti
