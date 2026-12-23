/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior derivative of test forms

For an open set $`\Omega` of a real normed space $`E`, a _test $`k`-form_ on $`\Omega` with
coefficients in $`F` is a test function $`\omega \in \mathcal{D}(\Omega, \cdot)` with values in the
continuous alternating $`k`-linear maps from $`E` to $`F`: a smooth compactly supported $`k`-form
whose support lies in $`\Omega`. This file packages Mathlib's exterior derivative {name}`extDeriv`
of differential forms on normed spaces as a continuous linear map between test forms, in the style
of Mathlib's {name}`TestFunction.fderivCLM`.

Test forms are the Euclidean chart model of the test forms acted on by currents: a $`k`-current on
$`\Omega` is a continuous linear functional $`T` on test $`k`-forms, and its boundary is the
transpose $`\partial T = T \circ d` of this exterior derivative. The identity $`d \circ d = 0` gives
$`\partial \circ \partial = 0`.

For a constant form $`\alpha`, a vector $`y` and a scalar test function $`g`, Cartan's formula reads
$`d(g \cdot \iota_y \alpha) + \iota_y d(g \cdot \alpha) = \partial_y g \cdot \alpha`, where
$`\iota_y \alpha` is the interior product. In degree $`k + 1 \ge \dim E` the second term vanishes,
so $`g \cdot \iota_y \alpha` has exterior derivative $`\partial_y g \cdot \alpha`. Consequently, if
a continuous linear functional $`T` on test $`(k + 1)`-forms, $`k + 1 \ge \dim E`, annihilates every
exact test form, then the scalar distribution $`g \mapsto T (g \cdot \alpha)` has vanishing
distributional derivatives in every direction. This is the step that reduces the constancy theorem
for top-degree currents without boundary to the constancy of scalar distributions whose derivatives
all vanish.

## Main declarations

* {forward}`TestFunction.extDerivCLM`: the exterior derivative as a continuous $`\mathbb{R}`-linear
  map from $`\mathcal{D}(\Omega, \Lambda^k)` to $`\mathcal{D}(\Omega, \Lambda^{k+1})`.
* {forward}`TestFunction.extDerivCLM_apply`: pointwise, it is Mathlib's {name}`extDeriv`.
* {forward}`TestFunction.extDerivCLM_extDerivCLM`: $`d(d(\omega)) = 0`.
* {forward}`TestFunction.extDerivCLM_monoCLM`: the exterior derivative commutes with extending a
  test form from $`\Omega'` to a larger open set $`\Omega`.
* {forward}`ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM`: restricting a current to an open
  subset commutes with the boundary.
* {forward}`TestFunction.extDerivCLM_postcompCLM_toSpanSingleton_curryLeft_add`: Cartan's formula
  $`d(g \cdot \iota_y \alpha) + \iota_y d(g \cdot \alpha) = \partial_y g \cdot \alpha` for a
  constant form $`\alpha`.
* {forward}`TestFunction.extDerivCLM_postcompCLM_toSpanSingleton_curryLeft`: the top-degree formula
  $`d(g \cdot \iota_y \alpha) = \partial_y g \cdot \alpha`.
* {forward}`TestFunction.extDerivCLM_postcompCLM_curryLeft_eq_divergence`: the identity
  $`d(\iota_{\varphi}(\alpha)) = \operatorname{div}(\varphi) \cdot \alpha` for a test vector field
  $`\varphi` and a constant top-degree form $`\alpha`.
* {forward}`TestFunction.map_postcompCLM_toSpanSingleton_lineDerivOp_eq_zero`: a functional on
  top-degree test forms annihilating exact forms induces scalar distributions with vanishing
  derivatives.

## References

* H. Federer, _Geometric Measure Theory_, §4.1.7.
* L. Simon, _Introduction to Geometric Measure Theory_, Chapter 6, §1.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousAlternatingMap LineDeriv
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' : Opens E} {k : ℕ}

/-- The *exterior derivative* of test {lean}`k`-forms on {lean}`Ω` with coefficients in {lean}`F`,
as a continuous linear map into the test $`(k + 1)`-forms. It is the alternatization
{name}`ContinuousAlternatingMap.alternatizeUncurryFinCLM` of the Fréchet derivative
{name}`TestFunction.fderivCLM`, so pointwise it is Mathlib's {name}`extDeriv`. -/
noncomputable def extDerivCLM :
    𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) :=
  postcompCLM (alternatizeUncurryFinCLM ℝ E F) ∘L fderivCLM ℝ ⊤ ⊤

/-- The exterior derivative of a test form is pointwise its exterior derivative as a
differential form. -/
@[simp]
theorem extDerivCLM_apply (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) (x : E) :
    extDerivCLM ω x = extDeriv (ω : E → E [⋀^Fin k]→L[ℝ] F) x := by
  simp [extDerivCLM, extDeriv]

/-- The exterior derivative of a test form, as a function, is its exterior derivative as a
differential form. -/
theorem coe_extDerivCLM (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    (extDerivCLM ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) = extDeriv (ω : E → E [⋀^Fin k]→L[ℝ] F) :=
  funext (extDerivCLM_apply ω)

/-- *$`d \circ d = 0`* on test forms. -/
@[simp]
theorem extDerivCLM_extDerivCLM (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    extDerivCLM (extDerivCLM ω) = 0 := by
  ext x : 1
  rw [extDerivCLM_apply, coe_extDerivCLM, extDeriv_extDeriv ω.contDiff (by simp)]
  simp

/-- *$`d \circ d = 0`* on test forms, as an identity of continuous linear maps. -/
@[simp]
theorem extDerivCLM_comp_extDerivCLM :
    (extDerivCLM ∘L extDerivCLM :
      𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓(Ω, E [⋀^Fin (k + 2)]→L[ℝ] F)) = 0 := by
  ext ω : 1
  exact extDerivCLM_extDerivCLM ω

/-- The exterior derivative does not enlarge the support of a test form. -/
theorem tsupport_extDerivCLM_subset (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    tsupport (extDerivCLM ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) ⊆ tsupport ω := by
  rw [coe_extDerivCLM]
  exact TauCeti.tsupport_extDeriv_subset

/-- The exterior derivative of a test form extended from {lean}`Ω'` to a larger open set {lean}`Ω`
is the extension of its exterior derivative. If $`\Omega' \not\subseteq \Omega` both sides are $`0`,
since {name}`monoCLM` is then the zero map. -/
@[simp]
theorem extDerivCLM_monoCLM (ω : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] F)) :
    extDerivCLM (monoCLM ℝ ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) =
      (monoCLM ℝ (extDerivCLM ω) : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F)) := by
  by_cases h : Ω' ≤ Ω
  · ext x : 1
    simp [monoCLM_apply, h]
  · have H : ¬ ((⊤ : ℕ∞) ≤ ⊤ ∧ Ω' ≤ Ω) := fun hh ↦ h hh.2
    simp [monoCLM_eq_zero H]

/-- In degree zero, the exterior derivative of the $`0`-form with values {lean}`f` is the $`1`-form
$`Df`. -/
theorem extDerivCLM_postcompCLM_constOfIsEmptyLIE (f : 𝓓(Ω, F)) :
    extDerivCLM (postcompCLM (constOfIsEmptyLIE ℝ E F (Fin 0) : F →L[ℝ] E [⋀^Fin 0]→L[ℝ] F) f) =
      postcompCLM
        (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1) :
          (E →L[ℝ] F) →L[ℝ] E [⋀^Fin 1]→L[ℝ] F)
        (fderivCLM ℝ ⊤ ⊤ f) := by
  ext x : 1
  simp only [extDerivCLM_apply, postcompCLM_apply, fderivCLM_apply]
  exact extDeriv_constOfIsEmpty (f : E → F) x

/-- *Cartan's formula for a constant form times a scalar test.* For a constant $`(k + 1)`-form
{lean}`α`, a vector {lean}`y` and a scalar test function {lean}`g`,
$`d(g \cdot \iota_y \alpha) + \iota_y d(g \cdot \alpha) = \partial_y g \cdot \alpha`. Here the
interior product $`\iota_y \alpha` is {lean}`α.curryLeft y`, and the left side is the Lie
derivative of $`g \cdot \alpha` along the constant vector field {lean}`y`. -/
theorem extDerivCLM_postcompCLM_toSpanSingleton_curryLeft_add (α : E [⋀^Fin (k + 1)]→L[ℝ] F)
    (y : E) (g : 𝓓(Ω, ℝ)) :
    extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (α.curryLeft y)) g) +
        postcompCLM (curryLeftFlipL y)
          (extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) g)) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (∂_{y} g) := by
  ext x : 1
  have hg : DifferentiableAt ℝ (g : E → ℝ) x := g.contDiff.differentiable (by simp) x
  -- The derivative of `g • β` at `x`, for a constant form `β`, is `w ↦ Dg(x) w • β`.
  have hd {m : ℕ} (β : E [⋀^Fin m]→L[ℝ] F) :
      fderiv ℝ (ContinuousLinearMap.toSpanSingleton ℝ β ∘ (g : E → ℝ)) x =
        (fderiv ℝ (g : E → ℝ) x).smulRight β := by
    have hfun : ContinuousLinearMap.toSpanSingleton ℝ β ∘ (g : E → ℝ) = fun z ↦ g z • β :=
      funext fun z ↦ ContinuousLinearMap.toSpanSingleton_apply ℝ β (g z)
    rw [hfun]
    exact (hg.hasFDerivAt.smul_const β).fderiv
  have hcomp : curryLeftFlipL y ∘L (fderiv ℝ (g : E → ℝ) x).smulRight α =
      (fderiv ℝ (g : E → ℝ) x).smulRight (α.curryLeft y) := by
    ext w : 1
    simp
  have hcartan := alternatizeUncurryFin_curryLeft_comp_add_curryLeft
    ((fderiv ℝ (g : E → ℝ) x).smulRight α) y
  rw [hcomp] at hcartan
  simp only [_root_.add_apply, postcompCLM_apply, Function.comp_apply, curryLeftFlipL_apply_apply,
    extDerivCLM_apply, extDeriv]
  rw [hd, hd, hcartan]
  simp [lineDerivOp_eq_lineDerivCLM ℝ, hg.lineDeriv_eq_fderiv]

/-- *The exterior derivative in top degree.* If $`\dim E \le k + 1`, then for a constant
$`(k + 1)`-form {lean}`α`, a vector {lean}`y` and a scalar test function {lean}`g`, the test
{lean}`k`-form $`g \cdot \iota_y \alpha` has exterior derivative $`\partial_y g \cdot \alpha`.
Here the interior product $`\iota_y \alpha` is {lean}`α.curryLeft y`. -/
theorem extDerivCLM_postcompCLM_toSpanSingleton_curryLeft [FiniteDimensional ℝ E]
    (hk : Module.finrank ℝ E ≤ k + 1) (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (y : E) (g : 𝓓(Ω, ℝ)) :
    extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (α.curryLeft y)) g) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (∂_{y} g) := by
  rw [← extDerivCLM_postcompCLM_toSpanSingleton_curryLeft_add, left_eq_add]
  -- The `(k + 2)`-form `d (g • α)` vanishes on a space of dimension at most `k + 1`.
  ext x : 1
  have h0 : extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) g) x = 0 :=
    eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hk)
  simp [h0]

/-- Exterior differentiation after contraction by a test vector field of a constant top-degree
form gives the divergence of that field times the top form. -/
theorem extDerivCLM_postcompCLM_curryLeft_eq_divergence [FiniteDimensional ℝ E]
    (hk : Module.finrank ℝ E ≤ k + 1)
    (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (φ : 𝓓(Ω, E)) :
    extDerivCLM (postcompCLM α.curryLeft φ) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (divergenceCLM φ) := by
  classical
  let b := Module.finBasis ℝ E
  let g (i : Fin (Module.finrank ℝ E)) : 𝓓(Ω, ℝ) := postcompCLM (b.coord i).toContinuousLinearMap φ
  have hφ : φ = ∑ i, postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (g i) := by
    exact (sum_postcompCLM_toSpanSingleton_coord b φ).symm
  have hι (i : Fin (Module.finrank ℝ E)) :
      postcompCLM α.curryLeft
          (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (g i)) =
        postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (α.curryLeft (b i))) (g i) := by
    ext x
    simp
  rw [hφ]
  simp only [_root_.map_sum, hι, extDerivCLM_postcompCLM_toSpanSingleton_curryLeft hk,
    divergenceCLM_postcompCLM_toSpanSingleton]

/-- A continuous linear functional {lean}`T` on test $`(k + 1)`-forms, $`\dim E \le k + 1`, that
annihilates every exact test form (that is, a top-degree current with zero boundary
$`T \circ d = 0`) annihilates $`\partial_y g \cdot \alpha` for every constant $`(k + 1)`-form
{lean}`α`, vector {lean}`y` and scalar test function {lean}`g`. Thus the scalar distribution
$`g \mapsto T (g \cdot \alpha)` has vanishing distributional derivatives. -/
theorem map_postcompCLM_toSpanSingleton_lineDerivOp_eq_zero [FiniteDimensional ℝ E]
    {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G} (hT : T ∘L extDerivCLM = 0)
    (hk : Module.finrank ℝ E ≤ k + 1) (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (y : E) (g : 𝓓(Ω, ℝ)) :
    T (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (∂_{y} g)) = 0 := by
  rw [← extDerivCLM_postcompCLM_toSpanSingleton_curryLeft hk, ← ContinuousLinearMap.comp_apply,
    hT, zero_apply]

end TestFunction

namespace ContinuousLinearMap

open TestFunction TopologicalSpace
open scoped Distributions

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {Ω Ω' : Opens E} {k : ℕ}

/-- *Restriction commutes with the boundary*: for a current {lean}`T` on {lean}`Ω` and an open
subset $`\Omega' \subseteq \Omega`, the boundary of the restriction
{lean}`T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] _)` of {lean}`T` to {lean}`Ω'` is the
restriction of the boundary $`\partial T = T \circ d`. -/
theorem comp_monoCLM_comp_extDerivCLM
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G) :
    (T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] _)) ∘L extDerivCLM =
      (T ∘L extDerivCLM) ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _) := by
  ext ω
  simp [extDerivCLM_monoCLM]

end ContinuousLinearMap
