/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensions of operators to subspaces and quotients of Lebesgue spaces

Let $`1 \le p \le r \le q < \infty` and let $`T : L^p(\mu) \to L^q(\rho)` be a bounded operator
between scalar Lebesgue spaces. Then $`T` has a tensor extension to the Banach space $`L^r(\nu)`,
for every measure $`\nu`, and the extension has norm at most $`\|T\|`, with equality when
$`L^r(\nu)` is nonzero:

* {forward}`ContinuousLinearMap.hasTensorExtension_Lp`: $`T` extends to
  $`L^p(\mu; L^r(\nu)) \to L^q(\rho; L^r(\nu))`;
* {forward}`ContinuousLinearMap.norm_tensorExtension_Lp_le`,
  {forward}`ContinuousLinearMap.norm_tensorExtension_Lp`: the extension has norm at most $`\|T\|`,
  with equality when $`L^r(\nu)` is nonzero.

The case $`p = r = q` says that every bounded operator $`L^p(\mu) \to L^p(\rho)` extends to
$`L^p(\nu)`-valued functions. The measures $`\mu`, $`\rho` and $`\nu` are arbitrary.

Extensions pass to quotients by closed subspaces
({name}`ContinuousLinearMap.HasTensorExtension.quotient`) and to Banach spaces with an antilipschitz
operator into the fibre ({name}`ContinuousLinearMap.HasTensorExtension.of_antilipschitz`). Hence
$`T` extends to every Banach space $`X` isomorphic to a closed subspace of a quotient of some
$`L^r(\nu)`:

* {forward}`ContinuousLinearMap.hasTensorExtension_of_antilipschitz_quotient_Lp`: the extension
  exists when some $`J : X \to L^r(\nu) / N` is $`L`-antilipschitz;
* {forward}`ContinuousLinearMap.norm_tensorExtension_le_of_antilipschitz_quotient_Lp`: it has norm
  at most $`L \|J\| \|T\|`, which is $`\|J\| \|J^{-1}\| \|T\|` for an isomorphism $`J` onto a closed
  subspace.

## Implementation notes

The extension is the composite

$`L^p(\mu; L^r(\nu)) \to L^r(\nu; L^p(\mu)) \to L^r(\nu; L^q(\rho)) \to L^q(\rho; L^r(\nu))`

of Minkowski's contraction {name}`TauCeti.minkowskiContraction` (interchanging the variables, valid
as $`p \le r`), of $`T` applied to the values, and of Minkowski's contraction again (valid as
$`r \le q`). Both contractions have norm at most one and exchange the factors of scalar elementary
tensors ({name}`TauCeti.minkowskiContraction_toSpanSingleton_compLp`), so the composite has norm at
most $`\|T\|` and satisfies the tensor identity. No σ-finiteness is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Section 2.1 (extension of operators to subspaces and quotients of Lebesgue
  spaces).
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {S R W : Type*} [MeasurableSpace S] [MeasurableSpace R] [MeasurableSpace W]
  {μ : Measure S} {ρ : Measure R} {ν : Measure W}
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- The extension of $`T : L^p(\mu) \to L^q(\rho)` to $`L^r(\nu)`-valued functions, for
$`p \le r \le q < \infty`: interchange the variables, apply {lean}`T` to the values and interchange
the variables back. -/
private def lpExtension (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) :
    Lp (Lp 𝕜 r ν) p μ →L[𝕜] Lp (Lp 𝕜 r ν) q ρ :=
  minkowskiContraction 𝕜 𝕜 ν ρ r q ∘L T.compLpL r ν ∘L minkowskiContraction 𝕜 𝕜 μ ν p r

/-- The composite of the two interchanges and {lean}`T` satisfies the tensor identity. -/
private theorem lpExtension_toSpanSingleton_compLp (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) (φ : Lp 𝕜 p μ) (x : Lp 𝕜 r ν) :
    lpExtension T ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) := by
  have hr : r ≠ ∞ := ne_top_of_le_ne_top hq hrq
  simp [lpExtension, minkowskiContraction_toSpanSingleton_compLp hpr hr,
    minkowskiContraction_toSpanSingleton_compLp hrq hq, comp_toSpanSingleton]

/-- The composite of the two interchanges and {lean}`T` has norm at most $`\|T\|`. -/
private theorem norm_lpExtension_le (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : ‖lpExtension (ν := ν) (r := r) T‖ ≤ ‖T‖ := by
  have hr : r ≠ ∞ := ne_top_of_le_ne_top hq hrq
  calc ‖lpExtension (ν := ν) (r := r) T‖
      ≤ ‖minkowskiContraction 𝕜 𝕜 ν ρ r q‖ * (‖T.compLpL r ν‖ *
          ‖minkowskiContraction 𝕜 𝕜 μ ν p r‖) :=
        (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
    _ ≤ 1 * (‖T‖ * 1) := by
        gcongr
        · exact norm_minkowskiContraction_le hrq hq
        · exact norm_compLpL_le T
        · exact norm_minkowskiContraction_le hpr hr
    _ = ‖T‖ := by ring

variable (ν) in
/-- *Extension to $`L^r`-valued functions.* For $`1 \le p \le r \le q < \infty` and arbitrary
measures {lean}`μ`, {lean}`ρ` and {lean}`ν`, every bounded operator $`T : L^p(\mu) \to L^q(\rho)`
has a tensor extension to $`L^r(\nu)`: a bounded operator
$`L^p(\mu; L^r(\nu)) \to L^q(\rho; L^r(\nu))` sending the class of $`s \mapsto \varphi(s) x` to the
class of $`t \mapsto (T \varphi)(t) x`. In particular every bounded operator
$`L^p(\mu) \to L^p(\rho)` extends to $`L^p(\nu)`. -/
theorem hasTensorExtension_Lp (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : T.HasTensorExtension (Lp 𝕜 r ν) :=
  .intro (lpExtension T) (lpExtension_toSpanSingleton_compLp hpr hrq hq T)

/-- For $`1 \le p \le r \le q < \infty`, the extension of a bounded operator
$`T : L^p(\mu) \to L^q(\rho)` to $`L^r(\nu)`-valued functions has norm at most $`\|T\|`. -/
theorem norm_tensorExtension_Lp_le (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : ‖T.tensorExtension (Lp 𝕜 r ν)‖ ≤ ‖T‖ := by
  rw [← eq_tensorExtension_of_forall (ne_top_of_le_ne_top hq (hpr.trans hrq))
    (lpExtension_toSpanSingleton_compLp hpr hrq hq T)]
  exact norm_lpExtension_le hpr hrq hq T

/-- *The extension to $`L^r`-valued functions is isometric.* For $`1 \le p \le r \le q < \infty` and
a nonzero $`L^r(\nu)`, the extension of a bounded operator $`T : L^p(\mu) \to L^q(\rho)` to
$`L^r(\nu)`-valued functions has norm $`\|T\|`. -/
theorem norm_tensorExtension_Lp [Nontrivial (Lp 𝕜 r ν)] (hpr : p ≤ r) (hrq : r ≤ q)
    (hq : q ≠ ∞) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : ‖T.tensorExtension (Lp 𝕜 r ν)‖ = ‖T‖ :=
  le_antisymm (norm_tensorExtension_Lp_le hpr hrq hq T)
    (hasTensorExtension_Lp ν hpr hrq hq T).norm_le_norm_tensorExtension

section Subquotient

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {N : Submodule 𝕜 (Lp 𝕜 r ν)}
  [IsClosed (N : Set (Lp 𝕜 r ν))] {J : X →L[𝕜] Lp 𝕜 r ν ⧸ N} {L : ℝ≥0}

/-- *Extension to subspaces of quotients of $`L^r`.* For $`1 \le p \le r \le q < \infty`, every
bounded operator $`T : L^p(\mu) \to L^q(\rho)` has a tensor extension to every Banach space
{lean}`X` admitting an antilipschitz bounded operator {lean}`J` into the quotient of some
$`L^r(\nu)` by a closed subspace {lean}`N`, that is, to every Banach space isomorphic to a closed
subspace of such a quotient. -/
theorem hasTensorExtension_of_antilipschitz_quotient_Lp [CompleteSpace X]
    (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≠ ∞) (hJ : AntilipschitzWith L J)
    (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) : T.HasTensorExtension X :=
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq (hpr.trans hrq)
  ((hasTensorExtension_Lp ν hpr hrq hq T).quotient N hp).of_antilipschitz hp hJ

/-- For $`1 \le p \le r \le q < \infty`, if $`J : X \to L^r(\nu) / N` is {lean}`L`-antilipschitz,
the extension of a bounded operator $`T : L^p(\mu) \to L^q(\rho)` to {lean}`X` has norm at most
$`L \|J\| \|T\|`. For an isomorphism {lean}`J` onto a closed subspace this is the bound
$`\|J\| \|J^{-1}\| \|T\|`, and for a nonzero Banach space {lean}`X` the extension has norm at least
$`\|T\|` ({name}`ContinuousLinearMap.HasTensorExtension.norm_le_norm_tensorExtension`). -/
theorem norm_tensorExtension_le_of_antilipschitz_quotient_Lp (hpr : p ≤ r)
    (hrq : r ≤ q) (hq : q ≠ ∞) (hJ : AntilipschitzWith L J) (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ρ) :
    ‖T.tensorExtension X‖ ≤ L * ‖J‖ * ‖T‖ := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq (hpr.trans hrq)
  have h := (hasTensorExtension_Lp ν hpr hrq hq T).quotient N hp
  calc ‖T.tensorExtension X‖ ≤ L * ‖J‖ * ‖T.tensorExtension (Lp 𝕜 r ν ⧸ N)‖ :=
        h.norm_tensorExtension_le_of_antilipschitz hp hJ
    _ ≤ L * ‖J‖ * ‖T‖ := by
        gcongr
        exact ((hasTensorExtension_Lp ν hpr hrq hq T).norm_tensorExtension_quotient_le N hp).trans
          (norm_tensorExtension_Lp_le hpr hrq hq T)

end Subquotient

end ContinuousLinearMap
