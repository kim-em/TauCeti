/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.OrbitIntegral
public import TauCeti.MeasureTheory.Group.Convolution.UCB
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant means and convolution of $`L^\infty` with $`L^1`

Let $`\mu` be a regular left Haar measure on a locally compact group $`G`. Convolution with a kernel
$`h \in L^1(G, \mu)` smooths $`\varphi \in L^\infty(G, \mu)` into the function

```
(h ⋆ φ) x = ∫ y, h y * φ (y⁻¹ * x) ∂μ
```

in {name}`TauCeti.UCB` $`G` ({name}`MeasureTheory.Lp.convolutionUCB`). This file records how a
left-invariant mean $`m` on {name}`TauCeti.UCB` $`G` interacts with this smoothing.

* On the class of a function $`\psi` already in {name}`TauCeti.UCB` $`G`, the convolution
  $`h \star \psi` is the orbit integral $`\int h(y) \cdot L_y \psi \, d\mu(y)`, so invariance of
  $`m` gives $`m(h \star \psi) = \left(\int h \, d\mu\right) m(\psi)`.
* Left translating the kernel left translates the convolution,
  $`(L_g h) \star \varphi = L_g (h \star \varphi)`, so
  $`m((L_g h) \star \varphi) = m(h \star \varphi)`.
* Convolution is associative across $`L^1` and $`L^\infty`: for kernels $`h, k \in L^1(G, \mu)`,
  smoothing $`\varphi` by the $`L^1` convolution $`h \star k`
  ({name}`MeasureTheory.Lp.convolutionL`) is smoothing $`\varphi` by $`k` and then the class of
  $`k \star \varphi` in $`L^\infty` by $`h` ({name}`MeasureTheory.Lp.convolutionUCB_convolutionL`).
  Hence $`m((h \star k) \star \varphi) = \left(\int h \, d\mu\right) m(k \star \varphi)`.

Together with $`h \star (L_g \varphi) = (R_{g^{-1}} h) \star \varphi`
({name}`MeasureTheory.Lp.convolutionUCB_apply_leftTranslation`), whose kernel $`R_{g^{-1}} h` is
again nonnegative of integral one when $`h` is, these identities are the tools for comparing $`m`
with the functional $`\varphi \mapsto m(h \star \varphi)` on $`L^\infty(G, \mu)`. That functional is
a positive normalized functional on $`L^\infty` for every nonnegative kernel of integral one; it is
left invariant once its value is known not to depend on the choice of such a kernel.

## Main results

* {forward}`MeasureTheory.Lp.convolutionUCB_toLpTop`:
  $`h \star \psi = \int h(y) \cdot L_y \psi \, d\mu(y)` for $`\psi \in \operatorname{UCB}(G)`.
* {forward}`TauCeti.Mean.IsLeftInvariant.apply_convolutionUCB_toLpTop`: a left-invariant mean
  satisfies $`m(h \star \psi) = \left(\int h \, d\mu\right) m(\psi)` for
  $`\psi \in \operatorname{UCB}(G)`.
* {forward}`TauCeti.Mean.IsLeftInvariant.apply_convolutionUCB_leftTranslation`: a left-invariant
  mean satisfies $`m((L_g h) \star \varphi) = m(h \star \varphi)`.
* {forward}`TauCeti.Mean.IsLeftInvariant.apply_convolutionUCB_convolutionL`: a left-invariant mean
  satisfies $`m((h \star k) \star \varphi) = \left(\int h \, d\mu\right) m(k \star \varphi)`.

## References

* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, Appendix G, proof of
  Theorem G.3.1.
-/

public section

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] [μ.Regular]

namespace MeasureTheory.Lp

open TauCeti

/-- The convolution $`h \star \psi` of a kernel $`h \in L^1(G, \mu)` with the class of a function
$`\psi \in \operatorname{UCB}(G)` is the {lean}`UCB G`-valued orbit integral
$`\int h(y) \cdot L_y \psi \, d\mu(y)`. -/
theorem convolutionUCB_toLpTop (h : Lp ℝ 1 μ) (ψ : UCB G) :
    convolutionUCB h (BoundedContinuousFunction.toLpTop μ ℝ (ψ : G →ᵇ ℝ)) =
      ∫ y, h y • UCB.leftTranslation y ψ ∂μ := by
  refine UCB.ext fun x => ?_
  rw [convolutionUCB_apply_of_ae_eq (ae_eq_refl _)
      (BoundedContinuousFunction.coeFn_toLpTop μ (ψ : G →ᵇ ℝ)) x,
    UCB.integral_smul_leftTranslation_apply (L1.integrable_coeFn h)]

end MeasureTheory.Lp

namespace TauCeti.Mean

/-- A left-invariant mean takes the value $`\left(\int h \, d\mu\right) m(\psi)` at the convolution
$`h \star \psi` of a kernel $`h \in L^1(G, \mu)` with the class of a function
$`\psi \in \operatorname{UCB}(G)`. In particular $`m(h \star \psi) = m(\psi)` when {lean}`h` has
integral one. -/
theorem IsLeftInvariant.apply_convolutionUCB_toLpTop {m : Mean G} (hm : m.IsLeftInvariant)
    (h : Lp ℝ 1 μ) (ψ : UCB G) :
    m (Lp.convolutionUCB h (BoundedContinuousFunction.toLpTop μ ℝ (ψ : G →ᵇ ℝ))) =
      (∫ y, h y ∂μ) * m ψ := by
  rw [Lp.convolutionUCB_toLpTop, hm.apply_integral_smul_leftTranslation (L1.integrable_coeFn h)]

/-- A left-invariant mean does not see left translation of the kernel:
$`m((L_g h) \star \varphi) = m(h \star \varphi)`. -/
theorem IsLeftInvariant.apply_convolutionUCB_leftTranslation {m : Mean G}
    (hm : m.IsLeftInvariant) (g : G) (h : Lp ℝ 1 μ) (φ : Lp ℝ ∞ μ) :
    m (Lp.convolutionUCB (Lp.leftTranslation μ 1 ℝ g h) φ) = m (Lp.convolutionUCB h φ) := by
  rw [Lp.convolutionUCB_leftTranslation_apply, hm.apply_leftTranslation]

/-- A left-invariant mean takes the value $`\left(\int h \, d\mu\right) m(k \star \varphi)` at
$`(h \star k) \star \varphi`, for kernels $`h, k \in L^1(G, \mu)` and
$`\varphi \in L^\infty(G, \mu)`. In particular $`m((h \star k) \star \varphi) = m(k \star \varphi)`
when {lean}`h` has integral one. -/
theorem IsLeftInvariant.apply_convolutionUCB_convolutionL {m : Mean G} (hm : m.IsLeftInvariant)
    (h k : Lp ℝ 1 μ) (φ : Lp ℝ ∞ μ) :
    m (Lp.convolutionUCB (Lp.convolutionL μ 1 ENNReal.one_ne_top h k) φ) =
      (∫ y, h y ∂μ) * m (Lp.convolutionUCB k φ) := by
  rw [Lp.convolutionUCB_convolutionL, hm.apply_convolutionUCB_toLpTop]

end TauCeti.Mean
