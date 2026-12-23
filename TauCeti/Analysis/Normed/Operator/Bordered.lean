/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Splitting.Family
import TauCeti.LinearAlgebra.LinearMap.Bordered
import scripts.DocRoles

set_option doc.verso true

/-!
# Block borderings of a family of operators

Let $`T(x)`, continuous $`\mathbb{k}`-linear maps from $`E` to $`F`, be a family of operators
between normed spaces, and border each $`T(x)` by a fixed vector $`c : F` and a fixed continuous
linear functional $`\mathcal{l} : E \to \mathbb{k}` to the block map
$`(e, w) \mapsto (T x e + w \cdot c, \mathcal{l} e)` from $`E \times \mathbb{k}` to
$`F \times \mathbb{k}`. The bordered family is continuous wherever $`T`
is. When $`T x_0` is an operator between Banach spaces with kernel the line through $`v` and range
the kernel of a functional $`\varphi`, and $`\mathcal{l} v = 1` and $`\varphi c = 1`, the block map
of $`T x_0` is bijective ({name}`LinearMap.bijective_coprod_smulRight_prod`), hence invertible by
the open mapping theorem, and so the block map of $`T(x)` stays invertible for $`x` near $`x_0`. For
a family of Fredholm operators this is a kernel chart of the determinant line valid near $`x_0`.

## Main results

* {forward}`ContinuousAt.coprod_smulRight_prod`: the bordered family is continuous at $`x_0` when
  $`T` is.
* {forward}`ContinuousAt.eventually_isInvertible_coprod_smulRight_prod`: near an operator with
  one-dimensional kernel and cokernel, the block bordering is invertible.
-/

public section

open LinearMap (ker range)

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] {T : X → E →L[𝕜] F} {x₀ : X}

/-- *Continuity of a block bordering.* If {lean}`T` is continuous at {lean}`x₀`, then so is the
block bordering $`x \mapsto ((e, w) \mapsto (T x e + w \cdot c, \mathcal{l} e))` by a fixed vector
{lean}`c` and functional {lean}`ℓ`. -/
theorem ContinuousAt.coprod_smulRight_prod (hT : ContinuousAt T x₀) (c : F)
    (ℓ : StrongDual 𝕜 E) :
    ContinuousAt (fun x ↦ ((T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c)).prod
      (ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)) x₀ :=
  (ContinuousLinearMap.prodL 𝕜).continuous.continuousAt.comp
    ((hT.continuousLinearMapCoprod
      (continuousAt_const (y := (ContinuousLinearMap.id 𝕜 𝕜).smulRight c))).prodMk
      (continuousAt_const (y := ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)))

/-- *Bordered kernel charts near an operator with one-dimensional kernel and cokernel.* Let
{lean}`T x₀` be an operator between Banach spaces with kernel the line through {lean}`v` and range
the kernel of {lean}`φ`, and let {lean}`ℓ v = 1` and {lean}`φ c = 1`. For a family {lean}`T`
continuous at {lean}`x₀`, the block bordering $`(e, w) \mapsto (T x e + w \cdot c, \mathcal{l} e)`
is invertible for every $`x` near {lean}`x₀`. -/
theorem ContinuousAt.eventually_isInvertible_coprod_smulRight_prod [CompleteSpace 𝕜]
    [CompleteSpace E] [CompleteSpace F] (hT : ContinuousAt T x₀) {v : E}
    (hker : ker (T x₀ : E →ₗ[𝕜] F) = 𝕜 ∙ v) {φ : StrongDual 𝕜 F}
    (hrange : range (T x₀ : E →ₗ[𝕜] F) = ker (φ : F →ₗ[𝕜] 𝕜)) {ℓ : StrongDual 𝕜 E}
    (hℓ : ℓ v = 1) {c : F} (hc : φ c = 1) :
    ∀ᶠ x in nhds x₀, (((T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c)).prod
      (ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)).IsInvertible := by
  obtain ⟨U, hU, hx₀, h⟩ := ContinuousLinearMap.exists_isOpen_isInvertible_prod
    (A := fun x ↦ (T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c))
    (q := ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜) (hT.continuousLinearMapCoprod continuousAt_const)
    (ContinuousLinearMap.isInvertible_iff_bijective.2
      (LinearMap.bijective_coprod_smulRight_prod (φ := (φ : F →ₗ[𝕜] 𝕜)) hker hrange hℓ hc))
  exact Filter.eventually_of_mem (hU.mem_nhds hx₀) h
