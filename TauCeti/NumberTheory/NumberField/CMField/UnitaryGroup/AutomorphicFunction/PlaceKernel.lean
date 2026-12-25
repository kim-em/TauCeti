/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Pi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Products over the infinite places of kernels on the archimedean unitary group

Let $`E` be a CM field, $`s \in \{\pm 1\}^{\iota}` a sign vector, $`G_{\infty}(s)` the archimedean
adelic unitary group ({name}`TauCeti.infiniteAdelicUnitaryGroup`) and
$`x_w \in U(\operatorname{diag}(s))(\mathbb{C})` the component of $`x \in G_{\infty}(s)` at an
infinite place $`w` ({name}`TauCeti.infiniteAdelicUnitaryGroup.proj`). For a kernel $`e_w` on
$`U(\operatorname{diag}(s))(\mathbb{C})` at every infinite place $`w`, the _place kernel_ is
$`x \mapsto \prod_w e_w(x_w)` ({forward}`TauCeti.infiniteAdelicUnitaryGroup.placeKernel`). For the
discrete series kernels $`e_w = d(l_w)\cdot\operatorname{conj}(c_{l_w})`, formal degree times
conjugate matrix coefficient, it is the type kernel $`e_l` of the parameter $`l = (l_w)_w`. Each
component $`x_w` is read through $`\operatorname{proj}(s, w)`, that is through the embedding
attached to $`w`, so a consumer defining the type kernel from this must use the same reading:
$`\operatorname{unitaryAt}(\Phi, w, s)` agrees with it when that embedding belongs to $`\Phi` and
differs from it by complex conjugation of the entries otherwise.

If every $`e_w` is an idempotent kernel for a σ-finite measure $`\mu_w`, the place kernel is an
idempotent kernel for every measure on $`G_{\infty}(s)` that the isomorphism
$`G_{\infty}(s) \simeq \prod_w U(\operatorname{diag}(s))(\mathbb{C})`
({name}`TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`) carries to the product measure
$`\prod_w \mu_w`, in particular for $`\prod_w \mu_w` carried back along it (a Haar measure if every
$`\mu_w` is, by Mathlib's
{name (full := MeasureTheory.Measure.pi.isHaarMeasure)}`Measure.pi.isHaarMeasure` and
{name}`ContinuousMulEquiv.isHaarMeasure_map`). For the type kernel, idempotence is one of the
conditions for a cusp kernel; the others, on decay and moments, are not treated here.

## Main definitions

* {forward}`TauCeti.infiniteAdelicUnitaryGroup.placeKernel` applied to $`s` and $`e`: the kernel
  $`x \mapsto \prod_w e_w(x_w)` on $`G_{\infty}(s)`.

## Main results

* {forward}`TauCeti.infiniteAdelicUnitaryGroup.isIdempotentKernel_placeKernel_of_measurePreserving`:
  the place kernel of idempotent kernels is an idempotent kernel for a measure that
  {forward_lean (ns := TauCeti.infiniteAdelicUnitaryGroup)}`placeEquiv` carries to the product
  measure.
* {forward}`TauCeti.infiniteAdelicUnitaryGroup.isIdempotentKernel_placeKernel`: the same for the
  transported product measure.

## Provenance

the source's definition of the type kernel in
[grh/src/Lib/Adelic/AutomorphicForms/Basic.lean][Basic] and the source's theorem that the type
kernel is idempotent in [grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean][RealConvolution]
of grh-lean (https://github.com/lsernau/grh-lean at [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC). There $`G_{\infty}(s)` is by definition the product of the complex
unitary groups with its Haar measure and the factors are the discrete series kernels; here the
factors are arbitrary idempotent kernels and the measure is the product measure transported along
{forward_lean (ns := TauCeti.infiniteAdelicUnitaryGroup)}`placeEquiv`.

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/Basic.lean
[RealConvolution]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix

namespace TauCeti.infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (s : ι → ℤˣ) in
/-- The _place kernel_ $`x \mapsto \prod_w e_w(x_w)` on $`G_{\infty}(s)` of kernels $`e_w` on
$`U(\operatorname{diag}(s))(\mathbb{C})` at the infinite places $`w`, where $`x_w` is the component
of {lean}`x` at $`w`. -/
def placeKernel (e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ)
    (x : infiniteAdelicUnitaryGroup E s) : ℂ :=
  ∏ w, e w (proj s w x)

variable {s : ι → ℤˣ} {e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}

/-- The place kernel at {lean}`x` is the product over the infinite places $`w` of $`e_w(x_w)`. -/
@[simp]
theorem placeKernel_apply (x : infiniteAdelicUnitaryGroup E s) :
    placeKernel s e x = ∏ w, e w (proj s w x) :=
  (rfl)

/-- The place kernel of continuous kernels is continuous. -/
theorem continuous_placeKernel (he : ∀ w, Continuous (e w)) : Continuous (placeKernel s e) :=
  continuous_finsetProd _ fun w _ ↦ (he w).comp (continuous_proj w)

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
  {μ : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}

/-- *The place kernel of idempotent kernels is an idempotent kernel*: if $`e_w` is an idempotent
kernel on $`U(\operatorname{diag}(s))(\mathbb{C})` for a σ-finite measure $`\mu_w` at every infinite
place $`w`, then $`x \mapsto \prod_w e_w(x_w)` is an idempotent kernel on $`G_{\infty}(s)` for every
measure {lean}`ν` that {lean}`placeEquiv E s`, the isomorphism of topological groups
$`G_{\infty}(s) \simeq \prod_w U(\operatorname{diag}(s))(\mathbb{C})`, carries to the product
measure $`\prod_w \mu_w`. -/
theorem isIdempotentKernel_placeKernel_of_measurePreserving [∀ w, SigmaFinite (μ w)]
    (he : ∀ w, IsIdempotentKernel (e w) (μ w)) {ν : Measure (infiniteAdelicUnitaryGroup E s)}
    (hν : MeasurePreserving (placeEquiv E s) ν (Measure.pi μ)) :
    IsIdempotentKernel (placeKernel s e) ν := by
  have h : placeKernel s e = fun x ↦ ∏ w, e w (placeEquiv E s x w) :=
    funext fun x ↦ by simp
  rw [h]
  exact (IsIdempotentKernel.pi he).comp_continuousMulEquiv (placeEquiv E s) hν

/-- *The place kernel of idempotent kernels is an idempotent kernel* for the transported product
measure: if $`e_w` is an idempotent kernel on $`U(\operatorname{diag}(s))(\mathbb{C})` for a
σ-finite measure $`\mu_w` at every infinite place $`w`, then $`x \mapsto \prod_w e_w(x_w)` is an
idempotent kernel on $`G_{\infty}(s)` for the product measure $`\prod_w \mu_w` transported along
the isomorphism of topological groups {lean}`placeEquiv E s`
$`G_{\infty}(s) \simeq \prod_w U(\operatorname{diag}(s))(\mathbb{C})`. -/
theorem isIdempotentKernel_placeKernel [∀ w, SigmaFinite (μ w)]
    (he : ∀ w, IsIdempotentKernel (e w) (μ w)) :
    IsIdempotentKernel (placeKernel s e) ((Measure.pi μ).map (placeEquiv E s).symm) :=
  isIdempotentKernel_placeKernel_of_measurePreserving he
    ((placeEquiv E s).symm.toHomeomorph.toMeasurableEquiv.measurePreserving_symm _)

end TauCeti.infiniteAdelicUnitaryGroup
