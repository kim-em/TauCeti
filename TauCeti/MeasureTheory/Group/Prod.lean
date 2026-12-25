/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Baire.Haar
import TauCeti.MeasureTheory.Group.ModularCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Product measures on groups: skew translations and strong measurability

On a product $`G \times H` of right invariant s-finite measures, a skew translation
$`(x, y) \mapsto (x * a, y * g(x))` with measurable $`g` preserves the product measure, since it
translates the base and each fibre. Likewise, on a product $`\mu \times P` with $`\mu` right
invariant and $`P` arbitrary, translating the first coordinate by a constant or by a further
variable preserves almost everywhere strong measurability.

On a locally compact Hausdorff group $`G` that is not assumed second countable,
$`\operatorname{borel}(G \times G)` can be strictly larger than the product σ-algebra
$`\operatorname{borel}(G) \times \operatorname{borel}(G)`, so $`G` need not satisfy
{name}`MeasurableMul₂` for $`G` and the measurable-group product lemmas in
{module}`Mathlib.MeasureTheory.Group.Prod` do not apply directly.

When $`G` is σ-compact and $`\mu` is a regular Haar measure, Haar completion regularity
({name}`MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_baire`) resolves this obstacle:
any $`\mu`-almost everywhere strongly measurable function $`f : G \to \beta` agrees outside a Baire
$`\mu`-null set $`N` with a function $`g` strongly measurable for {name}`TauCeti.baire` $`G`. Along
a continuous map $`\Phi : X \times Y \to G` out of a product of σ-compact spaces ({name}`T2Space`
$`Y`), $`g \circ \Phi` is strongly measurable for the product σ-algebra
({name}`Continuous.measurable_baire_prod_of_sigmaCompact`), and {forward_lean}`Φ ⁻¹' N` is
measurable in $`X \times Y` of product measure zero whenever almost every horizontal slice of
$`\Phi` is quasi-measure-preserving into $`\mu`. In particular, $`(x, y) \mapsto f(x^{-1} * y)`,
$`(x, y) \mapsto f(y^{-1} * x)`, $`(x, y) \mapsto f(x * y)`, and $`(x, y) \mapsto f(y * x)` are
almost everywhere strongly measurable for product measures without {name}`MeasurableMul₂` for $`G`.

## Main results

* {forward}`MeasureTheory.AEStronglyMeasurable.comp_continuous_prod_of_sigmaCompact`: product
  {name}`MeasureTheory.AEStronglyMeasurable` for $`f \circ \Phi` along continuous slicewise
  quasi-measure-preserving maps into a σ-compact locally compact Hausdorff group.
* {forward}`MeasureTheory.AEStronglyMeasurable.comp_div_fst` and
  {forward}`MeasureTheory.AEStronglyMeasurable.comp_div_fst_prod`: for a right invariant $`\mu` on a
  measurable group, $`(x, \omega) \mapsto f (x / a, \omega)` and
  $`((x, \omega), a) \mapsto f (x / a, \omega)` are almost everywhere strongly measurable whenever
  $`f` is, for $`\mu \times P` and $`(\mu \times P) \times \nu`; their additive forms are
  {forward}`MeasureTheory.AEStronglyMeasurable.comp_sub_fst` and
  {forward}`MeasureTheory.AEStronglyMeasurable.comp_sub_fst_prod`.
* {forward}`TauCeti.measurePreserving_skew_mul_right`: for right invariant s-finite measures,
  $`(x, y) \mapsto (x * a, y * g(x))` preserves the product measure for measurable $`g`; its
  additive form is {forward}`TauCeti.measurePreserving_skew_add_right`.
* {forward}`MeasureTheory.AEStronglyMeasurable.comp_inv_mul_prod`,
  {forward}`MeasureTheory.AEStronglyMeasurable.comp_inv_mul_swap_prod`,
  {forward}`MeasureTheory.AEStronglyMeasurable.comp_mul_prod`, and
  {forward}`MeasureTheory.AEStronglyMeasurable.comp_mul_swap_prod`: product strong measurability of
  $`(x, y) \mapsto f(x^{-1} * y)`, $`(x, y) \mapsto f(y^{-1} * x)`, $`(x, y) \mapsto f(x * y)`, and
  $`(x, y) \mapsto f(y * x)`.

## References

* D. H. Fremlin, _Measure Theory_, Vol. 4, Torres Fremlin (2003), §443M.
* G. B. Folland, _A Course in Abstract Harmonic Analysis_, 2nd ed., CRC Press (2016), §2.5.
-/

public section

open Function Set

namespace MeasureTheory

variable {X Y G β : Type*}
  [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [SigmaCompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [TopologicalSpace β]

/-- *Product strong measurability via Baire completion regularity.* Let {lean}`G` be a σ-compact
locally compact Hausdorff group with a regular Haar measure {lean}`μ`, and let
$`\Phi : X \times Y \to G` be a continuous map from a product of σ-compact spaces
({lean}`T2Space Y`) such that for {lean}`ν`-almost every $`x : X`, $`y \mapsto \Phi (x, y)` is
quasi-measure-preserving from {lean}`η` to {lean}`μ`. Then $`f \circ \Phi` is
{lean}`(ν.prod η)`-almost everywhere strongly measurable for every {lean}`μ`-almost everywhere
strongly measurable $`f : G \to \beta`, without assuming
$`\operatorname{borel}(X \times Y) = \operatorname{borel}(X) \times \operatorname{borel}(Y)`. -/
theorem AEStronglyMeasurable.comp_continuous_prod_of_sigmaCompact {ν : Measure X} {η : Measure Y}
    {f : G → β} (hf : AEStronglyMeasurable f μ) {Φ : X × Y → G} (hΦ : Continuous Φ)
    (hslice : ∀ᵐ x ∂ν, QuasiMeasurePreserving (fun y => Φ (x, y)) η μ) :
    AEStronglyMeasurable (f ∘ Φ) (ν.prod η) := by
  obtain ⟨g, N, hg, -, hNb, hN0, hfg⟩ := hf.exists_stronglyMeasurable_baire
  have hΦm : @Measurable (X × Y) G Prod.instMeasurableSpace (TauCeti.baire G) Φ :=
    hΦ.measurable_baire_prod_of_sigmaCompact
  refine (hg.comp_measurable hΦm).aestronglyMeasurable.congr ?_
  have hM0 : (ν.prod η) (Φ ⁻¹' N) = 0 := by
    refine Measure.measure_prod_null_of_ae_null (hΦm hNb) ?_
    filter_upwards [hslice] with x hx
    exact hx.preimage_null hN0
  exact ae_iff.2 (measure_mono_null (fun _ hp => hfg (Ne.symm hp)) hM0)

/-- On a σ-compact locally compact Hausdorff group {lean}`G` with a regular Haar measure {lean}`μ`,
$`(x, y) \mapsto f(x^{-1} * y)` is {lean}`(ν.prod μ)`-almost everywhere strongly measurable for any
measure {lean}`ν` on {lean}`G` and any {lean}`μ`-almost everywhere strongly measurable {lean}`f`. -/
theorem AEStronglyMeasurable.comp_inv_mul_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.1⁻¹ * q.2)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact (continuous_fst.inv.mul continuous_snd)
    (.of_forall fun x => (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving)

/-- On a σ-compact locally compact Hausdorff group {lean}`G` with a regular Haar measure {lean}`μ`,
the convolution translate $`(x, y) \mapsto f(y^{-1} * x)` is {lean}`(ν.prod μ)`-almost everywhere
strongly measurable for any measure {lean}`ν` on {lean}`G` and any {lean}`μ`-almost everywhere
strongly measurable {lean}`f`. -/
theorem AEStronglyMeasurable.comp_inv_mul_swap_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.2⁻¹ * q.1)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact (continuous_snd.inv.mul continuous_fst)
    (.of_forall fun x => Measure.quasiMeasurePreserving_inv_mul_of_regular μ x)

/-- On a σ-compact locally compact Hausdorff group {lean}`G` with a regular Haar measure {lean}`μ`,
$`(x, y) \mapsto f(x * y)` is {lean}`(ν.prod μ)`-almost everywhere strongly measurable for any
measure {lean}`ν` on {lean}`G` and any {lean}`μ`-almost everywhere strongly measurable {lean}`f`. -/
theorem AEStronglyMeasurable.comp_mul_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.1 * q.2)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact continuous_mul
    (.of_forall fun x => (measurePreserving_mul_left μ x).quasiMeasurePreserving)

/-- On a σ-compact locally compact Hausdorff group {lean}`G` with a regular Haar measure {lean}`μ`,
$`(x, y) \mapsto f(y * x)` is {lean}`(ν.prod μ)`-almost everywhere strongly measurable for any
measure {lean}`ν` on {lean}`G` and any {lean}`μ`-almost everywhere strongly measurable {lean}`f`. -/
theorem AEStronglyMeasurable.comp_mul_swap_prod {ν : Measure G} {f : G → β}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun q : G × G => f (q.2 * q.1)) (ν.prod μ) :=
  hf.comp_continuous_prod_of_sigmaCompact (continuous_snd.mul continuous_fst)
    (.of_forall fun x => Measure.quasiMeasurePreserving_mul_right_of_regular μ x)

end MeasureTheory

namespace MeasureTheory

variable {G Ω β : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [TopologicalSpace β]
  {μ : Measure G} [SFinite μ] [μ.IsMulRightInvariant] {P : Measure Ω} [SFinite P]
  {f : G × Ω → β}

/-- For a right invariant measure {lean}`μ`, translating the first coordinate,
$`(x, \omega) \mapsto f (x / a, \omega)`, preserves almost everywhere strong measurability for
{lean}`μ.prod P`. -/
@[to_additive /-- For a right invariant measure {lean}`μ`, translating the first coordinate,
$`(x, \omega) \mapsto f (x - a, \omega)`, preserves almost everywhere strong measurability for
{lean}`μ.prod P`. -/]
theorem AEStronglyMeasurable.comp_div_fst [MeasurableMul G]
    (hf : AEStronglyMeasurable f (μ.prod P)) (a : G) :
    AEStronglyMeasurable (fun z : G × Ω => f (z.1 / a, z.2)) (μ.prod P) :=
  hf.comp_measurePreserving ((measurePreserving_div_right μ a).prod (.id P))

/-- For a right invariant measure {lean}`μ`, translating the first coordinate by a further variable,
$`((x, \omega), a) \mapsto f (x / a, \omega)`, preserves almost everywhere strong measurability,
from {lean}`μ.prod P` to {lean}`(μ.prod P).prod ν`. -/
@[to_additive comp_sub_fst_prod
/-- For a right invariant measure `μ`, translating the first coordinate by a further variable,
`((x, ω), a) ↦ f (x - a, ω)`, preserves almost everywhere strong measurability, from `μ.prod P`
to `(μ.prod P).prod ν`. -/]
theorem AEStronglyMeasurable.comp_div_fst_prod [MeasurableMul₂ G] [MeasurableInv G]
    {ν : Measure G} [SFinite ν] (hf : AEStronglyMeasurable f (μ.prod P)) :
    AEStronglyMeasurable (fun q : (G × Ω) × G => f (q.1.1 / q.2, q.1.2)) ((μ.prod P).prod ν) :=
  hf.comp_quasiMeasurePreserving (QuasiMeasurePreserving.prod_of_left (by fun_prop)
    (.of_forall fun a => ((measurePreserving_div_right μ a).prod (.id P)).quasiMeasurePreserving))

end MeasureTheory

open MeasureTheory

namespace TauCeti

/-- On a product of right invariant s-finite measures, the skew translation
$`(x, y) \mapsto (x * a, y * g(x))` preserves the product measure for every measurable {lean}`g`: it
translates the base and each fibre. -/
@[to_additive /-- On a product of right invariant s-finite measures, the skew translation
$`(x, y) \mapsto (x + a, y + g x)` preserves the product measure for every measurable {lean}`g`: it
translates the base and each fibre. -/]
theorem measurePreserving_skew_mul_right {G H : Type*} [MeasurableSpace G] [Mul G]
    [MeasurableMul G] [MeasurableSpace H] [Mul H] [MeasurableMul₂ H] (μ : Measure G)
    (ν : Measure H) [SFinite μ] [SFinite ν] [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    (a : G) {g : G → H} (hg : Measurable g) :
    MeasurePreserving (fun p : G × H ↦ (p.1 * a, p.2 * g p.1)) (μ.prod ν) (μ.prod ν) :=
  (measurePreserving_mul_right μ a).skew_product (g := fun x y ↦ y * g x)
    (measurable_snd.mul (hg.comp measurable_fst))
    (Filter.Eventually.of_forall fun x ↦ (measurePreserving_mul_right ν (g x)).map_eq)

end TauCeti
