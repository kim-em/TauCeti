/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Restrict
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension by zero between restricted $`L^p` spaces

An $`L^p` function on a null-measurable set $`s` extends by zero to any larger set $`t \supseteq s`,
and the extension has the _same_ $`L^p` norm, because the added region contributes nothing. This
file bundles that extension as a linear isometry

the extension by zero {forward}`TauCeti.extendByZeroLpₗᵢ`, a $`\Bbbk`-linear isometry from
$`L^p(\mu|_s)` to $`L^p(\mu|_t)`,

together with the almost-everywhere description of its values,
{forward}`TauCeti.coeFn_extendByZeroLpₗᵢ`.

The one point that needs care is that $`L^p` elements are equivalence classes: {name}`Set.indicator`
of $`s` applied to the function $`f` depends on the chosen representative the coercion of $`f` to a
function, which is only pinned down ({name}`MeasureTheory.Measure.restrict` of $`\mu` to
$`s`)-almost everywhere, whereas the answer must be pinned down
({name}`MeasureTheory.Measure.restrict` of $`\mu` to $`t`)-almost everywhere.
{name}`MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq₀` reconciles the two: an identity holding
({name}`MeasureTheory.Measure.restrict` of $`\mu` to $`s`)-almost everywhere survives multiplication
by the indicator of $`s` as an identity against $`\mu`, hence against every restriction of $`\mu`.

## Main declarations

* {forward}`TauCeti.extendByZeroLpₗᵢ`: extension by zero as a linear isometry.
* {forward}`TauCeti.coeFn_extendByZeroLpₗᵢ` and {forward}`TauCeti.coeFn_extendByZeroLpₗᵢ_restrict`:
  the values of the extension, on $`t` and back on $`s`.
* {forward}`TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem` and
  {forward}`TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem`: the same values, split pointwise into
  the cases $`x \in s` and $`x \notin s`.
* {forward}`TauCeti.extendByZeroLpₗᵢ_self` and {forward}`TauCeti.extendByZeroLpₗᵢ_extendByZeroLpₗᵢ`:
  extending along $`s \subseteq s` is the identity, and extending twice is extending once.
* {forward}`TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq` and
  {forward}`TauCeti.coeFn_extendByZeroLpₗᵢ_comp`: the two ways an extension is recognised in
  practice — from a representative that already vanishes off $`s`, and through pointwise
  postcomposition by a map fixing $`0`.
* {forward}`TauCeti.setIntegral_extendByZeroLpₗᵢ`: integrating against the extension over $`t` is
  integrating against the original function over $`s`.
* {forward}`MeasureTheory.MemLp.of_restrict_of_support_subset`: the unbundled form for the whole
  space, a function supported in $`s` and in $`L^p(s)` is in $`L^p`.
* {forward}`TauCeti.extendByZeroRestrict` and {forward}`TauCeti.coeFn_extendByZeroRestrict`:
  extension by zero from $`\mu|_s` to $`\mu` as a linear isometry, and its almost-everywhere
  values.
* {forward}`TauCeti.LpToLpRestrictCLM_castLpₗᵢ_extendByZeroLpₗᵢ` and
  {forward}`TauCeti.castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero`: extension by
  zero to the whole space and restriction
  ({forward_lean (ns := MeasureTheory.Lp)}`LpToLpRestrictCLM`) undo each other, the second on
  functions vanishing off $`s`.
* {forward}`TauCeti.castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM`: in general, restricting to $`s`
  and then extending by zero to the whole space gives the class of $`1_s f`.
* {forward}`TauCeti.extendByZeroRestrict_LpToLpRestrictCLM_eq_self`,
  {forward}`TauCeti.extendByZeroRestrict_surjective` and
  {forward}`TauCeti.extendByZeroRestrictEquiv`: for $`p < \infty`, if every measurable subset of
  $`s^c` has measure $`0` or $`\infty`, every $`L^p(\mu)` function vanishes off $`s`, and extension
  by zero is a linear isometric equivalence $`L^p(\mu|_s) \simeq L^p(\mu)` whose inverse is
  restriction; {forward}`TauCeti.coeFn_extendByZeroRestrictEquiv` and
  {forward}`TauCeti.coeFn_extendByZeroRestrictEquiv_symm` describe both directions almost
  everywhere.
* {forward}`TauCeti.tendsto_sub_castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM`: along a directed
  monotone open cover $`U(k)` of a locally compact space, $`f - 1_{U k} f \to 0` in $`L^p` for
  $`p < \infty`.
* {forward}`MeasureTheory.Lp.norm_le_of_ae_eq_indicator`: a representative of the zero extension
  from a measurable set $`s` has $`L^p` norm at most the original one, even when the target set does
  not contain $`s`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set

open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {F : Type*} [NormedAddCommGroup F] (𝕜 : Type*)
  [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p : ℝ≥0∞} {μ : Measure α} {s t : Set α}

/-- The indicator of {lean}`s` applied to an $`L^p(s)` function is in $`L^p(t)`, for every set
{lean}`t`. -/
private theorem memLp_indicator_coeFn (hs : NullMeasurableSet s μ) (f : Lp F p (μ.restrict s)) :
    MemLp (s.indicator f) p (μ.restrict t) :=
  ((memLp_indicator_iff_restrict hs).2 (Lp.memLp f)).mono_measure Measure.restrict_le_self

/-- Extension by zero as a linear map; {forward}`TauCeti.extendByZeroLpₗᵢ` upgrades it to an
isometry. -/
private def extendByZeroLpₗ (hs : NullMeasurableSet s μ) :
    Lp F p (μ.restrict s) →ₗ[𝕜] Lp F p (μ.restrict t) where
  toFun f := (memLp_indicator_coeFn hs f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ <| ae_restrict_of_ae ?_
    exact ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 (Lp.coeFn_add f g)).trans
      (.of_eq (indicator_add' s _ _))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ <| ae_restrict_of_ae ?_
    exact ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 (Lp.coeFn_smul c f)).trans
      (.of_eq (indicator_const_smul s c _))

/-- The value of {name}`extendByZeroLpₗ`, as the class of the indicator of a representative. -/
private theorem extendByZeroLpₗ_apply (hs : NullMeasurableSet s μ) (f : Lp F p (μ.restrict s)) :
    extendByZeroLpₗ 𝕜 (t := t) hs f = (memLp_indicator_coeFn hs f).toLp _ :=
  rfl

variable (μ) in
/-- *Extension by zero as a linear isometry* $`L^p(s) \to L^p(t)` for a null-measurable
$`s \subseteq t`: a function on {lean}`s` is regarded as a function on the larger set {lean}`t` by
declaring it zero on {lean}`t \ s`.

It is an isometry, not merely a bounded map, because the enlarged region contributes nothing to
the $`L^p` norm; in particular the extension is injective, so $`L^p(s)` really does sit inside
$`L^p(t)`. -/
def extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t) :
    Lp F p (μ.restrict s) →ₗᵢ[𝕜] Lp F p (μ.restrict t) where
  toLinearMap := extendByZeroLpₗ 𝕜 hs
  norm_map' f := by
    rw [extendByZeroLpₗ_apply, Lp.norm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict (hs.mono Measure.restrict_le_self),
      Measure.restrict_restrict_of_subset hst, ← Lp.norm_def]

/-- *The extension by zero is the indicator of the original representative.* -/
theorem coeFn_extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t)
    (f : Lp F p (μ.restrict s)) :
    (extendByZeroLpₗᵢ 𝕜 μ hs hst f : α → F) =ᵐ[μ.restrict t] s.indicator (f : α → F) :=
  (memLp_indicator_coeFn hs f).coeFn_toLp

/-- *On {lean}`s`, the extension by zero agrees with the original function*, almost everywhere on
{lean}`t`. -/
theorem ae_extendByZeroLpₗᵢ_eq_of_mem [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t)
    (f : Lp F p (μ.restrict s)) :
    ∀ᵐ x ∂μ.restrict t, x ∈ s → extendByZeroLpₗᵢ 𝕜 μ hs hst f x = f x :=
  (coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f).mono fun _ hx hxs => hx.trans (indicator_of_mem hxs _)

/-- *Off {lean}`s`, the extension by zero vanishes*, almost everywhere on {lean}`t`. -/
theorem ae_extendByZeroLpₗᵢ_eq_zero_of_notMem [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ)
    (hst : s ⊆ t) (f : Lp F p (μ.restrict s)) :
    ∀ᵐ x ∂μ.restrict t, x ∉ s → extendByZeroLpₗᵢ 𝕜 μ hs hst f x = 0 :=
  (coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f).mono fun _ hx hxs => hx.trans (indicator_of_notMem hxs _)

/-- *The extension by zero restricts back to the original function.* -/
theorem coeFn_extendByZeroLpₗᵢ_restrict [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t)
    (f : Lp F p (μ.restrict s)) :
    (extendByZeroLpₗᵢ 𝕜 μ hs hst f : α → F) =ᵐ[μ.restrict s] (f : α → F) :=
  ((coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f).filter_mono
    (ae_mono (Measure.restrict_mono hst le_rfl))).trans
    (indicator_ae_eq_restrict hs)

/-- *Extending by zero along $`s \subseteq s` does nothing.* -/
@[simp]
theorem extendByZeroLpₗᵢ_self [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ)
    (f : Lp F p (μ.restrict s)) : extendByZeroLpₗᵢ 𝕜 μ hs Subset.rfl f = f :=
  Lp.ext (coeFn_extendByZeroLpₗᵢ_restrict 𝕜 hs Subset.rfl f)

/-- *Extending by zero twice is extending by zero once.* Zero-extending from {lean}`s` to {lean}`t`
and then from {lean}`t` to {lean}`u` is the zero-extension from {lean}`s` to {lean}`u`. -/
@[simp]
theorem extendByZeroLpₗᵢ_extendByZeroLpₗᵢ [Fact (1 ≤ p)] {u : Set α} (hs : NullMeasurableSet s μ)
    (ht : NullMeasurableSet t μ) (hst : s ⊆ t) (htu : t ⊆ u) (f : Lp F p (μ.restrict s)) :
    extendByZeroLpₗᵢ 𝕜 μ ht htu (extendByZeroLpₗᵢ 𝕜 μ hs hst f) =
      extendByZeroLpₗᵢ 𝕜 μ hs (hst.trans htu) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_extendByZeroLpₗᵢ 𝕜 ht htu (extendByZeroLpₗᵢ 𝕜 μ hs hst f),
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq₀ ht).1
      (coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f)),
    coeFn_extendByZeroLpₗᵢ 𝕜 hs (hst.trans htu) f] with x h1 h2 h3
  rw [h1, h2, h3, indicator_indicator, inter_eq_self_of_subset_right hst]

/-- *Recognising an extension by zero from a common representative.* A function {lean}`h` supported
in {lean}`s` that represents {lean}`f` on {lean}`s` and {lean}`g` on {lean}`t` exhibits {lean}`g` as
the zero-extension of {lean}`f`; this is how a function already known to vanish off {lean}`s` is
transported from $`L^p(s)` to $`L^p(t)`. -/
theorem extendByZeroLpₗᵢ_eq_of_ae_eq [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t)
    {h : α → F} (hsupp : Function.support h ⊆ s) {f : Lp F p (μ.restrict s)}
    {g : Lp F p (μ.restrict t)} (hf : ∀ᵐ x ∂μ.restrict s, f x = h x)
    (hg : ∀ᵐ x ∂μ.restrict t, g x = h x) : extendByZeroLpₗᵢ 𝕜 μ hs hst f = g :=
  Lp.ext <| ((coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f).trans <| ae_restrict_of_ae <|
    ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 hf).trans
      (.of_eq (indicator_eq_self.2 hsupp))).trans (Filter.EventuallyEq.symm hg)

/-- *Extension by zero commutes with pointwise postcomposition by a map fixing $`0`.* If {lean}`g'`
is the pointwise image of {lean}`f` under {lean}`L`, then the extension of {lean}`g'` is the
pointwise image under {lean}`L` of the extension of {lean}`f`: off {lean}`s` both sides are
{lean}`L 0 = 0`. The source and target may have different integrability exponents. -/
theorem coeFn_extendByZeroLpₗᵢ_comp {G : Type*} [NormedAddCommGroup G] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] {q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : NullMeasurableSet s μ) (hst : s ⊆ t) (L : F → G)
    (hL : L 0 = 0) {f : Lp F p (μ.restrict s)} {g' : Lp G q (μ.restrict s)}
    (hg' : ∀ᵐ x ∂μ.restrict s, g' x = L (f x)) :
    (extendByZeroLpₗᵢ 𝕜 μ hs hst g' : α → G) =ᵐ[μ.restrict t]
      fun x => L (extendByZeroLpₗᵢ 𝕜 μ hs hst f x) := by
  filter_upwards [coeFn_extendByZeroLpₗᵢ 𝕜 hs hst g', coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 hg')] with x h1 h2 h3
  rw [h1, h3, h2]
  exact congrFun (Set.indicator_comp_of_zero hL) x

/-- *Integrals against an extension by zero only see the original set.* For a pairing {lean}`L` with
{lean}`∀ x, L x 0 = 0`, integrating $`x \mapsto L(x, f_0(x))` over {lean}`t`, where $`f_0` is the
extension of {lean}`f` by zero, is integrating {lean}`fun x ↦ L x (f x)` over {lean}`s`. The
pairings met in weak formulations are $`L(x, y) = g(x) \cdot y` and
$`L(x, y) = \langle G(x), y \rangle`. -/
theorem setIntegral_extendByZeroLpₗᵢ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) (hst : s ⊆ t) (L : α → F → E)
    (hL : ∀ x, L x 0 = 0)
    (f : Lp F p (μ.restrict s)) :
    ∫ x in t, L x (extendByZeroLpₗᵢ 𝕜 μ hs hst f x) ∂μ = ∫ x in s, L x (f x) ∂μ := by
  calc ∫ x in t, L x (extendByZeroLpₗᵢ 𝕜 μ hs hst f x) ∂μ
      = ∫ x in t, s.indicator (fun x => L x (f x)) x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_extendByZeroLpₗᵢ 𝕜 hs hst f] with x hx
        rw [hx]
        by_cases hxs : x ∈ s
        · rw [indicator_of_mem hxs, indicator_of_mem hxs]
        · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, hL]
    _ = ∫ x in s, L x (f x) ∂μ := by
        rw [integral_indicator₀ (hs.mono Measure.restrict_le_self),
          Measure.restrict_restrict_of_subset hst]

omit 𝕜 in
/-- A function supported in a null-measurable set {lean}`s` and in $`L^p(s)` is in $`L^p` of the
whole space: its extension by zero is itself. -/
theorem _root_.MeasureTheory.MemLp.of_restrict_of_support_subset {f : α → F}
    (hs : NullMeasurableSet s μ) (hf : MemLp f p (μ.restrict s)) (hfs : Function.support f ⊆ s) :
    MemLp f p μ := by
  rw [← indicator_eq_self.2 hfs, memLp_indicator_iff_restrict hs]
  exact hf

/-- *The extension by zero to the whole space is the indicator of the original representative.* The
extension lands in $`L^p(\mu|_{\operatorname{univ}})`, which {name}`TauCeti.castLpₗᵢ` identifies
with $`L^p(\mu)`. -/
theorem coeFn_castLpₗᵢ_extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ)
    (f : Lp F p (μ.restrict s)) :
    (castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ (extendByZeroLpₗᵢ 𝕜 μ hs (subset_univ s) f) :
      α → F) =ᵐ[μ] s.indicator (f : α → F) :=
  .trans (.of_forall fun x => coeFn_castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ _ x)
    ((coeFn_extendByZeroLpₗᵢ 𝕜 hs (subset_univ s) f).filter_mono
      (ae_mono Measure.restrict_univ.ge))

variable (μ) in
/-- *Extension by zero from $`L^p(\mu|_s)` to $`L^p(\mu)`*, as a linear isometry. -/
def extendByZeroRestrict [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ) :
    Lp F p (μ.restrict s) →ₗᵢ[𝕜] Lp F p μ :=
  (castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ).toLinearIsometry.comp
    (extendByZeroLpₗᵢ 𝕜 μ hs (subset_univ s))

/-- {name}`TauCeti.extendByZeroRestrict` applies {name}`TauCeti.extendByZeroLpₗᵢ` followed by
{name}`TauCeti.castLpₗᵢ`. -/
theorem extendByZeroRestrict_apply [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ)
    (f : Lp F p (μ.restrict s)) :
    extendByZeroRestrict 𝕜 μ hs f =
      castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ (extendByZeroLpₗᵢ 𝕜 μ hs (subset_univ s) f) := by
  rw [extendByZeroRestrict]; rfl

/-- *The extension by zero from {lean}`μ.restrict s` to {lean}`μ` is the indicator of the original
representative.* -/
theorem coeFn_extendByZeroRestrict [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ)
    (f : Lp F p (μ.restrict s)) :
    (extendByZeroRestrict 𝕜 μ hs f : α → F) =ᵐ[μ] s.indicator (f : α → F) :=
  coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 hs f

/-- *Restricting the extension by zero to the whole space gives back the function.* -/
theorem LpToLpRestrictCLM_castLpₗᵢ_extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ)
    (f : Lp F p (μ.restrict s)) :
    LpToLpRestrictCLM α F 𝕜 μ p s
      (castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ (extendByZeroLpₗᵢ 𝕜 μ hs (subset_univ s) f)) = f :=
  Lp.ext <| (LpToLpRestrictCLM_coeFn 𝕜 s _).trans <|
    ((coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 hs f).filter_mono (ae_mono Measure.restrict_le_self)).trans
      (indicator_ae_eq_restrict hs)

/-- *Extending the restriction to {lean}`s` by zero cuts a function off to {lean}`s`.* For
$`f \in L^p(\mu)`, the extension by zero of the restriction of {lean}`f` to {lean}`s` is the class
of {lean}`s.indicator f`. -/
theorem castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM [Fact (1 ≤ p)] (hs : NullMeasurableSet s μ)
    (f : Lp F p μ) :
    castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
      (extendByZeroLpₗᵢ 𝕜 μ hs (subset_univ s) (LpToLpRestrictCLM α F 𝕜 μ p s f)) =
      ((Lp.memLp f).indicator hs).toLp (s.indicator f) :=
  Lp.ext <| (coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 hs _).trans <|
    ((ae_eq_restrict_iff_indicator_ae_eq₀ hs).1 (LpToLpRestrictCLM_coeFn 𝕜 s f)).trans
      (MemLp.coeFn_toLp _).symm

/-- *A function vanishing off {lean}`s` is the extension by zero of its restriction to {lean}`s`.*
-/
theorem castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero [Fact (1 ≤ p)]
    (hs : NullMeasurableSet s μ) {f : Lp F p μ} (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
      (extendByZeroLpₗᵢ 𝕜 μ hs (subset_univ s) (LpToLpRestrictCLM α F 𝕜 μ p s f)) = f := by
  rw [castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM 𝕜 hs f]
  refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
  filter_upwards [hf] with x hx
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
  · rw [indicator_of_notMem hxs, hx hxs]

/-- *Extending the restriction to a set with purely infinite complement gives back the function.*
For $`p < \infty`, if every measurable subset of $`s^c` has measure $`0` or $`\infty`, then every
$`f \in L^p(\mu)` vanishes almost everywhere off {lean}`s`, so it is the extension by zero of its
restriction to {lean}`s`. -/
theorem extendByZeroRestrict_LpToLpRestrictCLM_eq_self [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hs : NullMeasurableSet s μ) (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞)
    (f : Lp F p μ) : extendByZeroRestrict 𝕜 μ hs (LpToLpRestrictCLM α F 𝕜 μ p s f) = f := by
  rw [extendByZeroRestrict_apply]
  refine castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero 𝕜 hs ?_
  exact ((ae_restrict_iff'₀ hs.compl).1
    ((Lp.memLp f).ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top hp hs.compl h)).mono
    fun _ hx hxs ↦ hx hxs

/-- For $`p < \infty`, extension by zero $`L^p(\mu|_s) \to L^p(\mu)` is onto when every measurable
subset of $`s^c` has measure $`0` or $`\infty`. -/
theorem extendByZeroRestrict_surjective [Fact (1 ≤ p)] (hp : p ≠ ∞) (hs : NullMeasurableSet s μ)
    (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞) :
    Function.Surjective (extendByZeroRestrict (F := F) (p := p) 𝕜 μ hs) := fun f ↦
  ⟨_, extendByZeroRestrict_LpToLpRestrictCLM_eq_self 𝕜 hp hs h f⟩

variable (μ) in
/-- *Restriction to a set with purely infinite complement is an isometric isomorphism of $`L^p`,
$`p < \infty`.* If every measurable subset of $`s^c` has measure $`0` or $`\infty`, then extension
by zero $`L^p(\mu|_s) \to L^p(\mu)` is onto, so it is a linear isometric equivalence, whose inverse
is restriction to {lean}`s` ({forward}`TauCeti.extendByZeroRestrictEquiv_symm_apply`). -/
def extendByZeroRestrictEquiv [Fact (1 ≤ p)] (hp : p ≠ ∞) (hs : NullMeasurableSet s μ)
    (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞) :
    Lp F p (μ.restrict s) ≃ₗᵢ[𝕜] Lp F p μ :=
  .ofSurjective (extendByZeroRestrict 𝕜 μ hs) (extendByZeroRestrict_surjective 𝕜 hp hs h)

/-- The value of {name}`TauCeti.extendByZeroRestrictEquiv` is the extension by zero. -/
@[simp]
theorem extendByZeroRestrictEquiv_apply [Fact (1 ≤ p)] (hp : p ≠ ∞) (hs : NullMeasurableSet s μ)
    (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞) (f : Lp F p (μ.restrict s)) :
    extendByZeroRestrictEquiv 𝕜 μ hp hs h f = extendByZeroRestrict 𝕜 μ hs f := by
  rw [extendByZeroRestrictEquiv, LinearIsometryEquiv.coe_ofSurjective]

/-- The inverse of {name}`TauCeti.extendByZeroRestrictEquiv` is restriction to {lean}`s`. -/
@[simp]
theorem extendByZeroRestrictEquiv_symm_apply [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hs : NullMeasurableSet s μ) (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞)
    (f : Lp F p μ) :
    (extendByZeroRestrictEquiv 𝕜 μ hp hs h).symm f = LpToLpRestrictCLM α F 𝕜 μ p s f := by
  rw [LinearIsometryEquiv.symm_apply_eq, extendByZeroRestrictEquiv_apply,
    extendByZeroRestrict_LpToLpRestrictCLM_eq_self 𝕜 hp hs h]

/-- {name}`TauCeti.extendByZeroRestrictEquiv` sends a class to the indicator of its representative.
-/
theorem coeFn_extendByZeroRestrictEquiv [Fact (1 ≤ p)] (hp : p ≠ ∞) (hs : NullMeasurableSet s μ)
    (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞) (f : Lp F p (μ.restrict s)) :
    (extendByZeroRestrictEquiv 𝕜 μ hp hs h f : α → F) =ᵐ[μ] s.indicator (f : α → F) := by
  rw [extendByZeroRestrictEquiv_apply]
  exact coeFn_extendByZeroRestrict 𝕜 hs f

/-- The inverse of {name}`TauCeti.extendByZeroRestrictEquiv` keeps the original representative,
almost everywhere on {lean}`s`. -/
theorem coeFn_extendByZeroRestrictEquiv_symm [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hs : NullMeasurableSet s μ) (h : ∀ t ⊆ sᶜ, MeasurableSet t → μ t = 0 ∨ μ t = ∞)
    (f : Lp F p μ) :
    ((extendByZeroRestrictEquiv 𝕜 μ hp hs h).symm f : α → F) =ᵐ[μ.restrict s] f := by
  rw [extendByZeroRestrictEquiv_symm_apply]
  exact LpToLpRestrictCLM_coeFn 𝕜 s f

/-- *Exhaustion in $`L^p`.* Along a monotone family of open sets $`U(k)`, indexed by a directed
order, that covers a locally compact space, the part $`f - 1_{U k} f` of $`f \in L^p(\mu)` outside
$`U(k)` tends to $`0` for $`p < \infty`: a compactly supported approximation of {lean}`f` lies in
some $`U(k)`. -/
theorem tendsto_sub_castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM [TopologicalSpace α]
    [R1Space α] [WeaklyLocallyCompactSpace α] [BorelSpace α] [μ.Regular]
    [NormedSpace ℝ F] [Fact (1 ≤ p)] (hp : p ≠ ∞) {κ : Type*} [Preorder κ] [IsDirectedOrder κ]
    [Nonempty κ] {U : κ → Set α} (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : ⋃ k, U k = univ) (f : Lp F p μ) :
    Filter.Tendsto (fun k => f - castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
      (extendByZeroLpₗᵢ 𝕜 μ (hU k).nullMeasurableSet (subset_univ _)
        (LpToLpRestrictCLM α F 𝕜 μ p (U k) f))) Filter.atTop (nhds 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- Approximate `f` within `ε / 3` by a compactly supported `g`; its support lies in some `U k₀`.
  obtain ⟨g, hgc, hgle, -, hgmem⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp
    (ε := ENNReal.ofReal (ε / 3)) (by simp [hε])
  obtain ⟨k₀, hk₀⟩ := hgc.isCompact.elim_directed_cover U hU (by rw [hcover]; exact subset_univ _)
    (fun i j => (directed_of (· ≤ ·) i j).imp fun _ hk => ⟨hmono hk.1, hmono hk.2⟩)
  have hfg : ‖f - hgmem.toLp g‖ ≤ ε / 3 := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      (Filter.EventuallyEq.rfl.sub hgmem.coeFn_toLp))]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hgle
  filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
  set J := (castLpₗᵢ (𝕜 := 𝕜) (E := F) (p := p) Measure.restrict_univ).toLinearIsometry.comp
    (extendByZeroLpₗᵢ 𝕜 μ (hU k).nullMeasurableSet (subset_univ _))
  have hg : J (LpToLpRestrictCLM α F 𝕜 μ p (U k) (hgmem.toLp g)) = hgmem.toLp g := by
    refine castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero 𝕜 _ ?_
    filter_upwards [hgmem.coeFn_toLp] with x hx hxU
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxU (hmono hk (hk₀ h))
  have hsplit : f - J (LpToLpRestrictCLM α F 𝕜 μ p (U k) f) = (f - hgmem.toLp g) -
      J (LpToLpRestrictCLM α F 𝕜 μ p (U k) (f - hgmem.toLp g)) := by
    rw [map_sub, map_sub, hg]
    abel
  simp only [J, LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry,
    Function.comp_apply] at hsplit
  rw [dist_zero_right, hsplit]
  calc _ ≤ ‖f - hgmem.toLp g‖ + ‖LpToLpRestrictCLM α F 𝕜 μ p (U k) (f - hgmem.toLp g)‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    _ ≤ ε / 3 + ε / 3 := add_le_add hfg ((norm_Lp_toLp_restrict_le _ _).trans hfg)
    _ < ε := by linarith

end TauCeti

namespace MeasureTheory.Lp

open scoped ENNReal

/-- The $`L^p` norm of a representative that equals the zero extension from a measurable set
is no larger than its norm on the original set, even after restriction to another set. -/
theorem norm_le_of_ae_eq_indicator {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {s t : Set α} {p : ℝ≥0∞} (hs : MeasurableSet s)
    {u : Lp F p (μ.restrict s)} {w : Lp F p (μ.restrict t)}
    (hw : (w : α → F) =ᵐ[μ.restrict t] s.indicator u) : ‖w‖ ≤ ‖u‖ := by
  rw [Lp.norm_def w, Lp.norm_def u, eLpNorm_congr_ae hw,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    Measure.restrict_restrict hs]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_left le_rfl))

end MeasureTheory.Lp
