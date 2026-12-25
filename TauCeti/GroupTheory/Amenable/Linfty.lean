/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Finite
public import TauCeti.MeasureTheory.Function.Lp.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Function.Lp.AddContent
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.Group.UCB.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant means on $`L^\infty` and invariant means on {forward_lean (ns := TauCeti.Mean)}`UCB`

Let $`\mu` be a left-invariant measure on the Borel sets of a topological group $`G`, for instance a
left Haar measure. Taking almost-everywhere classes, $`f \mapsto [f]`, is a positive linear map
$`\operatorname{UCB}(G) \to L^\infty(G, \mu)` which sends $`1` to $`1` and intertwines the left
translations $`L_g(f) = f(g^{-1} \cdot \cdot)` on both sides
({name}`BoundedContinuousFunction.toLpTop`, {name}`MeasureTheory.Lp.leftTranslation_toLpTop`). When
$`\mu` is positive on nonempty open sets, as Haar measures are, it is moreover isometric
({name}`BoundedContinuousFunction.norm_toLpTop`).

Consequently a positive linear functional $`M` on $`L^\infty(G, \mu)` with $`M(1) = 1` restricts to
a mean $`f \mapsto M [f]` on $`\operatorname{UCB}(G)` ({forward}`TauCeti.Mean.ofLpTop`), and this
mean is left invariant when $`M` is. So a topological group is amenable as soon as $`L^\infty` of
some left-invariant measure carries a left-invariant mean; this is one implication of the
characterization of amenable locally compact groups by invariant means on Haar $`L^\infty`. Such
functionals correspond to finitely additive probabilities on the Borel sets vanishing on $`\mu`-null
sets ({module}`TauCeti.MeasureTheory.Function.Lp.AddContent`), so a left-invariant such probability
also makes $`G` amenable. For the counting measure no nonempty Borel set is null, so any
left-invariant finitely additive probability on the Borel sets suffices.

On a discrete group, conversely, every mean on $`\operatorname{UCB}(G)` arises in this way, from
exactly one functional ({forward}`TauCeti.Mean.lpTopEquiv`), whenever $`\mu` charges every point
($`\mu` satisfies {name}`MeasureTheory.Measure.IsOpenPosMeasure`): then every essentially bounded
function is bounded, so taking classes identifies $`\operatorname{UCB}(G)`, which is all bounded
functions, with $`L^\infty(G, \mu)` ({name}`BoundedContinuousFunction.toLpTopLinearIsometryEquiv`).
The correspondence preserves left invariance. Hence a discrete group is amenable exactly when
$`L^\infty` of a Haar measure, or of any left-invariant measure charging every point, carries a
left-invariant mean ({forward}`TauCeti.amenable_iff_exists_lpTop_invariant`). This is the
characterization of amenable locally compact groups by invariant means on Haar $`L^\infty`, in the
discrete case.

Whether $`L^\infty(G, \mu)` carries such an invariant functional depends only on the null sets of
$`\mu`: the classes of essentially bounded functions for measures with the same null sets
correspond, compatibly with order, the constant one and left translation. In particular it is
unchanged by multiplying $`\mu` by a nonzero constant, and on a locally compact group it does not
depend on the choice of regular Haar measure.

For a Borel probability measure $`\mu`, integration $`\varphi \mapsto \int \varphi(x) \, d\mu(x)` is
a normalized positive functional on $`L^\infty(G, \mu)`
({name}`MeasureTheory.Lp.integralPositiveLinearMap`), left invariant when $`\mu` is. Its restriction
to $`\operatorname{UCB}(G)` is the mean $`f \mapsto \int f(x) \, d\mu(x)`
({forward}`TauCeti.Mean.integral`). For a compact group, the normalized Haar measure
{name}`TauCeti.haarProb` of $`G` is such a measure. Hence every compact topological group is
amenable, for its given topology. On a finite group, with any group topology, the Haar mean is the
normalized counting mean $`f \mapsto \left(\sum_x f(x)\right) / |G|`, since that is the only
left-invariant mean ({name}`TauCeti.Mean.IsLeftInvariant.eq_uniform`).

## Main definitions

* {forward}`TauCeti.Mean.ofLpTop` applied to $`M` and $`hM`: the restriction $`f \mapsto M [f]` of a
  normalized positive functional on $`L^\infty` to a mean on $`\operatorname{UCB}(G)`.
* the equivalence {forward}`TauCeti.Mean.lpTopEquiv` for $`\mu`: on a discrete group, the bijection
  between means on $`\operatorname{UCB}(G)` and normalized positive functionals on
  $`L^\infty(G, \mu)`, inverse to {forward}`TauCeti.Mean.ofLpTop`.
* the mean {forward}`TauCeti.Mean.integral` for $`\mu`: integration against a Borel probability
  measure, as a mean on $`\operatorname{UCB}(G)`.

## Main results

* {forward}`TauCeti.Mean.isLeftInvariant_ofLpTop`: the restriction of a left-invariant functional is
  a left-invariant mean.
* {forward}`TauCeti.Amenable.of_lpTop`: a topological group with a left-invariant normalized
  positive functional on $`L^\infty` of a left-invariant measure is amenable.
* {forward}`TauCeti.Amenable.of_addContent`: a topological group with a left-invariant finitely
  additive probability on its Borel sets is amenable.
* {forward}`TauCeti.Mean.isLeftInvariant_iff_lpTopEquiv`: on a discrete group, a mean is left
  invariant exactly when the corresponding functional on $`L^\infty` is.
* {forward}`TauCeti.amenable_iff_exists_lpTop_invariant`: a discrete group is amenable exactly when
  $`L^\infty` of a left-invariant measure charging every point carries a left-invariant mean.
* {forward}`TauCeti.Mean.isLeftInvariant_integral`: integration against a left-invariant probability
  measure is a left-invariant mean.
* {forward}`TauCeti.exists_lpTop_invariant_of_absolutelyContinuous`: such a functional for $`\mu`
  gives one for every left-invariant $`\nu` with $`\mu \ll \nu`.
* {forward}`TauCeti.exists_lpTop_invariant_smul_iff`,
  {forward}`TauCeti.exists_lpTop_invariant_iff_of_regular`: existence is unchanged by scaling
  $`\mu`, and is the same for all regular Haar measures.
* {forward}`TauCeti.Amenable.of_compactSpace`: every compact topological group is amenable.
* {forward}`TauCeti.Mean.integral_haarProb`: on a finite group, integration against normalized Haar
  measure is the uniform mean.

## References

* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, Appendix G, in particular Theorem
  G.3.1 for the comparison of means on {forward_lean (ns := TauCeti.Mean)}`UCB` and on $`L^\infty`.
-/

public section

noncomputable section

open MeasureTheory BoundedContinuousFunction
open scoped ENNReal BoundedContinuousFunction Pointwise

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G}

namespace Mean

/-- The restriction $`f \mapsto M [f]` of a positive linear functional {lean}`M` on
$`L^\infty(G, \mu)` with {lean}`M 1 = 1` to a mean on {lean}`UCB G`, where $`[f]` is the
almost-everywhere class of $`f`. -/
def ofLpTop (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) (hM : M 1 = 1) : Mean G :=
  mk₀ (M.toLinearMap ∘ₗ (toLpTop μ ℝ).toLinearMap ∘ₗ (ucb G).val.toLinearMap)
    (fun f hf => M.map_nonneg (by simpa using toLpTop_mono μ (f := 0) hf))
    (by simpa using hM)

/-- The restricted mean evaluates {lean}`M` on the class of {lean}`f` in $`L^\infty`. -/
@[simp]
theorem ofLpTop_apply (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) (hM : M 1 = 1) (f : UCB G) :
    ofLpTop M hM f = M (toLpTop μ ℝ (f : G →ᵇ ℝ)) :=
  mk₀_apply ..

/-- If a normalized positive functional on $`L^\infty(G, \mu)` is invariant under left translation,
so is its restriction to {lean}`UCB G`. -/
theorem isLeftInvariant_ofLpTop [μ.IsMulLeftInvariant] {M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ}
    (hM : M 1 = 1) (h : ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ) :
    (Mean.ofLpTop M hM).IsLeftInvariant := by
  refine isLeftInvariant_iff.2 fun g f => ?_
  rw [ofLpTop_apply, ofLpTop_apply, UCB.coe_leftTranslation, ← Lp.leftTranslation_toLpTop, h]

variable (μ) in
/-- Integration against a Borel probability measure {lean}`μ`, $`f \mapsto \int f(x) \, d\mu(x)`, as
a mean on {lean}`UCB G`. It is the restriction to {lean}`UCB G` of integration against {lean}`μ` on
$`L^\infty(G, \mu)`. -/
def integral [IsProbabilityMeasure μ] : Mean G :=
  ofLpTop (Lp.integralPositiveLinearMap μ ∞) (by simp)

/-- The integration mean integrates a function in {lean}`UCB G` against {lean}`μ`. -/
@[simp]
theorem integral_apply [IsProbabilityMeasure μ] (f : UCB G) :
    integral μ f = ∫ x, (f : G →ᵇ ℝ) x ∂μ := by
  rw [integral, ofLpTop_apply, Lp.integralPositiveLinearMap_apply]
  exact integral_congr_ae (coeFn_toLpTop μ (𝕜 := ℝ) (f : G →ᵇ ℝ))

/-- Integration against a Dirac mass is evaluation at its point. -/
@[simp]
theorem integral_dirac (x : G) : integral (Measure.dirac x) = eval G x :=
  ext fun f => by
    rw [integral_apply, eval_apply, integral_dirac' _ _ (f : G →ᵇ ℝ).continuous.stronglyMeasurable]

/-- Integration against a left-invariant probability measure is a left-invariant mean. -/
theorem isLeftInvariant_integral [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    (integral μ).IsLeftInvariant :=
  isLeftInvariant_ofLpTop _ fun g φ => by simp

end Mean

/-- A topological group is amenable if, for some left-invariant measure {lean}`μ` on its Borel sets,
$`L^\infty(G, \mu)` carries a positive linear functional {lean}`M` with {lean}`M 1 = 1` which is
invariant under left translation. -/
theorem Amenable.of_lpTop [μ.IsMulLeftInvariant] (M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ) (hM : M 1 = 1)
    (h : ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ) : Amenable G :=
  (amenable_iff G).2 ⟨Mean.ofLpTop M hM, Mean.isLeftInvariant_ofLpTop hM h⟩

/-- A topological group is amenable if there is a left-invariant finitely additive probability
{lean}`ν` on its Borel sets. -/
theorem Amenable.of_addContent
    (ν : AddContent ℝ {s : Set G | MeasurableSet s}) (hν₀ : ∀ s, MeasurableSet s → 0 ≤ ν s)
    (hν₁ : ν Set.univ = 1) (hν : ∀ (g : G) s, MeasurableSet s → ν (g • s) = ν s) :
    Amenable G := by
  have hνμ : ∀ s, MeasurableSet s → (Measure.count : Measure G) s = 0 → ν s = 0 :=
    fun s _ hs ↦ by rw [Measure.count_eq_zero_iff.1 hs, addContent_empty]
  refine Amenable.of_lpTop (μ := Measure.count) (PositiveLinearMap.ofAddContentLpTop ν hν₀ hνμ)
    (by simpa using hν₁)
    ((PositiveLinearMap.forall_apply_leftTranslation_eq_iff _).2 fun g s hs => ?_)
  rw [PositiveLinearMap.toAddContentLpTop_ofAddContentLpTop_apply _ _ hs,
    PositiveLinearMap.toAddContentLpTop_ofAddContentLpTop_apply _ _ (hs.const_smul g), hν g s hs]

section Discrete

variable [DiscreteTopology G] [μ.IsOpenPosMeasure]

namespace Mean

variable (μ) in
/-- On a discrete group, means on {lean}`UCB G` correspond to positive linear functionals $`M` on
$`L^\infty(G, \mu)` with $`M(1) = 1`, for any measure {lean}`μ` charging every point. A mean $`m`
corresponds to $`[f] \mapsto m f`, and the inverse is the restriction {name}`TauCeti.Mean.ofLpTop`.
-/
def lpTopEquiv : Mean G ≃ {M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ // M 1 = 1} where
  toFun m := ⟨{
      toLinearMap := m.toPositiveLinearMap.toLinearMap ∘ₗ ((UCB.discreteLinearIsometryEquiv G).trans
        (toLpTopLinearIsometryEquiv μ ℝ)).symm.toLinearEquiv.toLinearMap
      monotone' := fun _ _ h => OrderHomClass.mono m (by simpa using h) },
    (congrArg m (by simp)).trans m.map_one⟩
  invFun M := ofLpTop M.val M.property
  left_inv m := ext fun f => (ofLpTop_apply _ _ f).trans
    (congrArg m (by simpa using (UCB.discreteAlgEquiv G).symm_apply_apply f))
  right_inv M := Subtype.ext (PositiveLinearMap.ext fun φ =>
    (ofLpTop_apply M.val M.property _).trans (congrArg M.val (by simp)))

/-- The functional corresponding to a mean {lean}`m` evaluates {lean}`m` on the bounded function
representing a class in $`L^\infty`. -/
theorem lpTopEquiv_apply (m : Mean G) (φ : Lp ℝ ∞ μ) :
    (lpTopEquiv μ m).val φ =
      m ((UCB.discreteAlgEquiv G).symm ((toLpTopLinearIsometryEquiv μ ℝ).symm φ)) :=
  congrArg m (by simp)

/-- The functional corresponding to a mean {lean}`m` takes the value $`m(f)` at the class of
{lean}`f`. -/
@[simp]
theorem lpTopEquiv_apply_toLpTop (m : Mean G) (f : G →ᵇ ℝ) :
    (lpTopEquiv μ m).val (toLpTop μ ℝ f) = m ((UCB.discreteAlgEquiv G).symm f) := by
  rw [lpTopEquiv_apply, toLpTopLinearIsometryEquiv_symm_toLpTop]

/-- The mean corresponding to a normalized positive functional on $`L^\infty` is its restriction. -/
@[simp]
theorem lpTopEquiv_symm_apply (M : {M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ // M 1 = 1}) :
    (lpTopEquiv μ).symm M = ofLpTop M.val M.property :=
  (rfl)

/-- The correspondence between means on a discrete group and normalized positive functionals on
$`L^\infty(G, \mu)` preserves and reflects left invariance. -/
theorem isLeftInvariant_iff_lpTopEquiv [μ.IsMulLeftInvariant] {m : Mean G} :
    m.IsLeftInvariant ↔
      ∀ g φ, (lpTopEquiv μ m).val (Lp.leftTranslation μ ∞ ℝ g φ) = (lpTopEquiv μ m).val φ := by
  refine ⟨fun hm g φ => ?_, fun h => ?_⟩
  · obtain ⟨f, rfl⟩ := toLpTop_surjective μ (𝕜 := ℝ) φ
    rw [Lp.leftTranslation_toLpTop, lpTopEquiv_apply_toLpTop, lpTopEquiv_apply_toLpTop,
      UCB.discreteAlgEquiv_symm_compContinuous_mulLeft, hm.apply_leftTranslation]
  · rw [← (lpTopEquiv μ).symm_apply_apply m, lpTopEquiv_symm_apply]
    exact isLeftInvariant_ofLpTop _ h

end Mean

variable (μ) in
/-- A discrete group is amenable exactly when, for a left-invariant measure {lean}`μ` charging every
point (for instance a Haar measure), $`L^\infty(G, \mu)` carries a left-invariant positive linear
functional $`M` with $`M(1) = 1`. -/
theorem amenable_iff_exists_lpTop_invariant [μ.IsMulLeftInvariant] :
    Amenable G ↔ ∃ M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ, M 1 = 1 ∧
      ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ := by
  refine ⟨fun h => ?_, fun ⟨M, hM, h⟩ => Amenable.of_lpTop M hM h⟩
  obtain ⟨m, hm⟩ := (amenable_iff G).1 h
  exact ⟨(Mean.lpTopEquiv μ m).val, (Mean.lpTopEquiv μ m).property,
    Mean.isLeftInvariant_iff_lpTopEquiv.1 hm⟩

end Discrete

end TauCeti

namespace TauCeti

/-! ### Independence of the measure within its class -/

section AbsolutelyContinuous

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ ν : Measure G}
  [μ.IsMulLeftInvariant] [ν.IsMulLeftInvariant]

/-- Let $`\mu \ll \nu` be left-invariant measures on a group. If $`L^\infty(G, \mu)` carries a
left-invariant positive linear functional $`M` with $`M(1) = 1`, then so does $`L^\infty(G, \nu)`:
send a {lean}`ν`-class to its {lean}`μ`-class and apply $`M`. -/
theorem exists_lpTop_invariant_of_absolutelyContinuous (h : μ ≪ ν)
    (hμ : ∃ M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ, M 1 = 1 ∧
      ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ) :
    ∃ M : Lp ℝ ∞ ν →ₚ[ℝ] ℝ, M 1 = 1 ∧ ∀ g φ, M (Lp.leftTranslation ν ∞ ℝ g φ) = M φ := by
  obtain ⟨M, hM₁, hM⟩ := hμ
  let T : Lp ℝ ∞ ν →L[ℝ] Lp ℝ ∞ μ := Lp.linftyOfAbsolutelyContinuous ℝ h
  let M' : Lp ℝ ∞ ν →ₚ[ℝ] ℝ :=
    { M.toLinearMap ∘ₗ (T : Lp ℝ ∞ ν →ₗ[ℝ] Lp ℝ ∞ μ) with
      monotone' := fun _ _ hφψ => M.monotone' (Lp.linftyOfAbsolutelyContinuous_mono h hφψ) }
  -- `M'` is built as a structure, so its evaluation is `M ∘ T` by definition.
  have hM' (φ : Lp ℝ ∞ ν) : M' φ = M (T φ) := rfl
  refine ⟨M', ?_, fun g φ => ?_⟩
  · rw [hM', Lp.linftyOfAbsolutelyContinuous_one, hM₁]
  · rw [hM', hM', ← Lp.leftTranslation_linftyOfAbsolutelyContinuous, hM]

/-- For left-invariant measures {lean}`μ` and {lean}`ν` on a group with the same null sets,
$`L^\infty(G, \mu)` carries a left-invariant positive linear functional taking the value $`1` at
$`1` if and only if $`L^\infty(G, \nu)` does. -/
theorem exists_lpTop_invariant_congr (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    (∃ M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ, M 1 = 1 ∧ ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ) ↔
      ∃ M : Lp ℝ ∞ ν →ₚ[ℝ] ℝ, M 1 = 1 ∧
        ∀ g φ, M (Lp.leftTranslation ν ∞ ℝ g φ) = M φ :=
  ⟨exists_lpTop_invariant_of_absolutelyContinuous hμν,
    exists_lpTop_invariant_of_absolutelyContinuous hνμ⟩

/-- The existence of a left-invariant positive linear functional on $`L^\infty(G, \mu)` taking the
value $`1` at $`1` is unchanged when {lean}`μ` is multiplied by a nonzero constant. -/
theorem exists_lpTop_invariant_smul_iff {c : ℝ≥0∞} (hc : c ≠ 0) :
    (∃ M : Lp ℝ ∞ (c • μ) →ₚ[ℝ] ℝ, M 1 = 1 ∧
      ∀ g φ, M (Lp.leftTranslation (c • μ) ∞ ℝ g φ) = M φ) ↔
      ∃ M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ, M 1 = 1 ∧
        ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ :=
  exists_lpTop_invariant_congr Measure.smul_absolutelyContinuous
    (Measure.absolutelyContinuous_smul hc)

end AbsolutelyContinuous

/-- On a locally compact group, the existence of a left-invariant positive linear functional on Haar
$`L^\infty` taking the value $`1` at $`1` does not depend on the choice of regular Haar measure. -/
theorem exists_lpTop_invariant_iff_of_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure] [μ.Regular] [ν.Regular] :
    (∃ M : Lp ℝ ∞ μ →ₚ[ℝ] ℝ, M 1 = 1 ∧ ∀ g φ, M (Lp.leftTranslation μ ∞ ℝ g φ) = M φ) ↔
      ∃ M : Lp ℝ ∞ ν →ₚ[ℝ] ℝ, M 1 = 1 ∧
        ∀ g φ, M (Lp.leftTranslation ν ∞ ℝ g φ) = M φ := by
  refine exists_lpTop_invariant_congr ?_ ?_
  · rw [Measure.isMulLeftInvariant_eq_smul_of_regular μ ν]
    exact Measure.smul_absolutelyContinuous
  · rw [Measure.isMulLeftInvariant_eq_smul_of_regular ν μ]
    exact Measure.smul_absolutelyContinuous

end TauCeti

namespace TauCeti

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every compact topological group is amenable: integration against normalized Haar measure is
a left-invariant mean on {lean}`UCB G`. -/
instance (priority := 100) Amenable.of_compactSpace [CompactSpace G] : Amenable G := by
  borelize G
  exact (amenable_iff G).2 ⟨Mean.integral (haarProb G), Mean.isLeftInvariant_integral⟩

variable [MeasurableSpace G] [BorelSpace G]

/-- On a finite group, with any group topology, integration against normalized Haar measure is
the normalized counting mean $`f \mapsto \left(\sum_x f(x)\right) / |G|`. -/
theorem Mean.integral_haarProb [Finite G] : integral (haarProb G) = uniform G :=
  isLeftInvariant_integral.eq_uniform

end TauCeti
