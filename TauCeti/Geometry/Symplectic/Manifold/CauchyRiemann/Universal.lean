/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Cokernel
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Duality
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Topology.VectorBundle.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal linearized Cauchy–Riemann operator of a simple curve is onto

Let $`f : S \to N` be a smooth pseudoholomorphic map from a closed connected Riemann surface into a
manifold with a smooth almost complex structure $`J`, and $`1 < p < \infty`. Its linearized operator
$`D_f` ({name}`TauCeti.linearizedCauchyRiemannOperator`) is a smooth real Cauchy–Riemann operator on
the complex bundle $`f^*(TN, J)`, with Sobolev realization
$`D_f : W^{1,p}(S, f^*(TN, J)) \to L^p(S, \Lambda^{0,1} \otimes f^*(TN, J))`. Varying $`J` along a
section $`Y` of $`\operatorname{End}(TN)` anticommuting with $`J` changes the Cauchy–Riemann section
at $`f` by the variation form $`\frac{1}{2} Y(f) \circ df \circ j`
({name}`TauCeti.structureVariationForm`), a continuous $`(0,1)`-form
({name}`TauCeti.continuous_structureVariationForm`). The *universal linearized operator*
$`(\xi, Y) \mapsto D_f \xi + \frac{1}{2} Y(f) \circ df \circ j` is the derivative of the
Cauchy–Riemann section on the product of the maps and the almost complex structures. This file
proves that it is onto when $`f` is somewhere injective (the surjectivity step in the proof of
McDuff–Salamon, Proposition 3.2.1): the range of $`D_f` and the variation forms of the smooth
compactly supported variations of $`J` ({forward}`TauCeti.structureVariations`) span every $`L^p`
$`(0,1)`-form
({forward}`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`).
This is the surjectivity on which the Sard–Smale construction of regular almost complex structures
rests.

The metrics are those of the duality theory of real Cauchy–Riemann operators: a smooth metric on
$`TS` for which the complex structure of $`S` is orthogonal, the Riemannian volume, and on
$`f^*(TN, J)` the average over $`J` of the pulled-back smooth metric of $`N`
({name}`TauCeti.Bundle.ContinuousComplexStructure.riemannianMetric`), for which $`J` is orthogonal.

## The argument

By the duality theory of $`D_f`, the sum of its range and the variation forms is everything as soon
as every smooth $`(0,1)`-form $`\eta` with $`D_f^* \eta = 0` that is $`L^2`-orthogonal to all
variation forms vanishes
({name}`TauCeti.IsRealCauchyRiemannOperator.range_sobolevL_sup_span_eq_top`). The duality needs a
smooth metric connection on $`f^*(TN, J)`, which exists
({name}`CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible`), and the
statement does not depend on it. The vanishing of $`\eta` is the injective-point argument of
McDuff–Salamon,
{name}`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`: the
injective points of a somewhere injective curve are dense, and at each of them a variation of $`J`
localized near the image point detects $`\eta`.

## Main definitions

* {forward}`TauCeti.structureVariationSection`: the variation form of $`Y`, as a continuous section.
* {forward}`TauCeti.structureVariations`: the $`L^p` classes of the variation forms of the smooth
  compactly supported variations of $`J`.

## Main results

* {forward}`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`:
  for a somewhere injective closed curve, the universal linearized operator is onto.
* {forward}`TauCeti.span_structureVariations_eq_bot_of_mfderiv_eq_zero`: where $`df = 0` everywhere,
  the variations of $`J` span nothing, so no surjectivity is gained from them. A constant map is the
  case {forward}`TauCeti.span_structureVariations_const_eq_bot`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.2 (Proposition 3.2.1 and its proof).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (J : SmoothAlmostComplexStructure I N)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- $`f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

/-! ### The variation forms as continuous sections -/

variable (G) in
/-- The variation form $`\frac{1}{2} Y(f) \circ df \circ j` ({name}`TauCeti.structureVariationForm`)
of a smooth section {lean}`Y` of $`\operatorname{End}(TN)`, as a continuous section of the bundle of
$`f^*(TN, J)`-valued one-forms ({name}`TauCeti.continuous_structureVariationForm`). -/
def structureVariationSection
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    Cₛ^0⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z⟯ :=
  ⟨fun z ↦ structureVariationForm f J z (Y (f z)),
    contMDiff_zero_iff.2 (continuous_structureVariationForm f J G Y)⟩

@[simp]
theorem structureVariationSection_apply
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (z : S) :
    structureVariationSection f J G Y z = structureVariationForm f J z (Y (f z)) :=
  (rfl)

/-! ### The variations of $`J` as $`L^p` forms -/

variable (A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure f).Fiber) (p : ℝ≥0∞)
  [Fact (1 ≤ p)]

/-- The *variations of {lean}`J`* as $`L^p` $`(0,1)`-forms: the classes in
$`L^p(S, \Lambda^{0,1} \otimes f^*(TN, J))` of the variation forms
$`\frac{1}{2} Y(f) \circ df \circ j` ({name}`TauCeti.structureVariationSection`) of the smooth
sections $`Y` of $`\operatorname{End}(TN)` with compact support that anticommute with {lean}`J`, the
tangent vectors at {lean}`J` to the almost complex structures. Where {lean}`f` is pseudoholomorphic
these forms are of type $`(0,1)` ({name}`TauCeti.isZeroOneForm_structureVariationForm`); the set
consists of the $`L^p` $`(0,1)`-forms with the same Sobolev data as one of them. -/
def structureVariations : Set (zeroOneSobolevSections A volume p 0) :=
  {w | ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
    IsCompact Y.tsupport ∧
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (J.almostComplexStructureAt x).tangentSpace) ∧
      (w : SobolevSection A.tangentHom volume p 0) =
        SobolevSection.ofContMDiffSection A.tangentHom volume p 0
          (structureVariationSection f J G Y)}

variable {f J A p}

/-- Membership in the variations of {lean}`J`. -/
theorem mem_structureVariations {w : zeroOneSobolevSections A volume p 0} :
    w ∈ structureVariations f J A p ↔
      ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
        IsCompact Y.tsupport ∧
          (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
            (J.almostComplexStructureAt x).tangentSpace) ∧
          (w : SobolevSection A.tangentHom volume p 0) =
            SobolevSection.ofContMDiffSection A.tangentHom volume p 0
              (structureVariationSection f J G Y) :=
  Iff.rfl

/-- Where {lean}`f` is pseudoholomorphic, the variation form of a variation {lean}`Y` of {lean}`J`
is an $`L^p` $`(0,1)`-form. -/
theorem ofContMDiffSection_structureVariationSection_mem_zeroOneSobolevSections
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hYJ : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace) :
    SobolevSection.ofContMDiffSection A.tangentHom volume p 0 (structureVariationSection f J G Y) ∈
      zeroOneSobolevSections A volume p 0 :=
  ofContMDiffSection_mem_zeroOneSobolevSections fun z ↦
    isZeroOneForm_structureVariationForm (hf.isPseudoholomorphicAt z) (hYJ (f z))

/-- The $`L^p` class of the variation form of a compactly supported variation of {lean}`J` is one of
the variations of {lean}`J`. -/
theorem mk_mem_structureVariations
    {Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hYc : IsCompact Y.tsupport)
    (hYJ : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace)
    (hY : SobolevSection.ofContMDiffSection A.tangentHom volume p 0
      (structureVariationSection f J G Y) ∈ zeroOneSobolevSections A volume p 0) :
    (⟨_, hY⟩ : zeroOneSobolevSections A volume p 0) ∈ structureVariations f J A p :=
  ⟨Y, hYc, hYJ, rfl⟩

/-- *A map with vanishing differential has no nonzero variations of {lean}`J`.* If $`df = 0`
everywhere, as for a constant map, every variation form $`\frac{1}{2} Y(f) \circ df \circ j`
vanishes ({name}`TauCeti.structureVariationForm_eq_zero_of_mfderiv_eq_zero`), so the variations of
{lean}`J` are at most the zero form. -/
theorem structureVariations_subset_singleton_zero_of_mfderiv_eq_zero
    (hf : ∀ z, mfderiv 𝓘(ℝ, ℂ) I f z = 0) :
    structureVariations f J A p ⊆ {0} := by
  rintro w ⟨Y, -, -, hw⟩
  have h0 : structureVariationSection f J G Y = 0 := by
    ext z : 1
    rw [structureVariationSection_apply, structureVariationForm_eq_zero_of_mfderiv_eq_zero J (hf z),
      ContMDiffSection.coe_zero, Pi.zero_apply]
  rw [Set.mem_singleton_iff, ← Submodule.coe_eq_zero, hw, h0]
  exact map_zero _

/-- If $`df = 0` everywhere, as for a constant map, the variations of {lean}`J` span nothing: the
universal linearized operator has the range of $`D_f` alone, and no transversality is gained by
varying {lean}`J`. -/
theorem span_structureVariations_eq_bot_of_mfderiv_eq_zero
    (hf : ∀ z, mfderiv 𝓘(ℝ, ℂ) I f z = 0) :
    Submodule.span ℝ (structureVariations f J A p) = ⊥ :=
  Submodule.span_eq_bot.2 fun _ hw ↦
    structureVariations_subset_singleton_zero_of_mfderiv_eq_zero hf hw

/-- *A constant map has no variations of {lean}`J`.* For the constant map at {lean}`y`, the
variation forms $`\frac{1}{2} Y(u) \circ du \circ j` of all variations $`Y` of {lean}`J` vanish,
since $`du = 0`, so they span nothing and the universal linearized operator has the range of the
linearized operator alone. -/
theorem span_structureVariations_const_eq_bot (y : N)
    (A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure (ContMDiffMap.const y)).Fiber) :
    Submodule.span ℝ (structureVariations (ContMDiffMap.const y) J A p) = ⊥ :=
  span_structureVariations_eq_bot_of_mfderiv_eq_zero fun _ ↦ mfderiv_const

/-! ### Surjectivity of the universal operator -/

variable [I.Boundaryless] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [T2Space N] [T2Space S] [ConnectedSpace S] [MeasurableSpace S] [BorelSpace S]

/-- *The universal linearized operator of a simple closed curve is onto* (the surjectivity step in
the proof of McDuff–Salamon, Proposition 3.2.1). Let $`f : S \to N` be a smooth pseudoholomorphic
map from a closed connected Riemann surface into a boundaryless manifold with a smooth almost
complex structure {lean}`J` and a smooth metric, with a smooth metric on $`TS` for which the complex
structure $`j` of {lean}`S` is orthogonal, and let $`1 < p < \infty`. If {lean}`f` is somewhere
injective, then every $`L^p` $`(0,1)`-form with values in $`f^*(TN, J)` is $`D_f \xi` plus a finite
linear combination of variation forms $`\frac{1}{2} Y(f) \circ df \circ j` of smooth compactly
supported variations $`Y` of {lean}`J`: the range of the Sobolev realization
$`D_f : W^{1,p} \to L^p` and the variations of {lean}`J` ({name}`TauCeti.structureVariations`) span
all $`L^p` $`(0,1)`-forms. -/
theorem range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (structureVariations f J A p) = ⊤ := by
  have := A.compactSpace
  have : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞)
  -- The averaged metric of `f^*(TN, J)` is smooth, and there is a smooth metric connection.
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ E ((f : S → N) *ᵖ (TangentSpace I)) :=
    Bundle.Pullback.isContMDiffRiemannianBundle f
  have hfib := Bundle.ContinuousComplexStructure.isContMDiffRiemannianBundle_fiber
    (IB := 𝓘(ℝ, ℂ)) (V := (f : S → N) *ᵖ (TangentSpace I)) (n := ∞) G (Jf) fun z ↦
      J.contMDiffAt_pullbackComplexStructure (f := f) (n := ⊤) (f.contMDiff z)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ G (Jf).Fiber := hfib
  obtain ⟨cov, hcovs, hcov⟩ :=
    CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible
      (I := 𝓘(ℝ, ℂ)) (F := G) (V := (Jf).Fiber) (n := ⊤) (k := ∞) le_rfl
  have hD := isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf
  have hDs := contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf
  have hV := Bundle.ContinuousComplexStructure.inner_I_smul_I_smul
    (V := (f : S → N) *ᵖ (TangentSpace I)) (Jf)
  refine IsRealCauchyRiemannOperator.range_sobolevL_sup_span_eq_top (V := (Jf).Fiber) A hD
    hDs cov hp hp_top hcov hj hV fun η hη hη01 _ hηT ↦ ?_
  -- A smooth `(0,1)`-form orthogonal to every variation form vanishes, by the injective-point
  -- argument.
  refine eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero
    (μ := riemannianVolume 𝓘(ℝ, ℂ) S) hj hf hfi hη.continuous hη01 fun Y hYc hYJ ↦ ?_
  have hY := ofContMDiffSection_structureVariationSection_mem_zeroOneSobolevSections
    (A := A) (p := p) hf hYJ
  exact (zeroOneHilbertSchmidtL_ofContMDiffSection (A := A) (μ := volume) (p := p) (k := 0)
    isPositiveDensityMeasure_riemannianVolume hη.continuous hY).symm.trans
      (hηT _ (mk_mem_structureVariations hYc hYJ hY))

end TauCeti
