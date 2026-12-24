/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Flow
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Period
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Orientation
import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudoholomorphic curves in the cross summand of a symplectic suspension

Let $`\varphi` be a diffeomorphism of a Hausdorff $`\sigma`-compact smooth manifold $`M`, modelled
on a finite-dimensional space, preserving a closed two-form $`\sigma`. Let $`Y_{\varphi}` be its
smooth mapping torus, with suspension vector field $`T = \partial_t`, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry
$`\Omega = ds \land dt + \omega_v`, where $`\omega_v` is the fiber form $`\sigma_v` pulled back
along the projection $`X_{\varphi} \to Y_{\varphi}`. The second integral homology of $`X_{\varphi}`
contains the cross summand $`[S^1_s] \times H_1(Y_{\varphi}; \mathbb{Z})`.

This file classifies the compact pseudoholomorphic curves whose class lies in that summand. Let $`C`
be a compact connected boundaryless smooth surface with an orientation $`o` and an integral
fundamental class $`\mu \in H_2(C; \mathbb{Z})` ({name}`TauCeti.IsFundamentalClass`), and let
$`u : C \to X_{\varphi}` be a smooth map such that $`u_* \mu` is a cross product $`\alpha \times a`
of a class $`\alpha` of positive degree of the circle $`\mathbb{R} / \mathbb{Z}`, such as its
fundamental class, with a class $`a` of $`Y_{\varphi}`.

Pairing a closed two-form $`\beta` with $`u_* \mu` computes $`\pm \int_C u^* \beta`, with one sign
for all $`\beta`
({name}`TauCeti.exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm`), and
$`\omega_v` has zero period on cross products
({name (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero)}`closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero`).
So the vertical area $`\int_C u^* \omega_v` vanishes, and the $`\Omega`-area $`\int_C u^* \Omega` is
$`\pm` the period of $`ds \land dt` on $`\alpha \times a`. When $`C` is the torus
$`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`, oriented as the product of its circles,
and $`\mu` is its class $`[\mathbb{R} / p\mathbb{Z}] \times [\mathbb{R} / q\mathbb{Z}]`, the sign is
$`+`, by
{forward (full := TauCeti.SmoothMappingTorus.integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_addCircleProdFundamentalClass_eq)}`integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_addCircleProdFundamentalClass_eq`.

Now let $`u` be pseudoholomorphic for an almost complex structure $`j` on $`C`, positive for $`o`,
and an almost complex structure $`J` on $`X_{\varphi}` of block form along the image of $`u`
($`J \partial_s = T`, $`J` preserves the vertical subbundle $`V`, and $`\omega_v` tames $`J` on
$`V`). Since the vertical area vanishes, every tangent image of $`u` is horizontal. If $`u` is not
constant, its image is exactly the orbit torus $`(\mathbb{R} / \mathbb{Z}) \times \gamma` over one
primitive closed orbit $`\gamma` of the suspension flow, and the image determines $`\gamma`, since a
primitive closed orbit is determined by its image. When $`C` is modelled on the plane, $`u` factors
through the orbit torus by a map of positive degree $`m`, and its $`\Omega`-area is $`m d`, where
$`d` is the least period of $`\gamma`. Its integral class $`u_* \mu` is then $`\pm m` times the
class $`[\mathbb{R} / \mathbb{Z}] \times [\gamma]` of the orbit torus, by the degree formula for
fundamental classes
({name}`TauCeti.SmoothMappingTorus.exists_singularHomologyMap_orbitTorus_comp_eq_smul`): the
covering multiplicity of $`u` is its integral multiplicity over that class. If $`u` is an embedding,
it is $`\tau \circ \Phi` for the orbit torus $`\tau` and an orientation-preserving diffeomorphism
$`\Phi` of $`C` onto the parameter torus
$`(\mathbb{R} / \mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z})`, and its $`\Omega`-area is $`d`.

Together these classify the compact embedded pseudoholomorphic curves of a symplectic suspension
whose class lies in the cross summand: each is an orbit torus over a primitive closed orbit, with
$`\Omega`-area the period of the orbit and $`\omega_v`-area zero. Neither compactness of $`M` nor
nondegeneracy of $`\sigma` is needed.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothMappingTorus`.

* {forward (full := TauCeti.SmoothMappingTorus.integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq)}`integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq`:
  a closed surface whose class lies in the cross summand has zero vertical area.
* {forward (full := TauCeti.SmoothMappingTorus.exists_closedFormHomologyPeriod_wedgeTimeForm_eq_mul_integralTopForm)}`exists_closedFormHomologyPeriod_wedgeTimeForm_eq_mul_integralTopForm`:
  its $`\Omega`-area is $`\pm` the period of $`ds \land dt` on its class.
* for a torus with its product class, the $`\Omega`-area is that period:
  {forward (full := TauCeti.SmoothMappingTorus.integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_addCircleProdFundamentalClass_eq)}`integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_addCircleProdFundamentalClass_eq`.
* {forward (full := TauCeti.SmoothMappingTorus.range_eq_range_orbitTorus_of_singularHomologyMap_eq)}`range_eq_range_orbitTorus_of_singularHomologyMap_eq`:
  the image of a nonconstant pseudoholomorphic closed surface whose class lies in the cross summand
  is an orbit torus over a primitive closed orbit.
* {forward (full := TauCeti.SmoothMappingTorus.existsUnique_isPrimitive_range_eq_univ_prod_support_of_singularHomologyMap_eq)}`existsUnique_isPrimitive_range_eq_univ_prod_support_of_singularHomologyMap_eq`:
  that image is $`(\mathbb{R} / \mathbb{Z}) \times \gamma` for exactly one primitive closed orbit
  $`\gamma` of the suspension flow.
* {forward (full := TauCeti.SmoothMappingTorus.exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass)}`exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass`:
  such a surface modelled on the plane factors through the orbit torus by a map of positive degree
  $`m`, its integral class is $`\pm m` times the orbit-torus class
  $`[\mathbb{R} / \mathbb{Z}] \times [\gamma]`, and its $`\Omega`-area is $`m d`.
* {forward (full := TauCeti.SmoothMappingTorus.exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq)}`exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq`:
  an embedded one is parametrized by the orbit torus through an orientation-preserving
  diffeomorphism.
* {forward (full := TauCeti.SmoothMappingTorus.integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_injective)}`integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_injective`:
  an embedded one has $`\Omega`-area the least period of its closed orbit.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2.
* Eleny-Nicoleta Ionel and Thomas H. Parker, _Gromov invariants and symplectic maps_,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  $`S^1 \times Y_{\varphi}`).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {i k : ℕ} {α : ((singularChains ℤ).obj (TopCat.of UnitAddCircle)).homology i}
  {a : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology k}

/-! ### Areas of a closed surface in the cross summand -/

section Area

variable {E' H' C : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {o : Manifold.Orientation I' C (Fin 2)} {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
  {u : C → UnitAddCircle × SmoothMappingTorus φ}

/-- *A closed surface in the cross summand has zero vertical area.* Let {lean}`u` be a smooth map
from a compact connected oriented boundaryless surface {lean}`C` to $`X_{\varphi}`, and suppose that
the image $`u_* \mu` of an integral fundamental class {lean}`μ` of {lean}`C` is the cross product
$`\alpha \times a` of a class {lean}`α` of positive degree of the circle with a class {lean}`a` of
the mapping torus. Then the vertical area $`\int_C u^* \omega_v` vanishes. -/
theorem integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a) :
    integralTopForm o (SmoothForm.mpullback u hu
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val = 0 := by
  rw [← coe_verticalForm hσc, SmoothForm.coe_mpullback,
    ← closedFormHomologyPeriod_singularHomologyMap_eq_zero_iff
      (by rw [← o.card_eq, Fintype.card_fin]) o hμ hu, hu₂]
  exact closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero hσc h hi α a

/-- *The $`\Omega`-area of a closed surface in the cross summand is a period of $`ds \land dt` up to
sign.* Let {lean}`u` be a smooth map from a compact connected oriented boundaryless surface
{lean}`C` to $`X_{\varphi}`, and suppose that the image $`u_* \mu` of an integral fundamental class
{lean}`μ` of {lean}`C` is the cross product $`\alpha \times a` of a class {lean}`α` of positive
degree of the circle with a class {lean}`a` of the mapping torus. Then the period of the closed form
$`ds \land dt` on $`\alpha \times a` is $`s \int_C u^* \Omega` for a sign $`s = \pm1`, the sign
comparing {lean}`μ` with the orientation of {lean}`C`. -/
theorem exists_closedFormHomologyPeriod_wedgeTimeForm_eq_mul_integralTopForm
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      closedFormHomologyPeriod (wedgeTimeForm φ)
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
            (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a) =
        s * integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val := by
  obtain ⟨s, hs, hper⟩ := exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm
    (by rw [← o.card_eq, Fintype.card_fin]) o hμ hu
  refine ⟨s, hs, ?_⟩
  rw [← closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear hσc h hi, ← hu₂,
    hper, coe_suspensionClosedForm, SmoothForm.coe_mpullback]

end Area

/-- *The $`\Omega`-area of a torus in the cross summand is a period of $`ds \land dt`.* Let
{lean}`u` be a smooth map from the torus
$`\mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}`, oriented as the product of the positive
orientations of its circles, to $`X_{\varphi}`, and suppose that the image $`u_*[T]` of the class of
the torus is the cross product $`\alpha \times a` of a class {lean}`α` of positive degree of the
circle with a class {lean}`a` of the mapping torus. Then the $`\Omega`-area $`\int_T u^* \Omega` is
the period of the closed form $`ds \land dt` on $`\alpha \times a`, with no sign: the class of the
torus is positive for its product orientation. -/
theorem
    integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_addCircleProdFundamentalClass_eq
    {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
    {u : AddCircle p × AddCircle q → UnitAddCircle × SmoothMappingTorus φ}
    (hσc : σ.IsClosed) (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩
        (addCircleProdFundamentalClass p q) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a) :
    integralTopForm ((AddCircle.orientation p).prod (AddCircle.orientation q))
        (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
      closedFormHomologyPeriod (wedgeTimeForm φ)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a) := by
  rw [← coe_suspensionClosedForm hσc,
    ← closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass hu, hu₂,
    closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear hσc h hi]

/-! ### Pseudoholomorphic closed surfaces in the cross summand -/

section Pseudoholomorphic

variable [I.Boundaryless]
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  {E' H' C : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {o : Manifold.Orientation I' C (Fin 2)} {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {j : SmoothAlmostComplexStructure I' C}

/-- *A nonconstant pseudoholomorphic closed surface in the cross summand fills one orbit torus.* Let
{lean}`u` be a smooth pseudoholomorphic map from a compact connected boundaryless surface {lean}`C`,
oriented so that the frames $`(e, j e)` are positive, into $`X_{\varphi}` with an almost complex
structure of block form along the image of {lean}`u` whose vertical restriction is tamed by
$`\omega_v`. Suppose that the image $`u_* \mu` of an integral fundamental class {lean}`μ` of
{lean}`C` is the cross product $`\alpha \times a` of a class {lean}`α` of positive degree of the
circle with a class {lean}`a` of the mapping torus, and that {lean}`u` is not constant. Then for
every value $`(s, [t, x])` of {lean}`u`, the image of {lean}`u` is exactly the image
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` of the orbit torus of the primitive closed orbit
$`\gamma` through $`[0, x]`. -/
theorem range_eq_range_orbitTorus_of_singularHomologyMap_eq
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hS : ∀ c, J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c),
      J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) :
    range u = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x)) :=
  range_eq_range_orbitTorus_of_integralTopForm_eq_zero_of_mfderiv_ne_zero hu ho hhol hS hV htame
    (integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq hσc hμ hu
      h hi hu₂) hne hc

/-- *A nonconstant pseudoholomorphic closed surface in the cross summand fills the orbit torus of
exactly one primitive closed orbit.* Under the hypotheses of
{name}`range_eq_range_orbitTorus_of_singularHomologyMap_eq`, there is exactly one primitive closed
orbit $`\gamma` of the suspension flow such that the image of {lean}`u` is
$`(\mathbb{R} / \mathbb{Z}) \times \gamma`. -/
theorem existsUnique_isPrimitive_range_eq_univ_prod_support_of_singularHomologyMap_eq
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hS : ∀ c, J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c),
      J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0) :
    ∃! γ : (flow φ).ClosedOrbit, γ.IsPrimitive ∧ range u = univ ×ˢ γ.support := by
  obtain ⟨⟨t, x⟩, hz⟩ := uncurry_mk_surjective φ (u c₀).2
  have hc : (u c₀).2 = mk φ t x := hz.symm
  rw [range_eq_range_orbitTorus_of_singularHomologyMap_eq hσc hμ hu h hi hu₂ ho hhol hS hV htame
    hne hc]
  -- The vertical area vanishes, so `x` is a periodic point of `φ`.
  exact existsUnique_isPrimitive_range_orbitTorus_eq_univ_prod_support _
    (minimalPeriod_pos_of_integralTopForm_eq_zero_of_mfderiv_ne_zero hu ho hhol hS hV htame
      (integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq hσc hμ
        hu h hi hu₂) hne hc)

/-- *The oriented parametrization of an embedded pseudoholomorphic closed surface in the cross
summand.* Under the hypotheses of {name}`range_eq_range_orbitTorus_of_singularHomologyMap_eq`, let
{lean}`u` moreover be an embedding: injective, with injective differential. Let $`(s, [t, x])` be a
value of {lean}`u`, where {lean}`x` has least period {lean}`d`. Then $`u = \tau \circ \Phi` for the
orbit torus $`\tau` of {lean}`x` and a diffeomorphism
$`\Phi : C \simeq (\mathbb{R} / \mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z})` that preserves
orientation at every point, for the product of the positive orientations of the two circles. -/
theorem exists_diffeomorph_orbitTorus_comp_eq_of_singularHomologyMap_eq
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (hu₁ : Injective u) (h : i + k = 2)
    (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hS : ∀ c, J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c),
      J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
    {c : C} {t : ℝ} {x : M} {d : ℕ} [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x)
    (hc : (u c).2 = mk φ t x) (hd : minimalPeriod φ x = d) :
    ∃ Φ : C ≃ₘ⟮I', 𝓘(ℝ).prod 𝓘(ℝ)⟯ UnitAddCircle × AddCircle (d : ℝ),
      orbitTorus φ hx ∘ Φ = u ∧ ∀ c, Manifold.Orientation.IsOrientationPreservingAt o
        ((AddCircle.orientation (1 : ℝ)).prod (AddCircle.orientation (d : ℝ))) Φ c :=
  exists_diffeomorph_orbitTorus_comp_eq_of_integralTopForm_eq_zero hx hu hu₁ ho hhol hS hV htame
    (integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq hσc hμ hu
      h hi hu₂) hinj hc hd

/-- *The $`\Omega`-area of an embedded pseudoholomorphic closed surface in the cross summand.* Under
the hypotheses of {name}`range_eq_range_orbitTorus_of_singularHomologyMap_eq`, let {lean}`u`
moreover be an embedding: injective, with injective differential. Then for every value
$`(s, [t, x])` of {lean}`u`, the $`\Omega`-area of {lean}`u` is the least period of {lean}`x`, the
period of the primitive closed orbit $`\gamma` whose orbit torus
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` is the image of {lean}`u`. -/
theorem integralTopForm_mpullback_suspensionForm_of_singularHomologyMap_eq_of_injective
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (hu₁ : Injective u) (h : i + k = 2)
    (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hS : ∀ c, J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c),
      J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) :
    integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
      minimalPeriod φ x :=
  integralTopForm_mpullback_suspensionForm_of_integralTopForm_eq_zero hu hu₁ ho hhol hS hV htame
    (integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq hσc hμ hu
      h hi hu₂) hinj hc

end Pseudoholomorphic

/-! ### The covering degree of a pseudoholomorphic closed surface in the cross summand -/

section Degree

variable [I.Boundaryless]
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  {H' C : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (ℝ × ℝ) H'} [I'.Boundaryless]
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] {o : Manifold.Orientation I' C (Fin 2)}
  {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {j : SmoothAlmostComplexStructure I' C}

/-- *A nonconstant pseudoholomorphic closed surface in the cross summand covers one orbit torus, and
its class is a multiple of the orbit-torus class.* Under the hypotheses of
{name}`range_eq_range_orbitTorus_of_singularHomologyMap_eq`, with {lean}`C` modelled on the plane
$`\mathbb{R} \times \mathbb{R}`, let $`(s, [t, x])` be a value of {lean}`u`, where {lean}`x` has
least period {lean}`d`. Then $`u = \tau \circ v` for the orbit torus $`\tau` of {lean}`x` and a
smooth map $`v` of positive degree $`m` from {lean}`C` to the parameter torus
$`(\mathbb{R} / \mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z})`, oriented as the product of the
positive orientations of its circles, such that
$`u_* \mu = \pm m \cdot [\mathbb{R} / \mathbb{Z}] \times [\gamma]`, for the integral class
$`[\mathbb{R} / \mathbb{Z}] \times [\gamma]` of the orbit torus of {lean}`x`
({name}`orbitTorusHomologyClass`) and a sign comparing {lean}`μ` with {lean}`o`, and the
$`\Omega`-area of {lean}`u` is $`m d`. So the covering multiplicity of {lean}`u` is its integral
multiplicity over the class of the orbit torus of the primitive orbit through {lean}`x`. By
{name}`exists_closedFormHomologyPeriod_wedgeTimeForm_eq_mul_integralTopForm`, $`\pm m d` is also the
period of $`ds \land dt` on the class $`\alpha \times a` of {lean}`u`. -/
theorem exists_singularHomologyMap_eq_degree_smul_orbitTorusHomologyClass
    (hσc : σ.IsClosed) (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (h : i + k = 2) (hi : i ≠ 0)
    (hu₂ : ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) i k 2 h α a)
    (ho : ∀ c (b : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j J u c)
    (hS : ∀ c, J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c),
      J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ c, ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    {c₀ : C} (hne : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c₀ ≠ 0)
    {c : C} {t : ℝ} {x : M} (hc : (u c).2 = mk φ t x) {d : ℕ}
    [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x) (hd : minimalPeriod φ x = d) :
    ∃ v : C → UnitAddCircle × AddCircle (d : ℝ),
      ContMDiff I' (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v ∧ orbitTorus φ hx ∘ v = u ∧
      0 < degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v ∧
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ =
          (s * degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v) •
            orbitTorusHomologyClass hx) ∧
      integralTopForm o (SmoothForm.mpullback u hu (suspensionForm φ σ hσ)).val =
        degree o ((AddCircle.orientation 1).prod (AddCircle.orientation (d : ℝ))) v * d := by
  obtain ⟨v, hv, rfl, hpos, harea⟩ :=
    exists_degree_pos_orbitTorus_comp_eq_of_integralTopForm_eq_zero hu ho hhol hS hV htame
      (integralTopForm_mpullback_mpullback_snd_fiberForm_eq_zero_of_singularHomologyMap_eq hσc hμ
        hu h hi hu₂) hne hc hx hd
  obtain ⟨s, hs, hcls⟩ := exists_singularHomologyMap_orbitTorus_comp_eq_smul (by simp) hx o hμ
    (hv.of_le (by simp))
  exact ⟨v, hv, rfl, hpos, ⟨s, hs, hcls⟩, harea⟩

end Degree

end TauCeti.SmoothMappingTorus
