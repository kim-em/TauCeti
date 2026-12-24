/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Class
import TauCeti.Geometry.Symplectic.Manifold.AreaHom
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
import scripts.DocRoles

set_option doc.verso true

/-!
# Configurations of embedded curves of zero vertical period in a symplectic suspension

Let $`\varphi` be a diffeomorphism of a Hausdorff $`\sigma`-compact boundaryless smooth manifold
$`M`, modelled on a finite-dimensional space, preserving a closed two-form $`\sigma`. Let
$`Y_{\varphi}` be its smooth mapping torus, with suspension vector field $`T = \partial_t`, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}`, with $`\omega_v` the fiber form
$`\sigma_v` pulled back along the projection $`X_{\varphi} \to Y_{\varphi}`. Let $`J` be an almost
complex structure on $`X_{\varphi}` of block form everywhere: $`J \partial_s = T`, $`J` preserves
the vertical subbundle $`V`, and $`\omega_v` tames the restriction of $`J` to $`V`.

Taubes's count of embedded pseudoholomorphic curves in a class $`A \in H_2(X_{\varphi}; \mathbb{Z})`
runs over the configurations {name}`TauCeti.embeddedCurveConfigurations` of $`J` and $`A`: finite
families of pairwise disjoint embedded $`J`-holomorphic images $`S` with positive multiplicities
$`l(S)` and $`\sum l(S) \cdot [S] = A`. This file shows that if $`\omega_v` has zero period on $`A`,
then every component of every such configuration is an orbit torus
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` over a primitive closed orbit $`\gamma` of the suspension
flow ({forward}`TauCeti.SmoothMappingTorus.eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`),
and $`\gamma` has positive period
({forward}`TauCeti.SmoothMappingTorus.minimalPeriod_pos_of_mem_embeddedCurveConfigurations`). So the
configurations in class $`A` are exactly the configurations of the orbit-torus images
({forward}`TauCeti.SmoothMappingTorus.compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations`),
and the weighted count in class $`A` may be computed over the orbit tori alone
({forward}`TauCeti.SmoothMappingTorus.configurationCount_orbitTorus_eq`), whatever the weights. The
hypothesis holds on the Poincaré dual of a class pulled back from $`Y_{\varphi}`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Cycle")}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularCapLinearMap_eq_zero`).

*Proof.* The periods of a closed two-form on the classes of embedded curves are minus the integrals
over their complex-oriented parametrizing surfaces ({name}`TauCeti.EmbeddedPseudoholomorphicCurve`
{name (full := TauCeti.EmbeddedPseudoholomorphicCurve.closedFormHomologyPeriod_homologyClass_eq_neg_integralTopForm)}`closedFormHomologyPeriod_homologyClass_eq_neg_integralTopForm`).
The vertical area $`\int_{\Sigma} u^* \omega_v` of a pseudoholomorphic map is nonnegative, since
$`\omega_v` is nonnegative on complex tangent planes
({name}`TauCeti.SmoothMappingTorus.integralTopForm_mpullback_mpullback_snd_fiberForm_nonneg`). So
$`-\langle [\omega_v], A \rangle = \sum l(S) \int_{\Sigma_S} u_S^* \omega_v` is a sum of nonnegative
terms, and if it vanishes, every component has zero vertical area. An embedded curve is a smooth
immersion, and a compact immersed pseudoholomorphic curve of zero vertical area has image an orbit
torus ({name}`TauCeti.SmoothMappingTorus.range_eq_range_orbitTorus_of_integralTopForm_eq_zero`).

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothMappingTorus`.

* {forward (full := TauCeti.SmoothMappingTorus.eq_range_orbitTorus_of_mem_embeddedCurveConfigurations)}`eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`:
  if $`\omega_v` has zero period on $`A`, each component of a configuration in class $`A` is the
  orbit torus through any of its points.
* {forward (full := TauCeti.SmoothMappingTorus.minimalPeriod_pos_of_mem_embeddedCurveConfigurations)}`minimalPeriod_pos_of_mem_embeddedCurveConfigurations`:
  that orbit torus lies over a periodic point.
* {forward (full := TauCeti.SmoothMappingTorus.compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations)}`compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations`:
  the configurations in such a class are the configurations of the orbit-torus images.
* {forward (full := TauCeti.SmoothMappingTorus.configurationCount_orbitTorus_eq)}`configurationCount_orbitTorus_eq`:
  the weighted count in such a class is the count over the orbit-torus images.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893, §1 (configurations of embedded curves).
* Eleny-Nicoleta Ionel and Thomas H. Parker, _Gromov invariants and symplectic maps_,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  $`S^1 \times Y_{\varphi}`).
* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic &
  Geometric Topology 5 (2005), 301–354, Section 2 (nonnegativity of $`\omega_{\varphi}` on
  holomorphic curves and the curves on which it vanishes).
-/

public section

noncomputable section

open Set Function Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}

omit [SigmaCompactSpace M] in
/-- The vertical area $`\int_{\Sigma} u^* \omega_v` of an embedded pseudoholomorphic curve
$`u : \Sigma \to X_{\varphi}`, over $`\Sigma` with its complex orientation, is nonnegative when
{lean}`J` has block form with vertical restriction tamed by $`\omega_v`. -/
private theorem integralTopForm_verticalForm_nonneg (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (C : EmbeddedPseudoholomorphicCurve J) :
    0 ≤ integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (mpullback 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) C.toFun
        (verticalForm hσ hσc).val.val) := by
  rw [coe_verticalForm, ← SmoothForm.coe_mpullback C.toFun C.contMDiff]
  exact integralTopForm_mpullback_mpullback_snd_fiberForm_nonneg C.contMDiff
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)
    (isPseudoholomorphic_iff.1 C.isPseudoholomorphic) (fun c ↦ hJs _) (fun c ↦ hJV _)
    (fun c ↦ hJtame _)

open EmbeddedPseudoholomorphicCurve in
/-- Under the hypotheses of
{forward}`TauCeti.SmoothMappingTorus.eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`, every
component of a configuration in class {lean}`A` is the image of an embedded pseudoholomorphic curve
of zero vertical area. -/
private theorem exists_range_eq_integralTopForm_eq_zero_of_mem_embeddedCurveConfigurations
    (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)
    {l : Set (UnitAddCircle × SmoothMappingTorus φ) →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J A) {S : Set (UnitAddCircle × SmoothMappingTorus φ)}
    (hS : S ∈ l.support) :
    ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧
      integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (SmoothForm.mpullback C.toFun C.contMDiff
          (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val = 0 := by
  obtain ⟨himg, -, -⟩ := mem_embeddedCurveConfigurations.1 hl
  -- Minus the vertical period is additive, and on the class of a component it is the vertical
  -- area, which is nonnegative.
  let f := areaHom (verticalForm hσ hσc)
  have hfC (C : EmbeddedPseudoholomorphicCurve J) : f (embeddedCurveClass J (range C.toFun)) =
      integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (mpullback 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) C.toFun (verticalForm hσ hσc).val.val) := by
    rw [embeddedCurveClass_range, areaHom_homologyClass]
  have hnonneg : ∀ T ∈ {S | IsEmbeddedPseudoholomorphicImage J S},
      0 ≤ f (embeddedCurveClass J T) := fun T hT ↦ by
    obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
    exact (hfC C).symm ▸ integralTopForm_verticalForm_nonneg hσc hJs hJV hJtame C
  -- These areas, weighted by the multiplicities, add up to minus the vertical period of `A`,
  -- which is zero, so each of them vanishes.
  have hA' : f A = 0 := by rw [areaHom_apply, hA, neg_zero]
  have hfS : f (embeddedCurveClass J S) = 0 :=
    le_antisymm ((area_le_of_mem_compatibleConfigurations hnonneg
      (embeddedCurveConfigurations_def (J := J) A ▸ hl) hS).trans_eq hA')
      (hnonneg S (himg S hS))
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (himg S hS)
  rw [hfC, coe_verticalForm, ← SmoothForm.coe_mpullback C.toFun C.contMDiff] at hfS
  exact ⟨C, rfl, hfS⟩

/-- *Components of a configuration of zero vertical period are orbit tori.* Let {lean}`J` be an
almost complex structure on $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of block
form everywhere ($`J \partial_s = T`, {lean}`J` preserves the vertical subbundle $`V`) with vertical
restriction tamed by $`\omega_v`, and let $`A \in H_2(X_{\varphi}; \mathbb{Z})` be a class on which
$`\omega_v` has zero period, such as the Poincaré dual of a class pulled back from $`Y_{\varphi}`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Cycle")}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_singularCapLinearMap_eq_zero`).
Then every component {lean}`S` of a configuration of embedded {lean}`J`-holomorphic curves in class
{lean}`A` is the image $`(\mathbb{R} / \mathbb{Z}) \times \gamma` of the orbit torus of the
primitive closed orbit $`\gamma` through $`[0, x]`, for every point $`(s, [t, x])` of {lean}`S`. -/
theorem eq_range_orbitTorus_of_mem_embeddedCurveConfigurations (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)
    {l : Set (UnitAddCircle × SmoothMappingTorus φ) →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J A) {S : Set (UnitAddCircle × SmoothMappingTorus φ)}
    (hS : S ∈ l.support)
    {q : UnitAddCircle × SmoothMappingTorus φ} (hq : q ∈ S) {t : ℝ} {x : M}
    (hqx : q.2 = mk φ t x) :
    S = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x)) := by
  obtain ⟨C, rfl, h0⟩ := exists_range_eq_integralTopForm_eq_zero_of_mem_embeddedCurveConfigurations
    hσc hJs hJV hJtame hA hl hS
  -- An embedded curve is an immersion, so a component of zero vertical area fills an orbit torus.
  obtain ⟨c, rfl⟩ := hq
  exact range_eq_range_orbitTorus_of_integralTopForm_eq_zero C.contMDiff
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)
    (isPseudoholomorphic_iff.1 C.isPseudoholomorphic) (fun c ↦ hJs _) (fun c ↦ hJV _)
    (fun c ↦ hJtame _) h0 (fun c ↦ C.isImmersion.mfderiv_injective one_ne_zero c) hqx

/-- *Components of a configuration of zero vertical period lie over periodic orbits.* Under the
hypotheses of
{name}`TauCeti.SmoothMappingTorus.eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`, for every
point $`(s, [t, x])` of a component {lean}`S` of a configuration of embedded {lean}`J`-holomorphic
curves in class {lean}`A`, the point {lean}`x` is a periodic point of {lean}`φ`: its least period is
positive. So {lean}`S` is the image of an embedded orbit torus over a closed orbit of positive
period. -/
theorem minimalPeriod_pos_of_mem_embeddedCurveConfigurations (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)
    {l : Set (UnitAddCircle × SmoothMappingTorus φ) →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J A) {S : Set (UnitAddCircle × SmoothMappingTorus φ)}
    (hS : S ∈ l.support)
    {q : UnitAddCircle × SmoothMappingTorus φ} (hq : q ∈ S) {t : ℝ} {x : M}
    (hqx : q.2 = mk φ t x) :
    0 < minimalPeriod φ x := by
  obtain ⟨C, rfl, h0⟩ := exists_range_eq_integralTopForm_eq_zero_of_mem_embeddedCurveConfigurations
    hσc hJs hJV hJtame hA hl hS
  obtain ⟨c, rfl⟩ := hq
  exact minimalPeriod_pos_of_integralTopForm_eq_zero C.contMDiff
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)
    (isPseudoholomorphic_iff.1 C.isPseudoholomorphic) (fun c ↦ hJs _) (fun c ↦ hJV _)
    (fun c ↦ hJtame _) h0 (fun c ↦ C.isImmersion.mfderiv_injective one_ne_zero c) hqx

/-- *The configurations of zero vertical period are configurations of orbit tori.* Let {lean}`J` be
an almost complex structure on $`X_{\varphi}` of block form everywhere with vertical restriction
tamed by $`\omega_v`, and let $`\omega_v` have zero period on $`A \in H_2(X_{\varphi}; \mathbb{Z})`.
Then the configurations of embedded {lean}`J`-holomorphic curves in class {lean}`A` are exactly the
configurations in class {lean}`A` whose components are images of orbit tori
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` of primitive closed orbits $`\gamma`. -/
theorem compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0) :
    compatibleConfigurations Disjoint (embeddedCurveClass J)
      {S ∈ {S | IsEmbeddedPseudoholomorphicImage J S} |
        ∃ x : M, S = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x))} A =
      embeddedCurveConfigurations J A := by
  rw [embeddedCurveConfigurations_def]
  refine compatibleConfigurations_eq_of_forall_support_subset (fun _ hS ↦ hS.1) fun l hl S hS ↦ ?_
  rw [← embeddedCurveConfigurations_def] at hl
  have hSimg := (mem_embeddedCurveConfigurations.1 hl).1 S hS
  -- Every point of `S` has the form `(s, [t, x])`.
  obtain ⟨⟨s, y⟩, hq⟩ := hSimg.nonempty
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  exact ⟨hSimg, x,
    eq_range_orbitTorus_of_mem_embeddedCurveConfigurations hσc hJs hJV hJtame hA hl hS hq rfl⟩

/-- *The count in a class of zero vertical period runs over orbit tori.* Let {lean}`J` be an almost
complex structure on $`X_{\varphi}` of block form everywhere with vertical restriction tamed by
$`\omega_v`, and let $`\omega_v` have zero period on $`A \in H_2(X_{\varphi}; \mathbb{Z})`. Then for
all weights {lean}`w`, the weighted count of the configurations of embedded {lean}`J`-holomorphic
curves in class {lean}`A` equals the weighted count of the configurations of the orbit-torus images
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` in class {lean}`A`. -/
theorem configurationCount_orbitTorus_eq {R : Type*} [CommSemiring R]
    {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R} (hσc : σ.IsClosed)
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0) :
    configurationCount Disjoint (embeddedCurveClass J) w
      {S ∈ {S | IsEmbeddedPseudoholomorphicImage J S} |
        ∃ x : M, S = range (orbitTorus φ (isPeriodicPt_minimalPeriod φ x))} A =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} A := by
  rw [configurationCount_def, configurationCount_def,
    compatibleConfigurations_orbitTorus_eq_embeddedCurveConfigurations hσc hJs hJV hJtame hA,
    embeddedCurveConfigurations_def]

end TauCeti.SmoothMappingTorus
