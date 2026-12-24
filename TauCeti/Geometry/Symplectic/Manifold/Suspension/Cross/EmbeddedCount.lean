/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Configuration
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.PoincareDual
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Zeta

import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's count of embedded curves in the cross classes of a symplectic suspension

Let $`\varphi` be a diffeomorphism of a surface $`M` preserving a closed two-form $`\sigma`, let
$`Y_{\varphi}` be its mapping torus and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry
$`\Omega = ds \land dt + \omega_v`. Let $`J` be an almost complex structure on $`X_{\varphi}` of
block form everywhere: $`J \partial_s = T`, $`J` preserves the vertical subbundle $`V`, and
$`\omega_v` tames the restriction of $`J` to $`V`. Taubes's weighted count $`\operatorname{Gr}_J(A)`
of embedded $`J`-holomorphic curves in a class $`A \in H_2(X_{\varphi}; \mathbb{Z})` runs over all
configurations of pairwise disjoint embedded $`J`-holomorphic images in class $`A`
({name}`TauCeti.embeddedCurveConfigurations`): its candidates are all embedded pseudoholomorphic
images $`\{S \mid \operatorname{IsEmbeddedPseudoholomorphicImage}(J, S)\}`. This file computes it in
the classes $`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` of the cross summand, for
$`c \in H_1(Y_{\varphi}; \mathbb{Z})` ({name}`TauCeti.SmoothMappingTorus.circleCrossHom`), torsion
classes included.

*Reduction to chosen orbit tori.* Let $`x(i)` be points of least periods $`d(i) > 0` such that every
periodic point of $`\varphi` lies on the orbit of some $`x(i)`. If $`\omega_v` has zero period on
$`A`, every component of a configuration of embedded curves in class $`A` is the orbit torus
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` over a closed orbit $`\gamma` of positive period
({name}`TauCeti.SmoothMappingTorus.eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`,
{name}`TauCeti.SmoothMappingTorus.minimalPeriod_pos_of_mem_embeddedCurveConfigurations`), and that
orbit passes through some $`x(i)`, so the component is the orbit torus of $`x(i)`. Hence the
configurations of embedded curves in class $`A` are exactly the configurations of the orbit tori of
the $`x(i)` (
{forward (full := TauCeti.SmoothMappingTorus.embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus)}`embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus`),
and for all weights Taubes's count in class $`A` is the count of these orbit tori
({forward}`TauCeti.SmoothMappingTorus.configurationCount_range_orbitTorus_eq`). The vertical form
has zero period on every cross class $`\chi c`
({name}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_circleCrossHom`).

*The count is the zeta function.* Let $`M` be a compact surface, $`\sigma` nondegenerate and
$`\varphi` nondegenerate up to every period, let the $`x(i)` be one point on each periodic orbit,
and let each orbit torus carry the four-twist weights of the label read off from its linearized
return map $`D(i) = d(\varphi^{[d(i)]})_{x(i)}`. The counts of the orbit tori of the $`x(i)` in the
classes $`\chi c` are the coefficients of the Euler product and of the zeta function of the closed
orbits ({name}`TauCeti.SmoothMappingTorus.configurationCount_circleCrossHom_eq_coeff_eulerProduct`,
{name}`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta`).
With the reduction above, Taubes's count of all embedded curves in the class $`\chi c` is the
coefficient at $`c` of the integral Euler product
$`\prod_i (1 - \sigma'(i) e^{[\gamma_{x(i)}]})^{-(\varepsilon(i) \sigma'(i))}`, with
$`\varepsilon(i) = \operatorname{sgn} \det(1 - D(i))` and $`\sigma' i = -1` if
$`\det(1 + D(i)) < 0`, $`\sigma' i = 1` otherwise
({forward (full := TauCeti.SmoothMappingTorus.configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct)}`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct`),
and over every $`\mathbb{Q}`-algebra the coefficient at $`c` of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) n]})_{x(i)}) \frac{e^{n [\gamma_{x(i)}]}}{n}\right)`
in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`
({forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`).
Since every closed orbit has period at least one, the count vanishes in every nonzero class $`c` of
nonpositive integral time period
({forward (full := TauCeti.SmoothMappingTorus.configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos)}`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos`).
In a class of zero vertical period off the range of $`\chi`, the count vanishes whatever the weights
({forward (full := TauCeti.SmoothMappingTorus.configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom)}`configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom`),
with no hypothesis on the periodic points.

*Pulled-back classes.* For a homological orientation of the closed three-manifold $`Y_{\varphi}` and
the product orientation of $`X_{\varphi}`, the Poincaré dual of a class
$`\operatorname{pr}_2^* \psi` pulled back from $`\psi \in H^2(Y_{\varphi}; \mathbb{Z})` is
$`-\chi(\operatorname{PD}_Y(\psi))` (
{forward (full := TauCeti.SmoothMappingTorus.secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom)}`secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom`).
So Taubes's count in the class $`\operatorname{PD}_X(\operatorname{pr}_2^* \psi)` of a pulled-back
label is the coefficient at $`-\operatorname{PD}_Y(\psi)` of the zeta function (
{forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta)}`intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta`).

These are the counts at a block almost complex structure, with the labels of the orbit tori
prescribed by their return maps. The comparison of these labels with the determinant signs of the
twisted normal operators of the orbit tori is not made here.

## Main results

* {forward (full := TauCeti.SmoothMappingTorus.embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus)}`embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus`:
  in a class of zero vertical period, the configurations of embedded curves are the configurations
  of the orbit tori of points meeting every periodic orbit.
* {forward}`TauCeti.SmoothMappingTorus.configurationCount_range_orbitTorus_eq`: so is the weighted
  count.
* {forward (full := TauCeti.SmoothMappingTorus.configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct)}`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct`,
  
  {forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`:
  Taubes's count of embedded curves in the class $`\chi c` is the coefficient at $`c` of the Euler
  product and of the zeta function of the closed orbits.
* {forward (full := TauCeti.SmoothMappingTorus.configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos)}`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos`:
  it vanishes in every nonzero class $`\chi c` of nonpositive integral time period.
* {forward (full := TauCeti.SmoothMappingTorus.configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom)}`configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom`:
  it vanishes in every class of zero vertical period off the range of $`\chi`.
* {forward (full := TauCeti.SmoothMappingTorus.secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom)}`secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom`:
  $`\operatorname{PD}_X(\operatorname{pr}_2^* \psi) = -\chi(\operatorname{PD}_Y(\psi))`.
* {forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta)}`intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta`:
  Taubes's count in the class $`\operatorname{PD}_X(\operatorname{pr}_2^* \psi)` is the coefficient
  at $`-\operatorname{PD}_Y(\psi)` of the zeta function.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
-/

public section

open Function Module Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm φ σ hσ)) q v (J q v))

/-! ### Reduction to chosen orbit tori -/

section Reduction

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hcov : ∀ y ∈ periodicPts φ, ∃ i, ∃ j, (⇑φ)^[j] (x i) = y) {hσc : σ.IsClosed}
  {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
  (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
    ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)

include hJs hJV hJtame hd hmin hcov hA in
/-- *The configurations of zero vertical period are configurations of chosen orbit tori.* Let
{lean}`J` be an almost complex structure on
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of block form everywhere with vertical
restriction tamed by $`\omega_v`, let $`\omega_v` have zero period on
$`A \in H_2(X_{\varphi}; \mathbb{Z})`, and let $`x(i)` be points of least periods $`d(i) > 0` such
that every periodic point of {lean}`φ` lies on the orbit of some $`x(i)`. Then the configurations of
embedded {lean}`J`-holomorphic curves in class {lean}`A` are exactly the configurations in class
{lean}`A` of the orbit tori $`(\mathbb{R} / \mathbb{Z}) \times \gamma_{x i}` of the $`x(i)`. -/
theorem embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus :
    embeddedCurveConfigurations J A =
      compatibleConfigurations Disjoint (embeddedCurveClass J)
        (range fun i ↦ range (orbitTorus φ (hxd i))) A := by
  ext l
  have himage (i : ι) : IsEmbeddedPseudoholomorphicImage J (range (orbitTorus φ (hxd i))) :=
    have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
    isEmbeddedPseudoholomorphicImage_range_orbitTorus (hxd i) (hmin i) fun y _ ↦ hJs y
  rw [mem_compatibleConfigurations_range_orbitTorus_iff hxd himage, iff_self_and]
  intro hl S hS
  -- A point `(s, [t, y])` of the component `S` lies over a periodic point `y`, whose orbit passes
  -- through some `x i`; so `S` is the orbit torus of `y`, which is the orbit torus of `x i`.
  obtain ⟨⟨s, z⟩, hq⟩ := ((mem_embeddedCurveConfigurations.1 hl).1 S hS).nonempty
  obtain ⟨⟨t, y⟩, rfl⟩ := uncurry_mk_surjective φ z
  obtain ⟨i, j, hj⟩ := hcov y (minimalPeriod_pos_iff_mem_periodicPts.1
    (minimalPeriod_pos_of_mem_embeddedCurveConfigurations hσc hJs hJV hJtame hA hl hS hq rfl))
  have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
  rw [eq_range_orbitTorus_of_mem_embeddedCurveConfigurations hσc hJs hJV hJtame hA hl hS hq rfl]
  exact ⟨i, (range_orbitTorus_eq_iff (hxd i) (isPeriodicPt_minimalPeriod φ y)).2 ⟨j, hj⟩⟩

include hJs hJV hJtame hd hmin hcov hA in
/-- *Taubes's count in a class of zero vertical period is a count of chosen orbit tori.* Under the
hypotheses of 
{name}`embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus`, for all weights
{lean}`w`, the weighted count of the configurations of the orbit tori of the $`x(i)` in class
{lean}`A` is the weighted count of all configurations of embedded {lean}`J`-holomorphic curves in
class {lean}`A`. -/
theorem configurationCount_range_orbitTorus_eq {R : Type*} [CommSemiring R]
    {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R} :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) A =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} A := by
  rw [configurationCount_def, configurationCount_def, ← embeddedCurveConfigurations_def,
    embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus hJs hJV hJtame hxd hd
      hmin hcov hA]

end Reduction

include hJs hJV hJtame in
/-- *Taubes's count vanishes off the cross classes.* Let {lean}`J` be an almost complex structure on
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of block form everywhere with vertical
restriction tamed by $`\omega_v`, and let $`\omega_v` have zero period on
$`A \in H_2(X_{\varphi}; \mathbb{Z})`. If {lean}`A` is not of the form
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` for a class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`,
that is ({name}`TauCeti.SmoothMappingTorus.mem_range_circleCrossHom_iff`), if its image in
$`H_2(Y_{\varphi}; \mathbb{Z})` does not vanish, then the weighted count of the configurations of
embedded {lean}`J`-holomorphic curves in class {lean}`A` vanishes, whatever the weights. -/
theorem configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom
    {R : Type*} [CommSemiring R] {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R}
    {hσc : σ.IsClosed} {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)
    (hAχ : A ∉ range (circleCrossHom φ)) :
    configurationCount Disjoint (embeddedCurveClass J) w
      {S | IsEmbeddedPseudoholomorphicImage J S} A = 0 := by
  -- Index the orbit tori by all periodic points, each with its least period.
  have hxd (y : periodicPts φ) : IsPeriodicPt φ (minimalPeriod φ y) y :=
    isPeriodicPt_minimalPeriod φ y
  have hd (y : periodicPts φ) : 0 < minimalPeriod φ y :=
    minimalPeriod_pos_of_mem_periodicPts y.property
  rw [← configurationCount_range_orbitTorus_eq hJs hJV hJtame hxd hd (fun _ ↦ rfl)
    (fun y hy ↦ ⟨⟨y, hy⟩, 0, rfl⟩) hA]
  exact configurationCount_eq_zero_of_notMem_range_circleCrossHom hxd hd (fun _ ↦ rfl)
    (fun _ y _ ↦ hJs y) hAχ

/-! ### The count in the cross classes -/

section Count

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

include hJs hJV hJtame hd hmin hrep in
/-- With one point $`x(i)` on each periodic orbit, the weighted count of the orbit tori of the
$`x(i)` in a class $`\chi c` is Taubes's count of all embedded {lean}`J`-holomorphic curves in
$`\chi c`. -/
private theorem configurationCount_range_orbitTorus_circleCrossHom_eq (hσc : σ.IsClosed)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) :=
  configurationCount_range_orbitTorus_eq hJs hJV hJtame hxd hd hmin (fun y hy ↦ (hrep y hy).exists)
    (closedFormHomologyPeriod_verticalForm_circleCrossHom hσ hσc c)

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- *Taubes's count in the class $`\chi c` is a coefficient of the Euler product of the closed
orbits.* Let {lean}`φ` be a diffeomorphism of a compact surface preserving a closed nondegenerate
two-form {lean}`σ`, nondegenerate up to every period, and let {lean}`J` be an almost complex
structure on $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of block form everywhere
with vertical restriction tamed by $`\omega_v`. Let $`x(i)` be points of least periods $`d(i) > 0`,
one on each periodic orbit of {lean}`φ`, and let the orbit torus of each $`x(i)` carry the
four-twist weights of the label read off from its linearized return map
$`D(i) = d(\varphi^{[d(i)]})_{x(i)}`, the other embedded images carrying arbitrary weights. Then for
every class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`, torsion classes included, the weighted count of
the configurations of embedded {lean}`J`-holomorphic curves in the class
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the coefficient at {lean}`c` of the Euler product
$`\prod_i (1 - \sigma'(i) e^{[\gamma_{x(i)}]})^{-(\varepsilon(i) \sigma'(i))}` of the closed orbits
in $`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)`, with
$`\varepsilon(i) = \operatorname{sgn} \det(1 - D(i))` and $`\sigma' i = -1` if
$`\det(1 + D(i)) < 0`, $`\sigma' i = 1` otherwise. -/
theorem configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct
    [CompactSpace M] (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) =
      (eulerProduct (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (fun i ↦ if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then -1 else 1)
          (fun i ↦ -(SignType.sign (LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)) *
            if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then -1 else 1))).coeff c := by
  -- Distinct `x i` lie on distinct orbits, since each periodic point lies on exactly one of them.
  have horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k := fun _ _ _ ↦
    eq_of_iterate_eq_of_existsUnique_iterate (fun k ↦ mk_mem_periodicPts (hd k) (hxd k)) hrep
  have hJ (i : ι) := fun y (_ : y ∈ range (orbitTorus φ (hxd i))) ↦ hJs y
  rw [← configurationCount_range_orbitTorus_circleCrossHom_eq hJs hJV hJtame hxd hd hmin hrep hσc c]
  exact configurationCount_circleCrossHom_eq_coeff_eulerProduct hxd hφ hd hmin horb hJ
    (areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos (hσ := hσ) (hσc := hσc)
      hxd hd hmin hJ)
    (finite_setOf_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_le (hσ := hσ)
      (hσc := hσc) hxd hφ hd hmin horb hJ)
    hE hσn hw c

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- *Taubes's count in the class $`\chi c` is a coefficient of the zeta function.* Under the
hypotheses of
{name}`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct`,
over any $`\mathbb{Q}`-algebra {lean}`K` and for every class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`,
torsion classes included, the weighted count of the configurations of embedded {lean}`J`-holomorphic
curves in the class $`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the coefficient at {lean}`c`
of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) n]})_{x(i)}) \frac{e^{n [\gamma_{x(i)}]}}{n}\right)`
of the closed orbits in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. -/
theorem
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
    [CompactSpace M] (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  have horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k := fun _ _ _ ↦
    eq_of_iterate_eq_of_existsUnique_iterate (fun k ↦ mk_mem_periodicPts (hd k) (hxd k)) hrep
  have hJ (i : ι) := fun y (_ : y ∈ range (orbitTorus φ (hxd i))) ↦ hJs y
  rw [← configurationCount_range_orbitTorus_circleCrossHom_eq hJs hJV hJtame hxd hd hmin hrep hσc c]
  exact intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta hxd hφ hd hmin horb hJ
    (areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos (hσ := hσ) (hσc := hσc)
      hxd hd hmin hJ)
    (finite_setOf_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_le (hσ := hσ)
      (hσc := hσc) hxd hφ hd hmin horb hJ)
    hE hσn hw K c

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- *Taubes's count vanishes in nonpositive period.* Under the hypotheses of

{name}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`,
the weighted count of the configurations of embedded {lean}`J`-holomorphic curves in the class
$`\chi c` vanishes for every nonzero class $`c \in H_1(Y_{\varphi}; \mathbb{Z})` of integral time
period ({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom`) at most $`0`: the orbit zeta function
is $`1` plus classes of period at least $`1`. -/
theorem configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos
    [CompactSpace M] (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : intTimePeriodHom φ c ≤ 0) (hc₀ : c ≠ 0) :
    configurationCount Disjoint (embeddedCurveClass J) w
      {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) = 0 := by
  classical
  have h :=
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
      hJs hJV hJtame hxd hφ hd hmin hrep hw hE hσc hσn ℚ c
  -- Every closed orbit has period at least `1`, and `c` has period less than `1`.
  have hmem := mem_periodFiltration.1 (orbitZeta_sub_one_mem_periodFiltration (K := ℚ)
    (N := timePeriodHom φ) (γ := fun i ↦ closedOrbitHomologyClass (hxd i)) one_pos
    (fun i ↦ by simpa using Nat.one_le_iff_ne_zero.2 (hd i).ne')
    fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
      fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) c
    (by rw [← intCast_intTimePeriodHom]; exact_mod_cast hc.trans_lt one_pos)
  rw [coeff_sub, coeff_one] at hmem
  simp only [hc₀, ↓reduceIte, sub_zero] at hmem
  exact_mod_cast h.trans hmem

end Count

/-! ### Pulled-back classes -/

section PoincareDual

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable [CompactSpace M] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] in
/-- *The Poincaré dual of a pulled-back class is a cross class.* For a homological orientation of
the closed three-manifold $`Y_{\varphi}` and the product orientation of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, the Poincaré dual in $`X_{\varphi}`
of the pullback $`\operatorname{pr}_2^* \psi` of a class $`\psi \in H^2(Y_{\varphi}; \mathbb{Z})` is
$`-\chi(\operatorname{PD}_Y(\psi)) = [\mathbb{R} / \mathbb{Z}] \times \operatorname{PD}_Y(\psi)`. -/
theorem secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (HomologicalOrientation.prod (by simp)
        ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
          oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
        (TopCat.singularCohomologyMap (TopCat.ofHom
          (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
            2 ψ) =
      -circleCrossHom φ ((TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2)
        (q := 1) rfl (oN.intFundamentalClass hN) ψ) := by
  rw [← Iso.hom_inv_id_apply (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))
      2) (HomologicalOrientation.secondPoincareDualEquiv _ _ _ _),
    oN.uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod hN]
  -- The cap product lands in `H₁(Y_φ; ℤ)` written through the singular homology functor, which is
  -- the domain of `χ` only up to unfolding, so `circleCrossHom_apply` is used as an equation.
  exact (neg_neg _).symm.trans (congrArg Neg.neg (circleCrossHom_apply _)).symm

variable {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N)
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- *Taubes's count in the Poincaré dual of a pulled-back class is a coefficient of the zeta
function.* Under the hypotheses of
{name}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`,
give the closed three-manifold $`Y_{\varphi}` a homological orientation and
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` the product orientation. Then over any
$`\mathbb{Q}`-algebra {lean}`K` and for every class $`\psi \in H^2(Y_{\varphi}; \mathbb{Z})`,
torsion classes included, the weighted count of the configurations of embedded {lean}`J`-holomorphic
curves in the class $`\operatorname{PD}_X(\operatorname{pr}_2^* \psi)` is the coefficient at
$`-\operatorname{PD}_Y(\psi)` of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) n]})_{x(i)}) \frac{e^{n [\gamma_{x(i)}]}}{n}\right)`
of the closed orbits in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. -/
theorem intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta
    (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S}
        ((HomologicalOrientation.prod (by simp)
          ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
            oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
          (TopCat.singularCohomologyMap (TopCat.ofHom
            (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
              2 ψ)) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff
        (-(TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2) (q := 1) rfl
          (oN.intFundamentalClass hN) ψ) := by
  -- Name `PD_Y(ψ)` as a class of `H₁(Y_φ; ℤ)`, the domain of `χ`: the cap product lands in the
  -- same group written through the singular homology functor, equal to it only up to unfolding.
  obtain ⟨c, hc⟩ : ∃ c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1,
      c = (TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2) (q := 1) rfl
        (oN.intFundamentalClass hN) ψ :=
    ⟨_, rfl⟩
  rw [secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom oN hN, ← hc,
    ← map_neg (circleCrossHom φ)]
  exact
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
      hJs hJV hJtame hxd hφ hd hmin hrep hw hE hσc hσn K (-c)

end PoincareDual

end TauCeti.SmoothMappingTorus
