/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Zeta
public import TauCeti.Geometry.Symplectic.Manifold.AreaHom
public import TauCeti.Geometry.Symplectic.Manifold.FixedPoint
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Period
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.EmbeddedTorus
import TauCeti.Dynamics.PeriodicPts.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted count of the embedded orbit tori of a symplectic suspension

Let $`\varphi` be a diffeomorphism of a surface $`M` preserving a closed nondegenerate two-form
$`\sigma`, nondegenerate up to every period, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` be its symplectic suspension, with
$`\Omega = ds \land dt + \omega_v` ({name}`TauCeti.SmoothMappingTorus.suspensionClosedForm`). For an
almost complex structure $`J` on $`X_{\varphi}` with $`J \partial_s = T` along the orbit tori, the
image $`(\mathbb{R} / \mathbb{Z}) \times \gamma` of the orbit torus of a point of least period $`d`
is an embedded $`J`-holomorphic image, a candidate of Taubes's weighted count of embedded curves
({name}`TauCeti.SmoothMappingTorus.isEmbeddedPseudoholomorphicImage_range_orbitTorus`), and its
class in $`H_2(X_{\varphi}; \mathbb{Z})` is minus the class of the parametrized orbit torus
({name}`TauCeti.SmoothMappingTorus.uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus`).

This file runs the zeta assembly of
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Zeta` on these actual candidates, with
their actual classes in $`H_2(X_{\varphi}; \mathbb{Z})`, rather than on an abstract index with
abstract classes.

*The area.* With the orientation conventions of singular homology used here, the class of an
embedded orbit torus has negative $`\Omega`-period: the parametrized orbit torus of a point of
period $`d` has $`\Omega`-period $`d` on its class $`[\mathbb{R} / \mathbb{Z}] \times [\gamma]`
({name (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass)}`SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass`),
and the class of the embedded image is minus that class. The area of a class
$`A \in H_2(X_{\varphi}; \mathbb{Z})` is therefore taken to be $`-\langle[\Omega], A\rangle`, the
area homomorphism {name}`TauCeti.areaHom` of $`\Omega`, and the embedded orbit torus over a point of
least period $`d` has area $`d`
({forward}`TauCeti.SmoothMappingTorus.areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus`).
This area is the period along which the counts of all classes are collected into a Novikov series.

*The candidates.* Let $`x(i)` be points on distinct periodic orbits of $`\varphi`, of least period
$`d(i)` (the family need not exhaust the periodic orbits), so that no $`x(i)` lies on the orbit of
another. The orbit tori of the $`x(i)` are pairwise disjoint, and distinct orbits give distinct
images. They have positive area, and when $`M` is compact only finitely many of them have area below
each bound
({forward (full := TauCeti.SmoothMappingTorus.finite_setOf_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_le)}`finite_setOf_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_le`),
which is what the generating series below needs. A configuration of these candidates in a class $`A`
is exactly a configuration of embedded $`J`-holomorphic images in class $`A`
({name}`TauCeti.embeddedCurveConfigurations`) all of whose components are orbit tori of the $`x(i)`
({forward}`TauCeti.SmoothMappingTorus.mem_compatibleConfigurations_range_orbitTorus_iff`).

*The count.* Let each orbit torus carry the four-twist weights {name}`TauCeti.torusWeight` of the
label read off from the linearized return map $`D(i) = d(\varphi^{[d(i)]})_{x(i)}` of its orbit:
$`\sigma = +` when $`\det(1 - D(i)) > 0`, and the number of negative twisted signs is $`1` when
$`\det(1 + D(i)) < 0` and $`0` otherwise. Then the generating series
$`\sum_A \operatorname{Gr}(A) e^A` of the weighted counts of these configurations, a Novikov series
on $`H_2(X_{\varphi}; \mathbb{Z})` along the area, is the product over the orbits of the local
series of the orbit tori substituted at $`t = e^{[C_i]}`, for the classes $`[C_i]` of the embedded
tori
({forward}`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries`).
It is therefore the integral Euler product
({forward}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`),
and over any $`\mathbb{Q}`-algebra the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) n]})_{x(i)}) e^{n [C_i]} / n\right)`
({forward}`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus`),
whose signs are the local Lefschetz indices of the periodic points.

That the weights of the actual orbit tori, defined from the determinant signs of their twisted
normal operators, are the weights of these labels is a separate comparison, and so is the
statement that the configurations in a class with zero $`\omega_v`-period consist of orbit tori. The
weights here are an input on the candidates and are arbitrary elsewhere.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus`:
  the embedded orbit torus of a point of least period $`d` has area $`d`.
* {forward}`TauCeti.SmoothMappingTorus.mem_compatibleConfigurations_range_orbitTorus_iff`: the
  configurations of the orbit tori are the configurations of embedded curves made of orbit tori.
* {forward}`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries`:
  the generating series of their weighted counts is the product of their local series.
* {forward}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`,
  {forward}`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus`:
  it is the integral Euler product and the orbit zeta function.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
-/

public section

noncomputable section

open Filter Function Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}

/-! ### The area of classes of curves -/

variable {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {hσc : σ.IsClosed}
variable {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
  (UnitAddCircle × SmoothMappingTorus φ)}

/-- *The area of an embedded orbit torus is its period.* Let {lean}`x` be a periodic point of
{lean}`φ` of least period $`d > 0`, and {lean}`J` an almost complex structure on
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` sending $`\partial_s` to the suspension vector field
$`T` along the orbit torus of {lean}`x`. Then the class of the embedded {lean}`J`-holomorphic image
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` of the orbit torus has area {lean}`d`. -/
theorem areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus [I.Boundaryless]
    {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x) (hd : 0 < d) (hmin : minimalPeriod φ x = d)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J (range (orbitTorus φ hx))) = d := by
  have : Fact (0 < (d : ℝ)) := ⟨Nat.cast_pos.2 hd⟩
  rw [areaHom_apply, uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx hmin hJ,
    map_neg, closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass, neg_neg]

/-! ### The orbit tori of a family of periodic orbits -/

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
include hxd in
/-- *Configurations of orbit tori are configurations of embedded curves.* If the orbit tori of the
points $`x(i)` are embedded {lean}`J`-holomorphic images, a multiplicity assignment is a
configuration of these orbit tori in class {lean}`A` exactly when it is a configuration of embedded
{lean}`J`-holomorphic images in class {lean}`A` all of whose components are orbit tori of the
$`x(i)`.
-/
theorem mem_compatibleConfigurations_range_orbitTorus_iff
    (himage : ∀ i, IsEmbeddedPseudoholomorphicImage J (range (orbitTorus φ (hxd i))))
    {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    {l : Set (UnitAddCircle × SmoothMappingTorus φ) →₀ ℕ} :
    l ∈ compatibleConfigurations Disjoint (embeddedCurveClass J)
        (range fun i ↦ range (orbitTorus φ (hxd i))) A ↔
      l ∈ embeddedCurveConfigurations J A ∧
        ∀ S ∈ l.support, ∃ i, range (orbitTorus φ (hxd i)) = S := by
  have hsep : (range fun i ↦ range (orbitTorus φ (hxd i))) =
      {S ∈ {S | IsEmbeddedPseudoholomorphicImage J S} |
        S ∈ range fun i ↦ range (orbitTorus φ (hxd i))} := by
    ext S
    exact ⟨fun hS ↦ ⟨by obtain ⟨i, rfl⟩ := hS; exact himage i, hS⟩, And.right⟩
  rw [hsep, mem_compatibleConfigurations_sep_iff, embeddedCurveConfigurations_def]
  simp only [mem_range]

variable (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k)
  (hJ : ∀ i, ∀ y ∈ range (orbitTorus φ (hxd i)),
    J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
include hd horb in
/-- Points on distinct orbits have orbit tori with distinct images. -/
private theorem injective_range_orbitTorus : Injective fun i ↦ range (orbitTorus φ (hxd i)) := by
  intro i k h
  have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
  obtain ⟨j, hj⟩ := (range_orbitTorus_eq_iff (hxd i) (hxd k)).1 h
  exact horb i k j hj

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
include hd horb in
/-- Points on distinct orbits have disjoint orbit tori. -/
private theorem pairwise_disjoint_range_orbitTorus :
    Pairwise (Disjoint on fun i ↦ range (orbitTorus φ (hxd i))) := fun i k hik ↦
  have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
  (disjoint_range_orbitTorus_iff (hxd i) (hxd k)).2 fun ⟨j, hj⟩ ↦ hik (horb i k j hj)

include hd hmin hJ in
/-- *The orbit tori have positive area.* -/
theorem areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos [I.Boundaryless] :
    ∀ S ∈ range fun i ↦ range (orbitTorus φ (hxd i)),
      0 < areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S) := by
  rintro _ ⟨i, rfl⟩
  rw [areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus (hxd i) (hd i) (hmin i)
    (hJ i)]
  exact_mod_cast hd i

include hφ hd hmin horb hJ in
/-- *Finitely many orbit tori below each area.* For a diffeomorphism {lean}`φ` of a compact
manifold, nondegenerate up to every period, only finitely many of the orbit tori of points on
distinct orbits have area at most any bound. -/
theorem finite_setOf_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_le
    [I.Boundaryless] [CompactSpace M] (C : ℝ) :
    {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
      areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S) ≤ C}.Finite := by
  have hx : Injective x := fun i k h ↦ horb i k 0 h
  have htend := tendsto_cofinite_atTop_of_finite_ptsOfPeriod
    (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hx hxd hd
  have hfin : {i | (d i : ℝ) ≤ C}.Finite := by
    refine (eventually_cofinite.1 ((tendsto_natCast_atTop_atTop.comp htend).eventually
      (eventually_gt_atTop C))).subset fun i hi ↦ ?_
    simpa using hi
  refine (hfin.image fun i ↦ range (orbitTorus φ (hxd i))).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hC⟩
  rw [areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus (hxd i) (hd i) (hmin i)
    (hJ i)] at hC
  exact ⟨i, hC, rfl⟩

/-! ### The weighted count -/

variable {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hpos : ∀ S ∈ range fun i ↦ range (orbitTorus φ (hxd i)),
    0 < areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S))
  (hfin : ∀ C : ℝ, {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
    areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S) ≤ C}.Finite)

include hd horb hfin in
/-- When only finitely many orbit tori have area below each bound, their areas tend to infinity. -/
theorem tendsto_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus :
    Tendsto (fun i ↦ areaHom (suspensionClosedForm hσ hσc)
      (embeddedCurveClass J (range (orbitTorus φ (hxd i))))) cofinite atTop :=
  -- The preimage of the orbit tori of area at most `C` under the injective family of orbit tori
  -- is the set of orbits whose torus has area at most `C`.
  (northcott_iff_tendsto _).1 ⟨fun C ↦ by
    simpa using (hfin C).preimage (injective_range_orbitTorus hxd hd horb).injOn⟩

include hd horb in
/-- *The count of the orbit tori is the product of their local series.* Let $`x(i)` be points on
distinct periodic orbits of {lean}`φ`, and let each orbit torus carry the four-twist weights of the
label read off from the linearized return map $`D(i) = d(\varphi^{[d(i)]})_{x(i)}`. Then the product
over the orbits of the local series of the orbit tori, substituted at $`t = e^{[C_i]}` for the
classes $`[C_i]` of the embedded tori, converges in
$`\operatorname{Nov}(\mathbb{Z}, H_2(X_{\varphi}; \mathbb{Z}), \operatorname{area})` to the
generating series $`\sum_A \operatorname{Gr}(A) e^A` of the weighted counts of the configurations of
these orbit tori. -/
theorem hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0)) :
    HasProd (fun i ↦ ofPowerSeries (embeddedCurveClass J (range (orbitTorus φ (hxd i))))
        (hpos _ ⟨i, rfl⟩)
        (torusWeightSeries
          (decide (0 < LinearMap.det
            (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
          (if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then 1 else 0)))
      (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) :=
  hasProd_ofPowerSeries_configurationCountSeries_range (injective_range_orbitTorus hxd hd horb)
    (pairwise_disjoint_range_orbitTorus hxd hd horb) hpos hfin
    (fun i k ↦ by rw [hw, torusWeight_def]) fun i ↦ constantCoeff_torusWeightSeries _ _

include hφ hd horb in
/-- *The count of the orbit tori is an integral Euler product.* Let {lean}`φ` be a diffeomorphism of
a surface preserving a closed nondegenerate two-form {lean}`σ`, nondegenerate up to every period,
and let $`x(i)` be points on distinct periodic orbits, of periods $`d(i) > 0`, with linearized
return maps $`D(i) = d(\varphi^{[d(i)]})_{x(i)}`. Let each orbit torus carry the four-twist weights
of the label read off from $`D(i)`. Then the generating series $`\sum_A \operatorname{Gr}(A) e^A` of
the weighted counts of the configurations of these orbit tori, in
$`\operatorname{Nov}(\mathbb{Z}, H_2(X_{\varphi}; \mathbb{Z}), \operatorname{area})`, is the Euler
product $`\prod_i (1 - \sigma'(i) e^{[C_i]})^{-(\varepsilon(i) \sigma'(i))}` over the classes
$`[C_i]` of the embedded tori, with $`\varepsilon(i) = \operatorname{sgn} \det(1 - D(i))` and
$`\sigma' i = -1` if $`\det(1 + D(i)) < 0`, $`\sigma' i = 1` otherwise. -/
theorem configurationCountSeries_range_orbitTorus_eq_eulerProduct (hE : Module.finrank ℝ E = 2)
    (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0)) :
    configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin =
      eulerProduct (fun i ↦ embeddedCurveClass J (range (orbitTorus φ (hxd i))))
        (fun i ↦ hpos _ ⟨i, rfl⟩)
        (fun i ↦ if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then -1 else 1)
        (fun i ↦ -(SignType.sign (LinearMap.det
            (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)) *
          if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then -1 else 1)) := by
  choose P hdet hPadd hPsub _ hPnd using
    fun i ↦ SmoothTwoForm.exists_matrix_fixedPointDerivative hE hσn φ.contMDiff hσ (hxd i)
  have hP (i : ι) : (1 - P i).det ≠ 0 := by
    simpa using hPnd i _ (hφ _) 1 (by simpa using hd i) le_rfl
  have hN :=
    tendsto_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus hxd hd horb hfin
  have key := TauCeti.hasProd_ofPowerSeries_torusWeightSeries (fun i ↦ hpos _ ⟨i, rfl⟩) hN hdet hP
  simp only [hPadd, hPsub] at key
  -- `key` is stated on `E`, the goal on the tangent space at the subtype point `⟨x i, _⟩`; the
  -- two are the same space.
  exact (hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries hxd hd horb hpos hfin
    hw).unique key

include hφ hd horb in
/-- *The count of the orbit tori is the orbit zeta function.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`, over
any $`\mathbb{Q}`-algebra {lean}`K` the generating series $`\sum_A \operatorname{Gr}(A) e^A` of the
weighted counts of the configurations of the orbit tori is the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) n]})_{x(i)}) e^{n [C_i]} / n\right)`
in $`\operatorname{Nov}(K, H_2(X_{\varphi}; \mathbb{Z}), \operatorname{area})`, over the classes
$`[C_i]` of the embedded tori. The sign $`\operatorname{sgn} \det(1 - d(\varphi^{[d(i) n]})_{x(i)})`
is the local Lefschetz index of $`x(i)` as a fixed point of $`\varphi^{[d(i) n]}`. -/
theorem orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K] :
    orbitZeta K (areaHom (suspensionClosedForm hσ hσc))
        (fun i ↦ embeddedCurveClass J (range (orbitTorus φ (hxd i))))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) := by
  choose P hdet hPadd hPsub hPpow hPnd using
    fun i ↦ SmoothTwoForm.exists_matrix_fixedPointDerivative hE hσn φ.contMDiff hσ (hxd i)
  have hP (i : ι) (k : ℕ) (hk : k ≠ 0) : (1 - P i ^ k).det ≠ 0 :=
    hPnd i _ (hφ _) k (Nat.mul_pos (hd i) (Nat.pos_of_ne_zero hk)) le_rfl
  have hN :=
    tendsto_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus hxd hd horb hfin
  have key := TauCeti.orbitZeta_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries
    (fun i ↦ hpos _ ⟨i, rfl⟩) hN hdet hP K
  simp only [hPadd, hPsub, hPpow] at key
  -- As above, `key` and the goal differ only in how the tangent space is written.
  rw [key, (hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries hxd hd horb hpos hfin
    hw).tprod_eq]

end TauCeti.SmoothMappingTorus
