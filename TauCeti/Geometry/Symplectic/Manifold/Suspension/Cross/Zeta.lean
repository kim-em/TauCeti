/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ClosedOrbit
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorusCount
import TauCeti.AlgebraicTopology.Singular.Kunneth.AddCircle
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit-torus count of a symplectic suspension as the image of the zeta function of $`H_1`

Let $`\varphi` be a diffeomorphism of a surface $`M` preserving a closed two-form $`\sigma`, let
$`Y_{\varphi}` be its mapping torus and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry
$`\Omega = ds \land dt + \omega_v`. Two Novikov completions carry the series of Taubes's count on
$`X_{\varphi}`:

* the weighted counts $`\operatorname{Gr}(A)` of the configurations of embedded orbit tori, for
  $`A \in H_2(X_{\varphi}; \mathbb{Z})`, are collected in
  $`\operatorname{Nov}(\mathbb{Z}, H_2(X_{\varphi}; \mathbb{Z}), \operatorname{area})`, along the
  area $`A \mapsto -\langle[\Omega], A\rangle` ({name}`TauCeti.areaHom` of
  {name}`TauCeti.SmoothMappingTorus.suspensionClosedForm`), where they form the product of the local
  multiplicity series of the orbit tori
  ({name}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`);
* the orbit zeta function of $`\varphi`, with the classes
  $`[\gamma] \in H_1(Y_{\varphi}; \mathbb{Z})` of its closed orbits, lives in
  $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`, along the time period
  $`N(c) = \int_c dt` ({name}`TauCeti.SmoothMappingTorus.timePeriodHom`), where it is the product of
  the same local series substituted at {forward_lean}`t = e^[γ]`
  ({name (full := TauCeti.SmoothMappingTorus)}`SmoothMappingTorus`.
  {name (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative)}`orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative`).

This file constructs the map of exponents between them and shows that it carries the second
series to the first.

*The cross map.* The cross product with the circuit class of the circle gives the additive map
({forward}`TauCeti.SmoothMappingTorus.circleCrossHom`)

$`\chi : H_1(Y_{\varphi}; \mathbb{Z}) \to H_2(X_{\varphi}; \mathbb{Z})`,
$`c \mapsto -[\mathbb{R} / \mathbb{Z}] \times c`.

The sign is that of the complex orientation of the orbit tori: the embedded pseudoholomorphic orbit
torus $`(\mathbb{R} / \mathbb{Z}) \times \gamma` over a closed orbit $`\gamma` of least period has
class $`\chi [\gamma]`
({forward}`TauCeti.SmoothMappingTorus.circleCrossHom_closedOrbitHomologyClass`), since its class is
minus the class $`[\mathbb{R} / \mathbb{Z}] \times [\gamma]` of the parametrized torus
({name}`TauCeti.SmoothMappingTorus.uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus`).

*Areas are time periods.* The area of $`\chi c` is the time period of $`c`
({forward}`TauCeti.SmoothMappingTorus.areaHom_suspensionClosedForm_circleCrossHom`): the vertical
form $`\omega_v` has zero period on the cross summand, and the period of $`ds \land dt` on
$`[\mathbb{R} / \mathbb{Z}] \times c` is $`N(c)`
({name (full := TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass)}`closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass`).
So $`\chi` is compatible with the two period homomorphisms, and pushing forward along it is a
continuous ring map
$`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N) \to \operatorname{Nov}(K, H_2(X_{\varphi}; \mathbb{Z}), \operatorname{area})`
({name}`TauCeti.NovikovSeries.mapRingHom`).

*The count.* Let $`x_i` be points on distinct periodic orbits of $`\varphi`, of least periods
$`d_i`, and let each orbit torus carry the four-twist weights of the label read off from its
linearized return map $`D_i = d(\varphi^{[d_i]})_{x_i}`. When $`M` is a surface, $`\sigma` is
nondegenerate and $`\varphi` is nondegenerate up to every period, the generating series
$`\sum_A \operatorname{Gr}(A) e^A` of the counts of the configurations of these orbit tori is the
image under $`\chi` of the integral Euler product of the closed orbits in
$`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)`
({forward}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`),
and over a $`\mathbb{Q}`-algebra $`K` the image under $`\chi` of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d_i \cdot n]})_{x_i}) e^{n [\gamma_{x_i}]} / n\right)`
({forward (full := TauCeti.SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta)}`SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta`).
For finitely many orbit tori no nondegeneracy is needed to push forward the product: the series of
their counts is the image under $`\chi` of the product of their local series substituted at
$`t = e^{[\gamma_{x_i}]}` ({name (full := TauCeti.SmoothMappingTorus)}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries)}`configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries`).
When the $`x_i` are one point on each periodic orbit and $`M` is compact, this is the image under
$`\chi` of
$`\exp\left(\sum_{n > 0} \sum_{\varphi^{[n]}(y) = y} \operatorname{sgn} \det(1 - d(\varphi^{[n]})_y) / n \cdot e^{[\gamma_{y, n}]}\right)`,
a sum over the fixed points of the iterates of $`\varphi`
({forward (full := TauCeti.SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp)}`SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp`).
In this form the series of the count of $`X_{\varphi}` is the pushforward along $`\chi` of a series
indexed by the classes of $`H_1(Y_{\varphi}; \mathbb{Z})`, torsion included, as the zeta function of
$`\varphi` is.

*The counts by classes of $`H_1`.* The cross map is injective, torsion classes included
({forward}`TauCeti.SmoothMappingTorus.circleCrossHom_injective`), by the Künneth splitting of the
homology of a product with a circle
({name}`TopCat.injective_singularHomologyCrossBilinear_addCircleFundamentalClass`). A pushforward
along an injective map of exponents moves each coefficient to the image exponent and vanishes off
its range, so the identities of series become identities of the individual counts. The weighted
count in the class $`\chi c` of the orbit tori is the coefficient at $`c` of the integral Euler
product of the closed orbits
({forward}`TauCeti.SmoothMappingTorus.configurationCount_circleCrossHom_eq_coeff_eulerProduct`), and
over a $`\mathbb{Q}`-algebra the coefficient at $`c` of the orbit zeta function
({forward}`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta`).
For finitely many orbit tori the same holds when $`M` is compact and $`\varphi` is nondegenerate
only up to a period $`T`, at every class of time period at most $`T`
({forward}`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_le`):
below the period $`T + 1` the zeta function agrees with the product of the local series. Whatever
the weights, the count vanishes in every class outside the range of $`\chi`
({forward}`TauCeti.SmoothMappingTorus.configurationCount_eq_zero_of_notMem_range_circleCrossHom`),
since the class of every orbit torus lies in it; by the Künneth splitting, these are the classes
whose image in $`H_2(Y_{\varphi}; \mathbb{Z})` does not vanish
({forward}`TauCeti.SmoothMappingTorus.mem_range_circleCrossHom_iff`). So the counts
$`\operatorname{Gr}(A)` of the orbit tori of $`X_{\varphi}` are indexed by the classes of
$`H_1(Y_{\varphi}; \mathbb{Z})`, torsion included, and there they are the coefficients of the zeta
function of $`\varphi`. The comparison of the labels of the orbit tori with the determinant signs of
their twisted normal operators is not made here.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.circleCrossHom`: the cross map
  $`c \mapsto -[\mathbb{R} / \mathbb{Z}] \times c` from $`H_1(Y_{\varphi}; \mathbb{Z})` to
  $`H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.circleCrossHom_injective`: the cross map is injective.
* {forward}`TauCeti.SmoothMappingTorus.mem_range_circleCrossHom_iff`: its range is the kernel of the
  projection to $`H_2(Y_{\varphi}; \mathbb{Z})`.
* {forward}`TauCeti.SmoothMappingTorus.areaHom_suspensionClosedForm_circleCrossHom`: the area of
  $`\chi c` is the time period of $`c`.
* {forward}`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_circleCrossHom`: the
  vertical form $`\omega_v` has zero period on $`\chi c`.
* {forward}`TauCeti.SmoothMappingTorus.circleCrossHom_closedOrbitHomologyClass`: $`\chi` sends the
  class of a closed orbit of least period to the class of its embedded orbit torus.
* {forward}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`:
  the count of the orbit tori is the image of the integral Euler product of the closed orbits.
* {name (full := TauCeti.SmoothMappingTorus)}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries)}`configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries`:
  with no nondegeneracy, the count of finitely many orbit tori is the image of the product of their
  local series at the classes of the closed orbits.
* {forward (full := TauCeti.SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta)}`SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta`,
  {forward (full := TauCeti.SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp)}`SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp`:
  it is the image of the orbit zeta function of $`\varphi`, and of the exponential of the signed
  fixed points of its iterates.
* {forward}`TauCeti.SmoothMappingTorus.configurationCount_circleCrossHom_eq_coeff_eulerProduct`,
  {forward}`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta`,
  {forward}`TauCeti.SmoothMappingTorus.configurationCount_eq_zero_of_notMem_range_circleCrossHom`:
  the count in the class $`\chi c` is the coefficient at $`c` of the Euler product and of the zeta
  function, and for any weights the count vanishes off the range of $`\chi`.
* {forward}`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_le`:
  for finitely many orbit tori and a map nondegenerate up to period $`T`, the same for the classes
  of time period at most $`T`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and
  Seiberg–Witten invariants of 3-manifolds*, Topology 38 (1999), 861--888 (the zeta function
  indexed by $`H_1` of a mapping torus).
-/

public section

open Filter Function Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}

/-! ### The cross map -/

variable (φ) in
/-- The *cross map*
$`\chi : H_1(Y_{\varphi}; \mathbb{Z}) \to H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`,
$`c \mapsto -[\mathbb{R} / \mathbb{Z}] \times c`: minus the cross product with the circuit class of
the circle, read with coefficients $`\mathbb{Z}`. The sign makes $`\chi` send the class of a closed
orbit of least period to the class of its embedded pseudoholomorphic orbit torus
({forward}`TauCeti.SmoothMappingTorus.circleCrossHom_closedOrbitHomologyClass`). -/
noncomputable def circleCrossHom :
    ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 →+
      secondHomology (UnitAddCircle × SmoothMappingTorus φ) :=
  -(((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).inv.hom
      |>.toAddMonoidHom).comp
    (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
      (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1)).toAddMonoidHom)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- The cross map is minus the cross product with the circuit class of the circle. -/
theorem circleCrossHom_apply
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    circleCrossHom φ c =
      -(uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).inv.hom
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- Read with integer coefficients, $`\chi c` is $`-[\mathbb{R} / \mathbb{Z}] \times c`. -/
@[simp]
theorem uliftIntHomologyIso_hom_circleCrossHom
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom
        (circleCrossHom φ c) =
      -TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c := by
  rw [circleCrossHom_apply, map_neg]
  exact congrArg Neg.neg (CategoryTheory.Iso.inv_hom_id_apply _ _)

/-- *The area of $`\chi c` is the time period of {lean}`c`.* For a class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})`, the area $`-\langle[\Omega], \chi c\rangle` of
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the time period $`N(c) = \int_c dt`. -/
@[simp]
theorem areaHom_suspensionClosedForm_circleCrossHom
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    areaHom (suspensionClosedForm hσ hσc) (circleCrossHom φ c) = timePeriodHom φ c := by
  rw [areaHom_apply, uliftIntHomologyIso_hom_circleCrossHom, map_neg, neg_neg,
    closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear_fundamentalClass]

/-- *The vertical form has zero period on $`\chi c`.* For a class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})`, the fiber form $`\omega_v` has zero period on
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c`. -/
theorem closedFormHomologyPeriod_verticalForm_circleCrossHom
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom
        (circleCrossHom φ c)) = 0 := by
  rw [uliftIntHomologyIso_hom_circleCrossHom, map_neg,
    closedFormHomologyPeriod_verticalForm_singularHomologyCrossBilinear_eq_zero hσc rfl
      one_ne_zero, neg_zero]

variable (φ) in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- *The cross map is injective*, torsion classes included: by the Künneth splitting of
$`H_2((\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})`, crossing with the circuit class of
the circle is injective on $`H_1(Y_{\varphi}; \mathbb{Z})`. -/
theorem circleCrossHom_injective : Function.Injective (circleCrossHom φ) := fun c c' h ↦ by
  have h' := congrArg
    (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom h
  rw [uliftIntHomologyIso_hom_circleCrossHom, uliftIntHomologyIso_hom_circleCrossHom] at h'
  -- The Künneth lemma is stated in degree `1 + n`; at `n = 1` this is the degree `2` of `χ`.
  exact TopCat.injective_singularHomologyCrossBilinear_addCircleFundamentalClass
    (SmoothMappingTorus φ) 1 (neg_injective h')

variable (φ) in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- *The range of the cross map is the kernel of the projection.* A class
$`A \in H_2(X_{\varphi}; \mathbb{Z})` is $`\chi c` for some $`c \in H_1(Y_{\varphi}; \mathbb{Z})`
exactly when its image in $`H_2(Y_{\varphi}; \mathbb{Z})` under the projection
$`pr_2 : X_{\varphi} \to Y_{\varphi}` vanishes. -/
theorem mem_range_circleCrossHom_iff (A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)) :
    A ∈ range (circleCrossHom φ) ↔
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.snd :
          C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))).hom A = 0 := by
  set e := uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2
  -- Read with coefficients `ℤ`, `A` lies in the range of `χ` when it is a cross product with the
  -- circuit class, which by the Künneth splitting means that `pr₂` kills it.
  have key : A ∈ range (circleCrossHom φ) ↔ e.hom.hom A ∈ LinearMap.range
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1)) := by
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨-c, by rw [map_neg, uliftIntHomologyIso_hom_circleCrossHom]⟩
    · rintro ⟨c, hc⟩
      refine ⟨-c, e.toLinearEquiv.injective ?_⟩
      -- `Iso.toLinearEquiv_apply` does not fire: `secondHomology` and the homology of
      -- `TopCat.toSSet` are the same module only up to unfolding, so the goal is restated.
      change e.hom.hom (circleCrossHom φ (-c)) = e.hom.hom A
      rw [uliftIntHomologyIso_hom_circleCrossHom, map_neg, neg_neg, hc]
  refine key.trans
    ((TopCat.mem_range_singularHomologyCrossBilinear_addCircleFundamentalClass_iff (n := 1) _).trans
      ?_)
  -- The Künneth lemma reads `pr₂` through `ContinuousMap.singularHomologyMap` in degree `1 + 1`,
  -- which unfolds to the map of the homology of `TopCat.toSSet` in degree `2`.
  exact (homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom (TopCat.ofHom ContinuousMap.snd) 2
    A).symm

/-- The cross map carries the time period to the area, so it induces maps of Novikov series. -/
theorem exists_period_rescale_circleCrossHom (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hσc : σ.IsClosed) :
    ∃ c > 0, ∀ h,
      areaHom (suspensionClosedForm hσ hσc) (circleCrossHom φ h) = c * timePeriodHom φ h :=
  ⟨1, one_pos, fun h ↦ by rw [areaHom_suspensionClosedForm_circleCrossHom, one_mul]⟩

/-! ### The classes of the orbit tori -/

variable {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {hσc : σ.IsClosed}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}

omit [SigmaCompactSpace M] in
/-- *The cross map sends a closed orbit to its embedded orbit torus.* Let {lean}`x` be a periodic
point of {lean}`φ` of least period $`d > 0`, and {lean}`J` an almost complex structure on
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` sending $`\partial_s` to the suspension vector field
$`T` along the orbit torus of {lean}`x`. Then $`\chi` sends the class $`[\gamma_x]` of the closed
orbit of {lean}`x` to the class of the embedded {lean}`J`-holomorphic image
$`(\mathbb{R} / \mathbb{Z}) \times \gamma_x`. -/
theorem circleCrossHom_closedOrbitHomologyClass [I.Boundaryless] {d : ℕ} {x : M}
    (hx : IsPeriodicPt φ d x) (hd : 0 < d) (hmin : minimalPeriod φ x = d)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    circleCrossHom φ (closedOrbitHomologyClass hx) =
      embeddedCurveClass J (range (orbitTorus φ hx)) := by
  have : Fact (0 < (d : ℝ)) := ⟨Nat.cast_pos.2 hd⟩
  rw [← CategoryTheory.Iso.hom_inv_id_apply
      (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2)
      (embeddedCurveClass J (range (orbitTorus φ hx))),
    uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx hmin hJ, circleCrossHom_apply,
    ← orbitTorusHomologyClass_def]
  exact (map_neg _ _).symm

/-! ### The count of the orbit tori -/

section Count

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k)
  (hJ : ∀ i, ∀ y ∈ range (orbitTorus φ (hxd i)),
    J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2))
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hpos : ∀ S ∈ range fun i ↦ range (orbitTorus φ (hxd i)),
    0 < areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S))
  (hfin : ∀ C : ℝ, {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
    areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S) ≤ C}.Finite)

include hd horb hmin hJ hfin in
/-- When only finitely many orbit tori have area below each bound, the time periods of their
closed orbits tend to infinity. -/
private theorem tendsto_timePeriodHom_closedOrbitHomologyClass_of_finite [I.Boundaryless] :
    Tendsto (fun i ↦ timePeriodHom φ (closedOrbitHomologyClass (hxd i))) cofinite atTop := by
  refine (tendsto_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus hxd hd horb
    hfin).congr fun i ↦ ?_
  rw [← circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i),
    areaHom_suspensionClosedForm_circleCrossHom]

include hφ hd hmin horb hJ in
/-- *The count of the orbit tori is the image of the Euler product of the closed orbits.* Let
{lean}`φ` be a diffeomorphism of a surface preserving a closed nondegenerate two-form {lean}`σ`,
nondegenerate up to every period, and let $`x_i` be points on distinct periodic orbits, of least
periods $`d_i > 0`, with linearized return maps $`D_i = d(\varphi^{[d_i]})_{x_i}`. Let each orbit
torus carry the four-twist weights of the label read off from $`D_i`, and {lean}`J` send
$`\partial_s` to $`T` along the orbit tori. Then the generating series
$`\sum_A \operatorname{Gr}(A) e^A` of the weighted counts of the configurations of these orbit tori,
in $`\operatorname{Nov}(\mathbb{Z}, H_2(X_{\varphi}; \mathbb{Z}), \operatorname{area})`, is the
image under the cross map $`\chi` of the Euler product
$`\prod_i (1 - \sigma'_i e^{[\gamma_{x_i}]})^{-(\varepsilon_i \sigma'_i)}` of the closed orbits in
$`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)`, with
$`\varepsilon_i = \operatorname{sgn} \det(1 - D_i)` and $`\sigma' i = -1` if $`\det(1 + D(i)) < 0`,
$`\sigma' i = 1` otherwise. -/
theorem configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct [I.Boundaryless]
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0)) :
    configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin =
      mapRingHom (RingHom.id ℤ) (circleCrossHom φ) (exists_period_rescale_circleCrossHom hσ hσc)
        (eulerProduct (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (fun i ↦ if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then -1 else 1)
          (fun i ↦ -(SignType.sign (LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)) *
            if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then -1 else 1))) := by
  rw [configurationCountSeries_range_orbitTorus_eq_eulerProduct hxd hφ hd horb hpos hfin hE hσn hw,
    mapRingHom_eulerProduct _ _ _
      (fun i ↦ by
        rw [circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)]
        exact hpos _ ⟨i, rfl⟩)
      (tendsto_timePeriodHom_closedOrbitHomologyClass_of_finite hxd hd hmin horb hJ hfin)]
  -- The two Euler products differ only in how the classes of the orbit tori are written.
  congr 1
  funext i
  exact (circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)).symm

include hd hmin horb hJ in
/-- *The count of finitely many orbit tori is the image of the product of their local series.* Let
$`x_i`, for $`i` in a finite type, be points of least periods $`d_i > 0` on distinct periodic orbits
of {lean}`φ`, let {lean}`J` send $`\partial_s` to the suspension vector field along their orbit
tori, and let the orbit torus of each $`x_i` carry the four-twist weights of the label read off from
its linearized return map $`D_i = d(\varphi^{[d_i]})_{x_i}`. Then the generating series
$`\sum_A \operatorname{Gr}(A) e^A` of the weighted counts of the configurations of these orbit tori,
in $`\operatorname{Nov}(\mathbb{Z}, H_2(X_{\varphi}; \mathbb{Z}), \operatorname{area})`, is the
image under the cross map $`\chi` of the product over $`i` of their local series, substituted at
$`t = e^{[\gamma_{x_i}]}` for the classes of the closed orbits in
$`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)`. No nondegeneracy of {lean}`φ` is
needed. -/
theorem
configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries
    [I.Boundaryless] [Finite ι]
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0)) :
    configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin =
      mapRingHom (RingHom.id ℤ) (circleCrossHom φ) (exists_period_rescale_circleCrossHom hσ hσc)
        (∏' i, ofPowerSeries (closedOrbitHomologyClass (hxd i))
          (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (torusWeightSeries
            (decide (0 < LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
            (if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then 1 else 0))) := by
  have := Fintype.ofFinite ι
  rw [← (hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries hxd hd horb hpos hfin
    hw).tprod_eq, tprod_fintype, tprod_fintype, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mapRingHom_ofPowerSeries (hφγ := period_pos_of_rescale
    (exists_period_rescale_circleCrossHom hσ hσc)
    (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))), PowerSeries.map_id, id]
  -- The two substitutions differ only in how the class of the orbit torus is written.
  congr 2
  exact (circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)).symm

include hφ hd hmin horb hJ in
/-- *The count of the orbit tori is the image of the orbit zeta function.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`,
over any $`\mathbb{Q}`-algebra {lean}`K` the generating series $`\sum_A \operatorname{Gr}(A) e^A` of
the weighted counts of the configurations of the orbit tori is the image under the cross map $`\chi`
of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d_i \cdot n]})_{x_i}) e^{n [\gamma_{x_i}]} / n\right)`
of the closed orbits in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. -/
theorem mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta
    [I.Boundaryless] (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K] :
    mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) =
      mapRingHom (RingHom.id K) (circleCrossHom φ) (exists_period_rescale_circleCrossHom hσ hσc)
        (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) := by
  rw [← orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus hxd hφ hd horb hpos
      hfin hE hσn hw K,
    mapRingHom_orbitZeta _ _ _ (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
      (tendsto_timePeriodHom_closedOrbitHomologyClass_of_finite hxd hd hmin horb hJ hfin)]
  congr 1
  funext i
  exact (circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)).symm

include hφ hd hmin horb hJ hpos hfin in
/-- *The counts of the orbit tori by classes of $`H_1(Y_{\varphi}; \mathbb{Z})`.* Under the
hypotheses of
{name}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`,
for every class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`, torsion classes included, the weighted count
$`\operatorname{Gr}(\chi c)` of the configurations of the orbit tori in the class
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the coefficient at {lean}`c` of the Euler product
$`\prod_i (1 - \sigma'_i e^{[\gamma_{x_i}]})^{-(\varepsilon_i \sigma'_i)}` of the closed orbits in
$`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)`. -/
theorem configurationCount_circleCrossHom_eq_coeff_eulerProduct [I.Boundaryless]
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) =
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
  rw [← coeff_configurationCountSeries (hpos := hpos) (hfin := hfin),
    configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct hxd hφ hd hmin horb hJ
      hpos hfin hE hσn hw,
    mapRingHom_apply, coeff_map_of_injective _ _ _ (circleCrossHom_injective φ)]
  simp

omit [SigmaCompactSpace M] in
include hd hmin hJ in
/-- *The orbit tori have no count off the range of the cross map.* Let $`x_i` be periodic points of
{lean}`φ` of least periods $`d_i > 0`, and {lean}`J` send $`\partial_s` to $`T` along their orbit
tori. Then, whatever the weights, the weighted count of the configurations of these orbit tori
vanishes in every class $`A \in H_2(X_{\varphi}; \mathbb{Z})` that is not of the form
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` for a class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`,
that is ({name}`TauCeti.SmoothMappingTorus.mem_range_circleCrossHom_iff`), whose image in
$`H_2(Y_{\varphi}; \mathbb{Z})` does not vanish: the class of every orbit torus is in the range of
$`\chi`. -/
theorem configurationCount_eq_zero_of_notMem_range_circleCrossHom [I.Boundaryless] {R : Type*}
    [CommSemiring R] {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R}
    {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    (hA : A ∉ range (circleCrossHom φ)) :
    configurationCount Disjoint (embeddedCurveClass J) w
      (range fun i ↦ range (orbitTorus φ (hxd i))) A = 0 := by
  refine configurationCount_eq_zero_of_notMem (S := AddMonoidHom.mrange (circleCrossHom φ))
    ?_ fun h ↦ hA (AddMonoidHom.mem_mrange.1 h)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)⟩

include hφ hd hmin horb hJ hpos hfin in
/-- *The counts of the orbit tori are the coefficients of the zeta function.* Under the hypotheses
of
{name}`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`,
over any $`\mathbb{Q}`-algebra {lean}`K` and for every class $`c \in H_1(Y_{\varphi}; \mathbb{Z})`,
torsion classes included, the weighted count $`\operatorname{Gr}(\chi c)` of the configurations of
the orbit tori in the class $`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the coefficient at
{lean}`c` of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d_i \cdot n]})_{x_i}) e^{n [\gamma_{x_i}]} / n\right)`
of the closed orbits in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. -/
theorem intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta [I.Boundaryless]
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  have h := congrArg (fun a ↦ coeff a (circleCrossHom φ c))
    (mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta hxd hφ hd hmin
      horb hJ hpos hfin hE hσn hw K)
  simp only [mapRingHom_apply] at h
  rw [coeff_map_of_injective _ _ _ (circleCrossHom_injective φ),
    coeff_map_id_right, coeff_configurationCountSeries] at h
  exact h

variable (hσ) in
include hσ hd hmin horb hJ in
/-- *Below a period cutoff, the counts of finitely many orbit tori are coefficients of the zeta
function.* Let {lean}`φ` be a diffeomorphism of a compact surface preserving a closed nondegenerate
two-form {lean}`σ`, nondegenerate up to period {lean}`T`. Let $`x_i`, for $`i` in a finite type, be
points of least periods $`d_i > 0` on distinct periodic orbits, let {lean}`J` send $`\partial_s` to
the suspension vector field along their orbit tori, and let the orbit torus of each $`x_i` carry the
four-twist weights of the label read off from its linearized return map
$`D_i = d(\varphi^{[d_i]})_{x_i}`. Then over any $`\mathbb{Q}`-algebra {lean}`K` and for every class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})` of time period at most {lean}`T`, torsion classes included,
the weighted count of the configurations of these orbit tori in the class
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the coefficient at {lean}`c` of the orbit zeta
function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d_i \cdot n]})_{x_i}) e^{n [\gamma_{x_i}]} / n\right)`
of the $`x_i` in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. Periodic points of
period above {lean}`T` may be degenerate. -/
theorem intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_le [I.Boundaryless]
    [Finite ι] [CompactSpace M] {T : ℕ} (hφT : IsNondegenerateUpToPeriod I φ T)
    (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : timePeriodHom φ c ≤ T) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  have hpos := areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos (hσ := hσ)
    (hσc := hσc) hxd hd hmin hJ
  -- Finitely many orbit tori: every set of them is finite.
  have hfin (C : ℝ) : {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
      areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S) ≤ C}.Finite :=
    (finite_range _).subset (sep_subset _ _)
  -- Below the period `T + 1` the zeta function agrees with the product of the local series.
  -- (The lemma name is longer than the indented line allows, so it starts in parentheses.)
  have key := mem_periodFiltration.1 (
  orbitZeta_closedOrbitHomologyClass_sub_mapRingHom_tprod_fixedPointDerivative_mem_periodFiltration
    hxd hd hφT hE hσn hσ K) c (by linarith)
  rw [coeff_sub, sub_eq_zero] at key
  rw [key, mapRingHom_apply, coeff_map_id_right, ← coeff_configurationCountSeries (hpos := hpos)
    (hfin := hfin),
    configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries
      hxd hd hmin horb hJ hpos hfin hw, mapRingHom_apply,
    coeff_map_of_injective _ _ _ (circleCrossHom_injective φ)]
  -- What remains is `(n : K) = Int.castRingHom K (RingHom.id ℤ n)`, up to coercions.
  simp

include hφ hd hmin hJ in
/-- *The count of the orbit tori as the image of a sum over fixed points.* Let {lean}`φ` be a
diffeomorphism of a compact surface preserving a closed nondegenerate two-form {lean}`σ`,
nondegenerate up to every period, and let $`x_i` be points of least periods $`d_i > 0` such that
every periodic point of {lean}`φ` lies on the orbit of exactly one $`x_i`. Let each orbit torus
carry the four-twist weights of the label read off from its linearized return map, and {lean}`J`
send $`\partial_s` to $`T` along the orbit tori. Then over any $`\mathbb{Q}`-algebra {lean}`K` the
generating series $`\sum_A \operatorname{Gr}(A) e^A` of the weighted counts of the configurations of
the orbit tori is the image under the cross map $`\chi` of
$`\exp\left(\sum_{n > 0} \sum_{\varphi^{[n]}(y) = y} \operatorname{sgn} \det(1 - d(\varphi^{[n]})_y) / n \cdot e^{[\gamma_{y, n}]}\right)`
in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. -/
theorem mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp [CompactSpace M]
    [I.Boundaryless] (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K] :
    mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) =
      mapRingHom (RingHom.id K) (circleCrossHom φ) (exists_period_rescale_circleCrossHom hσ hσc)
        (NormedSpace.exp (∑' q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt φ q.1 q.2},
          (single (closedOrbitHomologyClass q.property.2) (algebraMap ℚ K
            ((SignType.sign (LinearMap.det (LinearMap.id -
              fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)) :
            NovikovSeries K _ (timePeriodHom φ)))) := by
  -- Distinct `x i` lie on distinct orbits, since each periodic point lies on exactly one of them.
  have horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k := fun _ _ _ ↦
    eq_of_iterate_eq_of_existsUnique_iterate (fun k ↦ mk_mem_periodicPts (hd k) (hxd k)) hrep
  rw [mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta hxd hφ hd hmin
      horb hJ hpos hfin hE hσn hw K,
    orbitZeta_eq_exp_tsum_single_sign_det_div
      (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hxd hd hmin hrep K]

end Count

end TauCeti.SmoothMappingTorus
