/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Zeta
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Zeta
public import TauCeti.Geometry.Symplectic.Manifold.FixedPoint
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit-torus series of the closed orbits of a mapping torus

Let $`\varphi` be a diffeomorphism of a compact manifold $`M`, modelled on a finite-dimensional real
space, and let $`Y_{\varphi}` be its mapping torus. A point $`x` of period $`d > 0` gives the closed
orbit $`[t] \mapsto [t, x]` of the suspension flow, traversed once when $`d` is the least period of
$`x`, with class $`[\gamma_x] \in H_1(Y_{\varphi}; \mathbb{Z})`
({name}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass`) and time period $`N [\gamma_x] = d`
({name}`TauCeti.SmoothMappingTorus.timePeriodHom_closedOrbitHomologyClass`). The positivity of this
period is what allows the local multiplicity series $`f(t)` of the orbit torus
$`S^1 \times \gamma_x` to be substituted at $`t = e^{[\gamma_x]}` in the Novikov completion
$`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)`
({name}`TauCeti.NovikovSeries.ofPowerSeries`).

If $`\varphi` is nondegenerate up to every period, it has only finitely many points with a positive
period at most any bound. Hence for any family of distinct points $`x(i)` of positive periods
$`d(i)` the time periods $`N [\gamma_{x i}] = d i` tend to infinity along the cofinite filter
({name}`TauCeti.SmoothMappingTorus.tendsto_timePeriodHom_closedOrbitHomologyClass`, in
{module}`TauCeti.Geometry.Manifold.DeRham.MappingTorus`), which is the finiteness hypothesis of the
product formulas for orbit-torus series ({name}`TauCeti.hasProd_ofPowerSeries_torusWeightSeries`).
For such a family, for instance one point of least period on each periodic orbit, the product of the
substituted orbit-torus series therefore converges in
$`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)` to the integral Euler product,
and over a $`\mathbb{Q}`-algebra it is the orbit zeta function
({forward}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod`).

The labels of the orbit tori are read off, as in
{name}`TauCeti.ofPowerSeries_torusWeightSeries_eq_zpow_unitsOneSubSingle`, from $`2 \times 2`
matrices $`P(i)` of determinant one. In the first two statements below these are arbitrary inputs.
When $`M` is a surface and $`\varphi` preserves a nondegenerate two-form $`\sigma`, as an
area-preserving map does, they can be taken to be the linearized return maps of the orbits: the
fixed-point derivative $`D(i) = d(\varphi^{[d(i)]})_{x(i)}` ({name}`TauCeti.fixedPointDerivative`)
is an endomorphism of the two-dimensional tangent space $`T_{x i} M` of determinant one
({name}`TauCeti.SmoothTwoForm.det_fixedPointDerivative_iterate_eq_one`), and the return map of the
$`n`-fold cover is $`D(i)^n = d(\varphi^{[d(i) \cdot n]})_{x(i)}`
({name}`TauCeti.fixedPointDerivative_iterate_mul`). With these labels the product of the orbit-torus
series is the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) \cdot n]})_{x(i)}) e^{n [\gamma_{x(i)}]} / n\right)`,
whose signs are the local Lefschetz indices of the periodic points $`x(i)` of
$`\varphi^{[d(i) \cdot n]}`
({forward (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative)}`SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative`).
Identifying these labels with the determinant signs of the twisted normal operators of the orbit
tori is not done here.

The time period takes integer values, so pushing forward along it
({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom`) specializes these series to one variable $`t`,
in $`\operatorname{Nov}(K, \mathbb{Z}, \mathbb{Z} \hookrightarrow \mathbb{R}) = K(\!(t)\!)`. The
orbit zeta function of the closed orbits specializes to the orbit zeta function
$`\exp\left(\sum_i \sum_k \varepsilon(i, k + 1) / (k + 1) \cdot t^{(k + 1) d(i)}\right)` of their
periods
({forward (full := TauCeti.SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta_closedOrbitHomologyClass)}`SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta_closedOrbitHomologyClass`),
and for an area-preserving surface map the product of the orbit-torus series, each substituted at
$`t^d i`, is this univariate orbit zeta function
({forward}`TauCeti.SmoothMappingTorus.orbitZeta_natCast_eq_mapRingHom_tprod_fixedPointDerivative`).
Its logarithm has the coefficients
$`[t^m] = \frac{1}{m} \sum_{d(i) \mid m} d(i) \, \varepsilon(i, m / d(i))`
({name (scope := "TauCeti.RingTheory.NovikovSeries.OrbitZeta.Univariate")}`TauCeti.NovikovSeries.natCast_mul_coeff_orbitLog_natCast`).

## Main results

* {forward}`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_closedOrbitHomologyClass`:
  the product of the orbit-torus series of the closed orbits, labelled by matrices $`P(i)`,
  converges to the integral Euler product in
  $`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)`.
* {forward}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod`: that
  product is the orbit zeta function.
* {forward}`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_fixedPointDerivative`,
  {forward (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative)}`SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative`:
  the same statements for an area-preserving map of a surface, with the orbit tori labelled by the
  linearized return maps of the orbits.
* {forward (full := TauCeti.SmoothMappingTorus.mapRingHom_tprod_fixedPointDerivative_eq_exp_tsum_single_sign_det_div)}`SmoothMappingTorus.mapRingHom_tprod_fixedPointDerivative_eq_exp_tsum_single_sign_det_div`:
  when the $`x(i)` are one point on each periodic orbit, the product of the orbit-torus series is
  $`\exp\left(\sum_{n > 0} \sum_{\varphi^{[n]}(y) = y} \operatorname{sgn} \det(1 - d(\varphi^{[n]})_y) / n \cdot e^{[\gamma_{(y, n)}]}\right)`,
  a sum over the fixed points of the iterates of $`\varphi`.
* For a map nondegenerate only up to period $`T` and finitely many periodic points, the product of
  their orbit-torus series agrees with the orbit zeta function at every class of period at most
  $`T`:
  {forward (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_sub_mapRingHom_tprod_fixedPointDerivative_mem_periodFiltration)}`orbitZeta_closedOrbitHomologyClass_sub_mapRingHom_tprod_fixedPointDerivative_mem_periodFiltration`.
* {forward (full := TauCeti.SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta_closedOrbitHomologyClass)}`SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta_closedOrbitHomologyClass`,
  {forward}`TauCeti.SmoothMappingTorus.orbitZeta_natCast_eq_mapRingHom_tprod_fixedPointDerivative`:
  the specializations to one variable along the time period.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and
  Seiberg–Witten invariants of 3-manifolds*, Topology 38 (1999), 861--888.
-/

public section

open Filter Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N) {ι : Type*} {x : ι → M} (hx : Injective x)
  {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {P : ι → Matrix (Fin 2) (Fin 2) R} (hdet : ∀ i, (P i).det = 1)

include hφ hx hd hdet in
/-- *The orbit-torus series of the closed orbits converge to an integral Euler product.* Let
{lean}`φ` be a diffeomorphism of a compact manifold, nondegenerate up to every period, and let
$`x(i)` be distinct points of positive periods $`d(i)`. Let $`P(i)` be arbitrary nondegenerate
$`2 \times 2` matrices of determinant one, used as labels; their relation to the return maps of the
orbits is not part of this statement. The product over $`i` of the labelled local series of the
orbit tori, substituted at $`t = e^{[\gamma_{x(i)}]}`, converges in
$`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)` to the Euler product
$`\prod_i (1 - \sigma'(i) e^{[\gamma_{x(i)}]})^{-(\varepsilon(i) \sigma'(i))}`, with
$`\varepsilon(i) = \operatorname{sgn} \det(1 - P(i))` and $`\sigma' i = -1` if
$`\det(1 + P(i)) < 0`, $`\sigma' i = 1` otherwise. -/
theorem hasProd_ofPowerSeries_torusWeightSeries_closedOrbitHomologyClass
    (hP : ∀ i, (1 - P i).det ≠ 0) :
    HasProd (fun i ↦ ofPowerSeries (closedOrbitHomologyClass (hxd i))
        (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
        (torusWeightSeries (decide (0 < (1 - P i).det)) (if (1 + P i).det < 0 then 1 else 0)))
      (eulerProduct (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
        (fun i ↦ if (1 + P i).det < 0 then -1 else 1)
        (fun i ↦ -(SignType.sign (1 - P i).det * if (1 + P i).det < 0 then -1 else 1))) :=
  TauCeti.hasProd_ofPowerSeries_torusWeightSeries _
    (tendsto_timePeriodHom_closedOrbitHomologyClass
      (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hx hxd hd) hdet hP

include hφ hx hd hdet in
/-- *The orbit-torus series of the closed orbits give the orbit zeta function.* Under the hypotheses
of
{name}`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_closedOrbitHomologyClass`,
with every nonzero power of each of the arbitrary label matrices $`P(i)` nondegenerate, the product
of the substituted orbit-torus series is, over any $`\mathbb{Q}`-algebra {lean}`K`, the orbit zeta
function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - P(i)^n) e^{n [\gamma_{x(i)}]} / n\right)`
in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`.
-/
theorem orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod
    (hP : ∀ i, ∀ k ≠ 0, (1 - P i ^ k).det ≠ 0) (K : Type*) [CommRing K] [Algebra ℚ K] :
    orbitZeta K (timePeriodHom φ)
        (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (1 - P i ^ n).det) =
      mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (∏' i, ofPowerSeries (closedOrbitHomologyClass (hxd i))
          (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (torusWeightSeries (decide (0 < (1 - P i).det))
            (if (1 + P i).det < 0 then 1 else 0))) :=
  TauCeti.orbitZeta_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries _
    (tendsto_timePeriodHom_closedOrbitHomologyClass
      (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hx hxd hd) hdet hP K

/-! ### Labels from the linearized return maps

For a diffeomorphism $`\varphi` of a surface preserving a nondegenerate two-form $`\sigma`, the
labels can be read off from the linearized return maps of the orbits themselves: the return map of
the orbit through $`x(i)` is the fixed-point derivative $`D(i) = d(\varphi^{[d(i)]})_{x(i)}`, an
endomorphism of the two-dimensional tangent space $`T_{x i} M` of determinant one, and that of the
$`n`-fold cover is $`D(i)^n = d(\varphi^{[d(i) \cdot n]})_{x(i)}`. -/

variable {σ : SmoothTwoForm I M}

include hφ hx hd in
/-- *The orbit-torus series labelled by the return maps converge to an integral Euler product.* Let
{lean}`φ` be a diffeomorphism of a compact surface preserving a nondegenerate two-form {lean}`σ`,
nondegenerate up to every period, and let $`x(i)` be distinct points of positive periods $`d(i)`,
with linearized return maps $`D(i) = d(\varphi^{[d(i)]})_{x(i)}`. The product over $`i` of the local
series of the orbit tori labelled by $`D(i)`, substituted at $`t = e^{[\gamma_{x(i)}]}`, converges
in $`\operatorname{Nov}(\mathbb{Z}, H_1(Y_{\varphi}; \mathbb{Z}), N)` to the Euler product
$`\prod_i (1 - \sigma'(i) e^{[\gamma_{x(i)}]})^{-(\varepsilon(i) \sigma'(i))}`, with
$`\varepsilon(i) = \operatorname{sgn} \det(1 - D(i))` and $`\sigma' i = -1` if
$`\det(1 + D(i)) < 0`, $`\sigma' i = 1` otherwise. -/
theorem hasProd_ofPowerSeries_torusWeightSeries_fixedPointDerivative
    (hE : Module.finrank ℝ E = 2) (hσ : σ.IsNondegenerate)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) :
    HasProd (fun i ↦ ofPowerSeries (closedOrbitHomologyClass (hxd i))
        (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
        (torusWeightSeries
          (decide (0 < LinearMap.det
            (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
          (if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then 1 else 0)))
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
  choose P hdet hPadd hPsub _ hPnd using
    fun i ↦ SmoothTwoForm.exists_matrix_fixedPointDerivative hE hσ φ.contMDiff hφσ (hxd i)
  have hP (i : ι) : (1 - P i).det ≠ 0 := by
    simpa using hPnd i _ (hφ _) 1 (by simpa using hd i) le_rfl
  have key := hasProd_ofPowerSeries_torusWeightSeries_closedOrbitHomologyClass hφ hx hxd hd hdet hP
  simp only [hPadd, hPsub] at key
  -- `key` is stated on `E`, the goal on the tangent space at the subtype point `⟨x i, _⟩`; the
  -- two are the same space.
  exact key

include hφ hx hd in
/-- *The orbit-torus series labelled by the return maps give the orbit zeta function.* Under the
hypotheses of
{name}`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_fixedPointDerivative`, the
product of the orbit-torus series labelled by the linearized return maps
$`D(i) = d(\varphi^{[d(i)]})_{x(i)}` is, over any $`\mathbb{Q}`-algebra {lean}`K`, the orbit zeta
function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) \cdot n]})_{x(i)}) e^{n [\gamma_{x(i)}]} / n\right)`
in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. The sign
$`\operatorname{sgn} \det(1 - d(\varphi^{[d(i) \cdot n]})_{x(i)})` is the local Lefschetz index of
$`x(i)` as a fixed point of $`\varphi^{[d(i) \cdot n]}`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative
    (hE : Module.finrank ℝ E = 2) (hσ : σ.IsNondegenerate)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    orbitZeta K (timePeriodHom φ)
        (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (∏' i, ofPowerSeries (closedOrbitHomologyClass (hxd i))
          (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (torusWeightSeries
            (decide (0 < LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
            (if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then 1 else 0))) := by
  choose P hdet hPadd hPsub hPpow hPnd using
    fun i ↦ SmoothTwoForm.exists_matrix_fixedPointDerivative hE hσ φ.contMDiff hφσ (hxd i)
  have hP (i : ι) (k : ℕ) (hk : k ≠ 0) : (1 - P i ^ k).det ≠ 0 :=
    hPnd i _ (hφ _) k (Nat.mul_pos (hd i) (Nat.pos_of_ne_zero hk)) le_rfl
  have key := orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod hφ hx hxd hd hdet hP K
  simp only [hPadd, hPsub, hPpow] at key
  -- As above, `key` and the goal differ only in how the tangent space is written.
  exact key

include hφ hd in
/-- *The orbit-torus series labelled by the return maps as a sum over fixed points.* Let {lean}`φ`
be a diffeomorphism of a compact surface preserving a nondegenerate two-form {lean}`σ`,
nondegenerate up to every period, and let $`x(i)` be points of least periods $`d(i) > 0` such that
every periodic point of {lean}`φ` lies on the orbit of exactly one $`x(i)`. Then over any
$`\mathbb{Q}`-algebra {lean}`K` the product of the orbit-torus series labelled by the return maps
$`D(i) = d(\varphi^{[d(i)]})_{x(i)}`, substituted at $`t = e^{[\gamma_{x(i)}]}`, is
$`\exp\left(\sum_{n > 0} \sum_{\varphi^{[n]}(y) = y} \operatorname{sgn} \det(1 - d(\varphi^{[n]})_y) / n \cdot e^{[\gamma_{(y, n)}]}\right)`
in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`: the exponential of the signed fixed
points of the iterates of {lean}`φ`, weighted by one over the period. -/
theorem mapRingHom_tprod_fixedPointDerivative_eq_exp_tsum_single_sign_det_div
    (hmin : ∀ i, minimalPeriod φ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y) (hE : Module.finrank ℝ E = 2)
    (hσ : σ.IsNondegenerate) (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (K : Type*)
    [CommRing K] [Algebra ℚ K] :
    mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (∏' i, ofPowerSeries (closedOrbitHomologyClass (hxd i))
          (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (torusWeightSeries
            (decide (0 < LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
            (if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then 1 else 0))) =
      NormedSpace.exp (∑' q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt φ q.1 q.2},
        (single (closedOrbitHomologyClass q.property.2) (algebraMap ℚ K
          ((SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)) :
          NovikovSeries K _ (timePeriodHom φ))) := by
  have hx : Injective x :=
    injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  rw [← orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative hφ hx hxd hd
    hE hσ hφσ K, orbitZeta_eq_exp_tsum_single_sign_det_div
    (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hxd hd hmin hrep K]

include hd in
/-- *Below a period cutoff, the orbit-torus series labelled by the return maps give the orbit zeta
function.* Let {lean}`φ` be a diffeomorphism of a compact surface preserving a nondegenerate
two-form {lean}`σ`, nondegenerate only up to period {lean}`T`, and let $`x(i)`, for $`i` in a finite
type, be points of positive periods $`d(i)`, with linearized return maps
$`D(i) = d(\varphi^{[d(i)]})_{x(i)}`. Then over any $`\mathbb{Q}`-algebra {lean}`K` the product of
the orbit-torus series labelled by $`D(i)` agrees, below the period $`T + 1`, with the orbit zeta
function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) \cdot n]})_{x(i)}) e^{n [\gamma_{x(i)}]} / n\right)`
in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`: their coefficients at every class of
period at most {lean}`T` coincide. Periodic points of period greater than {lean}`T` may be
degenerate. -/
theorem
  orbitZeta_closedOrbitHomologyClass_sub_mapRingHom_tprod_fixedPointDerivative_mem_periodFiltration
    [Finite ι] {T : ℕ} (hφT : IsNondegenerateUpToPeriod I φ T) (hE : Module.finrank ℝ E = 2)
    (hσ : σ.IsNondegenerate) (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (K : Type*)
    [CommRing K] [Algebra ℚ K] :
    orbitZeta K (timePeriodHom φ)
        (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) -
      mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (∏' i, ofPowerSeries (closedOrbitHomologyClass (hxd i))
          (timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (torusWeightSeries
            (decide (0 < LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
            (if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then 1 else 0))) ∈ periodFiltration K (timePeriodHom φ) ((T : ℝ) + 1) := by
  choose P hdet hPadd hPsub hPpow hPnd using
    fun i ↦ SmoothTwoForm.exists_matrix_fixedPointDerivative hE hσ φ.contMDiff hφσ (hxd i)
  -- An iterate of period below `T + 1` has period at most `T`, so it is nondegenerate.
  have hP (i : ι) (n : ℕ) (hn : n ≠ 0)
      (hnT : n * timePeriodHom φ (closedOrbitHomologyClass (hxd i)) < (T : ℝ) + 1) :
      (1 - P i ^ n).det ≠ 0 := by
    rw [timePeriodHom_closedOrbitHomologyClass] at hnT
    have hle : d i * n ≤ T := by
      have : ((d i * n : ℕ) : ℝ) < T + 1 := by push_cast; linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    exact hPnd i T hφT n (Nat.mul_pos (hd i) (Nat.pos_of_ne_zero hn)) hle
  have hfin : Tendsto (fun i ↦ timePeriodHom φ (closedOrbitHomologyClass (hxd i))) cofinite
      atTop := by
    rw [cofinite_eq_bot]
    exact tendsto_bot
  have key := orbitZeta_sub_mapRingHom_tprod_ofPowerSeries_torusWeightSeries_mem_periodFiltration
    (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i)) hfin hdet hP K
  simp only [hPadd, hPsub, hPpow] at key
  -- As above, `key` and the goal differ only in how the tangent space is written.
  exact key

/-! ### Specialization to one variable along the time period

The time period takes integer values, so the pushforward along the integral time period
{name}`TauCeti.SmoothMappingTorus.intTimePeriodHom` specializes series indexed by
$`H_1(Y_{\varphi}; \mathbb{Z})` to series in one variable $`t`, in
$`\operatorname{Nov}(K, \mathbb{Z}, \mathbb{Z} \hookrightarrow \mathbb{R}) = K(\!(t)\!)`. It sends
the class $`[\gamma_{x i}]` of a closed orbit to its period $`d(i)`, and keeps the signs. -/

include hφ hx hd in
/-- *The univariate orbit zeta function of a mapping torus.* Let {lean}`φ` be a diffeomorphism of a
compact manifold, nondegenerate up to every period, and let $`x(i)` be distinct points of positive
periods $`d(i)`. The specialization along the time period of the orbit zeta function
$`\exp\left(\sum_i \sum_k \varepsilon(i, k + 1) / (k + 1) \cdot e^{(k + 1) [\gamma_{x(i)}]}\right)`
of their closed orbits is the orbit zeta function
$`\exp\left(\sum_i \sum_k \varepsilon(i, k + 1) / (k + 1) \cdot t^{(k + 1) d(i)}\right)` of their
periods. -/
theorem mapRingHom_intTimePeriodHom_orbitZeta_closedOrbitHomologyClass (ε : ι → ℕ → ℤ)
    (K : Type*) [CommRing K] [Algebra ℚ K] :
    mapRingHom (RingHom.id K) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i)) ε) =
      orbitZeta K (Int.castAddHom ℝ) (fun i ↦ (d i : ℤ)) ε := by
  rw [mapRingHom_orbitZeta _ _ _
    (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
    (tendsto_timePeriodHom_closedOrbitHomologyClass
      (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hx hxd hd)]
  congr 1
  funext i
  simp

include hφ hx hd in
/-- *The univariate orbit-torus product of an area-preserving surface map.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_fixedPointDerivative`, the
product over $`i` of the local series $`f_i` of the orbit tori labelled by the linearized return
maps $`D(i) = d(\varphi^{[d(i)]})_{x(i)}`, each substituted at $`t^d i`, is, over any
$`\mathbb{Q}`-algebra {lean}`K`, the univariate orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{[d(i) \cdot n]})_{x(i)}) t^{n d(i)} / n\right)`
in $`\operatorname{Nov}(K, \mathbb{Z}, \mathbb{Z} \hookrightarrow \mathbb{R})`. This is the
specialization along the time period of
{name}`SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative`.
-/
theorem orbitZeta_natCast_eq_mapRingHom_tprod_fixedPointDerivative
    (hE : Module.finrank ℝ E = 2) (hσ : σ.IsNondegenerate)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (K : Type*) [CommRing K] [Algebra ℚ K] :
    orbitZeta K (Int.castAddHom ℝ) (fun i ↦ (d i : ℤ))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (Int.castRingHom K) (AddMonoidHom.id ℤ) ⟨1, one_pos, by simp⟩
        (∏' i, ofPowerSeries (N := Int.castAddHom ℝ) (d i : ℤ) (by simpa using hd i)
          (torusWeightSeries
            (decide (0 < LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
            (if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then 1 else 0))) := by
  let ψ : NovikovSeries ℤ _ (timePeriodHom φ) →+* NovikovSeries ℤ ℤ (Int.castAddHom ℝ) :=
    mapRingHom (RingHom.id ℤ) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
  have hp := hasProd_ofPowerSeries_torusWeightSeries_fixedPointDerivative hφ hx hxd hd hE hσ hφσ
  -- The specialization is continuous, so it commutes with the product.
  have hψ := (hp.map ψ (continuous_mapRingHom _ _ _)).tprod_eq
  rw [← hp.tprod_eq] at hψ
  -- Specializing and then extending the coefficients is extending them and then specializing.
  have hcomm (a : NovikovSeries ℤ _ (timePeriodHom φ)) :
      mapRingHom (RingHom.id K) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
          (mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩ a) =
        mapRingHom (Int.castRingHom K) (AddMonoidHom.id ℤ) ⟨1, one_pos, by simp⟩ (ψ a) := by
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, mapRingHom_comp, mapRingHom_comp]
    -- Both composite coefficient maps are `Int.castRingHom K`, and both composite exponent maps
    -- are `intTimePeriodHom φ`.
    simp only [RingHom.id_comp, RingHom.comp_id, AddMonoidHom.comp_id, AddMonoidHom.id_comp]
  rw [← mapRingHom_intTimePeriodHom_orbitZeta_closedOrbitHomologyClass hφ hx hxd hd _ K,
    orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative hφ hx hxd hd hE hσ
      hφσ K, hcomm, ← hψ]
  -- Each specialized orbit-torus series is the series substituted at `t ^ d i`.
  congr 1
  refine tprod_congr fun i ↦ ?_
  rw [Function.comp_apply, mapRingHom_ofPowerSeries _ _ _ _ (by simpa using hd i),
    PowerSeries.map_id]
  congr 1
  simp

end TauCeti.SmoothMappingTorus
