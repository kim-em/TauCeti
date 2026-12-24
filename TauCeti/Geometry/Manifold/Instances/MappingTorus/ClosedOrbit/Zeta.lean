/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Basic
import TauCeti.RingTheory.NovikovSeries.OrbitZeta.FixedPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit zeta function of a mapping torus as a sum over fixed points

Let $`\varphi` be a diffeomorphism of a locally compact manifold $`M`, modelled on a
finite-dimensional real space, each of whose positive iterates has only finitely many fixed points
(for instance a diffeomorphism of a compact manifold nondegenerate up to every period), and let
$`Y_{\varphi}` be its mapping torus. A point $`y` with $`\varphi^n y = y`, $`n > 0`, gives a closed
orbit of the suspension flow of time period $`n`, with class
$`[\gamma_{y, n}] \in H_1(Y_{\varphi}; \mathbb{Z})`
({name}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass`), and a sign
$`\operatorname{sgn} \det (1 - d(\varphi^n)_y)`: the local Lefschetz index of $`y` as a fixed point
of $`\varphi^n` when $`y` is nondegenerate, and $`0` when it is degenerate. The _fixed-point form_
of the zeta function of $`\varphi` is the exponential of

$`\sum_{n \ge 1} \frac{1}{n} \sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y) e^{[\gamma_{y, n}]}`

in the Novikov completion $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)` along the time
period homomorphism $`N`, over a $`\mathbb{Q}`-algebra $`K`. Recording only the time period
$`N [\gamma_{y, n}] = n` would turn it into
$`\exp (\sum_{n \ge 1} (\sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y)) t^n / n)`.
When $`M` is compact and $`\varphi` is nondegenerate up to every period, the Lefschetz fixed-point
formula identifies these inner sums with the Lefschetz numbers $`L(\varphi^n)`; this is how the
fixed-point form compares the orbit zeta function with the homological zeta function
({module -checked}`TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz`). The
Lefschetz formula itself is
{name (scope := "TauCeti.Geometry.Manifold.FixedPointIndex.Lefschetz")}`TauCeti.intCast_finsum_sign_det_id_sub_fixedPointDerivative_eq_lefschetzNumber`.

This file proves that the fixed-point form is the orbit zeta function
({name}`TauCeti.NovikovSeries.orbitZeta`) of the periodic orbits of $`\varphi`, labelled by the
return maps: for points $`x(i)`, one on each periodic orbit, of least periods $`d(i)`,

$`\sum_{n, y} \operatorname{sgn} \det (1 - d(\varphi^n)_y) / n \cdot e^{[\gamma_{y, n}]} = \sum_i \sum_{k \ge 1} \operatorname{sgn} \det (1 - d(\varphi^{d(i) \cdot k})_{x(i)}) / k \cdot e^{k [\gamma_{x(i)}]}`

({forward}`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`). Indeed the pairs
$`(n, y)` are the pairs $`(d(i) \cdot k, \varphi^j(x(i)))` with $`k \ge 1` and $`j < d(i)`, each
exactly once ({name}`Function.periodicPairEquiv`). The class of the closed orbit of
$`\varphi^j (x i)` of period $`d(i) \cdot k` is $`k [\gamma_{x i}]`
({name}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_const_mul`,
{name}`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_apply_iterate`), its sign is that of
$`x(i)` ({name}`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`), and the $`d(i)` points of
the orbit together contribute $`d(i) / (d(i) \cdot k) = 1 / k`; this is the fixed-point form of the
orbit logarithm for any orbit-compatible labelling
({name}`TauCeti.NovikovSeries.hasSum_single_div_orbitLog`). Exponentiating,

$`\operatorname{orbitZeta} = \exp (\sum_{n, y} \operatorname{sgn} \det (1 - d(\varphi^n)_y) / n \cdot e^{[\gamma_{y, n}]})`

({forward}`TauCeti.SmoothMappingTorus.orbitZeta_eq_exp_tsum_single_sign_det_div`). The orbit zeta
function is in turn the product of the local multiplicity series of the orbit tori in
$`S^1 \times Y_{\varphi}` when $`M` is a surface and $`\varphi` is area-preserving
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ClosedOrbit")}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative`),
so this identifies that product with a sum over fixed points.

*The univariate specialization.* The integral time period
$`N : H_1(Y_{\varphi}; \mathbb{Z}) \to \mathbb{Z}`
({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom`) pushes the orbit zeta function forward to a
Novikov series on $`\mathbb{Z}`, a Laurent series in $`t = e^1`, forgetting the classes of the
orbits and keeping their periods. It is the power series

$`\exp (\sum_{n \ge 1} (\sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y)) t^n / n)`,

Mathlib's formal exponential {name}`PowerSeries.exp` substituted, evaluated at $`t`
({forward}`TauCeti.SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta`). Indeed the
pushforward of the fixed-point sum has coefficient
$`(1 / n) \sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y)` at $`t^n`, the fixed
points of $`\varphi^n` being the pairs $`(n, y)` of period $`n`, and the pushforward and the
evaluation at $`t` both commute with the exponential ({name}`TauCeti.NovikovSeries.mapRingHom_exp`,
{name}`TauCeti.NovikovSeries.ofPowerSeries_subst_exp`).

## Main results

* {forward}`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`: the terms of the fixed
  points of the iterates of $`\varphi` sum to the orbit logarithm of its periodic orbits.
* {forward}`TauCeti.SmoothMappingTorus.orbitZeta_eq_exp_tsum_single_sign_det_div`: the orbit zeta
  function is the exponential of that sum.
* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta`: its specialization
  along the time period is
  $`\exp (\sum_{n \ge 1} (\sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y)) t^n / n)`.
* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_singularHomologyMap_of_forall_proj_eq`:
  a map of mapping tori over the circle transports orbit zeta functions.

## References

* M. Hutchings and Y.-J. Lee, _Circle-valued Morse theory and Reidemeister torsion_,
  Geom. Topol. 3 (1999), Section 2.
* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

open Filter Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod φ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (K : Type*) [CommRing K] [Algebra ℚ K]

include hfin hxd hd hmin hrep in
/-- *The fixed points of the iterates sum to the orbit logarithm.* Let {lean}`φ` be a diffeomorphism
each of whose positive iterates has finitely many fixed points, and let $`x(i)` be points of least
periods {lean}`∀ i, d i > 0` such that every periodic point of {lean}`φ` lies on the orbit of
exactly one $`x(i)`. Then over any $`\mathbb{Q}`-algebra {lean}`K`, the terms
$`\operatorname{sgn} \det (1 - d(\varphi^n)_y) / n \cdot e^{[\gamma_{y, n}]}`, one for each $`n > 0`
and each fixed point $`y` of $`\varphi^n`, sum in
$`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)` to the orbit logarithm
$`\sum_i \sum_{k \ge 1} \operatorname{sgn} \det (1 - d(\varphi^{d(i) \cdot k})_{x(i)}) / k \cdot e^{k [\gamma_{x(i)}]}`
of the periodic orbits, labelled by their return maps. -/
theorem hasSum_single_sign_det_div_orbitLog :
    HasSum (fun q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt φ q.1 q.2} ↦
      (single (closedOrbitHomologyClass q.property.2) (algebraMap ℚ K
        ((SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)) :
        NovikovSeries K _ (timePeriodHom φ)))
      (orbitLog K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) := by
  have hx : Injective x :=
    injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  refine hasSum_single_div_orbitLog K hmin hd hrep
    (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
    (tendsto_timePeriodHom_closedOrbitHomologyClass hfin hx hxd hd) _ _ _ (fun i k j h ↦ ?_)
    fun i k j h ↦ ?_
  · -- The closed orbit through `φ^[j] (x i)` of period `d i * (k + 1)` has class
    -- `(k + 1) • [γ_(x i)]`.
    have key (n : ℕ) (hn : n = (k + 1) * d i) (h' : IsPeriodicPt φ n ((⇑φ)^[j] (x i))) :
        closedOrbitHomologyClass h' = (k + 1) • closedOrbitHomologyClass (hxd i) := by
      subst hn
      rw [closedOrbitHomologyClass_apply_iterate ((hxd i).const_mul (k + 1)) j,
        closedOrbitHomologyClass_const_mul]
    exact key _ (Nat.mul_comm _ _) h.2
  · -- Its sign is that of `x i`.
    rw [det_id_sub_fixedPointDerivative_apply_iterate ((hxd i).mul_const (k + 1))
      (fun _ ↦ φ.contMDiff.mdifferentiable (by simp) _) j]

include hfin hxd hd hmin hrep in
/-- *The orbit zeta function as a sum over fixed points.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, the orbit zeta function of
the periodic orbits of {lean}`φ`, labelled by their return maps, is
$`\exp (\sum_{n > 0} \sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y) / n \cdot e^{[\gamma_{y, n}]})`.
-/
theorem orbitZeta_eq_exp_tsum_single_sign_det_div :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      NormedSpace.exp (∑' q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt φ q.1 q.2},
        (single (closedOrbitHomologyClass q.property.2) (algebraMap ℚ K
          ((SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)) :
          NovikovSeries K _ (timePeriodHom φ))) := by
  rw [orbitZeta_def, (hasSum_single_sign_det_div_orbitLog hfin hxd hd hmin hrep K).tsum_eq]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
include hfin in
/-- The terms of the fixed-point sum of the iterates of {lean}`φ`, specialized to their time
periods, have coefficient
$`(1 / n) \sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y)` at the period
{lean}`n`. -/
private theorem finsum_coeff_single_natCast (n : ℕ) :
    ∑ᶠ q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt φ q.1 q.2},
        (single (q.val.1 : ℤ) (algebraMap ℚ K
          ((SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)) :
          NovikovSeries K ℤ (Int.castAddHom ℝ)).coeff n =
      (n : ℚ)⁻¹ • ((∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) : ℤ) : K) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- No closed orbit has period `0`.
    simp only [CharP.cast_eq_zero, inv_zero, zero_smul]
    exact finsum_eq_zero_of_forall_eq_zero fun q ↦
      coeff_single_of_ne (by exact_mod_cast q.property.1.ne) _
  -- The fixed points `y` of `φ^[n]` are the pairs `(n, y)` contributing to the coefficient of `n`.
  refine (finsum_congr fun q ↦ ?_).trans
    ((Function.finsum_ite_fst_eq_finsum_fixedPoints_iterate hn (fun q ↦
      (single (q.val.1 : ℤ) (algebraMap ℚ K
        ((SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)) :
        NovikovSeries K ℤ (Int.castAddHom ℝ)).coeff n)).trans ?_)
  · -- The coefficient of `n` vanishes off the pairs of period `n`.
    split_ifs with hqn
    · rfl
    · exact coeff_single_of_ne (by exact_mod_cast Ne.symm hqn) _
  have : Finite {y : M // (⇑φ)^[n] y = y} := (hfin n hn).to_subtype
  have := Fintype.ofFinite {y : M // (⇑φ)^[n] y = y}
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [coeff_single_same, Int.cast_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [div_eq_inv_mul, _root_.map_mul, map_intCast, Algebra.smul_def]

include hfin hxd hd hmin hrep in
/-- *The univariate orbit zeta function.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, the pushforward of the orbit
zeta function of the periodic orbits of {lean}`φ` along the integral time period
$`N : H_1(Y_{\varphi}; \mathbb{Z}) \to \mathbb{Z}` is the image at $`t = e^1` of the power series
$`\exp (\sum_{n \ge 1} (\sum_{\varphi^n y = y} \operatorname{sgn} \det (1 - d(\varphi^n)_y)) t^n / n)`,
the formal exponential substituted. -/
theorem mapRingHom_intTimePeriodHom_orbitZeta :
    mapRingHom (RingHom.id K) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) ((PowerSeries.exp K).subst (PowerSeries.mk fun n ↦
        (n : ℚ)⁻¹ • ((∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) : ℤ) : K))) := by
  have hpos i := timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i)
  rw [orbitZeta_def, ofPowerSeries_subst_exp _ ?hc]
  case hc => simp only [PowerSeries.constantCoeff_mk, Nat.cast_zero, inv_zero, zero_smul]
  rw [mapRingHom_exp _ _ _ (orbitLog_mem_posIdeal hpos _)]
  congr 1
  -- Compare coefficients, pushing the fixed-point sum forward along the time period.
  have hs := (hasSum_single_sign_det_div_orbitLog hfin hxd hd hmin hrep K).map
    (mapRingHom (RingHom.id K) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ))
    (continuous_mapRingHom _ _ _)
  ext h
  rw [coeff_eq_finsum_of_hasSum hs h]
  simp only [Function.comp_apply, mapRingHom_apply, map_single,
    intTimePeriodHom_closedOrbitHomologyClass, AddMonoidHom.coe_ofClass, RingHom.id_apply]
  rcases lt_or_ge h 0 with hneg | hnn
  · -- No closed orbit has negative period.
    rw [coeff_ofPowerSeries_of_forall_nsmul_ne _ fun n hn ↦ by simp at hn; omega]
    exact finsum_eq_zero_of_forall_eq_zero fun q ↦ coeff_single_of_ne (by omega) _
  · lift h to ℕ using hnn with n
    rw [finsum_coeff_single_natCast hfin, show (n : ℤ) = n • (1 : ℤ) by simp,
      coeff_ofPowerSeries_nsmul, PowerSeries.coeff_mk]

section Map

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [T2Space N] [LocallyCompactSpace N] {ψ : N ≃ₘ⟮J, J⟯ N}

include hfin hd hrep in
/-- *Maps over the circle transport orbit zeta functions.* Let $`F : Y_{\varphi} \to Y_{\psi}` be a
continuous map of mapping tori lying over the circle, and let the points $`x(i)`, one on each
periodic orbit of {lean}`φ`, have positive periods $`d(i)`, the positive iterates of {lean}`φ`
having finitely many fixed points. The pushforward along {lean}`F` of the orbit zeta function of the
closed orbits of {lean}`φ`, with any signs {lean}`ε`, is the orbit zeta function of the transported
classes $`F_* [\gamma_{x(i)}] \in H_1(Y_{\psi}; \mathbb{Z})` in the Novikov completion along the
time period of {lean}`ψ`. -/
theorem mapRingHom_orbitZeta_singularHomologyMap_of_forall_proj_eq
    (F : C(SmoothMappingTorus φ, SmoothMappingTorus ψ)) (hF : ∀ z, proj ψ (F z) = proj φ z)
    (ε : ι → ℕ → ℤ) :
    mapRingHom (RingHom.id K) (ContinuousMap.singularHomologyMap ℤ 1 F).toAddMonoidHom
        (exists_period_rescale_singularHomologyMap_of_forall_proj_eq F hF)
        (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i)) ε) =
      orbitZeta K (timePeriodHom ψ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1 F
        (closedOrbitHomologyClass (hxd i))) ε :=
  mapRingHom_orbitZeta _ _ _ (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
    (tendsto_timePeriodHom_closedOrbitHomologyClass hfin
      (injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep) hxd hd)
    ε

end Map

end TauCeti.SmoothMappingTorus
