/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.TorusAutomorphism.FixedPointIndex
public import TauCeti.Dynamics.TorusAutomorphism.Torsion.Zeta
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.FixedPointIndex
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Torus
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.CokernelIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit zeta function of the mapping torus of a linear torus automorphism

Let $`p > 0`, let $`A \in \operatorname{GL}(\iota, \mathbb{Z})` act on the torus
$`T^n = \iota \to \operatorname{AddCircle}(p)`, let $`\varphi` be a diffeomorphism of $`T^n` with
$`\varphi(x) = A \cdot x`, such as {name}`Diffeomorph.constSmul` applied to $`A`
({name}`Diffeomorph.coe_constSmul`), and let $`Y_{\varphi}` be its mapping torus. When no positive
power of $`A` has eigenvalue $`1`, that is $`\det (1 - A^n) \ne 0` for every $`n \ge 1`, each
iterate $`\varphi^n` has finitely many fixed points
({name}`AddCircle.finite_ptsOfPeriod_generalLinearGroup_smul_iff`), so the periodic orbits of
$`\varphi` define the orbit zeta function of the suspension flow of $`Y_{\varphi}`
({name}`TauCeti.SmoothMappingTorus.orbitZeta_eq_exp_tsum_single_sign_det_div`). This file identifies
its univariate specialization along the integral time period
$`N : H_1(Y_{\varphi}; \mathbb{Z}) \to \mathbb{Z}` with the Lefschetz zeta function of $`\varphi`
({forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`):

$`N_* \zeta_{\mathrm{orb}} = \exp (\sum_{n \ge 1} L(\varphi^n) t^n / n) = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)`,

evaluated at $`t = e^1`. The orbit zeta function and the Lefschetz zeta function agree exactly when
the Lefschetz fixed-point formula holds for every iterate
({name}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff`), and
for $`\varphi(x) = A \cdot x` both sides of that formula are $`\det (1 - A^n)` ({name}`AddCircle`
{name (full := AddCircle.finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul_eq_lefschetzNumber)}`finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul_eq_lefschetzNumber`).

On the two-torus with $`\det A = 1`, an area-preserving linear map, the Lefschetz zeta function is
the homology determinant formula $`\det (1 - t A) / (1 - t)^2`, so this is also the specialized
orbit zeta function ({name}`TauCeti.SmoothMappingTorus`
{forward (full := TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul)}`mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul`).
For Arnold's cat map {forward_lean}`A = !![2, 1; 1, 1]`, every iterate of which is nondegenerate, it
is $`(1 - 3 t + t^2) / (1 - t)^2 = 1 - t - 2 t^2 - 3 t^3 - \cdots`, with vacuum coefficient $`1`
({forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`).

*The orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})`.* Before the univariate
specialization, the orbit zeta function lives in the Novikov ring of $`H_1(Y_{\varphi}; \mathbb{Z})`
along the time period, and records the integral class of every closed orbit, torsion included. Let
$`[\gamma_0]` be the class of the closed orbit of period $`1` through the fixed point $`0`, and
$`j : T = \mathbb{Z}^i / (1 - A) \mathbb{Z}^i \to H_1(Y_{\varphi}; \mathbb{Z})` the injective map
induced by the inclusion of the fibre ({name}`TauCeti.SmoothMappingTorus.fiberCokernelHom`). The
closed orbit through a point $`y` of period $`n` has class $`n \cdot [\gamma_0] - j(\tau_n y)`,
where $`\tau_n y` is its torsion label ({name}`TauCeti.SmoothMappingTorus`
{name (full := TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom)}`closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom`),
and $`(c, n) \mapsto n \cdot [\gamma_0] - j c` is an isomorphism
$`T \times \mathbb{Z} \simeq H_1(Y_{\varphi}; \mathbb{Z})`
({name}`TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv`). So the orbit zeta function is the
pushforward of the torsion-labelled one
({forward}`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul`),
which {name}`AddCircle.orbitZeta_torsionLabel_eq` computes, and

$`\zeta_{\mathrm{orb}} = 1 + (\sum_{c \in T} |\det (1 - A)|^{-1} e^{-j c}) (\zeta_A(e^{[\gamma_0]}) - 1)`,
$`\zeta_A = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)`

({forward}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`). Its
coefficient at $`n \cdot [\gamma_0] - j c`, $`n \ge 1`, is $`[t^n] \zeta_A / |\det (1 - A)|` for
every $`c \in T`
({forward}`TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_of_coe_eq_smul`);
that is, at every class of time period $`n \ge 1`, whatever its torsion part
({forward}`TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_coe_eq_smul`). It vanishes at every class
not of the form $`n \cdot [\gamma_0] - j c` with $`n \ge 0`
({forward}`TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul`).
The nonconstant coefficients of $`\zeta_A` are thus shared equally among the $`|\det (1 - A)|`
classes over each period, and the refined series is not the univariate one placed on the multiples
of $`[\gamma_0]`, unless $`\det (1 - A) = \pm1`. Then $`T` is trivial, as for the cat map, and
$`\zeta_{\mathrm{orb}} = \zeta_A(e^{[\gamma_0]})` ({name}`TauCeti.SmoothMappingTorus`
{forward (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one)}`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one`).
For the cat map, $`\det (1 - P) = -1`, and the refined series is
$`1 - e^{[\gamma_0]} - 2 e^{2 [\gamma_0]} - 3 e^{3 [\gamma_0]} - \cdots`, with vacuum coefficient
$`1` ({name}`TauCeti.SmoothMappingTorus`
{forward (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul)}`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`).

*Perturbations.* A diffeomorphism $`\psi` of the torus homotopic to $`x \mapsto A \cdot x` whose
iterates have only nondegenerate fixed points, such as a generic perturbation of
$`x \mapsto A \cdot x`, has the same univariate orbit zeta function
$`\exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)`, even when some $`A^n` has eigenvalue $`1`
({name}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta` applied to
$`f(x) = A \cdot x`, whose Lefschetz numbers are $`\det (1 - A^n)`,
{name}`Matrix.lefschetzZeta_smulVecHom`): both are the fixed-point index zeta function of
$`x \mapsto A \cdot x`, which is its Lefschetz zeta function
({name}`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`). For a perturbation of the identity of
a torus of positive dimension it is $`1`
({forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_one_of_homotopic_id`).

The statements are about any choice of points $`x(i)`, one on each periodic orbit of $`\varphi`, of
least periods $`d(i)`; such a choice exists
({name}`Function.exists_forall_mem_periodicPts_existsUnique_iterate_eq`).

## Main results

* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`:
  the univariate orbit zeta function of the mapping torus of $`x \mapsto A \cdot x` is its Lefschetz
  zeta function.
* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_subst_exp_of_coe_eq_smul`:
  it is $`\exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)`.
* {name}`TauCeti.SmoothMappingTorus`
  {forward (full := TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul)}`mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul`:
  on the two-torus with $`\det A = 1` it is $`\det (1 - t A) / (1 - t)^2`.
* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`:
  for the cat map it is $`1 - t - 2 t^2 - 3 t^3 - \cdots`.
* {forward}`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul`:
  the orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})` is the pushforward of the
  torsion-labelled one.
* {forward}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`: the
  orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})` is
  $`1 + P (\zeta_A(e^{[\gamma_0]}) - 1)`, with $`P = \sum_{c \in T} |\det (1 - A)|^{-1} e^{-j c}`.
* {forward}`TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_of_coe_eq_smul`,
  {forward}`TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul`:
  its coefficients and its support.
* {forward}`TauCeti.SmoothMappingTorus.coeff_orbitZeta_fiberCokernelHom_eq_zero_of_coe_eq_smul`: it
  vanishes at the classes of the nonzero torsion labels, which have time period $`0`.
* {forward}`TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_coe_eq_smul`: its coefficient at any class
  of time period $`n \ge 1` is $`[t^n] \zeta_A / |\det (1 - A)|`.
* {name}`TauCeti.SmoothMappingTorus`
  {forward (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one)}`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one`:
  when $`\det (1 - A) = \pm1` it is $`\zeta_A(e^{[\gamma_0]})`.
* {name}`TauCeti.SmoothMappingTorus`
  {forward (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul)}`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`:
  for the cat map it is the image at {forward_lean}`e^[γ₀]` of $`1 - t - 2 t^2 - 3 t^3 - \cdots`.
* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_one_of_homotopic_id`: for a
  nondegenerate perturbation of the identity it is $`1`.

## References

* S. Smale, _Differentiable dynamical systems_, Bull. Amer. Math. Soc. 73 (1967), 747–817.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158, Lemma 3.1.
* M. Hutchings and Y.-J. Lee, _Circle-valued Morse theory and Reidemeister torsion_,
  Geom. Topol. 3 (1999), Section 2.
* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_,
  Cambridge University Press, 1995, Section 1.8.
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι] {A : GL ι ℤ}
  {φ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}
  {κ : Type*} {x : κ → ι → AddCircle p} {d : κ → ℕ}

variable (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0)
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (k : Type) [Field k] [Algebra ℚ k]

open AddCircle in
include hφ hA hxd hd hmin hrep in
/-- *The orbit zeta function of the mapping torus of a linear torus automorphism is its Lefschetz
zeta function.* Let $`A \in \operatorname{GL}(\iota, \mathbb{Z})` act on the torus
{lean}`ι → AddCircle p` by the diffeomorphism $`\varphi(x) = A \cdot x`, with
$`\det (1 - A^n) \ne 0` for every $`n \ge 1`, let $`x(i)` be points of least periods $`d(i)`, one on
each periodic orbit of {lean}`φ`, and let {lean}`k` be a field of characteristic zero. The
pushforward of the orbit zeta function of the mapping torus of {lean}`φ` along the integral time
period is the image at $`t = e^1` of the Lefschetz zeta function
$`\exp (\sum_{n \ge 1} L(\varphi^n) t^n / n)` of {lean}`φ`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        ((⟨φ, φ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)).lefschetzZeta k) := by
  have := algebraRat.charZero k
  refine (mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff
    (fun n hn ↦ hφ ▸ (finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn)) hxd hd
    hmin hrep k).2 fun n _ ↦ ?_
  -- Both sides of the Lefschetz formula for `φⁿ` only see the map `⇑φ = fun y ↦ A • y`.
  suffices key : ∀ (f : (ι → AddCircle p) → ι → AddCircle p) (hf : Continuous f),
      f = (fun y ↦ A • y) →
      ((∑ᶠ y : {y : ι → AddCircle p // f^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) f^[n] y)) :
          ℤ) : ℤ) : k) =
        (⟨f^[n], hf.iterate n⟩ : C(ι → AddCircle p, ι → AddCircle p)).lefschetzNumber k from
    key φ φ.continuous hφ
  rintro f hf rfl
  exact
    finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul_eq_lefschetzNumber
      p k A n

include hφ hA hxd hd hmin hrep in
/-- *The orbit zeta function of the mapping torus of a linear torus automorphism.* Under the
hypotheses of
{name}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`,
the pushforward of the orbit zeta function of the mapping torus of $`\varphi(x) = A \cdot x` along
the integral time period is the image at $`t = e^1` of
$`\exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_subst_exp_of_coe_eq_smul :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) ((PowerSeries.exp k).subst
        (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : k))) := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul hφ hA hxd hd hmin hrep k,
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ]
  -- `continuousMap_eq_smulVecHom` produces `ContinuousMap.ofClass`, while
  -- `lefschetzZeta_smulVecHom` is stated with `toContinuousMap`; the two agree by unfolding.
  erw [Matrix.lefschetzZeta_smulVecHom _ k (Fact.out : 0 < p).ne']

/-- *The orbit zeta function of the mapping torus of an area-preserving linear map of the
two-torus.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`
on the two-torus {lean}`Fin 2 → AddCircle p`, if moreover $`\det A = 1`, the pushforward of the
orbit zeta function of the mapping torus of $`\varphi(x) = A \cdot x` along the integral time period
is the image at $`t = e^1` of the homology determinant formula $`\det (1 - t A) / (1 - t)^2`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul {A : GL (Fin 2) ℤ}
    {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}
    (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0)
    {x : κ → Fin 2 → AddCircle p} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
    (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        ((((A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom k)).charpolyRev : PowerSeries k) *
          PowerSeries.mk 1 ^ 2) := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul hφ hA hxd hd hmin hrep k,
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ]
  -- As above, `ContinuousMap.ofClass` and `toContinuousMap` agree by unfolding.
  erw [Matrix.lefschetzZeta_smulVecHom_fin_two_of_det_eq_one hdet k (Fact.out : 0 < p).ne']

/-- *The orbit zeta function of the mapping torus of Arnold's cat map.* Let {lean}`φ` be the cat map
$`x \mapsto P \cdot x` of the torus {lean}`Fin 2 → AddCircle p`, {forward_lean}`P = !![2, 1; 1, 1]`,
and let $`x(i)` be points of least periods $`d(i)`, one on each periodic orbit of {lean}`φ`. The
pushforward of the orbit zeta function of the mapping torus of {lean}`φ` along the integral time
period is the image at $`t = e^1` of
$`(1 - 3 t + t^2) / (1 - t)^2 = 1 - t - 2 t^2 - 3 t^3 - \cdots`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul
    {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) {x : κ → Fin 2 → AddCircle p}
    (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod φ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y) :
    mapRingHom (RingHom.id ℚ) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta ℚ (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) (PowerSeries.mk fun n ↦ if n = 0 then 1 else -(n : ℚ)) := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul hφ
      (fun _ hn ↦ det_one_sub_coe_catMapUnit_pow_ne_zero hn.ne') hxd hd hmin hrep ℚ,
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ, coe_catMapUnit]
  -- As above, `ContinuousMap.ofClass` and `toContinuousMap` agree by unfolding.
  erw [lefschetzZeta_smulVecHom_catMap]

/-! ### The orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})` -/

section Homology

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The map $`(c, n) \mapsto n [\gamma_0] - \iota c` rescales time periods by $`1`: it is an
exponent map along which Novikov series indexed by torsion labels and periods push forward to series
indexed by $`H_1(Y_{\varphi}; \mathbb{Z})`. -/
theorem exists_period_rescale_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y) :
    ∃ c > 0, ∀ a, timePeriodHom φ (torsionPeriodClassHom φ hφ a) =
      c * (Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ) a :=
  ⟨1, one_pos, fun a ↦ by simp⟩

/-- The Lefschetz sign of a point of period {lean}`n` of $`\varphi(x) = A \cdot x` is
$`\operatorname{sgn} \det (1 - A^n)`. -/
private theorem sign_det_id_sub_fixedPointDerivative_iterate (hφ : ⇑φ = fun y ↦ A • y) (n : ℕ)
    {y : ι → AddCircle p} (hy : (⇑φ)^[n] y = y) :
    SignType.sign (LinearMap.det (LinearMap.id -
        fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[n] ⟨y, hy⟩)) =
      SignType.sign (1 - (A : Matrix ι ι ℤ) ^ n).det := by
  -- The fixed-point equation mentions `⇑φ`, so it is rewritten along with the map.
  revert hy
  rw [hφ]
  intro hy
  rw [AddCircle.det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul p A n ⟨y, hy⟩,
    sign_intCast]

include hφ hA hxd hd in
/-- *The orbit zeta function of the mapping torus as a pushforward of the torsion-labelled one.* Let
$`A \in \operatorname{GL}(\iota, \mathbb{Z})` act on the torus {lean}`ι → AddCircle p` by the
diffeomorphism $`\varphi(x) = A \cdot x`, with $`\det (1 - A^n) \ne 0` for every $`n \ge 1`, and let
$`x(i)` be distinct points of periods $`d(i) > 0`, such as one point on each periodic orbit of
{lean}`φ`. Over a commutative $`\mathbb{Q}`-algebra {lean}`K`, the orbit zeta function of the
mapping torus of {lean}`φ`, with the closed orbits labelled by their classes in
$`H_1(Y_{\varphi}; \mathbb{Z})` and their iterates by their Lefschetz signs, is the pushforward
along $`(c, n) \mapsto n [\gamma_0] - \iota c` of the orbit zeta function with the orbits labelled
by their torsion labels and periods ({name}`AddCircle.orbitZeta_torsionLabel_eq`). -/
theorem orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul
    (hx : Function.Injective x) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (RingHom.id K) (torsionPeriodClassHom φ hφ)
        (exists_period_rescale_torsionPeriodClassHom hφ)
        (orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
          (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i))
            (Fact.out : 0 < p).ne' ⟨x i, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt
              (hφ ▸ hxd i)⟩, (d i : ℤ)))
          (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det)) := by
  have hfin := tendsto_timePeriodHom_closedOrbitHomologyClass
    (fun n hn ↦ hφ ▸ (AddCircle.finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn))
    hx hxd hd
  rw [mapRingHom_orbitZeta _ _ _ (fun i ↦ by simpa using hd i) (by simpa using hfin)]
  congr 1
  · funext i
    exact closedOrbitHomologyClass_eq_torsionPeriodClassHom hφ (hA _ (hd i)) (hxd i)
  · funext i n
    exact congrArg _ (sign_det_id_sub_fixedPointDerivative_iterate hφ _ _)

include hφ hA hxd hd hmin hrep in
/-- *The orbit zeta function of the mapping torus of a linear torus automorphism, indexed by
$`H_1(Y_{\varphi}; \mathbb{Z})`.* Let $`A \in \operatorname{GL}(\iota, \mathbb{Z})` act on the torus
{lean}`ι → AddCircle p` by the diffeomorphism $`\varphi(x) = A \cdot x`, with
$`\det (1 - A^n) \ne 0` for every $`n \ge 1`, and let $`x(i)` be points of least periods $`d(i)`,
one on each periodic orbit of {lean}`φ`. Let $`[\gamma_0] \in H_1(Y_{\varphi}; \mathbb{Z})` be the
class of the closed orbit of period $`1` through $`0`, and
$`j : \mathbb{Z}^i / (1 - A) \mathbb{Z}^i \to H_1(Y_{\varphi}; \mathbb{Z})` the map induced by the
inclusion of the fibre ({name}`TauCeti.SmoothMappingTorus.fiberCokernelHom`). Over a commutative
$`\mathbb{Q}`-algebra {lean}`K`, the orbit zeta function of the closed orbits of the suspension
flow, in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}))` along the time period, is

$`1 + (\sum_{c} |\det (1 - A)|^{-1} e^{-j c}) (\zeta_A(e^{[\gamma_0]}) - 1)`,

where $`\zeta_A = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)` is the univariate zeta function of
{lean}`A`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      1 + (∑ᶠ c, single (-fiberCokernelHom φ hφ c)
          (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        (ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
          (timePeriodHom_closedOrbitHomologyClass_pos (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
            one_pos) ((PowerSeries.exp K).subst
            (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) - 1) := by
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
      (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))
  rw [orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul hφ hA hxd hd K
      (injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep),
    AddCircle.orbitZeta_torsionLabel_eq (Fact.out : 0 < p).ne' hA K (hφ ▸ hxd) hd (hφ ▸ hmin)
      (hφ ▸ hrep), map_add, _root_.map_one, _root_.map_mul, map_sub, _root_.map_one,
    map_finsum _ (Set.toFinite _), mapRingHom_ofPowerSeries (hφγ := by simp)]
  simp [mapRingHom_apply, map_single]

include hφ hA hxd hd hmin hrep in
/-- *The coefficients of the orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})`, by time
period.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, the
coefficient of the orbit zeta function of the mapping torus at a class
$`h \in H_1(Y_{\varphi}; \mathbb{Z})` of time period $`n \ge 1` is
$`[t^n] \zeta_A / |\det (1 - A)|`, where $`\zeta_A = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)`
is the univariate zeta function of {lean}`A`. It depends only on the period: every torsion class
receives the same share of the coefficient of $`\zeta_A`. -/
theorem coeff_orbitZeta_of_coe_eq_smul
    {h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1} {n : ℕ}
    (hh : intTimePeriodHom φ h = n) (hn : 0 < n) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff h =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff n ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  obtain ⟨⟨c, m⟩, rfl⟩ := (torsionPeriodClassEquiv φ hφ).surjective h
  rw [coe_torsionPeriodClassEquiv] at hh ⊢
  -- The period of `m [γ₀] - ι c` is `m`.
  obtain rfl : m = n := by simpa only [intTimePeriodHom_torsionPeriodClassHom] using hh
  rw [orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul hφ hA hxd hd K
      (injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep),
    mapRingHom_apply, coeff_map_of_injective _ _ _ (torsionPeriodClassHom_injective hφ)]
  exact AddCircle.coeff_orbitZeta_torsionLabel (Fact.out : 0 < p).ne' hA K (hφ ▸ hxd) hd
    (hφ ▸ hmin) (hφ ▸ hrep) c hn

include hφ hA hxd hd hmin hrep in
/-- *The coefficients of the orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})`.* Under
the hypotheses of
{name}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, for every
class $`c \in \mathbb{Z}^i / (1 - A) \mathbb{Z}^i`, the coefficient of the orbit zeta function at
$`k \cdot [\gamma_0] - j c`, $`k \ge 1`, is $`[t^k] \zeta_A / |\det (1 - A)|`, where $`j` =
{name}`TauCeti.SmoothMappingTorus.fiberCokernelHom` is induced by the inclusion of the fibre. -/
theorem coeff_orbitZeta_closedOrbitHomologyClass_of_coe_eq_smul
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) {k : ℕ}
    (hk : 0 < k) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff
        (k • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
          fiberCokernelHom φ hφ c) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff k ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  have h := torsionPeriodClassHom_apply hφ c k
  rw [natCast_zsmul] at h
  rw [← h]
  exact coeff_orbitZeta_of_coe_eq_smul hφ hA hxd hd hmin hrep K
    (intTimePeriodHom_torsionPeriodClassHom hφ (c, k)) hk

include hφ hxd hd in
/-- *The support of the orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})`.* Under the
hypotheses of
{name}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, except that
the $`d(i)` need not be least periods, the $`x(i)` need not represent the periodic orbits, and no
nondegeneracy of the iterates of {lean}`A` is assumed, the orbit zeta function vanishes at every
class that is not of the form $`n \cdot [\gamma_0] - j c` with $`n \ge 0`, where $`j` =
{name}`TauCeti.SmoothMappingTorus.fiberCokernelHom`. -/
theorem coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul
    {h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hh : ∀ (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup)
      (n : ℕ), n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ c ≠ h) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff h = 0 := by
  -- Every class is `m [γ₀] - j c`, by `TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv`.
  obtain ⟨⟨c, m⟩, rfl⟩ := torsionPeriodClassHom_surjective hφ h
  rcases lt_or_ge m 0 with hm | hm
  · -- A class of negative time period lies below the support of `ζ - 1` and is not `0`.
    refine coeff_orbitZeta_eq_zero_of_lt_of_ne_zero one_pos
      (fun i ↦ by rw [timePeriodHom_closedOrbitHomologyClass]; exact_mod_cast hd i)
      (fun h ↦ hm.ne (congrArg Prod.snd ((injective_iff_map_eq_zero _).1
        (torsionPeriodClassHom_injective hφ) _ h))) ?_
    rw [timePeriodHom_torsionPeriodClassHom]
    exact_mod_cast hm.trans zero_lt_one
  · lift m to ℕ using hm
    exact absurd (by rw [torsionPeriodClassHom_apply, natCast_zsmul]) (hh c m)

include hxd hd in
/-- *The orbit zeta function indexed by $`H_1(Y_{\varphi}; \mathbb{Z})` at the classes of the
fibre.* Under the hypotheses of {name}`TauCeti.SmoothMappingTorus`
{name}`coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul`, the coefficient of the
orbit zeta function at the class $`j(c)` of a nonzero torsion label {lean}`c` vanishes, where $`j` =
{name}`TauCeti.SmoothMappingTorus.fiberCokernelHom`. Together with the constant coefficient $`1` at
the class $`0`, this gives the orbit zeta function at every class of time period $`0`. -/
theorem coeff_orbitZeta_fiberCokernelHom_eq_zero_of_coe_eq_smul
    {c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup}
    (hc : c ≠ 0) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff (fiberCokernelHom φ hφ c) = 0 :=
  coeff_orbitZeta_eq_zero_of_lt_of_ne_zero one_pos
    (fun i ↦ by rw [timePeriodHom_closedOrbitHomologyClass]; exact_mod_cast hd i)
    ((map_ne_zero_iff _ (fiberCokernelHom_injective hφ)).2 hc)
    (by rw [timePeriodHom_fiberCokernelHom]; exact zero_lt_one)

include hφ hA hxd hd hmin hrep in
/-- *Unimodular $`1 - A`.* Under the hypotheses of
{name}`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, if moreover
$`\det (1 - A) = \pm1`, as for Arnold's cat map, then the orbit zeta function indexed by
$`H_1(Y_{\varphi}; \mathbb{Z})` is the univariate zeta function
$`\zeta_A = \exp (\sum_{n \ge 1} \det (1 - A^n) t^n / n)` at {forward_lean}`t = e^[γ₀]`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one
    (hdet : (1 - (A : Matrix ι ι ℤ)).det.natAbs = 1) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
        (timePeriodHom_closedOrbitHomologyClass_pos (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
          one_pos) ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  -- `ℤⁱ / (1 - A) ℤⁱ` has `|det (1 - A)| = 1` element, so the average over it is `1`.
  have hsub : Subsingleton
      ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.subsingleton_quotient_range_mulVecLin_of_isUnit_det (Int.isUnit_iff_natAbs_eq.2 hdet)
  rw [orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul hφ hA hxd hd hmin hrep K,
    finsum_eq_single _ 0 fun c hc ↦ absurd (Subsingleton.elim c 0) hc, hdet]
  simp

end Homology

/-- *The orbit zeta function of the mapping torus of Arnold's cat map, indexed by $`H_1`.* Let
{lean}`φ` be the cat map $`x \mapsto P \cdot x` of the torus {lean}`Fin 2 → AddCircle p`,
{forward_lean}`P = !![2, 1; 1, 1]`, and let $`x(i)` be points of least periods $`d(i)`, one on each
periodic orbit of {lean}`φ`. Since $`\det (1 - P) = -1`, the orbit zeta function of the mapping
torus of {lean}`φ`, with each closed orbit at its class in $`H_1(Y_{\varphi}; \mathbb{Z})`, is the
image at {forward_lean}`e^[γ₀]` of $`(1 - 3 t + t^2) / (1 - t)^2 = 1 - t - 2 t^2 - 3 t^3 - \cdots`,
where $`[\gamma_0]` is the class of the closed orbit of period $`1` through $`0`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul
    {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) {x : κ → Fin 2 → AddCircle p}
    (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod φ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y) :
    orbitZeta ℚ (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
        (timePeriodHom_closedOrbitHomologyClass_pos (isPeriodicPt_zero_of_coe_eq_smul hφ 1) one_pos)
        (PowerSeries.mk fun n ↦ if n = 0 then 1 else -(n : ℚ)) := by
  rw [orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one hφ
    (fun _ hn ↦ det_one_sub_coe_catMapUnit_pow_ne_zero hn.ne') hxd hd hmin hrep ℚ
    (Int.isUnit_iff_natAbs_eq.1 isUnit_det_one_sub_coe_catMapUnit), coe_catMapUnit,
    ← subst_exp_two_sub_trace_catMap_pow]
  congr 3
  ext n
  rw [det_one_sub_catMap_pow, Int.cast_sub, Int.cast_ofNat]

/-! ### Perturbations of a linear map -/

omit [DecidableEq ι] in
/-- *The orbit zeta function of a perturbation of the identity of a torus is $`1`.* Let {lean}`ψ` be
a diffeomorphism of a torus {lean}`ι → AddCircle p` of positive dimension, homotopic to the
identity, all of whose iterates have only nondegenerate fixed points, such as a generic Hamiltonian
perturbation of the identity of the two-torus, and let $`x(i)` be points of least periods
$`d(i) > 0`, one on each periodic orbit of {lean}`ψ`. Over a field {lean}`k` of characteristic zero,
the pushforward of the orbit zeta function of the mapping torus of {lean}`ψ` along the integral time
period is $`1`: its coefficient in every positive period vanishes. The identity itself has only
degenerate, nonisolated periodic points, and its contribution is computed through the fixed-point
index ({name}`AddCircle.fixedPointIndexZeta_id`). -/
theorem mapRingHom_orbitZeta_eq_one_of_homotopic_id [Nonempty ι]
    {ψ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (hnd : ∀ N, IsNondegenerateUpToPeriod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ψ N)
    (hψ : (⟨ψ, ψ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)).Homotopic
      (ContinuousMap.id _)) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑ψ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) = 1 := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta hxd hd hmin hrep k hnd hψ,
    AddCircle.fixedPointIndexZeta_id, _root_.map_one]

end TauCeti.SmoothMappingTorus
