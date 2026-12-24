/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Isotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit zeta functions of perturbations within a homotopy class

Let $`f` be a continuous self-map of a manifold $`M`, whose fixed points may be degenerate or not
isolated, so that it has no orbit zeta function. Its Lefschetz zeta function
$`\zeta_f = \exp (\sum_{n \ge 1} L(f^n) t^n / n)` ({name}`ContinuousMap.lefschetzZeta`) is defined
from homology alone, and it is a homotopy invariant
({name}`ContinuousMap.lefschetzZeta_eq_of_homotopic`). So it can be computed from any diffeomorphism
$`\psi` homotopic to $`f` whose iterates have finitely many fixed points, such as a Hamiltonian
perturbation of an area-preserving surface map making its periodic orbits nondegenerate: the
univariate orbit zeta function of the mapping torus $`Y_{\psi}` is $`\zeta_f` exactly when the
signed fixed-point count of every iterate $`\psi^n` is the Lefschetz number $`L(f^n)`
({forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic`).
The Lefschetz side depends on $`f` only through its homotopy class, so it is the same for every such
perturbation $`\psi`. For a degree-one map $`f` of a closed oriented surface, $`\zeta_f` is the
homology determinant formula $`\det (1 - t P) / (1 - t)^2` with $`P = f_*` on $`H_1(M; k)` (in the
namespace TauCeti.SmoothMappingTorus,
{forward (full := TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic)}`mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic`).
A perturbation $`\psi` with $`\psi \circ \Phi_1 = \varphi` for a diffeotopy $`\Phi`, such as
$`\psi = \varphi \circ \Phi_1^{-1}` for the final map $`\Phi_1` of a Hamiltonian isotopy, is
homotopic to $`\varphi` ({name}`TauCeti.Diffeotopy.continuousMap_homotopic_of_mul_final_eq`), so
$`f = \varphi` applies.

*The classes of the orbits.* The orbit zeta function of $`\psi` before specialization is indexed by
$`H_1(Y_{\psi}; \mathbb{Z})`. A continuous map $`Y_{\psi} \to Y_{\varphi}` of mapping tori lying
over the circle preserves time periods
({name}`TauCeti.SmoothMappingTorus.timePeriodHom_singularHomologyMap_of_forall_proj_eq`), so it
carries the orbit zeta function of $`\psi` to the orbit zeta function, in the Novikov completion of
$`H_1(Y_{\varphi}; \mathbb{Z})` along the time period of $`\varphi`, of the transported classes of
the closed orbits of $`\psi`, with the same signs
({name}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_singularHomologyMap_of_forall_proj_eq`).
When $`\psi \circ \Phi_1 = \varphi`, the diffeomorphism $`Y_{\varphi} \simeq Y_{\psi}` of mapping
tori induced by $`\Phi` ({name}`TauCeti.SmoothMappingTorus.congrDiffeotopy`) lies over the circle,
so its inverse is such a map
({forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_symm_congrDiffeotopy`). This puts the
orbit zeta functions of all perturbations of $`\varphi` in one completed group ring.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic`:
  the univariate orbit zeta function of $`\psi` is the Lefschetz zeta function of any map homotopic
  to $`\psi` if and only if the Lefschetz fixed-point formula holds for the iterates of $`\psi`.
* in the namespace TauCeti.SmoothMappingTorus,
  {forward (full := TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic)}`mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic`:
  the surface form, with the homology determinant formula of the homotopic map.
* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_symm_congrDiffeotopy`: the orbit zeta
  function of an isotopic perturbation $`\psi` of $`\varphi`, transported to
  $`H_1(Y_{\varphi}; \mathbb{Z})`.
* {forward}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_symm_congrDiffeotopy_of_finite`: the
  same for finitely many closed orbits of $`\psi`.

## References

* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158, Lemma 3.1 (the homological zeta function of a degenerate map).
* S. Smale, _Differentiable dynamical systems_, Bull. Amer. Math. Soc. 73 (1967), 747–817 (the
  Lefschetz zeta function and its determinant formula).
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

section Lefschetz

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {ψ : M ≃ₘ⟮I, I⟯ M}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod ψ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  (k : Type) [Field k] [Algebra ℚ k]

include hfin hxd hd hmin hrep in
/-- *The orbit zeta function of a perturbation and the Lefschetz zeta function.* Let {lean}`ψ`
satisfy the hypotheses of {name}`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`,
and let {lean}`f` be a continuous map homotopic to {lean}`ψ`, such as a diffeomorphism of which
{lean}`ψ` is an isotopic perturbation. Over a field {lean}`k` of characteristic zero, the
pushforward of the orbit zeta function of the periodic orbits of {lean}`ψ` along the integral time
period is the image at $`t = e^1` of the Lefschetz zeta function of {lean}`f` if and only if, for
every $`n \ge 1`, the fixed points of $`\psi^n` counted with their signs
$`\operatorname{sgn} \det (1 - d(\psi^n)_y)` add up to the Lefschetz number $`L(f^n)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic {f : C(M, M)}
    (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) (f.lefschetzZeta k) ↔
    ∀ n, 0 < n → ((∑ᶠ y : {y : M // (⇑ψ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨f^[n], f.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  simp_rw [← ContinuousMap.lefschetzZeta_eq_of_homotopic hf,
    ← ContinuousMap.lefschetzNumber_iterate_eq_of_homotopic hf]
  exact mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff hfin hxd hd hmin hrep k

end Lefschetz

section Surface

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteCWType M] {ψ : M ≃ₘ⟮I, I⟯ M}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod ψ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  (o : HomologicalOrientation M E 2) (hE : finrank ℝ E = 2) (k : Type) [Field k] [Algebra ℚ k]

include hfin hxd hd hmin hrep in
/-- *The orbit zeta function of a perturbation and the homology determinant formula.* Let {lean}`M`
be a closed connected surface with a homological orientation, of finite CW type, let {lean}`ψ` be a
diffeomorphism of {lean}`M` satisfying the hypotheses of
{name}`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, and let {lean}`f` be a
continuous map of degree one homotopic to {lean}`ψ`, such as an orientation-preserving
diffeomorphism of which {lean}`ψ` is an isotopic perturbation. Over a field {lean}`k` of
characteristic zero, the pushforward of the orbit zeta function of the periodic orbits of {lean}`ψ`
along the integral time period is the image at $`t = e^1` of $`\det (1 - t P) / (1 - t)^2`, with
$`P = f_*` on $`H_1(M; k)`, if and only if, for every $`n \ge 1`, the fixed points of $`\psi^n`
counted with their signs $`\operatorname{sgn} \det (1 - d(\psi^n)_y)` add up to the Lefschetz number
$`L(f^n)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic
    {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) (hf₁ : o.degree o hE f = 1) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
          ((1 - PowerSeries.X) ^ 2)⁻¹) ↔
    ∀ n, 0 < n → ((∑ᶠ y : {y : M // (⇑ψ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨f^[n], f.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  rw [← o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hf₁]
  exact mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic
    hfin hxd hd hmin hrep k hf

end Surface

section Isotopy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ ψ : M ≃ₘ⟮I, I⟯ M}

variable (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ)

/-- The inverse of the diffeomorphism $`Y_{\varphi} \simeq Y_{\psi}` induced by a diffeotopy
{lean}`Φ` with $`\psi \circ \Phi_1 = \varphi` preserves time periods, so it is an exponent map for
the Novikov completions along the time periods. -/
theorem exists_period_rescale_singularHomologyMap_symm_congrDiffeotopy :
    ∃ c > 0, ∀ h, timePeriodHom φ ((ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom h) =
        c * timePeriodHom ψ h :=
  exists_period_rescale_singularHomologyMap_of_forall_proj_eq _ fun _ ↦ by simp

/-- The inverse of the diffeomorphism $`Y_{\varphi} \simeq Y_{\psi}` induced by a diffeotopy
{lean}`Φ` with $`\psi \circ \Phi_1 = \varphi` lies over the circle, so it intertwines the integral
time periods of {lean}`ψ` and {lean}`φ`. -/
theorem intTimePeriodHom_comp_singularHomologyMap_symm_congrDiffeotopy :
    (intTimePeriodHom φ).comp (ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom =
      intTimePeriodHom ψ :=
  AddMonoidHom.ext <| intTimePeriodHom_singularHomologyMap_of_forall_proj_eq _ fun _ ↦ by simp

variable {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod ψ n).Finite) (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  (K : Type*) [CommRing K] [Algebra ℚ K]

include hfin hd hrep in
/-- *The orbit zeta function of an isotopic perturbation in the homology of the original mapping
torus.* Let $`\psi \circ \Phi_1 = \varphi` for a diffeotopy {lean}`Φ`, so that {lean}`Φ` induces a
diffeomorphism $`F : Y_{\varphi} \simeq Y_{\psi}` over the circle, and let the points $`x(i)`, one
on each periodic orbit of {lean}`ψ`, have positive periods $`d(i)`, the positive iterates of
{lean}`ψ` having finitely many fixed points. The pushforward along $`F^{-1}` of the orbit zeta
function of the closed orbits of {lean}`ψ`, with any signs {lean}`ε`, is the orbit zeta function of
the transported classes $`F^{-1}_* [\gamma_{x(i)}] \in H_1(Y_{\varphi}; \mathbb{Z})` in the Novikov
completion along the time period of {lean}`φ`.
-/
theorem mapRingHom_orbitZeta_symm_congrDiffeotopy (ε : ι → ℕ → ℤ) :
    mapRingHom (RingHom.id K) (ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom
        (exists_period_rescale_singularHomologyMap_symm_congrDiffeotopy Φ hΦ)
        (orbitZeta K (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i)) ε) =
      orbitZeta K (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
          (closedOrbitHomologyClass (hxd i))) ε :=
  mapRingHom_orbitZeta_singularHomologyMap_of_forall_proj_eq hfin hxd hd hrep K _
    (fun _ ↦ by simp) ε

include hd in
/-- *The orbit zeta function of finitely many closed orbits of an isotopic perturbation in the
homology of the original mapping torus.* Let $`\psi \circ \Phi_1 = \varphi` for a diffeotopy
{lean}`Φ`, so that {lean}`Φ` induces a diffeomorphism $`F : Y_{\varphi} \simeq Y_{\psi}` over the
circle, and let $`x(i)` be finitely many points of positive periods $`d(i)`. The pushforward along
$`F^{-1}` of the orbit zeta function of their closed orbits, with any signs {lean}`ε`, is the orbit
zeta function of the transported classes
$`F^{-1}_* [\gamma_{x(i)}] \in H_1(Y_{\varphi}; \mathbb{Z})` in the Novikov completion along the
time period of {lean}`φ`. -/
theorem mapRingHom_orbitZeta_symm_congrDiffeotopy_of_finite [Finite ι] (ε : ι → ℕ → ℤ) :
    mapRingHom (RingHom.id K) (ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom
        (exists_period_rescale_singularHomologyMap_symm_congrDiffeotopy Φ hΦ)
        (orbitZeta K (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i)) ε) =
      orbitZeta K (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
          (closedOrbitHomologyClass (hxd i))) ε :=
  mapRingHom_orbitZeta _ _ _ (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
    (by simp [Filter.cofinite_eq_bot]) ε

end Isotopy

end TauCeti.SmoothMappingTorus
