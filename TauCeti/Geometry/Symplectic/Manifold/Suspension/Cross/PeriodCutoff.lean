/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's count on a symplectic suspension below a period cutoff

Let $`\varphi` be a diffeomorphism of a surface $`M` preserving a closed two-form $`\sigma`, let
$`Y_{\varphi}` be its mapping torus and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` carry
$`\Omega = ds \land dt + \omega_v` and an almost complex structure $`J` of block form everywhere,
with vertical restriction tamed by $`\omega_v`. In
{module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount` Taubes's weighted
count $`\operatorname{Gr}_J(\chi c)` of embedded $`J`-holomorphic curves in a cross class
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c`, $`c \in H_1(Y_{\varphi}; \mathbb{Z})`, is computed
when $`\varphi` is nondegenerate at every period: it is the coefficient at $`c` of the orbit zeta
function of $`\varphi`. The Hamiltonian perturbations that make the periodic points of a degenerate
map nondegenerate do so up to a prescribed period $`T`, beyond which the periodic points may stay
degenerate and even infinite in number. This file proves the same identity for maps nondegenerate
only up to period $`T`, at every class of time period at most $`T`.

*Only the orbits of period at most $`T` count.* A configuration of embedded curves in the class
$`\chi c` consists of orbit tori $`(\mathbb{R} / \mathbb{Z}) \times \gamma` over closed orbits
$`\gamma`, and the area of such a torus is the least period of $`\gamma`, while the area of
$`\chi c` is the time period $`N(c) = \int_c dt`. So the count in $`\chi c` only involves orbits of
least period at most $`N(c)`: if $`N(c) \le T`, it is the count of the orbit tori of any periodic
points $`x_i` meeting every periodic orbit of least period at most $`T`
({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le)}`configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le`).
This uses no nondegeneracy.

*The count below the cutoff is the zeta function.* Let $`M` be compact and $`\sigma` nondegenerate,
let $`\varphi` be nondegenerate up to period $`T`, and let finitely many points $`x_i` on distinct
periodic orbits meet every periodic orbit of least period at most $`T`; such a family exists, since
the periodic points of period at most $`T` are isolated, hence finite in number
({name}`TauCeti.IsNondegenerateUpToPeriod.finite_ptsOfPeriod`). Let each orbit torus carry the
four-twist weights of the label read off from its linearized return map
$`D_i = d(\varphi^{d_i})_{x_i}`. Then over every $`\mathbb{Q}`-algebra $`K`, for every class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})` of time period at most $`T`, torsion classes included,
Taubes's count of all embedded $`J`-holomorphic curves in the class $`\chi c` is the coefficient at
$`c` of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{d_i n})_{x_i}) \, e^{n [\gamma_{x_i}]} / n\right)`
of the $`x_i` ({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le`).
It combines the reduction above with the same identity for the count of the orbit tori of the $`x_i`
alone
({name}`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_le`
in {module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Zeta`), which rests on the fact
that the count series of finitely many orbit tori is, with no nondegeneracy, the image under $`\chi`
of the product of their local series at the classes of the closed orbits
({name}`TauCeti.SmoothMappingTorus`.
{name (full := TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries)}`configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries`).
The algebraic input is the agreement below the cutoff of the orbit-torus series labelled by the
return maps with the orbit zeta function,
{name (full := TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_sub_mapRingHom_tprod_fixedPointDerivative_mem_periodFiltration)}`orbitZeta_closedOrbitHomologyClass_sub_mapRingHom_tprod_fixedPointDerivative_mem_periodFiltration`
in {module}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ClosedOrbit`. Below the cutoff the
labels need no control of the double covers: an orbit whose double cover is degenerate has least
period above $`T / 2`, so only its own coefficient, which does not see the twist, enters a class of
period at most $`T`.

For a homological orientation of $`Y_{\varphi}` and the product orientation of $`X_{\varphi}`, the
Poincaré dual of a class $`\operatorname{pr}_2^* \psi` pulled back from $`Y_{\varphi}` is
$`-\chi(\operatorname{PD}_Y(\psi))`, so the same holds for Taubes's count in the class
$`\operatorname{PD}_X(\operatorname{pr}_2^* \psi)` of a pulled-back label whose dual
$`-\operatorname{PD}_Y(\psi)` has time period at most $`T` ({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le)}`intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le`).

As in {module}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount`, the labels of
the orbit tori are those that their return maps prescribe; their comparison with the determinant
signs of the twisted normal operators of the orbit tori is not made here.

## Main results

* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le)}`configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le`:
  below the period cutoff, Taubes's count in the class $`\chi c` is the count of the orbit tori of
  the orbits of least period at most the cutoff.
* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le`:
  for a map nondegenerate up to period $`T`, Taubes's count in the class $`\chi c` with
  $`N(c) \le T` is the coefficient at $`c` of the orbit zeta function.
* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le)}`intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le`:
  the same for the Poincaré duals of pulled-back classes.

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
  {T : ℕ} {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hcov : ∀ y ∈ periodicPts φ, minimalPeriod φ y ≤ T → ∃ i, ∃ j, (⇑φ)^[j] (x i) = y)

include hJs hJV hJtame hd hcov in
/-- *Below a period cutoff, Taubes's count only sees the orbits of period at most the cutoff.* Let
{lean}`J` be an almost complex structure on
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of block form everywhere with vertical
restriction tamed by $`\omega_v`, and let $`x_i` be points of periods $`d_i > 0` such that every
periodic point of {lean}`φ` of least period at most {lean}`T` lies on the orbit of some $`x_i`. Then
for every class $`c \in H_1(Y_{\varphi}; \mathbb{Z})` of time period at most {lean}`T` and all
weights {lean}`w`, Taubes's weighted count of the configurations of embedded {lean}`J`-holomorphic
curves in the class $`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the weighted count of the
configurations of the orbit tori of the $`x_i` in that class. No nondegeneracy of {lean}`φ` is
needed: the orbit tori of the other orbits have area above {lean}`T`. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le
    {R : Type*} [CommSemiring R] {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R}
    (hσc : σ.IsClosed) {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : timePeriodHom φ c ≤ T) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) := by
  -- Index the orbit tori of all periodic orbits by all periodic points, each with its least
  -- period; Taubes's count is the count of these orbit tori.
  have hxd' (y : periodicPts φ) : IsPeriodicPt φ (minimalPeriod φ y) y :=
    isPeriodicPt_minimalPeriod φ y
  have hd' (y : periodicPts φ) : 0 < minimalPeriod φ y :=
    minimalPeriod_pos_of_mem_periodicPts y.property
  rw [← configurationCount_range_orbitTorus_eq hJs hJV hJtame hxd' hd' (fun _ ↦ rfl)
    (fun y hy ↦ ⟨⟨y, hy⟩, 0, rfl⟩) (closedFormHomologyPeriod_verticalForm_circleCrossHom hσ hσc c)]
  -- Discard the orbit tori of area above `N(c)`: those of the orbits of least period above `T`.
  refine configurationCount_eq_of_area_lt
    (fun S hS ↦ (areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos (hσ := hσ)
      (hσc := hσc) hxd' hd' (fun _ ↦ rfl) (fun _ q _ ↦ hJs q) S hS).le) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    have : Fact (0 < (minimalPeriod φ (x i) : ℝ)) :=
      ⟨Nat.cast_pos.2 (minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts (hd i) (hxd i)))⟩
    exact ⟨⟨x i, mk_mem_periodicPts (hd i) (hxd i)⟩,
      (range_orbitTorus_eq_iff (hxd' _) (hxd i)).2 ⟨0, rfl⟩⟩
  · rintro _ ⟨y, rfl⟩ hy
    rw [areaHom_suspensionClosedForm_circleCrossHom,
      areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus (hxd' y) (hd' y) rfl
        (fun q _ ↦ hJs q)]
    by_contra! hle
    obtain ⟨i, j, hj⟩ := hcov y y.property (by exact_mod_cast hle.trans hc)
    have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
    exact hy ⟨i, (range_orbitTorus_eq_iff (hxd i) (hxd' y)).2 ⟨j, hj⟩⟩

/-! ### The count below the cutoff -/

variable [Finite ι] (horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k)
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

variable [CompactSpace M] (hφT : IsNondegenerateUpToPeriod I φ T)

include hJs hJV hJtame hd hmin hcov horb hφT hw in
/-- *Below a period cutoff, Taubes's count in the class $`\chi c` is a coefficient of the zeta
function.* Let {lean}`φ` be a diffeomorphism of a compact surface preserving a closed nondegenerate
two-form {lean}`σ`, nondegenerate up to period {lean}`T`, and let {lean}`J` be an almost complex
structure on $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` of block form everywhere
with vertical restriction tamed by $`\omega_v`. Let $`x_i`, for $`i` in a finite type, be points of
least periods $`d_i > 0` on distinct periodic orbits, meeting every periodic orbit of least period
at most {lean}`T`, and let the orbit torus of each $`x_i` carry the four-twist weights of the label
read off from its linearized return map $`D_i = d(\varphi^{d_i})_{x_i}`, the other embedded images
carrying arbitrary weights. Then over any $`\mathbb{Q}`-algebra {lean}`K` and for every class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})` of time period at most {lean}`T`, torsion classes included,
the weighted count of the configurations of embedded {lean}`J`-holomorphic curves in the class
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c` is the coefficient at {lean}`c` of the orbit zeta
function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{d_i n})_{x_i}) \, e^{n [\gamma_{x_i}]} / n\right)`
of the $`x_i` in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. Periodic points of
period above {lean}`T` may be degenerate. -/
theorem
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le
    (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : timePeriodHom φ c ≤ T) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  rw [← configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le hJs hJV hJtame
    hxd hd hcov hσc hc]
  exact intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_le hσ hxd hd hmin horb
    (fun _ y _ ↦ hJs y) hφT hE hσc hσn hw K hc

/-! ### Pulled-back classes -/

section PoincareDual

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

include hJs hJV hJtame hd hmin hcov horb hφT hw in
/-- *Below a period cutoff, Taubes's count in the Poincaré dual of a pulled-back class is a
coefficient of the zeta function.* Under the hypotheses of {name}`TauCeti.SmoothMappingTorus`.
{name}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le`,
give the closed three-manifold $`Y_{\varphi}` a homological orientation and
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` the product orientation. Then over
any $`\mathbb{Q}`-algebra {lean}`K` and for every class
$`\psi \in H^2(Y_{\varphi}; \mathbb{Z})` whose dual $`-\operatorname{PD}_Y(\psi)` has time period at
most {lean}`T`, torsion classes included, the weighted count of the configurations of embedded
{lean}`J`-holomorphic curves in the class $`\operatorname{PD}_X(\operatorname{pr}_2^* \psi)` is the
coefficient at $`-\operatorname{PD}_Y(\psi)` of the orbit zeta function
$`\exp\left(\sum_i \sum_{n \ge 1} \operatorname{sgn} \det(1 - d(\varphi^{d_i n})_{x_i}) \, e^{n [\gamma_{x_i}]} / n\right)`
of the $`x_i` in $`\operatorname{Nov}(K, H_1(Y_{\varphi}; \mathbb{Z}), N)`. -/
theorem intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le
    (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hψ : timePeriodHom φ (-(TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2)
      (q := 1) rfl (oN.intFundamentalClass hN) ψ) ≤ T) :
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
  rw [← hc] at hψ
  exact
 intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le
      hJs hJV hJtame hxd hd hmin hcov horb hw hφT hE hσc hσn K hψ

end PoincareDual

end TauCeti.SmoothMappingTorus
