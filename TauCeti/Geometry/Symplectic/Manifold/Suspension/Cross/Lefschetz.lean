/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Surface
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.FixedPointIndex
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's count on a symplectic suspension and the Lefschetz zeta function

Let $`\psi` be a diffeomorphism of a compact surface $`M` preserving a closed nondegenerate
two-form, nondegenerate up to every period, and let
$`X_{\psi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\psi}` be its symplectic suspension with an almost
complex structure $`J` of block form whose vertical restriction is tamed by the vertical form.
Taubes's weighted count $`\operatorname{Gr}(\chi c)` of embedded $`J`-holomorphic curves in the
class $`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c`, for $`c \in H_1(Y_{\psi}; \mathbb{Z})`, is
the coefficient at $`c` of the orbit zeta function of $`\psi`, when each orbit torus carries the
four-twist weights of the label read off from its linearized return map (the
{name}`TauCeti.SmoothMappingTorus` theorem
{name (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`).
This file expresses these counts through the homology of $`M` alone, by the Lefschetz fixed-point
theorem.

*The period specialization.* Group the classes of $`H_1(Y_{\psi}; \mathbb{Z})` by their integral
time period $`N(c) = \int_c dt` ({name}`TauCeti.SmoothMappingTorus.intTimePeriodHom`). For every map
$`f : M \to M` homotopic to $`\psi`, such as a degenerate area-preserving map of which $`\psi` is a
perturbation, the sum of the counts $`\operatorname{Gr}(\chi c)` over the classes of period
$`a \ge 0` is the coefficient of $`t^a` in the Lefschetz zeta function
$`\zeta_f = \exp (\sum_{n \ge 1} L(f^n) t^n / n)` of $`f` (the {name}`TauCeti.SmoothMappingTorus`
theorem
{forward (full := TauCeti.SmoothMappingTorus.finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta)}`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`).
Classes of equal period, such as the torsion classes, are summed over, not separated. When $`M` is
connected and oriented and $`f` has degree one, as an orientation-preserving map does, $`\zeta_f` is
the homology determinant formula $`\det (1 - t P) / (1 - t)^2` with $`P = f_*` on $`H_1(M; k)`
({name}`TauCeti.HomologicalOrientation.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one`),
whose coefficient of $`t^a` is $`\det(1 - P, a + 1 - g)` for $`a \ge 2 g - 1`,
$`2 g = \dim H_1(M; k)`
({name}`TauCeti.HomologicalOrientation.coeff_lefschetzZeta_of_degree_eq_one`).

*When $`H_1(Y_{\psi}; \mathbb{Z}) \cong \mathbb{Z}`.* If the time period is injective, as when
$`\det(1 - \psi_*) = \pm 1` on $`H_1(M; \mathbb{Z})`
({name (scope := "TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass")}`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`),
each fibre of $`N` has at most one class. Then the count in the class $`\chi c` of period $`a \ge 0`
is the coefficient of $`t^a` in $`\zeta_f`, with no hypothesis on $`M` beyond those above: the
{name}`TauCeti.SmoothMappingTorus` theorem
{forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`.
On a connected oriented surface, for $`f` of degree one, it is the coefficient of $`t^a` in
$`\det (1 - t P) / (1 - t)^2` (the {name}`TauCeti.SmoothMappingTorus` theorem
{forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`),
and it is $`\det(1 - P, a + 1 - g)` for $`a \ge 2 g - 1` (the {name}`TauCeti.SmoothMappingTorus`
theorem
{forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul`).
This is the case $`\det (1 - P) = \pm1` of the identity of Ionel and Parker between the Gromov
series of a mapping torus and its Lefschetz zeta function, here for Taubes's count of embedded
curves.

These are the counts at a block almost complex structure, with the labels of the orbit tori
prescribed by their return maps.

## Main results

* The counts summed over a period are the coefficients of the Lefschetz zeta function of any map
  homotopic to the monodromy: the {name}`TauCeti.SmoothMappingTorus` theorem
  {forward (full := TauCeti.SmoothMappingTorus.finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta)}`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`
* The same for the count in a single class when the time period is injective: the
  {name}`TauCeti.SmoothMappingTorus` theorem
  {forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`
* the {name}`TauCeti.SmoothMappingTorus` theorem
  {forward (full := TauCeti.SmoothMappingTorus.finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv)}`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
  the {name}`TauCeti.SmoothMappingTorus` theorem
  {forward (full := TauCeti.SmoothMappingTorus.finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul)}`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul`:
  on an oriented surface, for a map of degree one, they are the coefficients of
  $`\det (1 - t P) / (1 - t)^2`, and $`\det(1 - P, a + 1 - g)` from $`a = 2 g - 1` on.
* the {name}`TauCeti.SmoothMappingTorus` theorem
  {forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
  the {name}`TauCeti.SmoothMappingTorus` theorem
  {forward (full := TauCeti.SmoothMappingTorus.intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul)}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul`:
  the same for the count in a single class when the time period is injective.

The vanishing of the count in nonzero classes of nonpositive period, which needs no Lefschetz
theory, is the {name}`TauCeti.SmoothMappingTorus` theorem
{name (full := TauCeti.SmoothMappingTorus.configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos)}`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos`.

## References

* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158 (Theorem 0.1: the Gromov series of a mapping torus is its Lefschetz zeta function;
  Lemma 3.1: the Lefschetz zeta function of a surface map).
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

open Function Module Set
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ψ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus ψ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField ψ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, J q v ∈ suspensionVerticalSubspace ψ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm ψ σ hσ)) q v (J q v))
  {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i))
  (hψ : ∀ N, IsNondegenerateUpToPeriod I ψ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  {w : Set (UnitAddCircle × SmoothMappingTorus ψ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus ψ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑ψ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))
  (hE : finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
  (k : Type) [Field k] [Algebra ℚ k] {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f)

include hJs hJV hJtame hψ hd hmin hrep hw hE hσc hσn hf in
/-- The counts summed over the classes of time period $`n \in \mathbb{Z}` are the coefficient at
{lean}`n` of the Lefschetz zeta function of {lean}`f`, placed on the multiples of
$`1 \in \mathbb{Z}`. -/
private theorem finsum_configurationCount_eq_coeff_ofPowerSeries_lefschetzZeta (n : ℤ) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {n},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      (ofPowerSeries (N := Int.castAddHom ℝ) 1 (by simp) (f.lefschetzZeta k)).coeff n := by
  rw [← mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta hxd hd hmin hrep k hψ hf,
    mapRingHom_apply, coeff_map]
  refine finsum_mem_congr rfl fun c _ ↦ ?_
  rw [intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
    hJs hJV hJtame hxd hψ hd hmin hrep hw hE hσc hσn k c, AddMonoidHom.coe_ofClass,
    RingHom.id_apply]

include hJs hJV hJtame hψ hd hmin hrep hw hE hσc hσn hf in
/-- *Taubes's count on a suspension, summed over a period, is the Lefschetz zeta function.* Let
{lean}`ψ` be a diffeomorphism of a compact surface preserving a closed nondegenerate two-form,
nondegenerate up to every period, homotopic to a continuous map {lean}`f`, and let {lean}`J` be an
almost complex structure on $`X_{\psi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\psi}` of block form
everywhere with vertical restriction tamed by $`\omega_v`. Let $`x(i)` be points of least periods
$`d(i) > 0`, one on each periodic orbit of {lean}`ψ`, and let the orbit torus of each $`x(i)` carry
the four-twist weights of the label read off from its linearized return map. Then over a field
{lean}`k` of characteristic zero, for every $`a \in \mathbb{N}`, the sum of the weighted counts of
the configurations of embedded {lean}`J`-holomorphic curves in the classes
$`\chi c = -[\mathbb{R} / \mathbb{Z}] \times c`, over the classes $`c \in H_1(Y_{\psi}; \mathbb{Z})`
of time period {lean}`a`, is the coefficient of $`t^a` in the Lefschetz zeta function
$`\exp (\sum_{n \ge 1} L(f^n) t^n / n)` of {lean}`f`. -/
theorem
    finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    (a : ℕ) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) := by
  rw [finsum_configurationCount_eq_coeff_ofPowerSeries_lefschetzZeta hJs hJV hJtame hxd hψ
    hd hmin hrep hw hE hσc hσn k hf, ← nsmul_one, coeff_ofPowerSeries_nsmul]

/-! ### When the time period is injective -/

section Injective

variable (hinj : Injective (intTimePeriodHom ψ))

include hJs hJV hJtame hψ hd hmin hrep hw hE hσc hσn hf hinj in
/-- *Taubes's count on a suspension with $`H_1(Y_{\psi}; \mathbb{Z}) \cong \mathbb{Z}` is the
Lefschetz zeta function.* Under the hypotheses of the {name}`TauCeti.SmoothMappingTorus` theorem
{name}`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`,
let the integral time period $`N : H_1(Y_{\psi}; \mathbb{Z}) \to \mathbb{Z}` be injective, as when
$`\det(1 - \psi_*) = \pm 1` on $`H_1(M; \mathbb{Z})`. Then the weighted count of the configurations
of embedded {lean}`J`-holomorphic curves in the class $`\chi c` of a class {lean}`c` of time period
$`a \in \mathbb{N}` is the coefficient of $`t^a` in the Lefschetz zeta function of {lean}`f`. -/
theorem
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) := by
  have h :=
    finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
      hJs hJV hJtame hxd hψ hd hmin hrep hw hE hσc hσn k hf a
  rwa [← hc, ← Set.image_singleton, hinj.preimage_image, finsum_mem_singleton] at h

end Injective

section Surface

variable [ConnectedSpace M] [FiniteCWType M] (o : HomologicalOrientation M E 2)
  (hdeg : o.degree o hE f = 1)

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg in
/-- *Taubes's count on a suspension, summed over a period, is the homology determinant formula.*
Under the hypotheses of the {name}`TauCeti.SmoothMappingTorus` theorem
{name}`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`,
let the surface be connected with a homological orientation, and let {lean}`f` have degree one, as
an orientation-preserving map does. Then for every $`a \in \mathbb{N}` the sum of the counts in the
classes $`\chi c` of time period {lean}`a` is the coefficient of $`t^a` in
$`\det (1 - t P) / (1 - t)^2`, with $`P = f_*` on $`H_1(M; k)`. -/
theorem
    finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv
    (a : ℕ) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
        ((1 - PowerSeries.X) ^ 2)⁻¹) :=
  (finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    hJs hJV hJtame hxd hψ hd hmin hrep hw hE hσc hσn k hf a).trans <| by
    rw [o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hdeg]

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg in
/-- *The coarse coefficients of Taubes's count on a suspension, summed over a period.* Under the
hypotheses of the {name}`TauCeti.SmoothMappingTorus` theorem
{name}`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
write $`2 g = \dim H_1(M; k)` and $`P = f_*` on $`H_1(M; k)`. Then for every $`a \ge 2 g - 1` the
sum of the counts in the classes $`\chi c` of time period {lean}`a` is $`\det(1 - P, a + 1 - g)`. -/
theorem finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul
    {a : ℕ} (ha : finrank k (((singularChains k).obj (TopCat.of M)).homology 1) ≤ a + 1) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      LinearMap.det (LinearMap.id - ContinuousMap.singularHomologyMap k 1 f) *
        ((a : k) + 1 - ((finrank k (((singularChains k).obj (TopCat.of M)).homology 1) / 2 : ℕ) :
          k)) :=
  (finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    hJs hJV hJtame hxd hψ hd hmin hrep hw hE hσc hσn k hf a).trans
    (o.coeff_lefschetzZeta_of_degree_eq_one hE k hdeg ha)

section Injective

variable (hinj : Injective (intTimePeriodHom ψ))

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg hinj in
/-- *Taubes's count on a suspension with $`H_1(Y_{\psi}; \mathbb{Z}) \cong \mathbb{Z}` is the
homology determinant formula.* Under the hypotheses of the {name}`TauCeti.SmoothMappingTorus`
theorem
{name}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`,
let the surface be connected with a homological orientation, and let {lean}`f` have degree one. Then
the weighted count of the configurations of embedded {lean}`J`-holomorphic curves in the class
$`\chi c` of a class {lean}`c` of time period $`a \in \mathbb{N}` is the coefficient of $`t^a` in
$`\det (1 - t P) / (1 - t)^2`, with $`P = f_*` on $`H_1(M; k)`. -/
theorem
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
        ((1 - PowerSeries.X) ^ 2)⁻¹) :=
  (intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    hJs hJV hJtame hxd hψ hd hmin hrep hw hE hσc hσn k hf hinj hc).trans <| by
    rw [o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hdeg]

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg hinj in
/-- *The coarse coefficients of Taubes's count on a suspension with
$`H_1(Y_{\psi}; \mathbb{Z}) \cong \mathbb{Z}`.* Under the hypotheses of the
{name}`TauCeti.SmoothMappingTorus` theorem
{name}`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
write $`2 g = \dim H_1(M; k)` and $`P = f_*` on $`H_1(M; k)`. Then the count in the class $`\chi c`
of a class {lean}`c` of time period $`a \ge 2 g - 1` is $`\det(1 - P, a + 1 - g)`. -/
theorem intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a)
    (ha : finrank k (((singularChains k).obj (TopCat.of M)).homology 1) ≤ a + 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      LinearMap.det (LinearMap.id - ContinuousMap.singularHomologyMap k 1 f) *
        ((a : k) + 1 - ((finrank k (((singularChains k).obj (TopCat.of M)).homology 1) / 2 : ℕ) :
          k)) :=
  (intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    hJs hJV hJtame hxd hψ hd hmin hrep hw hE hσc hσn k hf hinj hc).trans
    (o.coeff_lefschetzZeta_of_degree_eq_one hE k hdeg ha)

end Injective

end Surface

end TauCeti.SmoothMappingTorus
