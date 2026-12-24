/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.IntersectionForm
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced Atiyah–Bott form on the flat circle connections

Let $`M` be a closed oriented surface and consider the connections $`d + i a` on the trivial circle
bundle over $`M`, with the Atiyah–Bott form $`\Omega(a, b) = \int_M a \land b`
({name}`TauCeti.atiyahBottForm`) and the curvature moment map of the gauge action
({name}`TauCeti.atiyahBottMoment`). The zero level of the moment map is the space of flat
connections, the closed $`1`-forms, and its quotient by the gauge group is the moduli space
$`H^1_{dR}(M) / 2\pi H^1(M; \mathbb{Z})` of flat $`U(1)`-connections
({name (scope := "TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Moduli")}`TauCeti.flatCircleModuliEquiv`).
Its tangent space at every point is $`H^1_{dR}(M)`, and this file constructs the alternating
bilinear form that Ω induces on it, as symplectic reduction prescribes.

* *The gauge directions are Ω-orthogonal to the flat level.* The infinitesimal gauge transformations
  $`\xi_a = -d\xi` satisfy $`\Omega(\xi_a, b) = 0` for every flat direction $`b`
  ({forward}`TauCeti.atiyahBottForm_circleGaugeGenerator_eq_zero`): by the moment map equation
  $`\Omega(\xi_a, b) = \int_M \xi db`, which vanishes when $`db = 0`. Among the flat directions they
  are exactly the exact forms ({forward}`TauCeti.exists_circleGaugeGenerator_eq_iff`).
* *The reduced form.* Ω restricted to the closed forms descends to the bilinear form

  $`\Omega_{red}([a], [b]) = \int_M a \land b`

  on $`H^1_{dR}(M)` ({forward}`TauCeti.deRhamCohomology.atiyahBottForm`), the cup product
  $`H^1 \times H^1 \to H^2` followed by integration, which is the degree-one intersection form
  {name}`TauCeti.deRhamCohomology.intersectionForm`. It is the unique bilinear form on
  $`H^1_{dR}(M)` pulling back to Ω along the quotient map of the flat level
  ({forward}`TauCeti.deRhamCohomology.eq_atiyahBottForm_iff`), and it is alternating. In particular
  $`\Omega(a, b) = 0` whenever $`a` is exact and $`b` closed. Since Ω does not depend on the base
  connection, this one bilinear form is the reduced form at every point of the moduli space. Through
  the comparison map $`H^1_c(M) \to H^1_{dR}(M)` it is the Poincaré pairing
  ({forward}`TauCeti.deRhamCohomology.atiyahBottForm_eq_intersectionForm` and
  {name}`TauCeti.deRhamCohomology.intersectionForm_toDeRhamCohomology`).
* *Nondegeneracy.* By Poincaré duality in degree one
  ({name}`TauCeti.deRhamCohomology.intersectionForm_nondegenerate`), the reduced form is
  nondegenerate ({forward}`TauCeti.deRhamCohomology.atiyahBottForm_nondegenerate`), so it is a
  symplectic form on $`H^1_{dR}(M)`.
* *The null directions.* Whenever the reduced form is nondegenerate, as it is on every closed
  oriented surface, the null directions of Ω on the flat level are exactly the gauge directions
  ({forward}`TauCeti.forall_atiyahBottForm_eq_zero_iff`), as in regular symplectic reduction.

For the torus the reduced form is computed explicitly in holonomy coordinates in
{module -checked}`TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Torus`.

## Main definitions

* {forward}`TauCeti.deRhamCohomology.atiyahBottForm` $`o`: the reduced Atiyah–Bott form on
  $`H^1_{dR}(M)`.

## Main results

* {forward}`TauCeti.atiyahBottForm_circleGaugeGenerator_eq_zero`: gauge directions are Ω-orthogonal
  to the flat connections.
* {forward}`TauCeti.exists_circleGaugeGenerator_eq_iff`: a flat direction is a gauge direction
  exactly when its de Rham class vanishes.
* {forward}`TauCeti.deRhamCohomology.atiyahBottForm_mk`: $`\Omega_{red}([a], [b]) = \Omega(a, b)`
  for flat $`a`, $`b`.
* {forward}`TauCeti.deRhamCohomology.eq_atiyahBottForm_iff`: the reduced form is the only bilinear
  form on $`H^1_{dR}(M)` with this property.
* {forward}`TauCeti.deRhamCohomology.atiyahBottForm_isAlt`: the reduced form is alternating.
* {forward}`TauCeti.deRhamCohomology.atiyahBottForm_nondegenerate`: the reduced form is
  nondegenerate.
* {forward}`TauCeti.forall_atiyahBottForm_eq_zero_iff`: if the reduced form is nondegenerate, the
  kernel of Ω on the flat level is the gauge directions.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the symplectic structure of the moduli space of
  flat connections, which for $`U(1)` is a torus with the cup product form).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  (o : Manifold.Orientation I M (Fin 2))

/-- *Gauge directions are Ω-orthogonal to the flat level.* For every function {lean}`ξ` in the Lie
algebra of the gauge group and every closed $`1`-form {lean}`b`, a tangent vector of the flat level,
$`\Omega(\xi_a, b) = \int_M \xi db = 0` for the infinitesimal generator $`\xi_a = -d\xi`. -/
theorem atiyahBottForm_circleGaugeGenerator_eq_zero (ξ : C^∞⟮I, M; ℝ⟯) {b : SmoothForm I M ℝ 1}
    (hb : b ∈ closedForms I M 1) :
    atiyahBottForm o ξ.circleGaugeGenerator b = 0 := by
  rw [atiyahBottForm_circleGaugeGenerator,
    (atiyahBottMoment_eq_zero_iff o).2 ((mem_closedForms_iff_mextDerivₗ_eq_zero I b).1 hb),
    LinearMap.zero_apply]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- *The gauge directions among the flat directions are the exact forms.* A closed $`1`-form
{lean}`a` is an infinitesimal gauge transformation $`\xi_a = -d\xi` exactly when its de Rham class
vanishes. -/
theorem exists_circleGaugeGenerator_eq_iff (a : closedForms I M 1) :
    (∃ ξ : C^∞⟮I, M; ℝ⟯, ξ.circleGaugeGenerator = a.val) ↔ deRhamCohomology.mk I 1 a = 0 := by
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range]
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨-SmoothForm.ofFunction ξ, by
    rw [map_neg, ← hξ, ContMDiffMap.circleGaugeGenerator_def]⟩, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  -- `a = dψ` for a smooth function `ψ`, so `a = ξ_a` for `ξ = -ψ`.
  refine ⟨show C^∞⟮I, M; ℝ⟯ from ⟨_, (-ψ).contMDiff_apply_zero⟩, ?_⟩
  rw [ContMDiffMap.circleGaugeGenerator_def, ← SmoothForm.eq_ofFunction, map_neg, neg_neg, hψ]

namespace deRhamCohomology

/-- The *reduced Atiyah–Bott form* $`\Omega_{red}([a], [b]) = \int_M a \land b` on the first de Rham
cohomology of a closed oriented surface: the cup product $`H^1 \times H^1 \to H^2` followed by
integration, that is, the intersection form {name}`TauCeti.deRhamCohomology.intersectionForm` in
degree one. It is the form that the Atiyah–Bott form induces on the tangent spaces $`H^1_{dR}(M)` of
the moduli space of flat connections on the trivial circle bundle. -/
def atiyahBottForm : LinearMap.BilinForm ℝ (deRhamCohomology I M 1) :=
  intersectionForm (k := 1) o

/-- The reduced Atiyah–Bott form is the degree-one intersection form, so the
{name}`TauCeti.deRhamCohomology.intersectionForm` API applies to it. -/
theorem atiyahBottForm_eq_intersectionForm : atiyahBottForm o = intersectionForm (k := 1) o :=
  (rfl)

/-- *The reduced form pulls back to the Atiyah–Bott form along the flat level.* On the classes of
two flat connections, the reduced form is the Atiyah–Bott form $`\Omega(a, b) = \int_M a \land b`.
-/
@[simp]
theorem atiyahBottForm_mk (a b : closedForms I M 1) :
    atiyahBottForm o (mk I 1 a) (mk I 1 b) = TauCeti.atiyahBottForm o a.val b.val := by
  rw [atiyahBottForm_eq_intersectionForm, intersectionForm_mk, TauCeti.atiyahBottForm_apply]

/-- *Uniqueness of the reduced form.* A bilinear form on $`H^1_{dR}(M)` is the reduced
Atiyah–Bott form exactly when it pulls back to the Atiyah–Bott form along the quotient map of the
flat level. -/
theorem eq_atiyahBottForm_iff {B : LinearMap.BilinForm ℝ (deRhamCohomology I M 1)} :
    B = atiyahBottForm o ↔
      ∀ a b : closedForms I M 1,
        B (mk I 1 a) (mk I 1 b) = TauCeti.atiyahBottForm o a.val b.val := by
  refine ⟨fun h a b ↦ by rw [h, atiyahBottForm_mk], fun h ↦ LinearMap.ext fun x ↦
    LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mk_surjective I 1 x
  obtain ⟨b, rfl⟩ := mk_surjective I 1 y
  rw [h, atiyahBottForm_mk]

/-- The reduced Atiyah–Bott form is alternating. -/
theorem atiyahBottForm_isAlt : (atiyahBottForm o).IsAlt := fun x ↦ by
  obtain ⟨a, rfl⟩ := mk_surjective I 1 x
  rw [atiyahBottForm_mk]
  exact TauCeti.atiyahBottForm_isAlt o a.val

/-- *The reduced Atiyah–Bott form is nondegenerate*, so it is a symplectic form on $`H^1_{dR}(M)`.
-/
theorem atiyahBottForm_nondegenerate : (atiyahBottForm o).Nondegenerate := by
  rw [atiyahBottForm_eq_intersectionForm]
  exact intersectionForm_nondegenerate (k := 1) o

end deRhamCohomology

/-- *The kernel of Ω on the flat level is the gauge directions*, whenever the reduced form is
nondegenerate: a flat direction {lean}`a` is Ω-orthogonal to every flat direction exactly when it is
an infinitesimal gauge transformation $`\xi_a = -d\xi`, a tangent vector of the gauge orbit. -/
theorem forall_atiyahBottForm_eq_zero_iff (h : (deRhamCohomology.atiyahBottForm o).Nondegenerate)
    (a : closedForms I M 1) :
    (∀ b : closedForms I M 1, atiyahBottForm o a.val b.val = 0) ↔
      ∃ ξ : C^∞⟮I, M; ℝ⟯, ξ.circleGaugeGenerator = a.val := by
  rw [exists_circleGaugeGenerator_eq_iff]
  refine ⟨fun hb ↦ h.1 _ fun y ↦ ?_, fun ha b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := deRhamCohomology.mk_surjective I 1 y
    rw [deRhamCohomology.atiyahBottForm_mk, hb b]
  · rw [← deRhamCohomology.atiyahBottForm_mk, ha, map_zero, LinearMap.zero_apply]

end TauCeti
