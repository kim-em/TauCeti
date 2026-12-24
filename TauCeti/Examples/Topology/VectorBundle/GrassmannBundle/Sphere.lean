/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.HairyBall
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Topology.VectorBundle.GrassmannBundle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the Grassmann bundle $`G_1(S^2)` of the round sphere

Let $`S^2` be the unit sphere of $`\mathbb{R}^3` with its round metric
({name}`TauCeti.instRiemannianBundleSphere`). Its bundle of tangent lines $`G_1(S^2)` is compact
({forward (full := TauCeti.Examples.GrassmannBundleSphere.compactSpace_grassmannBundle_sphere)}`compactSpace_grassmannBundle_sphere`):
the base $`S^2` is compact and the projection $`G_1(S^2) \to S^2` is proper
({name}`TauCeti.grassmannBundle.isProperMap_proj`). This holds although the tangent bundle $`TS^2`
is not trivial: it has no nowhere-vanishing continuous section
({forward (full := TauCeti.Examples.GrassmannBundleSphere.not_exists_continuous_section_ne_zero)}`not_exists_continuous_section_ne_zero`,
by the hairy ball theorem {name}`TauCeti.exists_eq_zero_of_continuous_section`), so no linear
trivialization of $`TS^2` is defined on all of $`S^2`
({forward (full := TauCeti.Examples.GrassmannBundleSphere.not_exists_trivialization_baseSet_eq_univ)}`not_exists_trivialization_baseSet_eq_univ`).
Compactness of $`G_1(S^2)` comes from properness, not from a product structure.
-/

public section

noncomputable section

open Bundle Metric Module Set TauCeti
open scoped Manifold

namespace TauCeti.Examples.GrassmannBundleSphere

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- *$`G_1(S^2)` is compact.* The bundle of tangent lines of the round sphere is compact, since
$`S^2` is compact and the projection to $`S^2` is proper. -/
theorem compactSpace_grassmannBundle_sphere :
    CompactSpace (grassmannBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) 1) :=
  inferInstance

/-- *$`TS^2` has no nowhere-vanishing continuous section* (the hairy ball theorem). -/
theorem not_exists_continuous_section_ne_zero :
    ¬ ∃ V : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x,
      Continuous (fun x ↦
        (⟨x, V x⟩ : TangentBundle (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
      ∀ x, V x ≠ 0 := by
  rintro ⟨V, hV, hne⟩
  obtain ⟨x, hx⟩ := exists_eq_zero_of_continuous_section (n := 2) even_two hV
  exact hne x hx

/-- *$`TS^2` is not trivial.* No linear trivialization of the tangent bundle of $`S^2` has all of
$`S^2` as its base set: it would give a nowhere-vanishing continuous section. -/
theorem not_exists_trivialization_baseSet_eq_univ :
    ¬ ∃ (e : Trivialization (EuclideanSpace ℝ (Fin 2))
        (π (EuclideanSpace ℝ (Fin 2))
          fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x))
      (_ : e.IsLinear ℝ),
      e.baseSet = univ := by
  rintro ⟨e, _, he⟩
  exact not_exists_continuous_section_ne_zero
    (e.exists_continuous_forall_ne_zero_of_baseSet_eq_univ ℝ he)

end TauCeti.Examples.GrassmannBundleSphere
