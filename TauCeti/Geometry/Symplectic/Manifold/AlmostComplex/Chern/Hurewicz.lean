/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number on the second homology of a simply connected manifold

Let $`\sigma` be a fiberwise nondegenerate two-form on a simply connected Hausdorff σ-compact
manifold $`M`, for instance the symplectic form of a simply connected symplectic manifold. Its first
Chern number {name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom` is a homomorphism on the
second homotopy group $`\pi_2(M, x)`, the clutching number of the tangent bundle made complex by a
tame almost complex structure. The Hurewicz map $`\pi_2(M, x) \to H_2(M; \mathbb{Z})` is an
isomorphism at every base point ({name}`HomotopyGroup.hurewiczAddEquiv`), so the first Chern number
descends to an additive homomorphism
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.homologyFirstChernHom` from $`H_2(M; \mathbb{Z})` to
$`\mathbb{Z}`. Since both the first Chern number and the Hurewicz map are invariant under
base-point change, it agrees with the first Chern number on the Hurewicz class of every sphere, at
every base point
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom`).

Together with the integral of the symplectic form on $`H_2(M; \mathbb{Z})`
({name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere.Hurewicz")}`TauCeti.homologySphereIntegralHom`),
this is the pair of homomorphisms on $`H_2(M; \mathbb{Z})` from which capped Hamiltonian Floer
theory builds its period group
{name (scope := "TauCeti.Geometry.Symplectic.Floer.SphericalPeriodGroup")}`TauCeti.Floer.SphericalPeriodGroup`:
the action and the grading of a capped orbit change by the symplectic area and twice the first
Chern number of a sphere glued to its cap. No comparison with a cohomological first Chern class is
made here; the homomorphism is the clutching description transported along the Hurewicz isomorphism.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.homologyFirstChernHom`: the first Chern number on
  $`H_2(M; \mathbb{Z})` of a fiberwise nondegenerate two-form on a simply connected manifold.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom`: it agrees
  with the first Chern number on Hurewicz classes, at every base point.

## References

* A. Hatcher, _Algebraic Topology_, Section 4.2 (the Hurewicz theorem).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Section 11.1 (the first Chern class on spherical classes and the Novikov ring).
-/

public section

noncomputable section

open AlgebraicTopology HomotopyGroup
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [SimplyConnectedSpace M] {σ : SmoothTwoForm I M}

/-- *The first Chern number on $`H_2(M; \mathbb{Z})`* of a fiberwise nondegenerate two-form
{lean}`σ` on a simply connected manifold {lean}`M`: the first Chern number on $`\pi_2(M, x)` at a
base point, transported along the Hurewicz isomorphism $`\pi_2(M, x) \cong H_2(M; \mathbb{Z})`
({name}`HomotopyGroup.hurewiczLift`). It does not depend on the base point: it agrees with the first
Chern number on the Hurewicz class of every sphere, at every base point
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom`). -/
def homologyFirstChernHom (h : σ.IsNondegenerate) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+
      ℤ :=
  hurewiczLift h.firstChernHom

/-- *The first Chern number on $`H_2(M; \mathbb{Z})` is the first Chern number on Hurewicz classes*,
at every base point. -/
@[simp]
theorem homologyFirstChernHom_hurewiczIntHom (h : σ.IsNondegenerate) (x : M)
    (a : Additive (π_ 2 M x)) :
    h.homologyFirstChernHom (hurewiczIntHom M x 1 a) = h.firstChernHom x a :=
  hurewiczLift_hurewiczIntHom h.firstChernHom_homotopyGroupTransport x a

end TauCeti.SmoothTwoForm.IsNondegenerate
