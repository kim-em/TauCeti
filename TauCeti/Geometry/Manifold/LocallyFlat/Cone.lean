/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Geometry.Manifold.LocallyFlat.Linear
import scripts.DocRoles

set_option doc.verso true

/-!
# Cones over Jordan curves in the 2-sphere are locally flat

Let $`\gamma` be an embedding of the unit circle into the unit sphere $`S^2` of a three-dimensional
real inner product space $`E`. The cone over $`\gamma`, the map
$`r \cdot u \mapsto r \cdot \gamma u` of the plane $`\mathbb{C}` into $`E`
({name}`TauCeti.sphereCone`), is a *locally flat* embedding with complementary model $`\mathbb{R}`
({forward}`TauCeti.isLocallyFlat_sphereCone`): around every point of its image, including the cone
point $`0`, some chart of $`E` carries the image onto the coordinate plane
$`\mathbb{C} \times \{0\}`. Away from the cone point this is the local flatness of the curve itself,
but at the cone point it is a global statement about the curve, which is where the Schoenflies
theorem enters.

By the Schoenflies theorem on the 2-sphere
({name}`TauCeti.IsJordanCurve.exists_homeomorph_image_inner_eq_zero`), some homeomorphism $`H` of
$`S^2` carries a great circle onto the image of $`\gamma`; a point of $`S^2` off the curve exists
since $`S^2` is simply connected and the circle is not
({name (scope := "TauCeti.AlgebraicTopology.Sphere.CircleEmbedding")}`TauCeti.not_surjective_of_continuous_injective_circle_sphere`).
Reparametrizing the great circle by a homeomorphism $`\tau` of the circle, $`\gamma` is $`H`
composed with a linear isometric embedding $`\iota` of the unit circle of $`\mathbb{C}` as a great
circle, precomposed with $`\tau`
({name}`TauCeti.exists_homeomorph_comp_eq_of_continuous_injective`). Taking cones
({name}`Homeomorph.sphereCone`), the cone over $`\gamma` is the homeomorphism
$`\operatorname{sphereCone}(H)` of $`E` applied to the linear embedding $`\iota` of the plane,
precomposed with the homeomorphism $`\operatorname{sphereCone}(\tau)` of the plane, and a linear
plane in $`E` is flat ({name}`LinearMap.isLocallyFlat_of_injective`).

This is the local model of a piecewise-linear surface in a $`3`-manifold: near a vertex such a
surface is the cone over a polygonal Jordan curve in a small sphere around the vertex. The analogue
fails one dimension up, which is why piecewise-linear embeddings need not be locally flat in
codimension two: the cone over a knotted circle in $`S^3` is a piecewise-linear disc in
$`\mathbb{R}^4` that is not locally flat at its cone point.

## Main results

* {forward}`TauCeti.isLocallyFlat_sphereCone`: the cone over an embedded circle in the 2-sphere is a
  locally flat embedding of the plane into three-space.

## References

* E. E. Moise, _Geometric Topology in Dimensions 2 and 3_, Springer GTM 47 (1977), for the
  Schoenflies theorem and for tame surfaces in $`3`-manifolds.
* C. P. Rourke, B. J. Sanderson, _Introduction to Piecewise-Linear Topology_, Springer (1972),
  Chapter 1, for stars and links of points of polyhedra.
-/

public section

open scoped InnerProductSpace

open Function Metric Module Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 3)]

/-- *The cone over a Jordan curve in the 2-sphere is locally flat.* For an embedding {lean}`γ` of
the unit circle into the unit sphere of a three-dimensional real inner product space {lean}`E`, the
cone $`r \cdot u \mapsto r \cdot \gamma u` is a locally flat embedding of the plane $`\mathbb{C}`
into {lean}`E`, with complementary model $`\mathbb{R}`. -/
theorem isLocallyFlat_sphereCone {γ : sphere (0 : ℂ) 1 → sphere (0 : E) 1} (hγ : Continuous γ)
    (hγi : Injective γ) : IsLocallyFlat ℂ ℝ (sphereCone fun u => (γ u : E)) := by
  /- By Schoenflies, `γ = H ∘ L ∘ τ` on the circle, for a homeomorphism `H` of the sphere, a
  linear isometric embedding `L` and a homeomorphism `τ` of the circle. -/
  obtain ⟨L, H, τ, hHL⟩ := exists_homeomorph_comp_eq_of_continuous_injective hγ hγi
  /- Taking cones, the cone over `γ` is `sphereCone H ∘ L ∘ sphereCone τ`. -/
  have key : (sphereCone fun u => (γ u : E)) = H.sphereCone ∘ L ∘ τ.sphereCone := by
    funext z
    rcases eq_zero_or_exists_eq_smul_coe_sphere z with rfl | ⟨r, hr, u, rfl⟩
    · simp
    have hτu : L (τ u) = H.symm (γ u) := (congrFun hHL u).symm
    simp only [comp_apply, Homeomorph.coe_sphereCone, sphereCone_smul_coe hr.le]
    rw [map_smul, hτu, sphereCone_smul_coe hr.le]
    simp
  /- The plane `L` is flat, being linear. -/
  have hL : IsLocallyFlat ℂ ℝ L := by
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 2
    refine LinearMap.isLocallyFlat_of_injective L.toLinearMap L.injective ?_
    rw [Complex.finrank_real_complex, Module.finrank_self, Fact.out (p := finrank ℝ E = 3)]
  rw [key]
  exact (hL.comp_homeomorph τ.sphereCone).homeomorph_comp H.sphereCone

end TauCeti
