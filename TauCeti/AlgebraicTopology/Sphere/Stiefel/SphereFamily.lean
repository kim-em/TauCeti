/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Stiefel.DoubleLoop
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
public import TauCeti.Geometry.Manifold.Instances.Stiefel.Fiber
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Topology.MappingSpace.Evaluation
public import TauCeti.Topology.MappingSpace.Sphere.Basic
public import TauCeti.Topology.Sphere.Suspension
import scripts.DocRoles

set_option doc.verso true

/-!
# The fibered family of two-spheres of a sphere

Let $`S^n` be the unit sphere of a real inner product space $`E`, and let $`\Sigma = V_3(E)`
({name}`TauCeti.stiefel` of $`E` and $`3`) be the space of orthonormal triples $`(p, u, v)`: points
$`p` of the sphere together with an orthonormal two-frame $`(u, v)` of the tangent space $`p^\perp`.
The fibre of the projection $`\pi : \Sigma \to S^n` to the first vector over $`p` is the Stiefel
manifold $`\Sigma_p = V_2(p^\perp)` ({name}`TauCeti.stiefelFrameIncl`,
{name}`TauCeti.range_stiefelFrameIncl`), which parametrizes the double loops $`\sigma_{p,u,v}` of
{name}`TauCeti.stiefelDoubleLoop`. Barraud–Damian–Humilière–Oancea (Example 6.16) let the point $`p`
vary and read each double loop as a map from the two-sphere to $`S^n`, which gives a commutative
diagram over $`S^n`

```
Σ_p ──σ_p──→ Ω²Sⁿ = Map_*(S², Sⁿ)
 │                 │
 Σ  ───σ───→ Map(S², Sⁿ)
 │π                │ev
 Sⁿ ════════════ Sⁿ
```

This file constructs it.

* The family of based sphere maps over $`p` is $`\sigma_p`
  ({forward}`TauCeti.stiefelSphereFamilyFiber`): the double loops $`\sigma_{p,u,v}` transported
  along the homeomorphism $`\operatorname{Map}_*(S^2, S^n) \simeq_{t} \Omega^{2} S^n` of
  {name}`TauCeti.BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace`, with $`S^2`
  ({name}`TauCeti.Sphere2`) based at its north pole.
* The global family is $`\sigma` ({forward}`TauCeti.stiefelSphereFamily`). All the double loops are
  images of a single one: the double loop sweeping $`S^2 \subseteq \mathbb{R}^3` at the north pole
  $`e_0` for the frame $`(e_1, e_2)` is carried to $`\sigma_{p,u,v}` by the linear map
  $`\mathbb{R}^3 \to E` sending the standard basis to $`(p, u, v)`, because the meridians and
  rotations it is built from are linear combinations of $`p`, $`u` and $`v` with coefficients that
  only depend on the times ({name}`LinearMap.map_stiefelDoubleLoop`). This makes $`\sigma`
  continuous in the point $`p` as well as in the frame, and both families are equivariant under
  linear maps ({forward}`LinearMap.map_stiefelSphereFamily`,
  {forward}`LinearMap.map_stiefelSphereFamilyFiber`).
* $`\sigma` lies over the projection, $`ev \circ \sigma = \pi`
  ({forward}`TauCeti.mappingSpaceEval_comp_stiefelSphereFamily`), and on the fibre over $`p` it is
  $`\sigma_p` ({forward}`TauCeti.stiefelSphereFamily_stiefelFrameIncl`).

The class $`\sigma_{p^*}[\Sigma_p]` in $`H_{2n-3}(\Omega^2S^n)` is nonzero for even $`n` (the
source's Proposition 6.17), which is what makes these data a fibered family of two-spheres in the
sense of the source's Definition 6.14; that computation is not part of this file.

## Main declarations

* {forward}`TauCeti.stiefelSphereFamilyFiber`: the family
  $`\sigma_p : V_2(p^\perp) \to \operatorname{Map}_*(S^2, S^n)`, with
  {forward}`TauCeti.stiefelSphereFamilyFiber_apply_sphereCollapse` its values on the cube,
  {forward}`TauCeti.basedMapSphereHomeomorphIteratedLoopSpace_stiefelSphereFamilyFiber` its
  identification with the double loops and {forward}`LinearMap.map_stiefelSphereFamilyFiber` its
  equivariance.
* {forward}`TauCeti.stiefelSphereFamily`: the family
  $`\sigma : V_3(E) \to \operatorname{Map}(S^2, S^n)`, with
  {forward}`TauCeti.stiefelSphereFamily_apply_north`,
  {forward}`TauCeti.mappingSpaceEval_comp_stiefelSphereFamily`,
  {forward}`TauCeti.stiefelSphereFamily_stiefelFrameIncl` and
  {forward}`LinearMap.map_stiefelSphereFamily`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2, Definition 6.14 and
  Example 6.16.
-/

public section

noncomputable section

open Metric Real
open scoped unitInterval RealInnerProductSpace

namespace TauCeti

universe u

/-! ### The family over a point -/

section Fiber

open BasedTopologicalSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

/-- *The family $`\sigma_p` of based two-sphere maps over {lean}`p`*: the double loop
$`\sigma_{p,u,v}` of a frame $`(u, v)` of $`p^\perp` ({name}`TauCeti.stiefelDoubleLoop`), read as a
map from $`S^2` based at its north pole to the sphere based at {lean}`p`, through
$`\operatorname{Map}_*(S^2, S^n) \simeq_{t} \Omega^{2} S^n`. -/
def stiefelSphereFamilyFiber :
    C(stiefel (ℝ ∙ (p : E))ᗮ 2, BasedMap Sphere2 (sphere (0 : E) 1) Sphere2.north p) where
  toFun x := (BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 2
    ⟨sphere (0 : E) 1, p⟩ Sphere2.north).symm (stiefelDoubleLoop p x)
  continuous_toFun := (Homeomorph.continuous _).comp (continuous_stiefelDoubleLoop p)

/-- The based sphere map of a frame sends the north pole of $`S^2` to {lean}`p`. -/
@[simp]
theorem stiefelSphereFamilyFiber_apply_north (x : stiefel (ℝ ∙ (p : E))ᗮ 2) :
    (stiefelSphereFamilyFiber p x).val Sphere2.north = p :=
  (stiefelSphereFamilyFiber p x).property

/-- Under $`\operatorname{Map}_*(S^2, S^n) \simeq_{t} \Omega^{2} S^n`, the family $`\sigma_p` is the
family of double loops $`\sigma_{p,u,v}`. -/
@[simp]
theorem basedMapSphereHomeomorphIteratedLoopSpace_stiefelSphereFamilyFiber
    (x : stiefel (ℝ ∙ (p : E))ᗮ 2) :
    BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 2 ⟨sphere (0 : E) 1, p⟩
      Sphere2.north (stiefelSphereFamilyFiber p x) = stiefelDoubleLoop p x :=
  Homeomorph.apply_symm_apply _ _

/-- On the cube $`I^2`, collapsed onto $`S^2` by {name}`TauCeti.sphereCollapse`, the based sphere
map of a frame $`(u, v)` is the double loop $`\sigma_{p,u,v}`, the first coordinate being the loop
parameter of the loop of loops. -/
@[simp]
theorem stiefelSphereFamilyFiber_apply_sphereCollapse (x : stiefel (ℝ ∙ (p : E))ᗮ 2)
    (z : Fin 2 → I) :
    (stiefelSphereFamilyFiber p x).val (sphereCollapse 2 Sphere2.north z) =
      stiefelDoubleLoop p x (z 0) (z 1) := by
  have h := iteratedLoopSpaceHomeomorph_basedMapSphereHomeomorphIteratedLoopSpace 2
    ⟨sphere (0 : E) 1, p⟩ Sphere2.north (stiefelSphereFamilyFiber p x)
  rw [basedMapSphereHomeomorphIteratedLoopSpace_stiefelSphereFamilyFiber] at h
  rw [← basedMapSphereHomeomorph_apply, ← h, iteratedLoopSpaceHomeomorph_two_apply]

/-- *The family $`\sigma_p` is equivariant under linear maps.* If a linear map $`L : E \to F`
carries the point {lean}`p` and the frame $`(u, v)` of $`p^\perp` to the point {lean}`q` and the
frame $`(u', v')` of $`q^\perp`, then it carries the based sphere map of $`(u, v)` to that of
$`(u', v')`. -/
theorem _root_.LinearMap.map_stiefelSphereFamilyFiber {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) {q : sphere (0 : F) 1} (hq : (q : F) = L p)
    {x : stiefel (ℝ ∙ (p : E))ᗮ 2} {y : stiefel (ℝ ∙ (q : F))ᗮ 2}
    (hy : ∀ i, ((y : Fin 2 → (ℝ ∙ (q : F))ᗮ) i : F) = L ((x : Fin 2 → (ℝ ∙ (p : E))ᗮ) i))
    (w : Sphere2) :
    L ((stiefelSphereFamilyFiber p x).val w) = ((stiefelSphereFamilyFiber q y).val w : F) := by
  obtain ⟨z, rfl⟩ := sphereCollapse_surjective 2 Sphere2.north w
  rw [stiefelSphereFamilyFiber_apply_sphereCollapse, stiefelSphereFamilyFiber_apply_sphereCollapse]
  exact L.map_stiefelDoubleLoop hq hy _ _

end Fiber

/-! ### The family over the sphere -/

section Family

/-- The standard frame $`(e_1, e_2)` of the tangent space of $`S^2 \subseteq \mathbb{R}^3` at the
north pole $`e_0`. -/
private def standardFrame : stiefel (ℝ ∙ (Sphere2.north : EuclideanSpace ℝ (Fin 3)))ᗮ 2 :=
  ⟨![⟨!₂[0, 1, 0], Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      simp [Sphere2.coe_north, PiLp.inner_apply, Fin.sum_univ_three])⟩,
    ⟨!₂[0, 0, 1], Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      simp [Sphere2.coe_north, PiLp.inner_apply, Fin.sum_univ_three])⟩],
    mem_stiefel_two_iff.2 ⟨by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three],
      by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three],
      by simp [PiLp.inner_apply, Fin.sum_univ_three]⟩⟩

private theorem coe_standardFrame_zero :
    ((standardFrame : Fin 2 → (ℝ ∙ (Sphere2.north : EuclideanSpace ℝ (Fin 3)))ᗮ) 0 :
      EuclideanSpace ℝ (Fin 3)) = !₂[0, 1, 0] :=
  (rfl)

private theorem coe_standardFrame_one :
    ((standardFrame : Fin 2 → (ℝ ∙ (Sphere2.north : EuclideanSpace ℝ (Fin 3)))ᗮ) 1 :
      EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] :=
  (rfl)

/-- The double loop sweeping $`S^2 \subseteq \mathbb{R}^3` at the north pole $`e_0` for the standard
frame $`(e_1, e_2)`, as a map $`S^2 \to S^2`. Its coordinates are the coefficients of every
two-sphere $`\sigma_{p,u,v}` in the frame $`(p, u, v)`
({forward}`TauCeti.coe_stiefelSphereFamily_apply`). -/
def standardStiefelSphereMap : C(Sphere2, Sphere2) :=
  (stiefelSphereFamilyFiber Sphere2.north standardFrame).val

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *The family $`\sigma : V_3(E) \to \operatorname{Map}(S^2, S^n)` of two-spheres of the sphere*,
sending an orthonormal triple $`(p, u, v)` to the double loop $`\sigma_{p,u,v}`, read as a map from
$`S^2` to the round two-sphere of $`S^n` through $`p` spanned by $`p`, $`u` and $`v`. It is the
image of the double loop sweeping $`S^2 \subseteq \mathbb{R}^3` for the standard frame under the
linear isometry $`\mathbb{R}^3 \to E` sending the standard basis to $`(p, u, v)`
({name}`Orthonormal.synthesisMapIsometry`). -/
def stiefelSphereFamily : C(stiefel E 3, C(Sphere2, sphere (0 : E) 1)) :=
  ContinuousMap.curry
    { toFun := fun q =>
        (mem_stiefel_iff.1 q.1.property).synthesisMapIsometry.unitSphereMap
            (standardStiefelSphereMap q.2)
      continuous_toFun := continuous_induced_rng.2 <| by
        simp only [Function.comp_def, LinearIsometry.coe_unitSphereMap_apply,
          Orthonormal.synthesisMapIsometry_apply]
        refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ ?_
        · exact (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp
            (standardStiefelSphereMap.continuous.comp continuous_snd))
        · exact (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst) }

/-- The two-sphere $`\sigma_{p,u,v}` is the image of the standard double loop under the linear map
$`\mathbb{R}^3 \to E` sending the standard basis to $`(p, u, v)`: the linear combination of $`p`,
$`u` and $`v` whose coefficients are the coordinates of {name}`TauCeti.standardStiefelSphereMap`. -/
theorem coe_stiefelSphereFamily_apply (x : stiefel E 3) (y : Sphere2) :
    (stiefelSphereFamily x y : E) =
      ∑ i, (standardStiefelSphereMap y : EuclideanSpace ℝ (Fin 3)) i • (x : Fin 3 → E) i := by
  simp [stiefelSphereFamily]

private theorem coe_stiefelSphereFamily_apply_three (x : stiefel E 3) {y : Sphere2} {a b c : ℝ}
    (hy : (standardStiefelSphereMap y : EuclideanSpace ℝ (Fin 3)) = !₂[a, b, c]) :
    (stiefelSphereFamily x y : E) =
      a • (x : Fin 3 → E) 0 + b • (x : Fin 3 → E) 1 + c • (x : Fin 3 → E) 2 := by
  simp [coe_stiefelSphereFamily_apply, hy, Fin.sum_univ_three]

/-- *The family $`\sigma` lies over the projection to the first vector*: the north pole of the
two-sphere $`\sigma_{p,u,v}` goes to $`p`. -/
@[simp]
theorem stiefelSphereFamily_apply_north (x : stiefel E 3) :
    stiefelSphereFamily x Sphere2.north = stiefelProj E 3 0 x := by
  have h : standardStiefelSphereMap Sphere2.north = Sphere2.north :=
    stiefelSphereFamilyFiber_apply_north Sphere2.north standardFrame
  refine Subtype.ext ?_
  rw [coe_stiefelSphereFamily_apply_three x (by rw [h, Sphere2.coe_north])]
  simp

/-- The family $`\sigma` is a map over $`S^n`, from the projection $`V_3(E) \to S^n` to the first
vector to evaluation $`\operatorname{Map}(S^2, S^n) \to S^n` at the north pole. -/
theorem mappingSpaceEval_comp_stiefelSphereFamily :
    mappingSpaceEval Sphere2.north ∘ stiefelSphereFamily = stiefelProj E 3 0 :=
  funext fun x => (mappingSpaceEval_apply _ _).trans (stiefelSphereFamily_apply_north x)

/-- *The family $`\sigma` is equivariant under linear maps*: a linear map $`L : E \to F` carrying
the orthonormal triple {lean}`x` to the orthonormal triple {lean}`y` carries the two-sphere
$`\sigma_x` to $`\sigma_y`. -/
theorem _root_.LinearMap.map_stiefelSphereFamily {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) {x : stiefel E 3} {y : stiefel F 3}
    (hy : ∀ i, (y : Fin 3 → F) i = L ((x : Fin 3 → E) i)) (w : Sphere2) :
    L (stiefelSphereFamily x w) = (stiefelSphereFamily y w : F) := by
  simp [coe_stiefelSphereFamily_apply, hy]

/-- *On the fibre over {lean}`p`, the family $`\sigma` is the family $`\sigma_p` of based sphere
maps*: the triple $`(p, u, v)` goes to the based map of the double loop $`\sigma_{p,u,v}`. -/
@[simp]
theorem stiefelSphereFamily_stiefelFrameIncl (p : sphere (0 : E) 1)
    (y : stiefel (ℝ ∙ (p : E))ᗮ 2) :
    stiefelSphereFamily (stiefelFrameIncl p 2 y) = (stiefelSphereFamilyFiber p y).val := by
  ext w
  obtain ⟨z, rfl⟩ := sphereCollapse_surjective 2 Sphere2.north w
  rw [stiefelSphereFamilyFiber_apply_sphereCollapse, coe_stiefelSphereFamily_apply,
    standardStiefelSphereMap, stiefelSphereFamilyFiber_apply_sphereCollapse]
  rw [← synthesisMap_apply (𝕜 := ℝ)]
  refine LinearMap.map_stiefelDoubleLoop _ ?_ (fun i => ?_) _ _
  · simp [Sphere2.coe_north, Fin.sum_univ_three]
  · fin_cases i <;> simp [coe_standardFrame_zero, coe_standardFrame_one, Fin.sum_univ_three]

end Family

end TauCeti
