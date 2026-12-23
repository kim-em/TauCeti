/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Stiefel.SphereBundle
public import TauCeti.Topology.VectorBundle.StiefelBundle
import scripts.DocRoles

set_option doc.verso true

/-!
# The vertical two-sphere families of a sphere bundle

Let $`E \to B` be a real vector bundle whose fibres carry inner products, $`S(E)` its unit sphere
bundle ({name}`TauCeti.sphereBundle`), and $`\sigma : V_3(E) \to \operatorname{Map}(S^2, S(E))` the
Stiefel family of two-spheres of its Stiefel bundle of orthonormal $`3`-frames
({name}`TauCeti.stiefelBundleSphereFamily`, from
{module}`TauCeti.AlgebraicTopology.Sphere.Stiefel.SphereBundle`). It fits into the commutative
diagram of Barraud–Damian–Humilière–Oancea, Proposition 6.23:

```
V₂(q^⊥) ──σ_q──→ Ω²S(E) = Map_*(S², S(E))
   │                       │
 V₃(E)  ───σ───→   Map(S², S(E))
   │sphereProj 0           │ev
 S(E)   ════════════════ S(E)
```

Over each unit vector $`q \in S(E)` with $`b` the projection of $`q`, the vertical $`2`-frame fibre
$`V_2(q^\perp)` embeds into $`V_3(E)` via {name}`TauCeti.StiefelBundle.sphereFiberIncl` applied to
$`q` and $`2`, and the restricted based family {forward}`TauCeti.stiefelBundleSphereFamilyFiber`
factors as the model fibre family {name}`TauCeti.stiefelSphereFamilyFiber` on $`S(E_b)` followed
by the fibre inclusion $`S(E_b) \hookrightarrow S(E)`
({forward}`TauCeti.stiefelBundleSphereFamilyFiber_eq_map`). Under
$`\operatorname{Map}_*(S^2, S(E)) \simeq_{t} \Omega^2 S(E)`, it is the pushforward along
$`\Omega^2 (S(E_b) \hookrightarrow S(E))` of {name}`TauCeti.stiefelDoubleLoop`
({forward}`TauCeti.basedMapSphereHomeomorphIteratedLoopSpace_stiefelBundleSphereFamilyFiber`).

## Main declarations

* {forward}`TauCeti.sphereBundleProj_comp_stiefelBundleSphereFamily`: each two-sphere of $`\sigma`
  lies in one fibre of $`S(E) \to B`.
* {forward}`TauCeti.sphereBundleFiberBasedHom`: the based fibre inclusion
  $`(S(E_b), q) \to (S(E), q)`.
* {forward}`TauCeti.stiefelBundleSphereFamilyFiber`: the vertical family
  $`V_2(q^\perp) \to \operatorname{Map}_*(S^2, S(E))` over $`q : S(E)`, with
  {forward}`TauCeti.stiefelBundleSphereFamily_sphereFiberIncl`,
  {forward}`TauCeti.stiefelBundleSphereFamilyFiber_eq_map`, and
  {forward}`TauCeti.basedMapSphereHomeomorphIteratedLoopSpace_stiefelBundleSphereFamilyFiber`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2, Example 6.16 and Proposition 6.23.
-/

public section

noncomputable section

open Bundle Metric
open scoped unitInterval RealInnerProductSpace

namespace TauCeti

universe w

section BundleFamily

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Every two-sphere in the family {name}`stiefelBundleSphereFamily` projects constantly to the base
point {lean}`p.proj` of the frame. -/
theorem sphereBundleProj_comp_stiefelBundleSphereFamily (p : StiefelBundle F E 3) :
    (sphereBundleProj F E).comp (stiefelBundleSphereFamily F E p) =
      ContinuousMap.const Sphere2 p.proj := by
  ext y
  simp [stiefelBundleSphereFamily_apply]

variable (F E) in
omit [NormedSpace ℝ F] [∀ b, InnerProductSpace ℝ (E b)] [VectorBundle ℝ F E] in
/-- The fibre inclusion $`(S(E_b), q) \to (S(E), q)` (with $`b` the projection of $`q`) as a
morphism of based topological spaces. -/
abbrev sphereBundleFiberBasedHom (q : sphereBundle F E) :
    BasedTopologicalSpace.Hom
      ⟨sphere (0 : E q.val.proj) 1, unitSphereOfSphereBundle q⟩
      ⟨sphereBundle F E, q⟩ where
  toContinuousMap := sphereBundleFiberIncl F E q.val.proj
  map_basepoint := sphereBundleFiberIncl_unitSphereOfSphereBundle q

variable (F E) in
/-- *The vertical two-sphere family $`V_2(q^\perp) \to \operatorname{Map}_*(S^2, S(E))` over a unit
vector $`q : S(E)`.* -/
def stiefelBundleSphereFamilyFiber (q : sphereBundle F E) :
    C(stiefel (ℝ ∙ q.val.snd)ᗮ 2, BasedMap Sphere2 (sphereBundle F E) Sphere2.north q) :=
  BasedMap.lift ((stiefelBundleSphereFamily F E).comp (StiefelBundle.sphereFiberIncl q 2))
    fun x ↦ by simp

/-- The based sphere map associated to a vertical $`2`-frame at {lean}`q` sends the north pole to
{lean}`q`. -/
@[simp]
theorem stiefelBundleSphereFamilyFiber_apply_north (q : sphereBundle F E)
    (x : stiefel (ℝ ∙ q.val.snd)ᗮ 2) :
    (stiefelBundleSphereFamilyFiber F E q x).val Sphere2.north = q :=
  (stiefelBundleSphereFamilyFiber F E q x).property

/-- *Restricting {name}`stiefelBundleSphereFamily` to the vertical fibre $`V_2(q^\perp)` over
{lean}`q` recovers {name}`stiefelBundleSphereFamilyFiber`.* -/
@[simp]
theorem stiefelBundleSphereFamily_sphereFiberIncl (q : sphereBundle F E)
    (x : stiefel (ℝ ∙ q.val.snd)ᗮ 2) :
    stiefelBundleSphereFamily F E (StiefelBundle.sphereFiberIncl q 2 x) =
      (stiefelBundleSphereFamilyFiber F E q x).val := by
  rw [stiefelBundleSphereFamilyFiber, BasedMap.lift_apply_val, ContinuousMap.comp_apply]

/-- *The vertical family over $`q \in S(E)` is the model fibre family on $`S(E_b)` (with $`b` the
projection of $`q`) postcomposed with the fibre inclusion $`S(E_b) \hookrightarrow S(E)` (with $`b`
the projection of $`q`).* -/
theorem stiefelBundleSphereFamilyFiber_eq_map (q : sphereBundle F E)
    (x : stiefel (ℝ ∙ q.val.snd)ᗮ 2) :
    stiefelBundleSphereFamilyFiber F E q x =
      BasedMap.map (sphereBundleFiberIncl F E q.val.proj)
        (sphereBundleFiberIncl_unitSphereOfSphereBundle q)
        (stiefelSphereFamilyFiber (unitSphereOfSphereBundle q) x) := by
  refine Subtype.ext ?_
  rw [← stiefelBundleSphereFamily_sphereFiberIncl, StiefelBundle.sphereFiberIncl_apply,
    stiefelBundleSphereFamily_fiberIncl, stiefelSphereFamily_stiefelFrameIncl]
  exact ContinuousMap.ext fun y ↦
    (BasedMap.map_apply (sphereBundleFiberIncl F E q.val.proj) _ _ y).symm

/-- On the cube $`I^2` collapsed onto $`S^2`, the vertical family over {lean}`q` evaluates to the
double loop {name}`stiefelDoubleLoop` inside $`S(E_b)` (with $`b` the projection of $`q`) included
into $`S(E)`. -/
@[simp]
theorem stiefelBundleSphereFamilyFiber_apply_sphereCollapse (q : sphereBundle F E)
    (x : stiefel (ℝ ∙ q.val.snd)ᗮ 2) (z : Fin 2 → I) :
    (stiefelBundleSphereFamilyFiber F E q x).val (sphereCollapse 2 Sphere2.north z) =
      sphereBundleFiberIncl F E q.val.proj
        (stiefelDoubleLoop (unitSphereOfSphereBundle q) x (z 0) (z 1)) := by
  rw [stiefelBundleSphereFamilyFiber_eq_map, BasedMap.map_apply,
    stiefelSphereFamilyFiber_apply_sphereCollapse]

/-- *Factorization through $`\Omega^2 S(E_b) \to \Omega^2 S(E)` (with $`b` the projection of $`q`).*
Under $`\operatorname{Map}_*(S^2, S(E)) \simeq_{t} \Omega^2 S(E)`, the vertical family over
{lean}`q` sends a $`2`-frame {lean}`x` of $`q^\perp` to the double loop
{lean}`stiefelDoubleLoop (unitSphereOfSphereBundle q) x` pushed forward along the $`2`-fold loop map
of $`S(E_b) \hookrightarrow S(E)`. -/
theorem basedMapSphereHomeomorphIteratedLoopSpace_stiefelBundleSphereFamilyFiber
    (q : sphereBundle F E) (x : stiefel (ℝ ∙ q.val.snd)ᗮ 2) :
    BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 2
        ⟨sphereBundle F E, q⟩ Sphere2.north (stiefelBundleSphereFamilyFiber F E q x) =
      (sphereBundleFiberBasedHom F E q).iteratedLoopSpace 2
        (stiefelDoubleLoop (unitSphereOfSphereBundle q) x) := by
  let f := sphereBundleFiberBasedHom F E q
  let φ := stiefelSphereFamilyFiber (unitSphereOfSphereBundle q) x
  have hmap :=
    BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map 2 f Sphere2.north φ
  rw [stiefelBundleSphereFamilyFiber_eq_map]
  exact hmap.trans (by rw [basedMapSphereHomeomorphIteratedLoopSpace_stiefelSphereFamilyFiber])

end BundleFamily

end TauCeti
