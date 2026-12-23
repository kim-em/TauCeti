/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingSpace.HomotopyGroup
public import TauCeti.Topology.Homotopy.HomotopyGroup.IteratedLoopSpace.Basic
public import TauCeti.Topology.MappingSpace.Fibration
public import TauCeti.Topology.MappingSpace.Sphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy groups of mapping spaces out of spheres

Let $`S^k \subseteq \mathbb{R}^{k+1}` be the unit sphere, $`k \ge 1`, with a basepoint $`s_0`. For
every space $`Q`, evaluation $`\operatorname{Map}(S^k, Q) \to Q` at $`s_0` is a Hurewicz fibration
({name}`TauCeti.isHurewiczFibration_mappingSpaceEval_sphere`) with fibre over $`x` the based maps
$`\operatorname{Map}_*(S^k, Q)`, a copy of the $`k`-fold loop space $`\Omega^k_x Q`, and the
constant maps are a section. So its exact homotopy sequence splits
({name}`TauCeti.injective_homotopyGroupMap_basedMap_val`,
{name}`TauCeti.mem_range_homotopyGroupMap_basedMap_val_iff`): for $`m \ge 0` there are split short
exact sequences of groups

$`1 \to \pi_{m+1+k}(Q, x) \to \pi_{m+1}(\operatorname{Map}(S^k, Q), x) \to \pi_{m+1}(Q, x) \to 1`,

at the constant map at $`x`. The first map is the inclusion of the based maps after the shift
$`\pi_{m+1}(\operatorname{Map}_*(S^k, Q)) \cong \pi_{m+1}(\Omega^k Q) \cong \pi_{m+1+k}(Q, x)`
({forward}`TauCeti.basedMapSphereHomotopyGroupMulEquiv`), the second is evaluation, and the
splitting is given by the constant maps ({name}`TauCeti.mapHom_mappingSpaceEval_comp_mapHom_const`).
For $`k = 1` this is the free-loop sequence of
{module -checked}`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop`, on a different model of
the circle; for $`k = 2` it is the evaluation sequence of $`\operatorname{Map}(S^2, Q) \to Q`, with
fibre the double loop space $`\Omega^2Q`.

## Main declarations

* {forward}`TauCeti.basedMapSphereHomotopyGroupMulEquiv`: the shift
  $`\pi_{m+1}(\operatorname{Map}_*(S^k, Q)) \cong \pi_{m+1+k}(Q, x)` on the based-map fibre.
* {forward}`TauCeti.sphereMapHomotopyGroupHom`: the injection
  $`\pi_{m+1+k}(Q, x) \to \pi_{m+1}(\operatorname{Map}(S^k, Q), x)`, with
  {forward}`TauCeti.injective_sphereMapHomotopyGroupHom` and
  {forward}`TauCeti.range_sphereMapHomotopyGroupHom`, split by
  {name}`TauCeti.mapHom_mappingSpaceEval_comp_mapHom_const`.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapters I and IV.8.
* A. Hatcher, _Algebraic Topology_, Section 4.2, the long exact sequence of a fibration.
-/

public section

noncomputable section

open Metric Topology

universe u

namespace TauCeti

open BasedTopologicalSpace

variable (k : ℕ) {Q : Type u} [TopologicalSpace Q] (x : Q)
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

/-! ### The based-map fibre -/

/-- *The based-map fibre computes the shifted homotopy groups.* For $`k \ge 1`, the shift
$`\pi_{m+1}(\operatorname{Map}_*(S^k, Q)) \cong \pi_{m+1+k}(Q, x)` at the constant map: the based
maps are the {lean}`k`-fold loop space
({name}`TauCeti.BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace`), whose homotopy
groups are those of {lean}`Q` shifted by {lean}`k`
({name}`TauCeti.BasedTopologicalSpace.piIteratedLoopSpaceMulEquiv`). -/
def basedMapSphereHomotopyGroupMulEquiv [NeZero k] (m : ℕ) :
    π_ (m + 1) (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) Q s₀ x)
        ⟨ContinuousMap.const _ x, ContinuousMap.const_apply x s₀⟩ ≃*
      π_ (m + 1 + k) Q x :=
  (HomotopyGroup.homeomorphMulEquivOfEq
    (basedMapSphereHomeomorphIteratedLoopSpace k ⟨Q, x⟩ s₀)
    (basedMapSphereHomeomorphIteratedLoopSpace_const k ⟨Q, x⟩ s₀)).trans
    (piIteratedLoopSpaceMulEquiv k ⟨Q, x⟩ m)

/-- The shift on the based maps is the map induced by
{name}`TauCeti.BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace`, followed by the
shift {name}`TauCeti.BasedTopologicalSpace.piIteratedLoopSpaceMulEquiv` of the iterated loop space.
-/
@[simp]
theorem basedMapSphereHomotopyGroupMulEquiv_apply [NeZero k] (m : ℕ)
    (a : π_ (m + 1) (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) Q s₀ x)
      ⟨ContinuousMap.const _ x, ContinuousMap.const_apply x s₀⟩) :
    basedMapSphereHomotopyGroupMulEquiv k x s₀ m a =
      piIteratedLoopSpaceMulEquiv k ⟨Q, x⟩ m
        (HomotopyGroup.map
          ⟨basedMapSphereHomeomorphIteratedLoopSpace k ⟨Q, x⟩ s₀,
            (basedMapSphereHomeomorphIteratedLoopSpace k ⟨Q, x⟩ s₀).continuous⟩
          (basedMapSphereHomeomorphIteratedLoopSpace_const k ⟨Q, x⟩ s₀)
          a) := by
  rw [basedMapSphereHomotopyGroupMulEquiv, MulEquiv.trans_apply,
    HomotopyGroup.homeomorphMulEquivOfEq_apply]

/-! ### All maps -/

/-- The injection $`\pi_{m+1+k}(Q, x) \to \pi_{m+1}(\operatorname{Map}(S^k, Q), x)` at the constant
map: the inverse of the shift {name}`TauCeti.basedMapSphereHomotopyGroupMulEquiv`, followed by the
inclusion of the based maps ({name}`TauCeti.basedMapHomotopyGroupHom`). -/
def sphereMapHomotopyGroupHom [NeZero k] (m : ℕ) :
    π_ (m + 1 + k) Q x →*
      π_ (m + 1) C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Q) (ContinuousMap.const _ x) :=
  basedMapHomotopyGroupHom (basedMapSphereHomotopyGroupMulEquiv k x s₀ m)

/-- On the shift of a class of based maps, {name}`TauCeti.sphereMapHomotopyGroupHom` is the map
induced by the inclusion of the based maps. Not {attr}`@[simp]`: the simp normal form unfolds the
shift through {name}`TauCeti.basedMapSphereHomotopyGroupMulEquiv_apply`. -/
theorem sphereMapHomotopyGroupHom_basedMapSphereHomotopyGroupMulEquiv [NeZero k] (m : ℕ)
    (a : π_ (m + 1) (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) Q s₀ x)
      ⟨ContinuousMap.const _ x, ContinuousMap.const_apply x s₀⟩) :
    sphereMapHomotopyGroupHom k x s₀ m (basedMapSphereHomotopyGroupMulEquiv k x s₀ m a) =
      HomotopyGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ rfl a :=
  basedMapHomotopyGroupHom_apply_mulEquiv _ a

/-- The injection $`\pi_{m+1+k}(Q, x) \to \pi_{m+1}(\operatorname{Map}(S^k, Q), x)` is injective. -/
theorem injective_sphereMapHomotopyGroupHom [NeZero k] (m : ℕ) :
    Function.Injective (sphereMapHomotopyGroupHom k x s₀ m) :=
  injective_basedMapHomotopyGroupHom
    (isHurewiczFibration_mappingSpaceEval_sphere.{0} k s₀).mem_serreFibrations _

/-- *Exactness of the sphere-map sequence.* The image of
$`\pi_{m+1+k}(Q, x) \to \pi_{m+1}(\operatorname{Map}(S^k, Q), x)` is the kernel of evaluation
$`\pi_{m+1}(\operatorname{Map}(S^k, Q), x) \to \pi_{m+1}(Q, x)`. -/
theorem range_sphereMapHomotopyGroupHom [NeZero k] (m : ℕ) :
    (sphereMapHomotopyGroupHom k x s₀ m).range =
      (HomotopyGroup.mapHom (N := Fin (m + 1)) (mappingSpaceEval (X := Q) s₀)
        (leftInverse_mappingSpaceEval_const s₀ x)).ker :=
  range_basedMapHomotopyGroupHom
    (isHurewiczFibration_mappingSpaceEval_sphere.{0} k s₀).mem_serreFibrations _

end TauCeti
