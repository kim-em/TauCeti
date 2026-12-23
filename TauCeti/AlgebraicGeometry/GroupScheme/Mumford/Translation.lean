/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.Seesaw
import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Translation-invariant classes over an algebraically closed field

Let $`G` be a proper geometrically integral group scheme over an algebraically closed field $`K`,
for instance an abelian variety. This file proves that a line-bundle class $`c` on $`G` has trivial
normalized Mumford class $`m^*c \cdot p_1^*c^{-1} \cdot p_2^*c^{-1} \cdot \pi^*e^*c` on
$`G \times_K G` exactly when it is invariant under translation by every $`K`-point of $`G`:
$`t_x^*c = c` for all $`x \in G(K)`
({forward}`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft`). This is Mumford's
definition of $`\operatorname{Pic}^0`, so on an abelian variety the two descriptions of
$`\operatorname{Pic}^0` agree.

One direction holds over any base: a class with trivial Mumford class pairs trivially with every
point. For the converse, write $`M` for the Mumford class of $`c`. Its restriction to the fibre
$`\{x\} \times G` of the first projection $`G \times_K G \to G` over a $`K`-point $`x` is
$`t_x^*c \cdot c^{-1}`, which is trivial by hypothesis. Over an algebraically closed field the
$`K`-points are the closed points of $`G`; the set of points over whose fibre $`M` is trivial is
closed, and it contains the closed points, which are dense since $`G` is of finite type over $`K`.
So $`M` is trivial on every fibre, and by the seesaw principle it is the pullback of its restriction
to $`G \times \{e\}`, which is trivial.

Over a field that is not algebraically closed, invariance under the $`K`-points alone does not
suffice: on an elliptic curve $`E` over $`K` whose only $`K`-point is its origin $`0`, the class of
$`\mathcal{O}([0])` is invariant under every $`K`-point, but it has degree one and so does not lie
in $`\operatorname{Pic}^0`.

## Main results

* {forward}`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_mem_pairingKernel`: the Mumford class
  of $`c` is trivial exactly when every $`K`-point lies in the kernel $`K(c)(K)` of the pairing.
* {forward}`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft`: the Mumford
  class of $`c` is trivial exactly when $`t_x^*c = c` for every $`K`-point $`x`.

## References

* D. Mumford, _Abelian Varieties_, §8, the definition of $`\operatorname{Pic}^0` and its
  characterization by $`m^*L \cong p_1^*L \otimes p_2^*L`; §5, Corollary 6 (the seesaw theorem).
* J. S. Milne, _Abelian Varieties_ (2008), I, §8, the definition of $`\operatorname{Pic}^0`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K] [IsAlgClosed K] {G : Over (Spec (.of K))} [GrpObj G]
  [IsProper G.hom] [GeometricallyIntegral G.hom]

/-- *$`\operatorname{Pic}^0` by rational points.* On a proper geometrically integral group scheme
{lean}`G` over an algebraically closed field {lean}`K`, a class {lean}`c` has trivial Mumford class
exactly when every {lean}`K`-point of {lean}`G` lies in the kernel $`K(c)` of the pairing of
{lean}`c`. -/
theorem mumfordClass_eq_one_iff_forall_mem_pairingKernel {c : LineBundleClass G.left} :
    mumfordClass G c = 1 ↔ ∀ z : 𝟙_ (Over (Spec (.of K))) ⟶ G, z ∈ pairingKernel c (𝟙_ _) := by
  refine ⟨fun h z ↦ (forall_pairingKernel_eq_top_iff.mpr h _).ge (Subgroup.mem_top z), fun h ↦ ?_⟩
  set M := mumfordClass G c
  let π := pullback.fst G.hom G.hom
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  -- `M` is trivial on the fibre of `π` over every closed point, which is a `K`-point.
  have hclosed : closedPoints G.left ⊆ {s | pullback (π.fiberι s) M = 1} := by
    intro s hs
    let z := RationalPoint.pointOfClosedPoint s hs
    have key := (M.pullback_eq_one_iff_pullback_fiberι_eq_one π
      (Over.isPullback_whiskerRight z G).flip).mp
      (mem_pairingKernel_iff_pullback_mumfordClass.mp (h z))
    have hp := RationalPoint.pointOfClosedPoint_apply s hs (IsLocalRing.closedPoint K)
    rw [Set.mem_ofPred_eq, ← hp]
    exact key
  -- Hence on every fibre, as the trivial locus is closed and the closed points are dense.
  have hfib (s : G.left) : pullback (π.fiberι s) M = 1 := by
    have hcl := closure_minimal hclosed (isClosed_setOf_pullback_fiberι_eq_one M π)
    rw [closure_closedPoints] at hcl
    exact hcl (Set.mem_univ s)
  -- By the seesaw principle, `M` is pulled back from its restriction to `G × {e}`, which is
  -- trivial.
  let : G.left.Over (Spec (.of K)) := ⟨G.hom⟩
  have : IsProper (G.left ↘ Spec (.of K)) := inferInstanceAs (IsProper G.hom)
  have : GeometricallyIntegral (G.left ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral G.hom)
  rw [LineBundleClass.eq_pullback_fst_of_geometrically_fiberwise_trivial (x₀ := η[G].left)
    (Over.w η[G]) M ((M.fiberwise_trivial_iff_geometrically_fiberwise_trivial π).mp hfib)]
  refine (congrArg _ ?_).trans (pullback_one _)
  -- The section `s ↦ (s, e)` is the underlying morphism of `lift (𝟙 G) (toUnit G ≫ η[G])`.
  exact pullback_lift_id_unit_mumfordClass G c

/-- *Mumford's $`\operatorname{Pic}^0`.* On a proper geometrically integral group scheme over an
algebraically closed field {lean}`K`, for instance an abelian variety, a class {lean}`c` has trivial
Mumford class exactly when it is invariant under left translation by every {lean}`K`-point:
$`t_x^*c = c` for all $`x \in G(K)`, where $`t_x` is {name}`TauCeti.MonObj.mulLeft` applied to $`x`.
-/
theorem mumfordClass_eq_one_iff_forall_pullback_mulLeft {c : LineBundleClass G.left} :
    mumfordClass G c = 1 ↔
      ∀ z : 𝟙_ (Over (Spec (.of K))) ⟶ G, pullback (MonObj.mulLeft z).left c = c := by
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  rw [mumfordClass_eq_one_iff_forall_mem_pairingKernel]
  refine forall_congr' fun z ↦ ?_
  rw [mem_pairingKernel_iff_pullback_leftTranslation (Subsingleton.elim _ _), leftTranslation_hom]

end TauCeti.GroupScheme
