/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.Orientation.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientations of Euclidean products

A product $`M \times N` of manifolds modelled on $`\mathbb{R}^m` and $`\mathbb{R}^n` is charted on
the single Euclidean space $`\mathbb{R}^{m+n}` by {name}`TauCeti.prodEuclideanChartedSpace`, and the
identity map is a diffeomorphism {name}`TauCeti.prodEuclideanDiffeomorph` onto the product with its
native charted space. This file transports the product orientation
{name}`TauCeti.Manifold.Orientation.prod` along that diffeomorphism, and shows that the block
permutation and the reassociation of the Euclidean product charts
({name}`TauCeti.prodEuclideanComm`, {name}`TauCeti.prodEuclideanAssoc`) have the expected effect on
orientations: the sign rule $`(-1)^{m \cdot n}` for the swap, and no sign for associativity.

In the statements, {name}`TauCeti.prodEuclideanChartedSpace` is a local instance, and the index
types {forward_lean}`Fin (m + n)` and {forward_lean}`Fin (n + m)` (or
{forward_lean}`Fin (m + n + p)` and {forward_lean}`Fin (m + (n + p))`) are identified by
{name}`TauCeti.Manifold.Orientation.reindex`.

## Main definitions

* {forward}`TauCeti.Manifold.Orientation.prodEuclidean`: the product orientation of $`M \times N`
  for the charts on $`\mathbb{R}^{m+n}`, the pullback of $`\operatorname{prod}(o, o')` along the
  identity diffeomorphism.

## Main results

* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prodEuclideanDiffeomorph`: the
  identity from the Euclidean charts to the native product charts preserves orientation.
* {forward}`TauCeti.Manifold.Orientation.eq_prodEuclidean_iff`:
  {forward}`TauCeti.Manifold.Orientation.prodEuclidean` of $`o` and $`o'` is the only orientation
  for which this identity preserves orientation.
* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prodEuclideanComm`,
  {forward}`TauCeti.Manifold.Orientation.isOrientationReversingAt_prodEuclideanComm`: the block
  permutation preserves orientation if $`m \cdot n` is even and reverses it if $`m \cdot n` is odd.
* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prodEuclideanAssoc`: the
  reassociation preserves orientation.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

open TauCeti

variable {m n p : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) 1 M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P] [IsManifold (𝓡 p) 1 P]

attribute [local instance] prodEuclideanChartedSpace

/-- The Euclidean product charts make $`M \times N` a $`C^1` manifold. -/
local instance : IsManifold (𝓡 (m + n)) 1 (M × N) :=
  isManifold_prodEuclideanChartedSpace 1

/-- *The product orientation in the Euclidean product charts.* The orientation of $`M \times N`,
charted on $`\mathbb{R}^{m+n}` by {name}`TauCeti.prodEuclideanChartedSpace`, pulled back from the
product orientation {lean}`o.prod o'` along the identity diffeomorphism
{name}`TauCeti.prodEuclideanDiffeomorph`. -/
def prodEuclidean (o : Orientation (𝓡 m) M (Fin m)) (o' : Orientation (𝓡 n) N (Fin n)) :
    Orientation (𝓡 (m + n)) (M × N) (Fin (m + n)) :=
  (o.prod o').pullback
    (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1).contMDiff
    (fun _ ↦ Diffeomorph.isInvertible_mfderiv _ one_ne_zero) (by simp)

/-- The identity from the Euclidean product charts to the native product charts preserves the
orientations {lean}`prodEuclidean o o'` and {lean}`o.prod o'`. -/
theorem isOrientationPreservingAt_prodEuclideanDiffeomorph (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 n) N (Fin n)) (x : M × N) :
    IsOrientationPreservingAt (prodEuclidean o o') (o.prod o')
      (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) x :=
  isOrientationPreservingAt_pullback _ _ _ _ x

/-- The product orientation in the Euclidean charts is the only orientation from which the identity
to the native product charts preserves orientation. -/
theorem eq_prodEuclidean_iff (o : Orientation (𝓡 m) M (Fin m)) (o' : Orientation (𝓡 n) N (Fin n))
    {q : Orientation (𝓡 (m + n)) (M × N) (Fin (m + n))} :
    q = prodEuclidean o o' ↔ ∀ x, IsOrientationPreservingAt q (o.prod o')
      (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) x :=
  eq_pullback_iff _ _ _ _

/-- Reversing the first factor reverses the product orientation in the Euclidean charts. -/
@[simp]
theorem prodEuclidean_neg_left (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 n) N (Fin n)) : prodEuclidean (-o) o' = -prodEuclidean o o' := by
  rw [prodEuclidean, prodEuclidean, prod_neg_left, pullback_neg]

/-- Reversing the second factor reverses the product orientation in the Euclidean charts. -/
@[simp]
theorem prodEuclidean_neg_right (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 n) N (Fin n)) : prodEuclidean o (-o') = -prodEuclidean o o' := by
  rw [prodEuclidean, prodEuclidean, prod_neg_right, pullback_neg]

/-- The identity from the native product charts to the Euclidean ones preserves orientation, from
{lean}`o.prod o'` to {lean}`prodEuclidean o o'`. -/
theorem isOrientationPreservingAt_prodEuclideanDiffeomorph_symm (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 n) N (Fin n)) (x : M × N) :
    IsOrientationPreservingAt (o.prod o') (prodEuclidean o o')
      (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1).symm x :=
  (isOrientationPreservingAt_prodEuclideanDiffeomorph o o' _).diffeomorph_symm one_ne_zero

omit [IsManifold (𝓡 m) 1 M] [IsManifold (𝓡 n) 1 N] in
/-- The block permutation of the Euclidean product charts is {name}`Prod.swap`, read through the
identity diffeomorphisms to the native product charts. -/
private theorem coe_prodEuclideanComm_eq_comp :
    ⇑(prodEuclideanComm (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) =
      ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n) (m := m) (M := N) (N := M) 1).symm ∘
        Prod.swap ∘ ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) := by
  rw [coe_prodEuclideanComm, coe_prodEuclideanDiffeomorph, coe_prodEuclideanDiffeomorph_symm]
  rfl

/-- The block permutation {lean}`Prod.swap : M × N → N × M` of the Euclidean product charts
preserves the product orientations if $`m \cdot n` is even. -/
theorem isOrientationPreservingAt_prodEuclideanComm (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 n) N (Fin n)) (h : Even (m * n)) (x : M × N) :
    IsOrientationPreservingAt (prodEuclidean o o')
      ((prodEuclidean o' o).reindex (finCongr (add_comm n m)))
      (prodEuclideanComm (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) x := by
  rw [coe_prodEuclideanComm_eq_comp]
  exact ((isOrientationPreservingAt_prodEuclideanDiffeomorph_symm o' o _).reindex
    (finCongr (add_comm n m))).comp ((isOrientationPreservingAt_swap_prod o o' h _).comp
      (isOrientationPreservingAt_prodEuclideanDiffeomorph o o' x))

/-- The block permutation of the Euclidean product charts reverses the product orientations if
$`m \cdot n` is odd. -/
theorem isOrientationReversingAt_prodEuclideanComm (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 n) N (Fin n)) (h : Odd (m * n)) (x : M × N) :
    IsOrientationReversingAt (prodEuclidean o o')
      ((prodEuclidean o' o).reindex (finCongr (add_comm n m)))
      (prodEuclideanComm (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) x := by
  rw [coe_prodEuclideanComm_eq_comp]
  exact ((isOrientationPreservingAt_prodEuclideanDiffeomorph_symm o' o _).reindex
    (finCongr (add_comm n m))).comp_reversing ((isOrientationReversingAt_swap_prod o o' h _
      ).comp_preserving (isOrientationPreservingAt_prodEuclideanDiffeomorph o o' x))

omit [IsManifold (𝓡 m) 1 M] [IsManifold (𝓡 n) 1 N] [IsManifold (𝓡 p) 1 P] in
/-- The reassociation of the Euclidean product charts is {name}`Equiv.prodAssoc`, read through the
identity diffeomorphisms to the native product charts. -/
private theorem coe_prodEuclideanAssoc_eq_comp :
    ⇑(prodEuclideanAssoc (𝕜 := ℝ) (n := m) (m := n) (k := p) (M := M) (N := N)
      (P := P) 1) =
    ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n + p) (M := M) (N := N × P) 1).symm ∘
      Prod.map id ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n) (m := p) (M := N) (N := P)
        1).symm ∘ ⇑(Equiv.prodAssoc M N P) ∘
      Prod.map ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) id ∘
      ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m + n) (m := p) (M := M × N) (N := P) 1) := by
  rw [coe_prodEuclideanAssoc]
  simp only [coe_prodEuclideanDiffeomorph, coe_prodEuclideanDiffeomorph_symm, Prod.map_id,
    Function.comp_id, Function.id_comp]

/-- *Associativity of the Euclidean product orientation.* The reassociation
$`(M \times N) \times P \to M \times (N \times P)` of the Euclidean product charts preserves the
product orientations at every point, the index types {lean}`Fin (m + n + p)` and
{lean}`Fin (m + (n + p))` being identified. -/
theorem isOrientationPreservingAt_prodEuclideanAssoc (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 n) N (Fin n)) (o'' : Orientation (𝓡 p) P (Fin p))
    (x : (M × N) × P) :
    IsOrientationPreservingAt (prodEuclidean (prodEuclidean o o') o'')
      ((prodEuclidean o (prodEuclidean o' o'')).reindex (finCongr (add_assoc m n p).symm))
      (prodEuclideanAssoc (𝕜 := ℝ) (n := m) (m := n) (k := p) (M := M) (N := N) (P := P) 1)
      x := by
  rw [coe_prodEuclideanAssoc_eq_comp]
  have h1 := isOrientationPreservingAt_prodEuclideanDiffeomorph (prodEuclidean o o') o'' x
  have h2 : ∀ y : (M × N) × P, IsOrientationPreservingAt ((prodEuclidean o o').prod o'')
      ((o.prod o').prod o'')
      (Prod.map ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := m) (m := n) (M := M) (N := N) 1) id)
      y := fun y ↦ (isOrientationPreservingAt_prodEuclideanDiffeomorph o o' y.1).prodMap
        (isOrientationPreservingAt_id o'' y.2)
  have h4 : ∀ y : M × (N × P), IsOrientationPreservingAt (o.prod (o'.prod o''))
      (o.prod (prodEuclidean o' o'')) (Prod.map id ⇑(prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n)
        (m := p) (M := N) (N := P) 1).symm) y := fun y ↦
    (isOrientationPreservingAt_id o y.1).prodMap
      (isOrientationPreservingAt_prodEuclideanDiffeomorph_symm o' o'' y.2)
  exact ((isOrientationPreservingAt_prodEuclideanDiffeomorph_symm o (prodEuclidean o' o'') _
    ).reindex (finCongr (add_assoc m n p).symm)).comp
      (((h4 _).reindex (finCongr (add_assoc m n p).symm)).comp
        ((isOrientationPreservingAt_prodAssoc o o' o'' _).comp ((h2 _).comp h1)))

section One

variable [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) 1 N]

/-- Swapping two oriented one-dimensional factors reverses the product orientation. -/
theorem isOrientationReversingAt_prodEuclideanComm_one (o : Orientation (𝓡 1) M (Fin 1))
    (o' : Orientation (𝓡 1) N (Fin 1)) (x : M × N) :
    IsOrientationReversingAt (prodEuclidean o o')
      ((prodEuclidean o' o).reindex (finCongr (add_comm 1 1)))
      (prodEuclideanComm (𝕜 := ℝ) (n := 1) (m := 1) (M := M) (N := N) 1) x :=
  isOrientationReversingAt_prodEuclideanComm o o' (by decide) x

end One

section Zero

variable [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P] [IsManifold (𝓡 0) 1 P]

/-- Swapping with a zero-dimensional factor preserves the product orientation. -/
theorem isOrientationPreservingAt_prodEuclideanComm_zero (o : Orientation (𝓡 m) M (Fin m))
    (o' : Orientation (𝓡 0) P (Fin 0)) (x : M × P) :
    IsOrientationPreservingAt (prodEuclidean o o')
      ((prodEuclidean o' o).reindex (finCongr (add_comm 0 m)))
      (prodEuclideanComm (𝕜 := ℝ) (n := m) (m := 0) (M := M) (N := P) 1) x :=
  isOrientationPreservingAt_prodEuclideanComm o o' (by simp) x

end Zero

end TauCeti.Manifold.Orientation
