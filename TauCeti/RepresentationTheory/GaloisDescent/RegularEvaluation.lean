/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation maps from the regular semilinear representation

Let a finite group $`G` act on a semiring $`K` by ring automorphisms, and semilinearly on
$`K`-modules. The regular semilinear representation is the space $`G \to K`, where $`g` sends $`f`
to the function $`h \mapsto g \cdot f(g^{-1} h)`. A vector $`v` of a semilinear representation $`V`
gives the $`K`-linear evaluation map $`f \mapsto \sum_h f(h) \cdot h \cdot v` from $`G \to K` to
$`V`. This map is equivariant, and its image is the smallest invariant subspace that contains $`v`.
Thus an irreducible semilinear representation is a quotient of the regular one. When the order of
$`G` is invertible in $`K`, an averaging argument makes it a direct summand. That last step is not
in this file.

## Main definitions

* {forward}`TauCeti.GaloisDescent.leftRegularAct`: the semilinear action of $`g` on the functions
  $`G \to K`.

## Main results

* {forward}`TauCeti.GaloisDescent.leftRegularAct_one`,
  {forward}`TauCeti.GaloisDescent.leftRegularAct_mul_apply`: the laws of a group action.
* {forward}`TauCeti.GaloisDescent.fintypeLinearCombination_leftRegularAct`: the evaluation map is
  equivariant.
* {forward}`TauCeti.GaloisDescent.smul_mem_range_fintypeLinearCombination`: the image of the
  evaluation map at $`v` is invariant. By Mathlib's {name}`Fintype.range_linearCombination`, it is
  the span of the orbit of $`v`.
* {forward}`TauCeti.GaloisDescent.fintypeLinearCombination_smul_surjective_of_ne_zero`: if $`\bot`
  and $`\top` are the only invariant subspaces of $`V`, then the evaluation map at $`v \ne 0` is
  surjective.

## References

* K. S. Kedlaya, _Local monodromy of p-adic differential equations: an overview_ (2005),
  Section 4.2 and Lemma 4.3.2.
-/

public section

namespace TauCeti.GaloisDescent

variable {G K V : Type*} [Group G] [Semiring K] [MulSemiringAction G K]

/-- The action of {lean}`g` on the regular semilinear representation $`G \to K`. It sends $`f` to
$`h \mapsto g \cdot f(g^{-1} h)` and is semilinear along the action of {lean}`g` on {lean}`K`. -/
def leftRegularAct (K : Type*) [Semiring K] [MulSemiringAction G K] (g : G) :
    (G → K) →ₛₗ[MulSemiringAction.toRingHom G K g] (G → K) where
  toFun f h := g • f (g⁻¹ * h)
  map_add' f₁ f₂ := funext fun h ↦ smul_add g (f₁ (g⁻¹ * h)) (f₂ (g⁻¹ * h))
  map_smul' c f := funext fun h ↦ smul_mul' g c (f (g⁻¹ * h))

/-- The pointwise formula for the regular semilinear action. -/
@[simp]
theorem leftRegularAct_apply (g h : G) (f : G → K) :
    leftRegularAct K g f h = g • f (g⁻¹ * h) :=
  (rfl)

/-- The identity of {lean}`G` acts as the identity on the regular semilinear representation. -/
@[simp]
theorem leftRegularAct_one (f : G → K) : leftRegularAct K (1 : G) f = f :=
  funext fun h ↦ by simp

/-- A product in {lean}`G` acts as the composite on the regular semilinear representation. -/
theorem leftRegularAct_mul_apply (g h : G) (f : G → K) :
    leftRegularAct K (g * h) f = leftRegularAct K g (leftRegularAct K h f) :=
  funext fun x ↦ by simp [mul_smul, mul_assoc]

/-- The action of {lean}`g` moves the coordinate function at {lean}`h` to the one at $`g \cdot h`.
-/
@[simp]
theorem leftRegularAct_single [DecidableEq G] (g h : G) (c : K) :
    leftRegularAct K g (Pi.single h c) = Pi.single (g * h) (g • c) := by
  ext x
  simp [Pi.single_apply, inv_mul_eq_iff_eq_mul, apply_ite (g • ·)]

variable [Fintype G] [AddCommMonoid V] [Module K V] [DistribMulAction G V] [SMulDistribClass G K V]

/-- The evaluation map $`f \mapsto \sum_h f(h) \cdot h \cdot v` is equivariant from the regular
semilinear representation to {lean}`V`. -/
theorem fintypeLinearCombination_leftRegularAct (v : V) (g : G) (f : G → K) :
    Fintype.linearCombination K (fun h : G ↦ h • v) (leftRegularAct K g f) =
      g • Fintype.linearCombination K (fun h : G ↦ h • v) f := by
  simp only [Fintype.linearCombination_apply, Finset.smul_sum, leftRegularAct_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x ↦ by simp [smul_distrib_smul, mul_smul]

/-- The image of the evaluation map at {lean}`v` is invariant. -/
theorem smul_mem_range_fintypeLinearCombination (v : V) (g : G) {w : V}
    (hw : w ∈ LinearMap.range (Fintype.linearCombination K (fun h : G ↦ h • v))) :
    g • w ∈ LinearMap.range (Fintype.linearCombination K (fun h : G ↦ h • v)) := by
  obtain ⟨f, rfl⟩ := hw
  exact ⟨leftRegularAct K g f, fintypeLinearCombination_leftRegularAct v g f⟩

/-- If $`\bot` and $`\top` are the only invariant subspaces of {lean}`V`, and $`v \ne 0`, then the
evaluation map $`f \mapsto \sum_h f(h) \cdot h \cdot v` from the regular semilinear representation
to {lean}`V` is surjective. -/
theorem fintypeLinearCombination_smul_surjective_of_ne_zero
    (hirr : ∀ W : Submodule K V, (∀ (g : G), ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : V} (hv : v ≠ 0) :
    Function.Surjective (Fintype.linearCombination K (fun h : G ↦ h • v)) := by
  rw [← LinearMap.range_eq_top]
  refine (hirr _ fun g _ ↦ smul_mem_range_fintypeLinearCombination v g).resolve_left
    fun hbot ↦ hv ?_
  rw [← Submodule.mem_bot K, ← hbot, Fintype.range_linearCombination]
  exact Submodule.subset_span ⟨1, one_smul G v⟩

end TauCeti.GaloisDescent
