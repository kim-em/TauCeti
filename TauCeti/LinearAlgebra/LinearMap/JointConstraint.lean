/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import TauCeti.LinearAlgebra.FiniteDimensional.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# The joint constraint map of a linear condition and a quotient condition

Let $`a : V \to U` and $`s : V \to B` be linear maps and $`W \le B` a submodule. The *joint
constraint map* $`L : V \to U \times B / W`, $`v \mapsto (a(v), s(v) \bmod W)`, packages the two
conditions $`a(v) = 0` and $`s v \in W` into a single linear map, so that the vectors satisfying
both form its kernel and the solutions of the shifted conditions $`a v = a v_0`,
$`s (v - v_0) \in W` form the translate $`v_0 + \ker L`. Over a finite field such a translate has
$`\#K^{\dim V - \operatorname{rank} L}` elements, whatever the base point $`v_0`; enlarging $`W`
enlarges the kernel, and the vectors that satisfy the conditions for the larger subspace but not the
smaller one are counted by a difference of two such powers.

This is the binary linear algebra of fixed-fibre counts in central extensions (Wood, *Nonabelian
Cohen–Lenstra moments*, Duke Math. J. 168 (2019), §4.1, Proposition 4.1 and equation (6)). There
$`V = \mathbb{F}_2^N` is the space of parity vectors of class degrees, $`a` sends a parity vector to
its image in the abelianization, $`s` sends it to the square class of the corresponding product of
lift squares, and $`W` is a step of the torsion-image filtration of the square quotient. A fibre has
fixed points exactly when the parity vector of its degree lies in the translate $`v_0 + \ker L`.

## Main definitions

* {forward}`LinearMap.jointConstraintMap` applied to $`a`, $`s` and $`W`: the map
  $`v \mapsto (a(v), s(v) \bmod W)`.

## Main results

* {forward}`LinearMap.mem_ker_jointConstraintMap`:
  $`v \in \ker L \leftrightarrow a v = 0 \land s v \in W`.
* {forward}`LinearMap.ker_jointConstraintMap_mono`, {forward}`LinearMap.ker_jointConstraintMap_top`,
  {forward}`LinearMap.ker_jointConstraintMap_bot`: the kernel increases with $`W`, is $`\ker a` at
  $`W = \top` and $`\ker a \sqcap \ker s` at $`W = \bot`.
* {forward}`LinearMap.mem_vadd_ker_jointConstraintMap_iff`: the translate $`v_0 + \ker L` consists
  of the $`v` with $`a v = a v_0` and $`s (v - v_0) \in W`.
* {forward}`LinearMap.vadd_ker_jointConstraintMap_eq_singleton`: for injective $`a` the translate is
  $`\{v_0\}`.
* {forward}`LinearMap.ncard_vadd_ker_jointConstraintMap_sdiff`: over a finite field, for $`W \le W'`
  the vectors of $`v_0 + \ker L_{W'}` outside $`v_0 + \ker L_W` number
  $`\#K^{\dim V - \operatorname{rank} L_{W'}} - \#K^{\dim V - \operatorname{rank} L_W}`.

The cardinality of a single translate is the general count {name}`LinearMap.ncard_vadd_ker`.
-/

public section

open Module
open scoped Pointwise

namespace LinearMap

section Ring

variable {R V U B : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]
  [AddCommGroup B] [Module R B] (a : V →ₗ[R] U) (s : V →ₗ[R] B) (W : Submodule R B)

/-- *The joint constraint map* $`v \mapsto (a(v), s(v) \bmod W)` of a linear map $`a : V \to U`, a
linear map $`s : V \to B` and a submodule $`W \le B`. Its kernel consists of the $`v` with
$`a(v) = 0` and $`s v \in W`. -/
def jointConstraintMap : V →ₗ[R] U × (B ⧸ W) :=
  a.prod (W.mkQ ∘ₗ s)

@[simp]
theorem jointConstraintMap_apply (v : V) :
    a.jointConstraintMap s W v = (a v, Submodule.Quotient.mk (s v)) := by
  simp [jointConstraintMap]

/-- The kernel of the joint constraint map is $`\ker a \sqcap s^{-1}(W)`. -/
theorem ker_jointConstraintMap : ker (a.jointConstraintMap s W) = ker a ⊓ W.comap s := by
  rw [jointConstraintMap, ker_prod, ker_comp, Submodule.ker_mkQ]

theorem mem_ker_jointConstraintMap {v : V} :
    v ∈ ker (a.jointConstraintMap s W) ↔ a v = 0 ∧ s v ∈ W := by
  rw [ker_jointConstraintMap, Submodule.mem_inf, mem_ker, Submodule.mem_comap]

/-- The kernel of the joint constraint map increases with the subspace $`W`. -/
theorem ker_jointConstraintMap_mono :
    Monotone fun W : Submodule R B ↦ ker (a.jointConstraintMap s W) := fun _ _ h ↦ by
  simp only [ker_jointConstraintMap]
  exact inf_le_inf_left _ (Submodule.comap_mono h)

/-- At $`W = \top` only the condition $`a(v) = 0` remains. -/
@[simp]
theorem ker_jointConstraintMap_top : ker (a.jointConstraintMap s ⊤) = ker a := by
  rw [ker_jointConstraintMap, Submodule.comap_top, inf_top_eq]

/-- At $`W = \bot` the conditions are $`a(v) = 0` and $`s(v) = 0`. -/
@[simp]
theorem ker_jointConstraintMap_bot : ker (a.jointConstraintMap s ⊥) = ker a ⊓ ker s := by
  rw [ker_jointConstraintMap, Submodule.comap_bot]

/-- If {lean}`a` is injective, the joint constraint map is injective, whatever {lean}`s` and
{lean}`W`. -/
theorem ker_jointConstraintMap_eq_bot_of_injective (ha : Function.Injective a) :
    ker (a.jointConstraintMap s W) = ⊥ := by
  rw [ker_jointConstraintMap, ker_eq_bot.2 ha, bot_inf_eq]

/-- *The translated kernel.* The translate $`v_0 + \ker L` of the kernel of the joint constraint
map consists of the {lean}`v` with {lean}`a v = a v₀` and {lean}`s (v - v₀) ∈ W`. -/
theorem mem_vadd_ker_jointConstraintMap_iff {v₀ v : V} :
    v ∈ v₀ +ᵥ (ker (a.jointConstraintMap s W) : Set V) ↔ a v = a v₀ ∧ s (v - v₀) ∈ W := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe,
    mem_ker_jointConstraintMap, map_sub, sub_eq_zero]

/-- If {lean}`a` is injective, the only solution of $`a v = a v_0`, $`s (v - v_0) \in W` is
{lean}`v₀`. -/
theorem vadd_ker_jointConstraintMap_eq_singleton (ha : Function.Injective a) (v₀ : V) :
    v₀ +ᵥ (ker (a.jointConstraintMap s W) : Set V) = {v₀} := by
  rw [ker_jointConstraintMap_eq_bot_of_injective a s W ha, Submodule.bot_coe,
    Set.vadd_set_singleton, vadd_eq_add, add_zero]

end Ring

section DivisionRing

variable {K V U B : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [AddCommGroup U] [Module K U] [AddCommGroup B] [Module K B]
  (a : V →ₗ[K] U) (s : V →ₗ[K] B) {W W' : Submodule K B}

/-- *The histogram of a nested pair of constraints.* Over a finite field, for $`W \le W'`, the
vectors $`v` with $`a v = a v_0` and $`s (v - v_0) \in W'` but $`s (v - v_0) \notin W` number
$`\#K^{\dim V - \operatorname{rank} L_{W'}} - \#K^{\dim V - \operatorname{rank} L_W}`, where $`L_W`
is the joint constraint map for {lean}`W`. -/
theorem ncard_vadd_ker_jointConstraintMap_sdiff (h : W ≤ W') (v₀ : V) :
    ((v₀ +ᵥ (ker (a.jointConstraintMap s W') : Set V)) \
        (v₀ +ᵥ (ker (a.jointConstraintMap s W) : Set V))).ncard =
      Nat.card K ^ (finrank K V - finrank K (range (a.jointConstraintMap s W'))) -
        Nat.card K ^ (finrank K V - finrank K (range (a.jointConstraintMap s W))) := by
  have : Finite V := Module.finite_of_finite K
  rw [Set.ncard_sdiff (Set.vadd_set_mono (ker_jointConstraintMap_mono a s h)), ncard_vadd_ker,
    ncard_vadd_ker]

end DivisionRing

end LinearMap
