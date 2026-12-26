/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a commutative topological group along a continuous section

Let $`f` from $`G` to $`H` be a continuous homomorphism from a commutative topological group, and
let $`s` from $`H` to $`G` be a continuous homomorphic right inverse of $`f`. Then $`G` is
isomorphic as a topological group to the product of the kernel of $`f` with $`H`: an element $`x`
corresponds to its kernel part $`x \cdot s(f x)^{-1}` and its image $`f(x)`, with inverse
$`(k, t) \mapsto k \cdot s(t)`.

The kernel is given as any subgroup $`N` with the same members as {name}`MonoidHom.ker` of $`f`, so
that a kernel with its own name can be used directly.

## Main definitions

* {forward}`ContinuousMulEquiv.kerProdOfRightInverse` and
  {forward}`ContinuousAddEquiv.kerProdOfRightInverse`: the splitting an isomorphism of topological
  groups between $`G` and $`N \times H` determined by the section $`s`.

## References

* N. Bourbaki, _General Topology_, Chapters 1–4, Springer (1989), Chapter III (Topological
  groups), § 6 (Products and direct sums).
-/

public section

namespace ContinuousMulEquiv

variable {G H : Type*} [CommGroup G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] (f : G →ₜ* H) (s : H →ₜ* G) (hs : Function.RightInverse s f)
  {N : Subgroup G} (hN : ∀ x, x ∈ N ↔ f x = 1)

/-- *Splitting along a continuous section.* For a continuous homomorphism {lean}`f : G →ₜ* H` of a
commutative topological group with a continuous homomorphic right inverse {lean}`s`, the map
$`x \mapsto (x \cdot s(f x)^{-1}, f x)` is an isomorphism of topological groups {lean}`G ≃ₜ* N × H`,
where {lean}`N` is the kernel of {lean}`f`. -/
@[to_additive kerProdOfRightInverse /-- *Splitting along a continuous section.* For a continuous
homomorphism {lean}`f : G →ₜ+ H` of a commutative topological additive group with a continuous
homomorphic right inverse {lean}`s`, the map $`x \mapsto (x - s(f x), f x)` is an isomorphism of
topological additive groups {lean}`G ≃ₜ+ N × H`, where {lean}`N` is the kernel of {lean}`f`. -/]
def kerProdOfRightInverse : G ≃ₜ* N × H where
  -- Keep this membership proof a short term: a `simp`-generated proof term here makes the
  -- `simp` call in `map_mul'` below time out while comparing terms.
  toFun x := (⟨x * (s (f x))⁻¹,
    (hN _).mpr <| (map_mul_inv f x _).trans <| mul_inv_eq_one.mpr (hs (f x)).symm⟩, f x)
  invFun p := p.1 * s p.2
  left_inv x := by simp
  right_inv p := by ext <;> simp [(hN p.1).mp p.1.property, hs p.2]
  map_mul' x y := by ext <;> simp [mul_mul_mul_comm, mul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The kernel component of the splitting is $`x \cdot s(f x)^{-1}`. -/
@[to_additive (attr := simp) coe_kerProdOfRightInverse_apply_fst /-- The kernel component of the
splitting is $`x - s(f(x))`. -/]
theorem coe_kerProdOfRightInverse_apply_fst (x : G) :
    ((kerProdOfRightInverse f s hs hN x).1 : G) = x * (s (f x))⁻¹ :=
  (rfl)

/-- The second component of the splitting is {lean}`f`. -/
@[to_additive (attr := simp) kerProdOfRightInverse_apply_snd /-- The second component of the
splitting is {lean}`f`. -/]
theorem kerProdOfRightInverse_apply_snd (x : G) : (kerProdOfRightInverse f s hs hN x).2 = f x :=
  (rfl)

/-- The inverse of the splitting multiplies a kernel element by the section. -/
@[to_additive (attr := simp) kerProdOfRightInverse_symm_apply /-- The inverse of the splitting
adds a kernel element to the section. -/]
theorem kerProdOfRightInverse_symm_apply (p : N × H) :
    (kerProdOfRightInverse f s hs hN).symm p = p.1 * s p.2 :=
  (rfl)

end ContinuousMulEquiv
