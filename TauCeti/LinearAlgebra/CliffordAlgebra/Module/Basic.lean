/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford relations along algebra homomorphisms and on Clifford modules

For an algebra homomorphism $`\rho` from {name}`CliffordAlgebra` $`Q` to $`A` over $`K` (in
particular a {name}`CliffordAlgebra` $`Q`- module representation $`\rho`, a $`K`-algebra
homomorphism from {name}`CliffordAlgebra` $`Q` to {name}`Module.End` $`K` $`W`), Mathlib's
{name}`CliffordAlgebra.comp_ι_sq_scalar` records the fundamental squaring relation
$`\rho(\iota(Q, v)) \cdot \rho(\iota(Q, v)) = \operatorname{algebraMap}(K, A, Q(v))`. This file
collects its direct consequences for module actions, vectors with $`Q(v) = -1`, and polarized /
orthogonal anticommutators.

## Main definitions

* {forward}`CliffordAlgebra.liftEnd`: the representation of {name}`CliffordAlgebra` $`Q` on $`W`
  determined by a $`K`-linear map $`f` from $`M` to {name}`Module.End` $`K` $`W` satisfying
  $`f(v)(f(v)(w)) = Q(v) \cdot w`.

## Main results

* {forward}`AlgHom.map_cliffordAlgebraι_apply_self`: applying $`\rho(\iota(Q, v))` twice on a
  Clifford module scales by $`Q(v)`.
* {forward}`AlgHom.map_cliffordAlgebraι_mul_self_of_eq_neg_one`,
  {forward}`AlgHom.map_cliffordAlgebraι_apply_self_of_eq_neg_one`: a vector with $`Q(v) = -1`
  squares to $`-1` and acts as negation when applied twice.
* {forward}`AlgHom.map_cliffordAlgebraι_mul_add_swap`,
  {forward}`AlgHom.map_cliffordAlgebraι_anticommute_of_isOrtho`,
  {forward}`AlgHom.map_cliffordAlgebraι_apply_anticommute_of_isOrtho`: the polarized anticommutator
  relation and anticommutation of $`Q`-orthogonal vectors along $`\rho`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §1.
-/

public section

open CliffordAlgebra

namespace AlgHom

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {Q : QuadraticForm K M}

section Semiring

variable {A W : Type*} [Semiring A] [Algebra K A] [AddCommMonoid W] [Module K W]

/-- In a {lean}`CliffordAlgebra Q`-module, applying a vector {lean}`v` twice scales by {lean}`Q v`.
-/
@[simp]
theorem map_cliffordAlgebraι_apply_self (ρ : CliffordAlgebra Q →ₐ[K] Module.End K W)
    (v : M) (w : W) :
    ρ (ι Q v) (ρ (ι Q v) w) = Q v • w := by
  rw [← mul_apply_eq_comp, comp_ι_sq_scalar, Module.algebraMap_end_apply]

/-- Under any algebra homomorphism out of {lean}`CliffordAlgebra Q`, the anticommutator of two
vectors is the scalar $`\operatorname{polar}(Q, u, v)`. -/
theorem map_cliffordAlgebraι_mul_add_swap (ρ : CliffordAlgebra Q →ₐ[K] A) (u v : M) :
    ρ (ι Q u) * ρ (ι Q v) + ρ (ι Q v) * ρ (ι Q u) = algebraMap K A (QuadraticMap.polar Q u v) := by
  rw [← map_mul ρ, ← map_mul ρ, ← map_add ρ, ι_mul_ι_add_swap, AlgHom.commutes]

/-- Orthogonal vectors anticommute under any algebra homomorphism out of {lean}`CliffordAlgebra Q`.
-/
theorem map_cliffordAlgebraι_anticommute_of_isOrtho (ρ : CliffordAlgebra Q →ₐ[K] A)
    {u v : M} (huv : Q.IsOrtho u v) :
    ρ (ι Q u) * ρ (ι Q v) + ρ (ι Q v) * ρ (ι Q u) = 0 := by
  rw [← map_mul ρ, ← map_mul ρ, ← map_add ρ, ι_mul_ι_add_swap_of_isOrtho huv, map_zero]

/-- Orthogonal vectors act as anticommuting endomorphisms on any {lean}`CliffordAlgebra Q`-module.
-/
theorem map_cliffordAlgebraι_apply_anticommute_of_isOrtho
    (ρ : CliffordAlgebra Q →ₐ[K] Module.End K W) {u v : M} (huv : Q.IsOrtho u v) (w : W) :
    ρ (ι Q u) (ρ (ι Q v) w) + ρ (ι Q v) (ρ (ι Q u) w) = 0 := by
  have h := congrArg (fun T : Module.End K W ↦ T w)
    (ρ.map_cliffordAlgebraι_anticommute_of_isOrtho huv)
  simpa only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] using h

end Semiring

section Ring

variable {A W : Type*} [Ring A] [Algebra K A] [AddCommGroup W] [Module K W]

/-- A vector with {lean}`Q v = -1` maps to a square root of $`-1` under any algebra homomorphism out
of {lean}`CliffordAlgebra Q`. -/
theorem map_cliffordAlgebraι_mul_self_of_eq_neg_one (ρ : CliffordAlgebra Q →ₐ[K] A)
    {v : M} (hv : Q v = -1) :
    ρ (ι Q v) * ρ (ι Q v) = -1 := by
  simp [hv]

/-- In a {lean}`CliffordAlgebra Q`-module, applying a vector with {lean}`Q v = -1` twice negates
every element. -/
theorem map_cliffordAlgebraι_apply_self_of_eq_neg_one
    (ρ : CliffordAlgebra Q →ₐ[K] Module.End K W) {v : M} (hv : Q v = -1) (w : W) :
    ρ (ι Q v) (ρ (ι Q v) w) = -w := by
  simp [hv]

end Ring

end AlgHom

namespace CliffordAlgebra

variable {K M W : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommMonoid W]
  [Module K W]

/-- *A Clifford module from its Clifford multiplication.* A linear map
{lean}`f : M →ₗ[K] Module.End K W` satisfying the Clifford relation $`f(v)(f(v)(w)) = Q(v) \cdot w`
extends to a representation of {lean}`CliffordAlgebra Q` on {lean}`W`, sending $`\iota Q v` to
$`f(v)` ({forward}`CliffordAlgebra.liftEnd_ι`). This is {name}`CliffordAlgebra.lift` with values in
{lean}`Module.End K W`, with the relation checked pointwise. -/
def liftEnd (Q : QuadraticForm K M) (f : M →ₗ[K] Module.End K W)
    (hf : ∀ (v : M) (w : W), f v (f v w) = Q v • w) : CliffordAlgebra Q →ₐ[K] Module.End K W :=
  lift Q ⟨f, fun v ↦ LinearMap.ext fun w ↦ by
    rw [mul_apply_eq_comp, Module.algebraMap_end_apply, hf]⟩

/-- {lean}`CliffordAlgebra.liftEnd Q f hf` acts on a vector {lean}`ι Q v` as {lean}`f v`. -/
@[simp]
theorem liftEnd_ι (Q : QuadraticForm K M) (f : M →ₗ[K] Module.End K W)
    (hf : ∀ (v : M) (w : W), f v (f v w) = Q v • w) (v : M) :
    liftEnd Q f hf (ι Q v) = f v :=
  lift_ι_apply _ _ v

end CliffordAlgebra
