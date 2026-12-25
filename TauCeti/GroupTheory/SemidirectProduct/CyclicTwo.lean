/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.Data.ZMod.Two
import scripts.DocRoles

set_option doc.verso true

/-!
# Semidirect products by the cyclic group of order two

Write {forward_lean}`C₂ = Multiplicative (ZMod 2)` and $`\sigma = \operatorname{ofAdd}(1)` for its
generator. An action $`\varphi`, a monoid homomorphism from $`C_2` to $`\operatorname{MulAut}(N)`,
is determined by the involution $`\theta = \varphi \sigma`, and in $`N \rtimes[\varphi] C_2` an
element $`(n, \sigma)` squares to $`(n \theta(n), 1)`, so it is an involution exactly when
$`\theta n = n^{-1}` ({forward}`SemidirectProduct.sq_eq_one_iff_of_right_ne_one`).

For a commutative group $`G`, inversion is such an involution, and
{forward}`TauCeti.inversionAction` $`G` is the action of $`C_2` on $`G` whose generator acts by
inversion. Its semidirect product $`G \rtimes[\operatorname{inversionAction}(G)] C_2` is the
generalized dihedral group of $`G`.

## Main results

* {forward}`SemidirectProduct.sq_eq_one_iff_of_right_ne_one`: $`(n, \sigma)` is an involution of
  $`N \rtimes[\varphi] C_2` exactly when $`\varphi \sigma n = n^{-1}`.
* {forward}`TauCeti.inversionAction`: the action of $`C_2` on a commutative group by inversion.
-/

public section

open SemidirectProduct

namespace SemidirectProduct

variable {N : Type*} [Group N] {φ : Multiplicative (ZMod 2) →* MulAut N}

/-- An element of $`N \rtimes[\varphi] C_2` over the generator of $`C_2` squares to the identity
exactly when the generator sends its normal coordinate to its inverse. -/
theorem sq_eq_one_iff_of_right_ne_one {x : N ⋊[φ] Multiplicative (ZMod 2)} (hx : x.right ≠ 1) :
    x ^ 2 = 1 ↔ φ (.ofAdd 1) x.left = x.left⁻¹ := by
  have hx : x.right = .ofAdd 1 := x.right.eq_one_or_eq_ofAdd_one.resolve_left hx
  rw [sq, SemidirectProduct.ext_iff, mul_left, mul_right, hx, one_left, one_right,
    TauCeti.ofAdd_one_mul_ofAdd_one, and_iff_left rfl, mul_eq_one_iff_inv_eq, eq_comm]

end SemidirectProduct

namespace TauCeti

variable (G : Type*) [CommGroup G]

/-- The action of $`C_2` on a commutative group {lean}`G` whose generator acts by inversion. -/
noncomputable def inversionAction : Multiplicative (ZMod 2) →* MulAut G :=
  (zmodMonoidHomEquiv 2 _).symm ⟨MulEquiv.inv G, MulEquiv.ext fun _ ↦ by simp [sq]⟩

/-- The generator of $`C_2` acts by inversion. -/
@[simp]
theorem inversionAction_ofAdd_one : inversionAction G (.ofAdd 1) = MulEquiv.inv G :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

end TauCeti
