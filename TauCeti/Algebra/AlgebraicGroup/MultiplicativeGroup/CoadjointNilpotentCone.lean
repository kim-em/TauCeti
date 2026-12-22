/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.NilpotentCone
import TauCeti.Algebra.DualNumber.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint nilpotent cone of the multiplicative group

The multiplicative group $`\mathbb{G}_m = \operatorname{Spec} k[T, T^{-1}]` over a field $`k` is
commutative, so its coadjoint action is trivial and its coadjoint nilpotent cone is the origin of
the line $`\mathfrak{g}^*`: the ideal of the cone is the augmentation ideal. The cone is not cut out
by vanishing at geometric points alone. Over the dual numbers $`k[\varepsilon]`, the point
$`\varepsilon` of $`\mathfrak{g}^*`, the linear function on the Lie algebra $`\mathfrak{g} \cong k`
given by $`x \mapsto x \varepsilon`, becomes zero at every geometric point, but the invariant linear
coordinate takes the value $`\varepsilon \ne 0` on it, so it does not lie on the cone.

## Main results

* {forward}`TauCeti.MultiplicativeGroup.coadjointNilpotentConeIdeal_eq_ker_algebraMapInv`: the ideal
  of the coadjoint nilpotent cone of $`\mathbb{G}_m` is the augmentation ideal.
* {forward}`TauCeti.MultiplicativeGroup.not_coadjointNilpotentConeIdeal_le_ker_lift_smulRight_eps`:
  the point $`\varepsilon` over the dual numbers is not on the cone.
-/

public section

open scoped LaurentPolynomial DualNumber

namespace TauCeti.MultiplicativeGroup

universe u

variable (k : Type u) [Field k]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k k[T;T⁻¹])

/-- *The coadjoint nilpotent cone of $`\mathbb{G}_m` is the origin.* Its ideal is the augmentation
ideal of the polynomial functions on $`\mathfrak{g}^*`. -/
theorem coadjointNilpotentConeIdeal_eq_ker_algebraMapInv :
    coadjointNilpotentConeIdeal k k[T;T⁻¹] =
      RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra k 𝔤 →ₐ[k] k) : _ →+* k) :=
  coadjointNilpotentConeIdeal_eq_ker_algebraMapInv_of_isCocomm (CommHopfAlgCat.of k k[T;T⁻¹])

/-- *The point $`\varepsilon` of $`\mathfrak{g}^*` over the dual numbers is not on the coadjoint
nilpotent cone.* The covector $`x \mapsto x(T) \varepsilon` on the Lie algebra of $`\mathbb{G}_m`,
with values in $`k[\varepsilon]`, vanishes modulo $`\varepsilon`, but the invariant linear
coordinate, which lies in the ideal of the cone, takes the value $`\varepsilon \ne 0` there. -/
theorem not_coadjointNilpotentConeIdeal_le_ker_lift_smulRight_eps :
    ¬ coadjointNilpotentConeIdeal k k[T;T⁻¹] ≤ RingHom.ker (SymmetricAlgebra.lift
      (((tangentLinearEquiv (R := k) (B := k)).toLinearMap ∘ₗ
        (Derivation.cotangentLinearEquiv (R := k) (A := k[T;T⁻¹]) (B := k)).toLinearMap).smulRight
          (ε : k[ε])) : _ →+* k[ε]) := by
  refine (coadjointNilpotentConeIdeal_le_ker_lift_iff_of_isCocomm
    (CommHopfAlgCat.of k k[T;T⁻¹])).not.mpr fun h ↦ DualNumber.eps_ne_zero (R := k) ?_
  -- Evaluate at the tangent vector with coordinate one.
  have h1 := LinearMap.congr_fun h ((Derivation.cotangentLinearEquiv (R := k) (A := k[T;T⁻¹])
    (B := k)).symm ((tangentLinearEquiv (R := k) (B := k)).symm 1))
  simpa using h1

end TauCeti.MultiplicativeGroup
