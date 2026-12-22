/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Staircase
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# The parity of the coweights of the general linear group

For the diagonal torus of $`\operatorname{GL}_{n+1}`, with the upper-triangular base
{forward_lean}`TauCeti.GeneralLinear.diagonalRootBase n`, the sum of the positive roots is
$`2\rho = (n, n - 2, \ldots, -n)`
({name}`TauCeti.GeneralLinear.twoWeylVector_diagonalRootBase_apply`). So a coweight
$`\mu = (\mu_0, \ldots, \mu_n)` pairs with it to

```
⟨2ρ, μ⟩ = ∑ₐ (n - 2a) μₐ,
```

the dimension of the affine Schubert cell of $`\mu` when $`\mu` is dominant, and its parity
{name}`RootPairing.coweightParity` is $`n` times the total degree $`\sum_a \mu_a` modulo $`2`. The
total degree indexes the connected components of the affine Grassmannian of
$`\operatorname{GL}_{n+1}`. For $`\operatorname{GL}_2` the parity is the degree itself: the
minuscule coweight $`(1, 0)`, whose Schubert variety is the projective line, is odd, and the
coweight $`(1, 1)`, which lies in its component together with $`(2, 0)`, is even.

## Main results

* {forward}`TauCeti.GeneralLinear.toLinearMap_twoWeylVector_diagonalRootBase_apply`:
  $`\langle 2\rho, \mu \rangle = \sum_a (n - 2a) \mu_a`.
* {forward}`TauCeti.GeneralLinear.coweightParity_diagonalRootBase`: the parity of $`\mu` is
  $`n \sum_a \mu_a` modulo $`2`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate I, for the positive roots in
  type $`A_n`.
-/

public section

open RootPairing

namespace TauCeti.GeneralLinear

universe u

/-- *The pairing of a coweight of $`\operatorname{GL}_{n+1}` with the sum of the positive roots*:
$`\langle 2\rho, \mu \rangle = \sum_a (n - 2a) \mu_a` for the upper-triangular base. -/
theorem toLinearMap_twoWeylVector_diagonalRootBase_apply (n : ℕ)
    (μ : ULift.{u} (Fin (n + 1)) → ℤ) :
    (diagonalRootDatum.{u} (n + 1)).toLinearMap
        (twoWeylVector (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase n)) μ =
      ∑ a, ((n : ℤ) - 2 * (a.down : ℕ)) * μ a := by
  rw [diagonalRootDatum_toLinearMap, SplitTorus.dotPairing_apply,
    Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]
  simp only [twoWeylVector_diagonalRootBase_apply]

/-- *The parity of a coweight of $`\operatorname{GL}_{n+1}` is {lean}`n` times its total degree*
modulo $`2`. In particular every coweight of $`\operatorname{GL}_1`, or more generally of
$`\operatorname{GL}_{n+1}` with {lean}`n` even, has parity $`0`, and for $`\operatorname{GL}_2` the
parity is the degree. -/
theorem coweightParity_diagonalRootBase (n : ℕ) (μ : ULift.{u} (Fin (n + 1)) → ℤ) :
    (diagonalRootDatum.{u} (n + 1)).coweightParity (diagonalRootBase n) μ =
      n * ∑ a, (μ a : ZMod 2) := by
  rw [coweightParity_apply, toLinearMap_twoWeylVector_diagonalRootBase_apply, Finset.mul_sum]
  push_cast
  simp only [CharTwo.two_eq_zero, zero_mul, sub_zero]

end TauCeti.GeneralLinear
