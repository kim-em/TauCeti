/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.Topology.CWComplex.Classical.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of a torus

The circle is the sphere $`S^1`, so $`\chi(S^1) = 1 + (-1)^1 = 0`
({name}`TauCeti.eulerChar_sphere`). The Euler characteristic is multiplicative on finite products
({name}`TauCeti.eulerChar_pi`), so every torus $`T^n = S^1 \times \cdots \times S^1` with $`n > 0`
factors has Euler characteristic zero. The torus is modelled as
$`\prod_i \operatorname{AddCircle}(p(i))` over a nonempty finite index type, with nonzero periods.

## Main results

* {forward}`TauCeti.eulerChar_circle`, {forward}`TauCeti.eulerChar_addCircle`: $`\chi(S^1) = 0`.
* {forward}`TauCeti.eulerChar_torus`: $`\chi(T^n) = 0` for $`n > 0`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the Euler characteristic after Theorem 2.44.
-/

public section

namespace TauCeti

/-- The unit circle has Euler characteristic zero. -/
@[simp]
theorem eulerChar_circle : eulerChar Circle = 0 := by
  rw [Circle.homeomorphSphere.eulerChar_eq, eulerChar_sphere (n := 1) Complex.finrank_real_complex]
  norm_num

/-- An additive circle of nonzero period has Euler characteristic zero. -/
@[simp]
theorem eulerChar_addCircle (p : ℝ) [NeZero p] : eulerChar (AddCircle p) = 0 := by
  rw [(AddCircle.homeomorphCircle (NeZero.ne p)).eulerChar_eq, eulerChar_circle]

/-- *The Euler characteristic of a torus.*  A product {lean}`∀ i, AddCircle (p i)` of finitely many
circles of nonzero periods, with at least one factor, has Euler characteristic zero. -/
@[simp]
theorem eulerChar_torus {ι : Type*} [Finite ι] [Nonempty ι] (p : ι → ℝ) [∀ i, NeZero (p i)] :
    eulerChar (∀ i, AddCircle (p i)) = 0 := by
  have := Fintype.ofFinite ι
  rw [eulerChar_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary ι)) (eulerChar_addCircle _)

end TauCeti
