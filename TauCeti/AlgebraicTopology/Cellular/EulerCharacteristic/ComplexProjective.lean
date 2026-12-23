/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of complex projective space

Complex projective space $`\mathbb{C}P^n` has Euler characteristic $`n + 1`: its CW structure
({name}`TauCeti.ComplexProjectiveSpace.cwComplex`) has one cell in each even dimension
$`0, 2, \ldots, 2n` and none in odd dimensions, so every cell counts with sign $`+1`.

* {forward}`TauCeti.ComplexProjectiveSpace.cwEulerChar_cwComplex`: the alternating cell count of the
  CW structure on $`\mathbb{C}P^n`.
* {forward}`TauCeti.eulerChar_complexProjectiveSpace`: $`\chi(\mathbb{C}P^n) = n + 1`.
* {forward}`TauCeti.eulerChar_projectivization_complex`: $`\chi(\mathbb{P} \mathbb{C} V) = \dim V`,
  transported along the homeomorphism
  $`\mathbb{C}P^n \simeq_{t} \mathbb{P} \mathbb{C} (\operatorname{Fin}(n + 1) \to \mathbb{C})`
  ({name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`). In particular
  $`\chi(\mathbb{P} \mathbb{C} (\operatorname{Fin}(n + 1) \to \mathbb{C})) = n + 1`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, the Euler characteristic after Theorem 2.44, and Example 0.6.
-/

public section

open Set Topology.RelCWComplex

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-- The CW structure on $`\mathbb{C}P^n`, with one cell in each even dimension $`m \le 2n`, has
alternating cell count $`n + 1`. -/
theorem cwEulerChar_cwComplex :
    letI := cwComplex n
    cwEulerChar (univ : Set (ComplexProjectiveSpace n)) = n + 1 := by
  let := cwComplex n
  have := finite_cwComplex (n := n)
  have hEven (N : ℕ) :
      ∑ m ∈ Finset.range (2 * N + 1), (if Even m then (1 : ℤ) else 0) = N + 1 := by
    induction N with
    | zero => rw [Finset.sum_range_one]; simp
    | succ N ih =>
      have hN : 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 := by ring
      rw [hN, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [Nat.even_add_one, parity_simps]
  rw [cwEulerChar_eq_sum_range (C := (univ : Set (ComplexProjectiveSpace n))) (N := 2 * n + 1)
      fun m hm ↦
      (Nat.card_eq_zero.1 (by rw [nat_card_cell_cwComplex, ite_eq_right (by omega)])).resolve_right
        (not_infinite_iff_finite.2 (FiniteType.finite_cell m)), ← hEven n]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm : m ≤ 2 * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [nat_card_cell_cwComplex]
  by_cases he : Even m
  · simp [he, hm, he.neg_one_pow]
  · simp [he]

end ComplexProjectiveSpace

open ComplexProjectiveSpace in
/-- *The Euler characteristic of complex projective space.* $`\chi(\mathbb{C}P^n) = n + 1`. -/
theorem eulerChar_complexProjectiveSpace (n : ℕ) :
    eulerChar (ComplexProjectiveSpace n) = n + 1 := by
  let := cwComplex n
  have := finite_cwComplex (n := n)
  rw [eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv,
    cwEulerChar_cwComplex]

open scoped LinearAlgebra.Projectivization in
/-- *The Euler characteristic of complex projective space* on the projectivization carrier:
$`\chi(\mathbb{P} \mathbb{C} V) = \dim V` for a finite-dimensional Hausdorff complex topological
vector space {lean}`V`. For {forward_lean}`V = Fin (n + 1) → ℂ` this is $`n + 1`; for $`V = 0` the
projectivization is empty. -/
@[simp]
theorem eulerChar_projectivization_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [T2Space V] : eulerChar (ℙ ℂ V) = Module.finrank ℂ V := by
  cases h : Module.finrank ℂ V with
  | zero =>
    have := Module.finrank_zero_iff.1 h
    simp [eulerChar_of_discreteTopology]
  | succ n =>
    -- The factor `PUnit` lifts `CPⁿ` to the universe of `V`.
    rw [← ((Homeomorph.prodPUnit (ComplexProjectiveSpace n)).trans
      ((ComplexProjectiveSpace.homeomorphProjectivization n).trans
        (ContinuousLinearEquiv.ofFinrankEq (E := Fin (n + 1) → ℂ) (F := V)
          (by simp [h])).mapProjectivization)).eulerChar_eq,
      eulerChar_prod, eulerChar_complexProjectiveSpace, eulerChar_of_contractibleSpace,
      Nat.cast_succ, mul_one]

end TauCeti
