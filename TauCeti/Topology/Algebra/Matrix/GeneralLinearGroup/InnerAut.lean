/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of conjugation by invertible matrices

Over a topological commutative semiring $`R`, the inner automorphism $`X \mapsto g X g^{-1}` of the
matrix algebra ({name}`Matrix.GeneralLinearGroup.innerAut`) depends continuously on
$`g \in \operatorname{GL} n R`, as a map to the space of maps of the matrix algebra with the
topology of pointwise convergence: each value $`g X g^{-1}` is a product of continuous functions of
$`g` and $`g^{-1}`, and the topology of $`\operatorname{GL}(n, R)` is that of the pair
$`(g, g^{-1})`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.continuous_innerAut`: conjugation by invertible matrices is
  continuous.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- Conjugation by invertible matrices over a topological commutative semiring is continuous, as a
map to the space of maps of the matrix algebra with the topology of pointwise convergence. -/
theorem continuous_innerAut {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] :
    Continuous fun g : GL n R => ⇑(innerAut g) := by
  refine continuous_pi fun X => ?_
  simp only [innerAut_apply]
  exact (Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_coe_inv

end Matrix.GeneralLinearGroup
