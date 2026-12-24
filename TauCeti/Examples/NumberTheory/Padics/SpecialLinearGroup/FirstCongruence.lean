/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Padics.SpecialLinearGroup.FirstCongruence
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic

set_option doc.verso true

/-!
# Regression examples: the first congruence subgroup of $`\operatorname{SL}_2(\mathbb{Z}_p)`

These examples check from a downstream module that

* the index of $`G_1` in $`\operatorname{SL}_2(\mathbb{Z}_p)` is
  $`|\operatorname{SL}_2(\mathbb{F}_3)| = 24` for $`p = 3` and
  $`|\operatorname{SL}_2(\mathbb{F}_5)| = 120` for $`p = 5`, and that of $`G_1^2` in
  $`\operatorname{SL}_2(\mathbb{Z}_3)^2` is $`24^2 = 576`;
* $`G_1` and $`G_1^m` are found to be compact topological groups by instance search, so their
  Iwasawa algebras $`\mathbb{Z}_p[[G_1]]` and $`\mathbb{Z}_p[[G_1^m]]` are available;
* the identity lies in $`G_1`, and $`-1` does for $`p = 2` but not for $`p = 3`.
-/

open TauCeti

example : (firstCongruenceSubgroup (Fin 2) 3).index = 24 :=
  index_firstCongruenceSubgroup_fin_two 3

-- `5` is prime (`Nat.prime_five`), but `Fact (Nat.Prime 5)` is not a global instance.
example [Fact (Nat.Prime 5)] : (firstCongruenceSubgroup (Fin 2) 5).index = 120 :=
  index_firstCongruenceSubgroup_fin_two 5

example : (firstCongruenceProduct (Fin 2) 3 (Fin 2)).index = 576 :=
  index_firstCongruenceProduct_fin_two 3 (Fin 2)

section Compact

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

example : CompactSpace (firstCongruenceSubgroup (Fin 2) p) := inferInstance

example : IsTopologicalGroup (firstCongruenceSubgroup (Fin 2) p) := inferInstance

example : CompactSpace (firstCongruenceProduct (Fin 2) p (Fin m)) := inferInstance

example : IsTopologicalGroup (firstCongruenceProduct (Fin 2) p (Fin m)) := inferInstance

noncomputable example :
    Ring (completedGroupAlgebra ℤ_[p] (firstCongruenceProduct (Fin 2) p (Fin m))) :=
  inferInstance

example : (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]) ∈ firstCongruenceSubgroup (Fin 2) p :=
  one_mem _

end Compact

example : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ_[2]) ∈ firstCongruenceSubgroup (Fin 2) 2 :=
  neg_one_mem_firstCongruenceSubgroup_iff.mpr rfl

example : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ_[3]) ∉ firstCongruenceSubgroup (Fin 2) 3 :=
  fun h ↦ by simpa using neg_one_mem_firstCongruenceSubgroup_iff.mp h
