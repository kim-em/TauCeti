/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cocycle rule and the coboundaries against relations

A _relation_ on maps $`c : G \to V` is a finitely supported $`R : G \to A`, for an $`O`-algebra $`A`
acting on $`V`, and $`c` _obeys_ $`R` when $`\sum_g R(g) \cdot c(g) = 0`, that is when
{name}`Finsupp.linearCombination` $`A` $`c` sends $`R` to $`0`; a relation _holds on_ a set of maps
when each of them obeys it. This file records two facts about relations and the Selmer modules of
cocycles {name}`TauCeti.cocycleSelmerModule` of O, V, ρ, X, L.

* The instances $`\delta_{gh} - \delta_g - \rho(g) \delta_h` of the cocycle rule hold on every
  Selmer module of $`\rho`-cocycles.
* A relation $`f` that holds on a module of maps containing the coboundaries
  $`g \mapsto \rho(g) \cdot v - v` satisfies the operator identity $`\sum_g f(g) (\rho(g) - 1) = 0`
  on $`V`. For multiplicative $`\rho`, the coboundaries lie in the Selmer module without conditions
  ({name}`TauCeti.smul_sub_mem_cocycleSelmerModule`).

With
{name (scope := "TauCeti.LinearAlgebra.Dual.SaturatedSubmodule")}`Submodule.mem_sup_smul_top_iff_forall_linearCombination_mem`,
which cuts out a finitely generated saturated module of maps $`\Gamma \to X` modulo $`a` by the
relations that hold on it, the first fact says that the cocycle rule is among those relations when
the module consists of cocycles.

## Main results

* {forward}`TauCeti.linearCombination_single_mul_sub_eq_zero_of_apply_mul`: a map $`c` with
  $`c(g \cdot h) = c(g) + \rho(g) \cdot c(h)` obeys $`\delta_{gh} - \delta_g - \rho(g) \delta_h`.
* {forward}`TauCeti.linearCombination_single_mul_sub_eq_zero_of_mem_cocycleSelmerModule`: every
  member of $`\operatorname{cocycleSelmerModule}(O, V, \rho, X, L)` obeys
  $`\delta_{gh} - \delta_g - \rho(g) \delta_h`.
* {forward}`TauCeti.sum_mul_sub_one_smul_eq_zero_iff`: the coboundary
  $`g \mapsto \rho(g) \cdot v - v` obeys a relation $`f` if and only if
  $`(\sum_g f(g) (\rho(g) - 1)) \cdot v = 0`.

## References

* S. Bloch and K. Kato, _L-functions and Tamagawa numbers of motives_, The Grothendieck
  Festschrift, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990: the source of the finite
  local condition $`H^1_f`.
* The folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207: the formal
  proof whose route these results follow.
-/

public section

namespace TauCeti

variable {G O A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- *The cocycle rule is a relation.* If {lean}`c (g * h) = c g + ρ g • c h` for all {lean}`g` and
{lean}`h`, then {lean}`c` obeys the relation $`\delta_{gh} - \delta_g - \rho(g) \delta_h`. -/
theorem linearCombination_single_mul_sub_eq_zero_of_apply_mul [Mul G] {ρ : G → A} {c : G → V}
    (hstep : ∀ g h, c (g * h) = c g + ρ g • c h) (g h : G) :
    Finsupp.linearCombination A c
      (Finsupp.single (g * h) 1 - Finsupp.single g 1 - Finsupp.single h (ρ g)) = 0 := by
  simp [Finsupp.linearCombination_single, hstep]

/-- *The cocycle rule is a relation that holds on the Selmer module.* Every member {lean}`c` of
{lean}`cocycleSelmerModule O V ρ X L` obeys the relation
$`\delta_{gh} - \delta_g - \rho(g) \delta_h`, that is {lean}`c (g * h) - c g - ρ g • c h = 0`. -/
theorem linearCombination_single_mul_sub_eq_zero_of_mem_cocycleSelmerModule [Mul G]
    [TopologicalSpace G] [CommSemiring O] [Algebra O A] [Module O V] [IsScalarTower O A V]
    {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V}
    (hc : c ∈ cocycleSelmerModule O V ρ X L) (g h : G) :
    Finsupp.linearCombination A c
      (Finsupp.single (g * h) 1 - Finsupp.single g 1 - Finsupp.single h (ρ g)) = 0 :=
  linearCombination_single_mul_sub_eq_zero_of_apply_mul (apply_mul_of_mem_cocycleSelmerModule hc)
    g h

/-- *Relations obeyed by a coboundary.* For $`\rho : G \to A`, a relation {lean}`f : G →₀ A` and
$`v : V`, the coboundary $`g \mapsto \rho g \cdot v - v` obeys {lean}`f` if and only if the operator
$`\sum_g f(g) (\rho(g) - 1)` kills {lean}`v`. So a relation that holds on a module of maps
containing the coboundaries satisfies $`\sum_g f(g) (\rho(g) - 1) = 0` on {lean}`V`. -/
theorem sum_mul_sub_one_smul_eq_zero_iff (ρ : G → A) (f : G →₀ A) (v : V) :
    (f.sum fun g e ↦ e * (ρ g - 1)) • v = 0 ↔
      Finsupp.linearCombination A (fun g ↦ ρ g • v - v) f = 0 := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, mul_smul, sub_smul,
    smul_sub]

end TauCeti
