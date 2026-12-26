/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Matrix
public import TauCeti.RingTheory.Huber.OpenMapping
public import TauCeti.RingTheory.Huber.RingOfDefinition
import Mathlib.Topology.Baire.CompleteMetrizable
import scripts.DocRoles

set_option doc.verso true

/-!
# Dense submodules of a module-finite complete Tate-module

A dense submodule of a module-finite, complete, metrisable module over a complete Tate ring is
the whole module. This is Bosch–Güntzer–Remmert §3.7.2/1 in its intrinsic form, and it is the
step that makes finitely generated submodules closed on the route to Wedhorn 6.17/6.18.

The argument is the open mapping theorem followed by Nakayama. A finite spanning family presents
$`V` as an _open_ quotient of $`A^n` ({name}`TauCeti.Huber.IsTateRing.isOpenMap_linearCombination`),
so the image of a neighbourhood of zero consisting of topologically nilpotent scalars is a
neighbourhood of zero in $`V`. Density writes each generator as
$`g_v = m_v + \sum_j a_{vj} \cdot g_j` with $`m_v` in the submodule and every $`a_{vj}`
topologically nilpotent, and matrix Nakayama in the quotient
({name}`TauCeti.Huber.eq_zero_of_isTopologicallyNilpotent_entries_of_forall_eq_sum_smul`) forces
every generator into the submodule.

The neighbourhood of topologically nilpotent scalars is $`A^{\circ\circ}` itself, which is open
({name}`TauCeti.Huber.isOpen_setOf_isTopologicallyNilpotent`) and contains zero, so neither an ideal
of definition nor a pseudouniformiser has to be chosen.

## Main results

* {forward}`TauCeti.Huber.eq_top_of_dense_of_module_finite`: a dense submodule of a module-finite
  complete Tate-module is everything.

## References

* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §3.7.2/1.
* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Propositions 6.17–6.18.

Adapted from the AINTLIB development ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces) at commit
[37bbdaeb9ad9][AINTLIB-37bbdae], file [projects/AdicSpaces/Adic
spaces/WedhornBanachTheorem.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9/projects/AdicSpaces/Adic%20spaces/WedhornBanachTheorem.lean),
where the same statement is {lit}`eq_top_of_dense_of_finite`. The argument is AINTLIB's; three
things differ. The target is separated by {name}`T0Space` rather than {name}`T2Space`.
The neighbourhood of topologically nilpotent scalars is $`A^{\circ\circ}` itself
rather than $`\varpi \cdot A^0` for a chosen pseudouniformiser, so no unit has to be produced.
And the open presentation is the named
{name}`TauCeti.Huber.IsTateRing.isOpenMap_linearCombination` rather than a locally built linear map.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

open Filter Topology
open scoped Uniformity

public section

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T2Space A] [IsTopologicalRing A] [IsTateRing A]
  {V : Type*} [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [CompleteSpace V]
  [(𝓤 V).IsCountablyGenerated] [T0Space V] [Module A V] [ContinuousSMul A V]

/-- *A dense submodule of a module-finite complete Tate-module is everything*
(Bosch–Güntzer–Remmert §3.7.2/1).

{lean}`N` is a submodule of {lean}`V` whose closure is all of {lean}`V`; the conclusion is that
{lean}`N` was already all of {lean}`V`. The hypotheses are carried by the ambient instances:
{lean}`A` is a complete Hausdorff Tate ring, {lean}`V` is a complete $`T_0` topological
{lean}`A`-module with countably generated uniformity and continuous scalar action, and {lean}`V` is
_module-finite_ over {lean}`A`. Module-finiteness is what makes the statement true — a dense
submodule of an infinite-dimensional complete module need not be everything.

The proof is the open mapping theorem followed by matrix Nakayama; see the module docstring. -/
theorem eq_top_of_dense_of_module_finite [Module.Finite A V] (N : Submodule A V)
    (hN : Dense (N : Set V)) : N = ⊤ := by
  classical
  -- Derivable, so it is not asked of the caller (it is not found by instance search).
  let _ : (𝓤 A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  obtain ⟨n, g, hspan⟩ := Module.Finite.exists_fin (R := A) (M := V)
  set W : Set A := {a : A | IsTopologicallyNilpotent a}
  have hW_nhds : W ∈ nhds (0 : A) :=
    isOpen_setOf_isTopologicallyNilpotent.mem_nhds IsTopologicallyNilpotent.zero
  have hW_tn : ∀ a ∈ W, IsTopologicallyNilpotent a := fun _ ha ↦ ha
  have hopen : IsOpenMap (Fintype.linearCombination A g : (Fin n → A) → V) :=
    IsTateRing.isOpenMap_linearCombination g hspan
  have hWpi_nhds : Set.univ.pi (fun _ : Fin n ↦ W) ∈ nhds (0 : Fin n → A) :=
    set_pi_mem_nhds Set.finite_univ fun i _ ↦ by simpa using hW_nhds
  have hΩ_nhds :
      (Fintype.linearCombination A g) '' Set.univ.pi (fun _ : Fin n ↦ W) ∈ nhds (0 : V) := by
    have := hopen.image_mem_nhds (x := (0 : Fin n → A)) hWpi_nhds
    rwa [map_zero] at this
  -- Density writes each generator as an `N`-element plus a topologically nilpotent combination.
  have hextract : ∀ v : Fin n, ∃ a : Fin n → A, (∀ j, a j ∈ W) ∧
      ∃ m ∈ N, g v = m + ∑ j, a j • g j := by
    intro v
    have hnb : (fun z : V ↦ g v - z) ⁻¹'
        ((Fintype.linearCombination A g) '' Set.univ.pi (fun _ : Fin n ↦ W)) ∈ nhds (g v) := by
      refine (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds ?_
      simpa using hΩ_nhds
    obtain ⟨w, hwU, hwN⟩ := mem_closure_iff_nhds.mp (hN (g v)) _ hnb
    obtain ⟨a, haW, ha_eq⟩ := hwU
    refine ⟨a, fun j ↦ Set.mem_univ_pi.mp haW j, w, hwN, ?_⟩
    have hpa : (∑ j, a j • g j) = g v - w := by
      rw [← Fintype.linearCombination_apply]; exact ha_eq
    rw [hpa]; abel
  choose a haW m hmN hrel using hextract
  -- Matrix Nakayama in `V ⧸ N`.
  have hy : ∀ v, N.mkQ (g v) = ∑ j, Matrix.of a v j • N.mkQ (g j) := by
    intro v
    have hq0 : N.mkQ (m v) = 0 := (Submodule.Quotient.mk_eq_zero N).2 (hmN v)
    simp only [Matrix.of_apply]
    rw [hrel v, map_add, hq0, map_sum, zero_add]
    simp only [map_smul]
  have hzero := eq_zero_of_isTopologicallyNilpotent_entries_of_forall_eq_sum_smul
    (B := Matrix.of a)
    (fun i j ↦ hW_tn _ (haW i j)) hy
  refine eq_top_iff.2 ?_
  rw [← hspan]
  exact Submodule.span_le.2 (Set.range_subset_iff.2 fun v ↦
    (Submodule.Quotient.mk_eq_zero N).1 (by simpa using congrFun hzero v))

end TauCeti.Huber
