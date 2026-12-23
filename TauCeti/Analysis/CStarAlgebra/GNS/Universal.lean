/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.Representation.HilbertSum
public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.GNS.Nondegenerate
import TauCeti.Analysis.CStarAlgebra.State.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal GNS representation of a C⋆-algebra

For a possibly nonunital, possibly nonseparable C⋆-algebra $`A` carrying its C⋆-order,
{forward}`TauCeti.gnsUniversalRepresentation` applied to $`A` is the concrete *universal GNS
representation*: the Hilbert direct sum ({name}`NonUnitalStarAlgHom.hilbertSum`) of the GNS
representations {name}`PositiveLinearMap.gnsNonUnitalStarAlgHom` over all states
$`\varphi : \operatorname{stateSpace}(A)`.

Combining {name}`PositiveLinearMap.isNondegenerate_gnsNonUnitalStarAlgHom` with state separation
({name}`TauCeti.eq_zero_of_forall_mem_stateSpace_apply_star_mul_self_eq_zero`), this representation
is nondegenerate
({forward (full := TauCeti.isNondegenerate_gnsUniversalRepresentation)}`isNondegenerate_gnsUniversalRepresentation`),
injective
({forward (full := TauCeti.gnsUniversalRepresentation_injective)}`gnsUniversalRepresentation_injective`),
and hence isometric
({forward (full := TauCeti.isometry_gnsUniversalRepresentation)}`isometry_gnsUniversalRepresentation`).
When $`A` is trivial, its state space is empty and the Hilbert direct sum is the zero Hilbert space,
on which the zero representation is injective and nondegenerate.

For the order-free existential Gelfand–Naimark theorems, see
{name (scope := "TauCeti.Analysis.CStarAlgebra.Representation.GNS")}`TauCeti.CStarAlgebra.exists_faithful_nondegenerate_representation`
and
{name (scope := "TauCeti.Analysis.CStarAlgebra.Representation.GNS")}`TauCeti.CStarAlgebra.exists_faithful_representation`
in {module -checked}`TauCeti.Analysis.CStarAlgebra.Representation.GNS`.

## Main declarations

* {forward}`TauCeti.gnsUniversalRepresentation`: the Hilbert direct sum of the GNS representations
  over $`\operatorname{stateSpace}(A)`, with coordinate, {name}`lp.evalCLM`, and {name}`lp.single`
  lemmas.
* {forward}`TauCeti.isNondegenerate_gnsUniversalRepresentation`:
  {forward}`TauCeti.gnsUniversalRepresentation` applied to $`A` is nondegenerate.
* {forward}`TauCeti.gnsUniversalRepresentation_injective`:
  {forward}`TauCeti.gnsUniversalRepresentation` applied to $`A` is faithful.
* {forward}`TauCeti.isometry_gnsUniversalRepresentation` and
  {forward}`TauCeti.norm_gnsUniversalRepresentation_apply`:
  {forward}`TauCeti.gnsUniversalRepresentation` applied to $`A` is isometric.

## References

* I. M. Gelfand and M. A. Naimark, *On the imbedding of normed rings into the ring of operators in
  Hilbert space*, Mat. Sbornik 12 (1943), 197–213.
* B. Blackadar, _Operator Algebras_, Springer, 2006, II.6.2.5.
* G. J. Murphy, _C⋆-Algebras and Operator Theory_, Academic Press, 1990, Section 3.4
  (Theorem 3.4.1).
* G. K. Pedersen, _C⋆-Algebras and their Automorphism Groups_, Section 3.7.
* J. Peterson, _Notes on von Neumann algebras_ (2013), Theorem 4.1.6, pp. 57–58.
-/

public section

noncomputable section

universe u

open WeakDual
open scoped ComplexOrder

namespace TauCeti

section UniversalRepresentation

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The *universal GNS representation* of a C⋆-algebra {lean}`A`: the Hilbert direct sum over all
states $`\varphi : \operatorname{stateSpace}(A)` of their GNS representations
{lean}`fun φ : stateSpace A => (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom` on
{lean}`fun φ : stateSpace A => (StateSpace.toPositiveLinearMap φ).GNS`. -/
def gnsUniversalRepresentation :
    A →⋆ₙₐ[ℂ]
      (lp (fun φ : stateSpace A => (StateSpace.toPositiveLinearMap φ).GNS) 2 →L[ℂ]
        lp (fun φ : stateSpace A => (StateSpace.toPositiveLinearMap φ).GNS) 2) :=
  NonUnitalStarAlgHom.hilbertSum fun φ : stateSpace A =>
    (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom

/-- Unfolding lemma: {lean}`gnsUniversalRepresentation A` is the
{name (full := NonUnitalStarAlgHom.hilbertSum)}`hilbertSum` of the GNS representations of all states
of {lean}`A`. -/
theorem gnsUniversalRepresentation_def :
    gnsUniversalRepresentation A =
      NonUnitalStarAlgHom.hilbertSum fun φ : stateSpace A =>
        (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom :=
  (rfl)

/-- The universal GNS representation acts in each state coordinate {lean}`φ` by the GNS
representation of {lean}`φ`. -/
@[simp]
theorem gnsUniversalRepresentation_apply_apply (a : A)
    (x : lp (fun φ : stateSpace A => (StateSpace.toPositiveLinearMap φ).GNS) 2)
    (φ : stateSpace A) :
    gnsUniversalRepresentation A a x φ =
      (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom a (x φ) := by
  simp [gnsUniversalRepresentation_def]

/-- Coordinate evaluation in state {lean}`φ` intertwines {lean}`gnsUniversalRepresentation A a` with
the GNS representation of {lean}`φ`. -/
@[simp]
theorem evalCLM_comp_gnsUniversalRepresentation_apply (a : A) (φ : stateSpace A) :
    lp.evalCLM ℂ (fun ψ : stateSpace A => (StateSpace.toPositiveLinearMap ψ).GNS) 2 φ ∘L
        gnsUniversalRepresentation A a =
      (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom a ∘L
        lp.evalCLM ℂ (fun ψ : stateSpace A => (StateSpace.toPositiveLinearMap ψ).GNS) 2 φ := by
  simp [gnsUniversalRepresentation_def]

/-- On a single-state coordinate vector
{lean}`(lp.single 2 φ v : lp (fun φ : stateSpace A => (StateSpace.toPositiveLinearMap φ).GNS) 2)`,
the universal GNS representation acts in coordinate {lean}`φ` by the GNS representation of
{lean}`φ`. -/
@[simp]
theorem gnsUniversalRepresentation_apply_single [DecidableEq (stateSpace A)] (a : A)
    (φ : stateSpace A) (v : (StateSpace.toPositiveLinearMap φ).GNS) :
    gnsUniversalRepresentation A a (lp.single 2 φ v) =
      lp.single 2 φ ((StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom a v) := by
  simp [gnsUniversalRepresentation_def]

/-- The universal GNS representation is nondegenerate, even when {lean}`A` has no unit or is zero.
-/
@[simp]
theorem isNondegenerate_gnsUniversalRepresentation :
    (gnsUniversalRepresentation A).IsNondegenerate := by
  rw [gnsUniversalRepresentation_def, NonUnitalStarAlgHom.isNondegenerate_hilbertSum_iff]
  exact fun φ => (StateSpace.toPositiveLinearMap φ).isNondegenerate_gnsNonUnitalStarAlgHom

/-- *Faithfulness of the universal GNS representation.* The direct sum of the GNS
representations of all states of {lean}`A` is injective. -/
theorem gnsUniversalRepresentation_injective :
    Function.Injective (gnsUniversalRepresentation A) := by
  rw [gnsUniversalRepresentation_def, NonUnitalStarAlgHom.injective_hilbertSum_iff]
  intro a ha
  refine eq_zero_of_forall_mem_stateSpace_apply_star_mul_self_eq_zero fun φ hφ => ?_
  let s : stateSpace A := ⟨φ, hφ⟩
  simpa only [StateSpace.toPositiveLinearMap_apply] using
    (StateSpace.toPositiveLinearMap s).map_star_mul_self_eq_zero_of_gnsNonUnitalStarAlgHom_eq_zero
      (ha s)

/-- Two elements have the same image under {lean}`gnsUniversalRepresentation A` if and only if they
are equal. -/
@[simp]
theorem gnsUniversalRepresentation_inj {a b : A} :
    gnsUniversalRepresentation A a = gnsUniversalRepresentation A b ↔ a = b :=
  (gnsUniversalRepresentation_injective A).eq_iff

/-- {lean}`gnsUniversalRepresentation A a = 0` if and only if $`a = 0`. -/
theorem gnsUniversalRepresentation_apply_eq_zero_iff (a : A) :
    gnsUniversalRepresentation A a = 0 ↔ a = 0 :=
  map_eq_zero_iff _ (gnsUniversalRepresentation_injective A)

/-- The universal GNS representation is an isometry. -/
theorem isometry_gnsUniversalRepresentation : Isometry (gnsUniversalRepresentation A) :=
  NonUnitalStarAlgHom.isometry _ (gnsUniversalRepresentation_injective A)

/-- The universal GNS representation preserves norms. -/
@[simp]
theorem norm_gnsUniversalRepresentation_apply (a : A) :
    ‖gnsUniversalRepresentation A a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (gnsUniversalRepresentation_injective A) a

end UniversalRepresentation

end TauCeti
