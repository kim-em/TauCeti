/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Algebra.Group.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite embedding problems

A *finite embedding problem* for a topological group $`G` is a continuous surjection
$`\pi : G \twoheadrightarrow Q` onto a finite group together with a surjection
$`\alpha : E \twoheadrightarrow Q` of finite groups. A *solution* is a continuous homomorphism
$`\beta : G \to E` with $`\alpha \circ \beta = \pi`. For homomorphisms into finite discrete groups,
continuity is recorded as openness of the kernel. This equivalence uses the topological group
structure on $`G`.

A solution need not be surjective. For example, if $`G` is cyclic of order $`p`, $`Q = 1`, and
$`E = G \times G`, no homomorphism $`G \to E` is surjective.

A surjection $`\varphi : E \twoheadrightarrow F` of finite groups and a homomorphism
$`\beta : G \to F` with open kernel cut out an embedding problem,
{forward}`TauCeti.FiniteEmbeddingProblem.ofSurjective`: the quotient is the range of $`\beta` and
the group to map into is its preimage under $`\varphi`. Its solutions are exactly the lifts of
$`\beta` through $`\varphi` with open kernel, and its kernel is the kernel of $`\varphi`. This is
the problem that appears when a solution modulo a normal subgroup is lifted one step further, and at
each finite level of a lifting problem against a surjection of profinite groups.

## Main definitions

* {forward}`TauCeti.FiniteEmbeddingProblem`: a finite embedding problem for $`G`.
* {forward}`TauCeti.FiniteEmbeddingProblem.IsSolution`: a solution of a finite embedding problem.
* {forward}`TauCeti.FiniteEmbeddingProblem.ofSurjective`: the embedding problem cut out by a
  surjection $`\varphi : E \twoheadrightarrow F` of finite groups and a homomorphism
  $`\beta : G \to F` with open kernel.

## Main results

* {forward}`TauCeti.FiniteEmbeddingProblem.ker_ofSurjective_α`: the kernel of the problem cut out by
  $`\varphi` and $`\beta` is the kernel of $`\varphi`.
* {forward}`TauCeti.FiniteEmbeddingProblem.isSolution_ofSurjective_iff`: its solutions are the lifts
  of $`\beta` through $`\varphi` with open kernel.

## References

* J.-P. Serre, _Galois Cohomology_, Chapter I, §3.4 and §4.2.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, Chapter III, §5.
-/

public section

namespace TauCeti

universe u v w

/-- A *finite embedding problem* for a topological group {lean}`G`: a continuous surjection
$`\pi : G \twoheadrightarrow Q` onto a finite group, together with a surjection
$`\alpha : E \twoheadrightarrow Q` of finite groups. Continuity of
{forward (full := TauCeti.FiniteEmbeddingProblem.π)}`π` is recorded as openness of its kernel, which
is what continuity into a finite discrete group amounts to. -/
structure FiniteEmbeddingProblem (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  /-- The finite quotient of {lean}`G` the problem sits over. -/
  Q : Type v
  [groupQ : Group Q]
  [finiteQ : Finite Q]
  /-- The finite group into which a solution maps. -/
  E : Type w
  [groupE : Group E]
  [finiteE : Finite E]
  /-- The continuous surjection $`G \twoheadrightarrow Q`. -/
  π : G →* Q
  /-- Continuity of {name (full := TauCeti.FiniteEmbeddingProblem.π)}`π`, as openness of its kernel.
-/
  isOpen_ker_π : IsOpen (π.ker : Set G)
  /-- Surjectivity of {name (full := TauCeti.FiniteEmbeddingProblem.π)}`π`. -/
  π_surjective : Function.Surjective π
  /-- The surjection of finite groups $`E \twoheadrightarrow Q`. -/
  α : E →* Q
  /-- Surjectivity of {name (full := TauCeti.FiniteEmbeddingProblem.α)}`α`. -/
  α_surjective : Function.Surjective α

attribute [instance] FiniteEmbeddingProblem.groupQ FiniteEmbeddingProblem.finiteQ
  FiniteEmbeddingProblem.groupE FiniteEmbeddingProblem.finiteE

namespace FiniteEmbeddingProblem

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : FiniteEmbeddingProblem G)

/-- A *solution* of a finite embedding problem {lean}`P`: a homomorphism $`\beta : G \to E` with
open kernel (that is, continuous for the discrete topology on {name}`E`) such that
$`\alpha \circ \beta = \pi`. A solution need not be surjective. -/
def IsSolution (β : G →* P.E) : Prop :=
  IsOpen (β.ker : Set G) ∧ ∀ g : G, P.α (β g) = P.π g

variable {P}

/-- A homomorphism solves {lean}`P` exactly when its kernel is open and $`\alpha \circ \beta = \pi`.
-/
@[simp] theorem isSolution_iff {β : G →* P.E} :
    P.IsSolution β ↔ IsOpen (β.ker : Set G) ∧ P.α.comp β = P.π :=
  and_congr_right' <| by simp [MonoidHom.ext_iff]

/-- A solution of a finite embedding problem has open kernel. -/
theorem IsSolution.isOpen_ker {β : G →* P.E} (hβ : P.IsSolution β) : IsOpen (β.ker : Set G) :=
  hβ.1

/-- A solution of a finite embedding problem lifts {name}`π` through {name}`α`. -/
theorem IsSolution.comp_eq {β : G →* P.E} (hβ : P.IsSolution β) : P.α.comp β = P.π :=
  (isSolution_iff.mp hβ).2

/-! ### The embedding problem cut out by a surjection and a homomorphism with open kernel -/

section OfSurjective

variable {E : Type w} {F : Type v} [Group E] [Finite E] [Group F]

/-- The finite embedding problem cut out by a surjection $`\varphi : E \twoheadrightarrow F` of
finite groups and a homomorphism $`\beta : G \to F` with open kernel: the quotient is the range
$`\beta(G)`, the group to map into is its preimage $`\varphi^{-1}(\beta(G))`, and the two
surjections are the restrictions of {lean}`β` and of {lean}`φ`. Its kernel is the kernel of
{lean}`φ` ({forward}`TauCeti.FiniteEmbeddingProblem.ker_ofSurjective_α`), and its solutions are the
lifts of {lean}`β` through {lean}`φ` with open kernel
({forward}`TauCeti.FiniteEmbeddingProblem.isSolution_ofSurjective_iff`). -/
abbrev ofSurjective (φ : E →* F) (hφ : Function.Surjective φ) (β : G →* F)
    (hβ : IsOpen (β.ker : Set G)) : FiniteEmbeddingProblem G where
  Q := β.range
  finiteQ := have := Finite.of_surjective φ hφ; inferInstance
  E := β.range.comap φ
  π := β.rangeRestrict
  isOpen_ker_π := by rwa [MonoidHom.ker_rangeRestrict]
  π_surjective := β.rangeRestrict_surjective
  α := φ.subgroupComap β.range
  α_surjective := φ.subgroupComap_surjective _ hφ

variable {φ : E →* F} {hφ : Function.Surjective φ} {β : G →* F} {hβ : IsOpen (β.ker : Set G)}

@[simp]
theorem coe_ofSurjective_α_apply (x : β.range.comap φ) :
    ((ofSurjective φ hφ β hβ).α x : F) = φ x :=
  rfl

@[simp]
theorem coe_ofSurjective_π_apply (g : G) : ((ofSurjective φ hφ β hβ).π g : F) = β g :=
  β.coe_rangeRestrict g

/-- The kernel of the embedding problem cut out by {lean}`φ` and {lean}`β` is the kernel of
{lean}`φ`. -/
@[simp]
theorem ker_ofSurjective_α :
    (ofSurjective φ hφ β hβ).α.ker = φ.ker.subgroupOf (β.range.comap φ) := by
  ext
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, ← OneMemClass.coe_eq_one,
    coe_ofSurjective_α_apply]

/-- The solutions of the embedding problem cut out by {lean}`φ` and {lean}`β` are exactly the lifts
of {lean}`β` through {lean}`φ` with open kernel. -/
-- Not `@[simp]`: the `simp` lemma `isSolution_iff` already rewrites the left-hand side, so the
-- `simpNF` linter rejects the attribute.
theorem isSolution_ofSurjective_iff {β' : G →* β.range.comap φ} :
    (ofSurjective φ hφ β hβ).IsSolution β' ↔
      IsOpen (β'.ker : Set G) ∧ φ.comp ((β.range.comap φ).subtype.comp β') = β := by
  refine and_congr_right' ?_
  rw [MonoidHom.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [Subtype.ext_iff, coe_ofSurjective_α_apply, coe_ofSurjective_π_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply, Subgroup.coe_subtype]

/-- A solution of the embedding problem cut out by {lean}`φ` and {lean}`β`, composed with the
inclusion of $`\varphi^{-1}(\beta(G))` into {name}`E`, has open kernel. -/
theorem IsSolution.isOpen_ker_subtype_comp {β' : G →* β.range.comap φ}
    (h : (ofSurjective φ hφ β hβ).IsSolution β') :
    IsOpen (((β.range.comap φ).subtype.comp β').ker : Set G) := by
  rw [MonoidHom.ker_comp_of_injective _ _ (β.range.comap φ).subtype_injective]
  exact h.isOpen_ker

/-- A solution of the embedding problem cut out by {lean}`φ` and {lean}`β`, composed with the
inclusion of $`\varphi^{-1}(\beta(G))` into {name}`E`, lifts {lean}`β` through {lean}`φ`. -/
theorem IsSolution.comp_subtype_comp {β' : G →* β.range.comap φ}
    (h : (ofSurjective φ hφ β hβ).IsSolution β') :
    φ.comp ((β.range.comap φ).subtype.comp β') = β :=
  (isSolution_ofSurjective_iff.mp h).2

end OfSurjective

end FiniteEmbeddingProblem

end TauCeti
