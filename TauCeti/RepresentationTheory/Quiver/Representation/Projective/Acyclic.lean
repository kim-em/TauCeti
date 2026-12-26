/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.EulerForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The projectives at a vertex of an acyclic quiver

Over an acyclic quiver the only path $`i \to i` is the trivial one, so the path counts that
{name}`TauCeti.finrank_hom_indecProjRep_indecProjRep` and
{name}`TauCeti.titsForm_dimVector_indecProjRep` compute collapse to $`1` on the endomorphisms of
$`P_i` and on the Tits norm of its dimension vector: the projective $`P_i` is a brick, and
$`\dim P_i` is a root.

## Main results

* {forward}`TauCeti.finrank_end_indecProjRep_of_isAcyclic`: $`\dim \operatorname{End}(P_i) = 1` over
  an acyclic quiver.
* {forward}`TauCeti.titsForm_dimVector_indecProjRep_of_isAcyclic`:
  $`\operatorname{titsForm}(\dim P_i) = 1` over an acyclic quiver, acyclicity supplying the
  finiteness of the paths out of $`i` as well.

## References

See Assem--Simson--Skowroński, _Elements of the Representation Theory of Associative Algebras I_,
Ch. III.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]

/-- Over an acyclic quiver the endomorphism algebra of $`P_i` is one-dimensional, the trivial path
at {lean}`i` being the only path $`i \to i`: the projective $`P_i` is a brick. -/
theorem finrank_end_indecProjRep_of_isAcyclic (h : Quiver.IsAcyclic Q) (i : Q) :
    Module.finrank k (indecProjRep k Q i ⟶ indecProjRep k Q i) = 1 := by
  rw [finrank_hom_indecProjRep_indecProjRep, h.card_path_self]

/-- *Over an acyclic quiver the dimension vector of $`P_i` is a root of the Tits form*: its Tits
norm is $`1`, the trivial path being the only closed path at {lean}`i`. Acyclicity also supplies the
finiteness of the paths out of {lean}`i`, by {name}`TauCeti.finite_paths_of_isAcyclic`, so no
path-finiteness hypothesis is needed. -/
theorem titsForm_dimVector_indecProjRep_of_isAcyclic [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (h : Quiver.IsAcyclic Q) (i : Q) :
    titsForm Q (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ)) = 1 := by
  have := finite_paths_of_isAcyclic h
  rw [titsForm_dimVector_indecProjRep, h.card_path_self, Nat.cast_one]

end TauCeti
