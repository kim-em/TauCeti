/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.EulerForm
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler form against the dimension vector of a vertex projective

The Euler form of a finite quiver is the numerical shadow of the homological pairing: for
finite-dimensional representations of an acyclic quiver, $`\langle\dim M, \dim N\rangle` is
$`\dim \operatorname{Hom}(M, N) - \dim \operatorname{Ext}^1(M, N)`. On the projective $`P_i` that
identity needs no $`\operatorname{Ext}`, because $`\operatorname{Ext}^1(P_i, -)` vanishes and
$`\operatorname{Hom}(P_i, N)` is $`N_i`. This file proves the resulting closed formula,

$`\langle\dim P_i, e\rangle = e_i` for every $`e : Q \to \mathbb{Z}`,

which holds over any finite quiver with finitely many paths — no acyclicity, no algebraically
closed field, no finite-dimensionality of the representations involved.

## Main results

* {forward}`TauCeti.eulerForm_dimVector_indecProjRep`: $`\langle\dim P_i, e\rangle = e_i`.
* {forward}`TauCeti.eulerForm_dimVector_indecProjRep_eq_finrank_hom`: the homological reading,
  $`\langle\dim P_i, \dim N\rangle = \dim \operatorname{Hom}(P_i, N)`.
* {forward}`TauCeti.eulerForm_dimVector_indecProjRep_indecProjRep`: the Cartan pairing of two
  projectives counts the paths $`j \to i`.

## Implementation notes

The combinatorial core is {name}`TauCeti.eulerForm_card_path_left`, in
{module}`TauCeti.RepresentationTheory.Quiver.EulerForm`, which pairs a path-count vector against the
Euler form; the results below just rewrite $`\dim P_i` into that path count. Over an acyclic quiver
the Tits norm of $`\dim P_i` is $`1`; that statement lives in
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.Projective.Acyclic`.

The hypothesis carried throughout is that, for the vertex $`i` at hand, the type
{name}`Quiver.Path` of paths from $`i` to $`a` is {name}`Finite` for every vertex $`a`:
the finiteness that makes $`\operatorname{dimVector}(\operatorname{indecProjRep}(k, Q, i))` an
honest path count rather than the $`0` that {name}`Module.finrank` returns on an
infinite-dimensional space. For a finite quiver it follows from acyclicity, by
{name (scope := "TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths")}`TauCeti.finite_paths_of_isAcyclic`,
and it fails for the loop quiver.

Dimension vectors take values in $`\mathbb{N}` while the Euler form is defined on
$`Q \to \mathbb{Z}`, so every statement below feeds the Euler form the pointwise cast
$`v \mapsto (\operatorname{dimVector}(M, v) : \mathbb{Z})`.

The dual statements, for the injective $`I_i` on the right-hand side of the Euler form, need the
decomposition of a path by its _first_ arrow, which
{module}`TauCeti.RepresentationTheory.Quiver.LastArrow` does not provide; that decomposition is
built in {module}`TauCeti.RepresentationTheory.Quiver.FirstArrow` and the dual statements are in
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.Injective.EulerForm`.

## References

This is the projective case of the homological interpretation of the Euler form. See
Derksen--Weyman, _An Introduction to Quiver Representations_, Ch. 1, and Assem--Simson--Skowroński,
_Elements of the Representation Theory of Associative Algebras I_, Ch. III.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

variable (Q : Type v) [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
  (k : Type u) [Field k]

/-- *The Euler form against the dimension vector of $`P_i` is evaluation at {lean}`i`.* This is the
homological identity
$`\langle\dim M, \dim N\rangle = \dim \operatorname{Hom}(M, N) - \dim \operatorname{Ext}^1(M, N)` in
the one case where it needs no $`\operatorname{Ext}`: the projective $`P_i` represents evaluation at
{lean}`i`. -/
theorem eulerForm_dimVector_indecProjRep (i : Q) [∀ a : Q, Finite (Quiver.Path i a)] (e : Q → ℤ) :
    eulerForm Q (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ)) e = e i := by
  have hcount : (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ))
      = fun v ↦ (Nat.card (Quiver.Path i v) : ℤ) := by
    funext v
    rw [dimVector_indecProjRep]
  rw [hcount, eulerForm_card_path_left]

/-- *The homological reading of the Euler form at a projective.* For every representation {lean}`N`,
$`\langle\dim P_i, \dim N\rangle` is the dimension of $`\operatorname{Hom}(P_i, N)`; the
$`\operatorname{Ext}^1` term of the general identity is absent because $`P_i` is projective. -/
theorem eulerForm_dimVector_indecProjRep_eq_finrank_hom (i : Q) [∀ a : Q, Finite (Quiver.Path i a)]
    (N : QuiverRep k Q) :
    eulerForm Q (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ))
        (fun v ↦ (dimVector N v : ℤ))
      = (Module.finrank k (indecProjRep k Q i ⟶ N) : ℤ) := by
  rw [eulerForm_dimVector_indecProjRep, finrank_hom_indecProjRep]

/-- *The Cartan pairing of two vertex projectives.* $`\langle\dim P_i, \dim P_j\rangle` counts the
paths $`j \to i`, which is $`\dim \operatorname{Hom}(P_i, P_j)`: the Euler form reproduces the
path-counting Cartan matrix of a path algebra. -/
theorem eulerForm_dimVector_indecProjRep_indecProjRep (i : Q) [∀ a : Q, Finite (Quiver.Path i a)]
    (j : Q) :
    eulerForm Q (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ))
        (fun v ↦ (dimVector (indecProjRep k Q j) v : ℤ))
      = (Nat.card (Quiver.Path j i) : ℤ) := by
  rw [eulerForm_dimVector_indecProjRep, dimVector_indecProjRep]

/-- *The Euler pairing of a projective against a vertex simple.*
$`\langle\dim P_i, \alpha_j\rangle = \delta_{ij}`, the dimension of $`\operatorname{Hom}(P_i, S_j)`:
the projectives and the simples are dual bases for the Euler form. -/
theorem eulerForm_dimVector_indecProjRep_single [DecidableEq Q] (i : Q)
    [∀ a : Q, Finite (Quiver.Path i a)] (j : Q) :
    eulerForm Q (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ)) (Pi.single j 1)
      = if i = j then 1 else 0 := by
  rw [eulerForm_dimVector_indecProjRep, Pi.single_apply]

/-- The Tits norm of the dimension vector of $`P_i` counts the closed paths at {lean}`i`. -/
theorem titsForm_dimVector_indecProjRep (i : Q) [∀ a : Q, Finite (Quiver.Path i a)] :
    titsForm Q (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ))
      = (Nat.card (Quiver.Path i i) : ℤ) := by
  rw [titsForm_def, eulerForm_dimVector_indecProjRep, dimVector_indecProjRep]

end TauCeti
