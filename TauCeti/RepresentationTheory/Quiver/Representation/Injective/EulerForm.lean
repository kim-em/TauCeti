/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.EulerForm
public import TauCeti.RepresentationTheory.Quiver.Representation.Injective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler form against the dimension vector of a vertex injective

The Euler form of a finite quiver is the numerical shadow of the homological pairing: for
finite-dimensional representations of an acyclic quiver, $`\langle\dim M, \dim N\rangle` is
$`\dim \operatorname{Hom}(M, N) - \dim \operatorname{Ext}^1(M, N)`. On the injective $`I_i` in the
_right-hand_ argument that identity needs no $`\operatorname{Ext}`, because
$`\operatorname{Ext}^1(-, I_i)` vanishes and $`\operatorname{Hom}(M, I_i)` is the dual of $`M_i`.
This file proves the resulting closed formula,

$`\langle d, \dim I_i\rangle = d_i` for every $`d : Q \to \mathbb{Z}`,

which holds over any finite quiver with finitely many paths into $`i` — no acyclicity, no
algebraically closed field, no finite-dimensionality of the representations involved.

It is the mirror image of
{module -checked}`TauCeti.RepresentationTheory.Quiver.Representation.Projective.EulerForm`, which
computes the Euler form against $`\dim P_i` in the _left-hand_ argument. The Euler form is not
symmetric, so neither file's results follow from the other's; what makes them mirror images is that
the path-count vector of $`I_i` is the transpose of that of $`P_i`
({name}`TauCeti.dimVector_indecInjRep_eq_dimVector_indecProjRep`).

## Main results

* {forward}`TauCeti.eulerForm_dimVector_indecInjRep`: $`\langle d, \dim I_i\rangle = d_i`.
* {forward}`TauCeti.eulerForm_dimVector_indecInjRep_eq_finrank_hom`: the homological reading,
  $`\langle\dim M, \dim I_i\rangle = \dim \operatorname{Hom}(M, I_i)`.
* {forward}`TauCeti.eulerForm_dimVector_indecInjRep_indecInjRep`: the Cartan pairing of two
  injectives counts the paths $`j \to i`, the same count as for two projectives.
* {forward}`TauCeti.eulerForm_dimVector_indecProjRep_indecInjRep`: the mixed pairing
  $`\langle\dim P_i, \dim I_j\rangle` counts the paths $`i \to j`.

## Implementation notes

The combinatorial core is {name}`TauCeti.eulerForm_card_path_right`, in
{module}`TauCeti.RepresentationTheory.Quiver.EulerForm`, which pairs the Euler form against a
path-count vector on the right; the results below just rewrite $`\dim I_i` into that path count.

The hypothesis carried throughout is that {name}`Quiver.Path` $`a\ i` is {name}`Finite` for every
vertex $`a`, for the vertex $`i` at hand: the finiteness that makes
$`\operatorname{dimVector}(\operatorname{indecInjRep}(k, Q, i))` an honest path count rather than
the $`0` that {name}`Module.finrank` returns on an infinite-dimensional space.
For a finite quiver it follows from acyclicity, by
{name (scope := "TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths")}`TauCeti.finite_paths_of_isAcyclic`,
and it fails for the loop quiver. It is the transpose of the hypothesis
that {name}`Quiver.Path` $`i\ a` is finite for every $`a`, carried by the projective file, and
neither implies the other.

Dimension vectors take values in $`\mathbb{N}` while the Euler form is defined on
$`Q \to \mathbb{Z}`, so every statement below feeds the Euler form the pointwise cast
$`v \mapsto (\operatorname{dimVector}(M, v) : \mathbb{Z})`.

## References

This is the injective case of the homological interpretation of the Euler form. See Derksen--Weyman,
_An Introduction to Quiver Representations_, Ch. 1, and Assem--Simson--Skowroński, *Elements of
the Representation Theory of Associative Algebras I*, Ch. III.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

variable (Q : Type v) [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
  (k : Type u) [Field k]

/-- *The Euler form against the dimension vector of $`I_i` is evaluation at {lean}`i`.* This is the
homological identity
$`\langle\dim M, \dim N\rangle = \dim \operatorname{Hom}(M, N) - \dim \operatorname{Ext}^1(M, N)` in
the second case where it needs no $`\operatorname{Ext}`: the injective $`I_i` corepresents the dual
of evaluation at {lean}`i`. -/
theorem eulerForm_dimVector_indecInjRep (i : Q) [∀ a : Q, Finite (Quiver.Path a i)] (d : Q → ℤ) :
    eulerForm Q d (fun v ↦ (dimVector (indecInjRep k Q i) v : ℤ)) = d i := by
  have hcount : (fun v ↦ (dimVector (indecInjRep k Q i) v : ℤ))
      = fun v ↦ (Nat.card (Quiver.Path v i) : ℤ) := by
    funext v
    rw [dimVector_indecInjRep]
  rw [hcount, eulerForm_card_path_right]

/-- *The homological reading of the Euler form at an injective.* For every representation {lean}`M`,
$`\langle\dim M, \dim I_i\rangle` is the dimension of $`\operatorname{Hom}(M, I_i)`; the
$`\operatorname{Ext}^1` term of the general identity is absent because $`I_i` is injective. -/
theorem eulerForm_dimVector_indecInjRep_eq_finrank_hom (i : Q)
    [∀ a : Q, Finite (Quiver.Path a i)] (M : QuiverRep k Q) :
    eulerForm Q (fun v ↦ (dimVector M v : ℤ))
        (fun v ↦ (dimVector (indecInjRep k Q i) v : ℤ))
      = (Module.finrank k (M ⟶ indecInjRep k Q i) : ℤ) := by
  rw [eulerForm_dimVector_indecInjRep, finrank_hom_indecInjRep]

/-- *The Cartan pairing of two vertex injectives.* $`\langle\dim I_i, \dim I_j\rangle` counts the
paths $`j \to i`, which is $`\dim \operatorname{Hom}(I_i, I_j)`: the injectives reproduce the same
path-counting Cartan matrix as the projectives. -/
theorem eulerForm_dimVector_indecInjRep_indecInjRep (i j : Q)
    [∀ a : Q, Finite (Quiver.Path a j)] :
    eulerForm Q (fun v ↦ (dimVector (indecInjRep k Q i) v : ℤ))
        (fun v ↦ (dimVector (indecInjRep k Q j) v : ℤ))
      = (Nat.card (Quiver.Path j i) : ℤ) := by
  rw [eulerForm_dimVector_indecInjRep, dimVector_indecInjRep]

/-- *The mixed pairing of a projective against an injective.* $`\langle\dim P_i, \dim I_j\rangle`
counts the paths $`i \to j`; reading it instead as $`\dim \operatorname{Hom}(P_i, I_j)` is
{name}`TauCeti.eulerForm_dimVector_indecInjRep_eq_finrank_hom` at $`M := P_i`. Both
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.Projective.EulerForm")}`TauCeti.eulerForm_dimVector_indecProjRep`
and {name}`TauCeti.eulerForm_dimVector_indecInjRep` apply here, and they agree. -/
theorem eulerForm_dimVector_indecProjRep_indecInjRep (i j : Q)
    [∀ a : Q, Finite (Quiver.Path a j)] :
    eulerForm Q (fun v ↦ (dimVector (indecProjRep k Q i) v : ℤ))
        (fun v ↦ (dimVector (indecInjRep k Q j) v : ℤ))
      = (Nat.card (Quiver.Path i j) : ℤ) := by
  rw [eulerForm_dimVector_indecInjRep, dimVector_indecProjRep]

/-- *The Euler pairing of a vertex simple against an injective.*
$`\langle\alpha_j, \dim I_i\rangle = \delta_{ij}`, the dimension of $`\operatorname{Hom}(S_j, I_i)`:
the injectives and the simples are dual bases for the Euler form, as the projectives and the simples
are on the other side. -/
theorem eulerForm_single_dimVector_indecInjRep [DecidableEq Q] (i : Q)
    [∀ a : Q, Finite (Quiver.Path a i)] (j : Q) :
    eulerForm Q (Pi.single j 1) (fun v ↦ (dimVector (indecInjRep k Q i) v : ℤ))
      = if i = j then 1 else 0 := by
  rw [eulerForm_dimVector_indecInjRep, Pi.single_apply]

/-- The Tits norm of the dimension vector of $`I_i` counts the closed paths at {lean}`i`, the same
count as for $`P_i`. -/
theorem titsForm_dimVector_indecInjRep (i : Q) [∀ a : Q, Finite (Quiver.Path a i)] :
    titsForm Q (fun v ↦ (dimVector (indecInjRep k Q i) v : ℤ))
      = (Nat.card (Quiver.Path i i) : ℤ) := by
  rw [titsForm_def, eulerForm_dimVector_indecInjRep, dimVector_indecInjRep]

end TauCeti
