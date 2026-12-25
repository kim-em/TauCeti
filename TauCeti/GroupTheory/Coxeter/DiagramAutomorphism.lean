/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagram automorphisms of a Coxeter system

A _diagram automorphism_ of a Coxeter matrix $`M` on an index type $`B` is a permutation $`e` of
$`B` preserving the matrix, $`M(e(i), e(i')) = M(i, i')`. The images $`s(e(i))` of the simple
reflections then satisfy the Coxeter relations of $`M`, so the assignment $`s(i) \mapsto s(e(i))`
extends to the endomorphism {name}`CoxeterSystem.parabolicHom` from $`cs` to $`cs` of $`W` along
$`e`, and the endomorphism built from $`e^{-1}` inverts it. This file packages the result as the
automorphism {forward}`CoxeterSystem.diagramAut` of $`W`. On words it acts letterwise: the word $`l`
is sent to the word $`l` mapped letterwise by $`e` ({name}`List.map`). The construction is
functorial: the identity permutation gives the identity, inverses give inverses and composites give
composites.

Diagram automorphisms are how the symmetries of a Dynkin diagram, or of an affine Dynkin diagram,
act on the corresponding Weyl group; for instance, they are what moves the bipartite Coxeter
element of a two-coloured Coxeter graph ({module -checked}`TauCeti.GroupTheory.Coxeter.Bipartite`).

## Main definitions

* {forward}`CoxeterSystem.diagramAut`: the automorphism of $`W` induced by a diagram automorphism of
  $`M`.

## Main results

* {forward}`CoxeterSystem.diagramAut_apply`: the automorphism is {name}`CoxeterSystem.parabolicHom`
  along $`e`.
* {forward}`CoxeterSystem.diagramAut_simple`, {forward}`CoxeterSystem.diagramAut_symm_simple`: the
  automorphism and its inverse on simple reflections.
* {forward}`CoxeterSystem.diagramAut_wordProd`, {forward}`CoxeterSystem.diagramAut_symm_wordProd`:
  the automorphism sends the element spelled by a word $`l` to the element spelled by
  $`\operatorname{map}(e, l)`, and its inverse sends it to the element spelled by
  $`\operatorname{map}(e^{-1}, l)`.
* {forward}`CoxeterSystem.diagramAut_refl`, {forward}`CoxeterSystem.diagramAut_symm`,
  {forward}`CoxeterSystem.diagramAut_trans`: functoriality in the diagram automorphism.
* {forward}`CoxeterSystem.eq_diagramAut_of_forall_apply_simple_eq`: an endomorphism of $`W` that
  permutes the simple reflections along a diagram automorphism is the automorphism induced by it.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. IV, §1, no. 3.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (e : B ≃ B) (he : ∀ i i', M (e i) (e i') = M i i')

include he in
/-- The inverse of a diagram automorphism preserves the Coxeter matrix too. -/
private theorem symm_apply_symm_apply (i i' : B) : M (e.symm i) (e.symm i') = M i i' := by
  simpa using (he (e.symm i) (e.symm i')).symm

/-- *The automorphism of a Coxeter group induced by a diagram automorphism.* A permutation {lean}`e`
of the index type that preserves the Coxeter matrix, $`M(e(i), e(i')) = M(i, i')`, extends to the
automorphism of {lean}`W` sending each simple reflection $`s(i)` to $`s(e(i))`
({forward}`CoxeterSystem.diagramAut_simple`). It is {name}`CoxeterSystem.parabolicHom` along
{lean}`e`, inverted by {name}`CoxeterSystem.parabolicHom` along {lean}`e.symm`. -/
noncomputable def diagramAut : W ≃* W :=
  MonoidHom.toMulEquiv (cs.parabolicHom cs fun i i' ↦ (he i i').symm)
    (cs.parabolicHom cs fun i i' ↦ (symm_apply_symm_apply e he i i').symm)
    (cs.ext_simple fun i ↦ by simp) (cs.ext_simple fun i ↦ by simp)

/-- The automorphism induced by a diagram automorphism {lean}`e` is
{name}`CoxeterSystem.parabolicHom` along {lean}`e`, so the statements about that homomorphism apply
to it. -/
theorem diagramAut_apply (w : W) :
    cs.diagramAut e he w = cs.parabolicHom cs (fun i i' ↦ (he i i').symm) w :=
  (rfl)

/-- The automorphism induced by a diagram automorphism {lean}`e` sends the simple reflection $`s(i)`
to $`s(e(i))`. -/
@[simp]
theorem diagramAut_simple (i : B) : cs.diagramAut e he (cs.simple i) = cs.simple (e i) :=
  cs.parabolicHom_simple _ i

/-- The inverse of the automorphism induced by a diagram automorphism {lean}`e` sends the simple
reflection $`s(i)` to $`s(e^{-1}(i))`. -/
@[simp]
theorem diagramAut_symm_simple (i : B) :
    (cs.diagramAut e he).symm (cs.simple i) = cs.simple (e.symm i) := by
  rw [MulEquiv.symm_apply_eq, diagramAut_simple, Equiv.apply_symm_apply]

/-- The automorphism induced by a diagram automorphism {lean}`e` acts letterwise on words: it sends
the element spelled by {lean}`l` to the element spelled by {lean}`l.map e`. -/
@[simp]
theorem diagramAut_wordProd (l : List B) :
    cs.diagramAut e he (cs.wordProd l) = cs.wordProd (l.map e) :=
  cs.parabolicHom_wordProd _ l

/-- The inverse of the automorphism induced by a diagram automorphism {lean}`e` acts letterwise on
words: it sends the element spelled by {lean}`l` to the element spelled by {lean}`l.map e.symm`. -/
@[simp]
theorem diagramAut_symm_wordProd (l : List B) :
    (cs.diagramAut e he).symm (cs.wordProd l) = cs.wordProd (l.map e.symm) := by
  rw [MulEquiv.symm_apply_eq, diagramAut_wordProd, List.map_map, Equiv.self_comp_symm,
    List.map_id]

/-- The identity permutation induces the identity automorphism. -/
@[simp]
theorem diagramAut_refl : cs.diagramAut (Equiv.refl B) (fun _ _ ↦ rfl) = MulEquiv.refl W :=
  MulEquiv.toMonoidHom_injective (cs.ext_simple fun i ↦ cs.diagramAut_simple _ _ i)

/-- The inverse of the automorphism induced by {lean}`e` is the automorphism induced by
{lean}`e.symm`. -/
theorem diagramAut_symm (he' : ∀ i i', M (e.symm i) (e.symm i') = M i i') :
    (cs.diagramAut e he).symm = cs.diagramAut e.symm he' :=
  MulEquiv.toMonoidHom_injective (cs.ext_simple fun i ↦ by simp)

/-- *Diagram automorphisms compose*: applying the automorphism induced by {lean}`e` and then the one
induced by {lean}`e'` is the automorphism induced by {lean}`e.trans e'`. -/
theorem diagramAut_trans (e' : B ≃ B) (he' : ∀ i i', M (e' i) (e' i') = M i i')
    (hee' : ∀ i i', M ((e.trans e') i) ((e.trans e') i') = M i i') :
    (cs.diagramAut e he).trans (cs.diagramAut e' he') = cs.diagramAut (e.trans e') hee' :=
  MulEquiv.toMonoidHom_injective (cs.ext_simple fun i ↦ by simp)

/-- Applying the automorphisms induced by {lean}`e` and then by {lean}`e'` is applying the
automorphism induced by {lean}`e.trans e'`. -/
theorem diagramAut_apply_diagramAut (e' : B ≃ B) (he' : ∀ i i', M (e' i) (e' i') = M i i')
    (hee' : ∀ i i', M ((e.trans e') i) ((e.trans e') i') = M i i') (w : W) :
    cs.diagramAut e' he' (cs.diagramAut e he w) = cs.diagramAut (e.trans e') hee' w := by
  rw [← diagramAut_trans cs e he e' he' hee', MulEquiv.trans_apply]

/-- *An endomorphism of a Coxeter group that permutes the simple reflections along a diagram
automorphism is the automorphism induced by it*: if $`\psi(s(i)) = s(e(i))` for every $`i`, then
{lean}`ψ` is {lean}`CoxeterSystem.diagramAut cs e he`. -/
theorem eq_diagramAut_of_forall_apply_simple_eq (ψ : W →* W)
    (h : ∀ i, ψ (cs.simple i) = cs.simple (e i)) : ψ = (cs.diagramAut e he : W →* W) :=
  cs.ext_simple fun i ↦ by simpa using h i

end CoxeterSystem
