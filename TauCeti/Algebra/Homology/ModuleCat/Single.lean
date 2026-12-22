/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology
import scripts.DocRoles

set_option doc.verso true

/-!
# Single complexes of modules on a directed union of submodules

Let $`N(i)` be a directed family of submodules of a module $`B` with $`\bigsqcup_i N(i) = \top`.
Then every element of every term of the single complex $`B[j]` with $`B` in degree $`j` comes from
the single complex $`(N(i))[j]` for some $`i`
({forward}`HomologicalComplex.exists_single_map_subtype_f_apply_eq`).

For a complex shape on $`\mathbb{Z}`, the identification {name}`HomologicalComplex.singleObjXSelf`
of the term of degree $`0` of $`A[0]` with a module $`A` is the identity on elements
({forward}`HomologicalComplex.singleObjXSelf_inv_apply`).

For a module $`X`, the identification of $`X` with the degree $`0` cycles of the cochain complex
$`X[0]` sends an element $`x` to the cycle $`x`
({forward}`CochainComplex.iCycles_singleObjCyclesSelfIso_inv`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι' : Type*} [DecidableEq ι'] (c : ComplexShape ι')
  {ι : Type*} [Nonempty ι] {B : ModuleCat R} (N : ι → Submodule R B)

/-- For a directed family of submodules $`N(i)` exhausting {lean}`B`, every element of a term of the
single complex $`B[j]` comes from $`(N(i))[j]` for some $`i`. -/
lemma exists_single_map_subtype_f_apply_eq (j : ι') (hN : Directed (· ≤ ·) N)
    (htop : ⨆ i, N i = ⊤) (k : ι') (y : ((single (ModuleCat R) c j).obj B).X k) :
    ∃ i y', ((single (ModuleCat R) c j).map (X := ModuleCat.of R (N i)) (Y := B)
      (ModuleCat.ofHom (N i).subtype)).f k y' = y := by
  by_cases hk : k = j
  · subst hk
    have hy : (singleObjXSelf c k B).hom y ∈ ⨆ i, N i := htop ▸ Submodule.mem_top
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed N hN).1 hy
    refine ⟨i, (singleObjXSelf c k (ModuleCat.of R (N i))).inv ⟨_, hi⟩, ?_⟩
    rw [single_map_f_self]
    simp
  · have := ModuleCat.subsingleton_of_isZero (isZero_single_obj_X c j B k hk)
    exact ⟨Classical.arbitrary ι, 0, Subsingleton.elim _ _⟩

end HomologicalComplex

namespace HomologicalComplex

variable {R : Type*} [Ring R]

/-- For every complex shape on $`\mathbb{Z}`, the cochain shape $`up \mathbb{Z}` as well as the
chain shape $`\operatorname{down}(\mathbb{Z})`, the identification {name}`singleObjXSelf` of the
term of degree $`0` of the single complex on a module {lean}`A` with {lean}`A` is the identity on
elements: by definition of {name}`single`, that term is {lean}`A` itself. The degree is the numeral
$`0` because for a variable degree $`j` the decision $`j = j` inside {name}`single` does not reduce,
so {lean}`a` is not an element of that term by definition. It is not a {tactic}`simp` lemma: the
degree-zero lemmas of units such as
{name (scope := "TauCeti.Algebra.Homology.LinearHomComplex.Composition")}`TauCeti.linearHomComplexUnit_f_zero_apply`
are stated on terms of the form {lean}`(singleObjXSelf c 0 A).inv a`, which it would rewrite. -/
lemma singleObjXSelf_inv_apply (c : ComplexShape ℤ) (A : ModuleCat R) (a : A) :
    (singleObjXSelf c 0 A).inv a = a :=
  (rfl)

end HomologicalComplex

namespace CochainComplex

variable {R : Type*} [Ring R]

/-- The degree $`0` cycle of the single cochain complex $`X[0]` corresponding to an element
{lean}`x` of a module {lean}`X` is {lean}`x` itself. -/
lemma iCycles_singleObjCyclesSelfIso_inv (X : ModuleCat R) (x : X) :
    ((single₀ (ModuleCat R)).obj X).iCycles 0
        ((HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 X).inv x) = x := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles,
    single₀ObjXSelf, Iso.refl_inv]
  exact ConcreteCategory.id_apply x

end CochainComplex
