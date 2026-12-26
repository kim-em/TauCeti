/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Stability
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric functions of a fixed degree

A symmetric function of degree $`n` over a commutative ring $`R` is a symmetric polynomial of degree
$`n` "in infinitely many variables". This file realizes it as a *compatible family*: one symmetric
polynomial $`f_d` of degree $`n` in each finite alphabet {forward_lean}`Fin d`, such that setting
the last of $`d + 1` variables to zero turns $`f_{d+1}` into $`f_d`. These families form the
$`R`-submodule {forward}`TauCeti.stableSymmetricSubmodule` $`R` $`n` of the product of the
degree-$`n` pieces {name}`TauCeti.symmetricHomogeneousSubmodule` applied to {forward_lean}`Fin d`,
$`R` and $`n`; the degree-$`n` piece of the ring of symmetric functions $`\Lambda_R` is this module.

The point of the construction is that it loses nothing and adds nothing once the alphabet is large
enough. The Schur polynomials are stable under setting a variable to zero
({name}`TauCeti.aeval_snoc_zero_diagramSchurPoly`), so each partition $`\mu` of $`n` gives a
compatible family {forward}`TauCeti.stableSchur` $`R` $`\mu`, the *Schur function* $`s_{\mu}`.
Setting the last of $`d + 1` variables to zero is injective on symmetric polynomials of degree
$`n` as long as $`d \ge n`
({name}`TauCeti.injOn_aeval_snoc_zero_symmetricHomogeneousSubmodule`), and in $`d \ge n` variables
the Schur polynomials of _all_ partitions of $`n` are a basis of them. Consequently a compatible
family is determined by its member in any alphabet with at least $`n` letters, and every symmetric
polynomial of degree $`n` in any alphabet is such a member:

* {forward}`TauCeti.stableSymmetricProjEquiv`: for $`n \le d`, projecting to the alphabet
  {forward_lean}`Fin d` is a linear equivalence from the degree-$`n` symmetric functions onto the
  symmetric polynomials of degree $`n` in $`d` variables;
* {forward}`TauCeti.stableSchurBasis`: the Schur functions $`s_{\mu}`, for *all* partitions $`\mu`
  of $`n`, are an $`R`-basis of the degree-$`n` symmetric functions. Its coordinates are the Schur
  coordinates of any projection to $`d \ge n` variables
  ({forward}`TauCeti.stableSchurBasis_repr_apply`).

Below degree, projection stays surjective ({forward}`TauCeti.stableSymmetricProj_surjective`) but is
not injective: the Schur function $`s_{(1,1)}` vanishes in one variable.

## Main definitions

* {forward}`TauCeti.stableSymmetricSubmodule` $`R` $`n`: the compatible families of degree-$`n`
  symmetric polynomials, that is, the symmetric functions of degree $`n`.
* {forward}`TauCeti.stableSymmetricProj` $`R` $`n` $`d`: the projection to the alphabet
  {forward_lean}`Fin d`.
* {forward}`TauCeti.stableSchur` $`R` $`\mu`: the Schur function of a partition $`\mu`.
* {forward}`TauCeti.stableSymmetricProjEquiv` $`R` $`h`: the projection as a linear equivalence for
  $`n \le d`.
* {forward}`TauCeti.stableSchurBasis` $`R` $`n`: the Schur basis of the symmetric functions of
  degree $`n`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2: the ring $`\Lambda` as the inverse limit of the rings of symmetric polynomials in
  finitely many variables, and the restriction $`\Lambda^n \to \Lambda^n_d` being an isomorphism for
  $`d \ge n`; Section 3: the Schur functions are a basis of $`\Lambda^n`.
-/

public section

namespace TauCeti

open MvPolynomial

section CommSemiring

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- *The symmetric functions of degree {lean}`n`*: the families $`(f_d)_d` of symmetric polynomials
of degree {lean}`n`, one in each finite alphabet {forward_lean}`Fin d`, that are compatible under
setting the last variable to zero, $`f_{d+1}(x_0, \ldots, x_{d-1}, 0) = f_d(x_0, \ldots, x_{d-1})`.
-/
noncomputable def stableSymmetricSubmodule :
    Submodule R (∀ d : ℕ, symmetricHomogeneousSubmodule (Fin d) R n) where
  carrier := {f | ∀ d, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
    (f (d + 1) : MvPolynomial (Fin (d + 1)) R) = f d}
  add_mem' {f g} hf hg d := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, hf d, hg d]
  zero_mem' d := by simp
  smul_mem' c f hf d := by
    simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, hf d]

variable {R n}

/-- A family of symmetric polynomials of degree {lean}`n` is a symmetric function exactly when
setting the last variable to zero turns each member into the previous one. -/
@[simp]
theorem mem_stableSymmetricSubmodule {f : ∀ d : ℕ, symmetricHomogeneousSubmodule (Fin d) R n} :
    f ∈ stableSymmetricSubmodule R n ↔ ∀ d, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
      (f (d + 1) : MvPolynomial (Fin (d + 1)) R) = f d :=
  Iff.rfl

variable (R n) in
/-- The projection of the symmetric functions of degree {lean}`n` to the symmetric polynomials of
degree {lean}`n` in the alphabet {lean}`Fin d`: the member of a compatible family in {lean}`d`
variables. -/
noncomputable def stableSymmetricProj (d : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] symmetricHomogeneousSubmodule (Fin d) R n :=
  (LinearMap.proj d).comp (stableSymmetricSubmodule R n).subtype

/-- The projection to {lean}`d` variables reads off the member of the family in {lean}`d` variables.
-/
theorem stableSymmetricProj_apply (d : ℕ) (f : stableSymmetricSubmodule R n) :
    stableSymmetricProj R n d f = (f : ∀ d : ℕ, symmetricHomogeneousSubmodule (Fin d) R n) d :=
  (rfl)

/-- The projection to {lean}`d` variables of a compatible family given by its members. -/
@[simp]
theorem stableSymmetricProj_mk (d : ℕ) (f : ∀ d : ℕ, symmetricHomogeneousSubmodule (Fin d) R n)
    (hf : f ∈ stableSymmetricSubmodule R n) : stableSymmetricProj R n d ⟨f, hf⟩ = f d :=
  (rfl)

/-- Setting the last variable to zero in the projection to $`d + 1` variables gives the projection
to {lean}`d` variables.

Not a {tactic}`simp` lemma: {tactic}`simp` rewrites {name}`aeval` to {name}`bind₁` by
{name}`MvPolynomial.aeval_eq_bind₁`, so this left-hand side is not in {tactic}`simp`-normal form. -/
theorem aeval_snoc_zero_stableSymmetricProj (d : ℕ) (f : stableSymmetricSubmodule R n) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (stableSymmetricProj R n (d + 1) f : MvPolynomial (Fin (d + 1)) R) =
      stableSymmetricProj R n d f :=
  f.property d

/-- Two symmetric functions are equal when all their projections to finite alphabets are. -/
theorem stableSymmetricSubmodule_ext {f g : stableSymmetricSubmodule R n}
    (h : ∀ d, stableSymmetricProj R n d f = stableSymmetricProj R n d g) : f = g :=
  Subtype.ext (funext h)

variable (R) in
/-- *The Schur function* $`s_{\mu}` of a partition {lean}`μ` of {lean}`n`: the compatible family of
the Schur polynomials of {lean}`μ` in all finite alphabets. -/
noncomputable def stableSchur (μ : n.Partition) : stableSymmetricSubmodule R n :=
  ⟨fun d => ⟨schurPoly (Fin d) R μ, schurPoly_mem_symmetricHomogeneousSubmodule μ⟩,
    fun d => aeval_snoc_zero_schurPoly d μ⟩

/-- The projection of a Schur function to {lean}`d` variables is the Schur polynomial in {lean}`d`
variables.
-/
@[simp]
theorem coe_stableSymmetricProj_stableSchur (d : ℕ) (μ : n.Partition) :
    (stableSymmetricProj R n d (stableSchur R μ) : MvPolynomial (Fin d) R) =
      schurPoly (Fin d) R μ :=
  (rfl)

/-- *A symmetric function of degree {lean}`n` is determined by its projection to any alphabet with
at least {lean}`n` letters.* This is the step
{name}`TauCeti.injOn_aeval_snoc_zero_symmetricHomogeneousSubmodule`, propagated to larger alphabets.
-/
theorem stableSymmetricProj_injective {d : ℕ} (hn : n ≤ d) :
    Function.Injective (stableSymmetricProj R n d) := by
  intro f g hfg
  refine stableSymmetricSubmodule_ext fun e => Subtype.ext <| congrFun (eq_of_aeval_snoc_zero_of_eq
    (p := fun e => (stableSymmetricProj R n e f : MvPolynomial (Fin e) R))
    (q := fun e => (stableSymmetricProj R n e g : MvPolynomial (Fin e) R))
    (fun e => aeval_snoc_zero_stableSymmetricProj e f)
    (fun e => aeval_snoc_zero_stableSymmetricProj e g) (fun e hde ih => ?_)
    (congrArg Subtype.val hfg)) e
  exact injOn_aeval_snoc_zero_symmetricHomogeneousSubmodule (hn.trans hde)
    (stableSymmetricProj R n (e + 1) f).property (stableSymmetricProj R n (e + 1) g).property
    (by simp only [aeval_snoc_zero_stableSymmetricProj, ih])

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- *Every symmetric polynomial of degree {lean}`n` in finitely many variables is the projection of
a symmetric function of degree {lean}`n`*, in any alphabet, even one with fewer than {lean}`n`
letters. Its Schur basis consists of projections of Schur functions. -/
theorem stableSymmetricProj_surjective (d : ℕ) :
    Function.Surjective (stableSymmetricProj R n d) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (schurPolyBasis (Fin d) R n).span_eq,
    Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  exact ⟨stableSchur R μ.val, Subtype.ext (by simp)⟩

variable (R) in
/-- *The symmetric functions of degree {lean}`n` are the symmetric polynomials of degree {lean}`n`
in any alphabet with at least {lean}`n` letters*: for $`n \le d`, projection to {lean}`Fin d` is a
linear equivalence. -/
noncomputable def stableSymmetricProjEquiv {d : ℕ} (hn : n ≤ d) :
    stableSymmetricSubmodule R n ≃ₗ[R] symmetricHomogeneousSubmodule (Fin d) R n :=
  .ofBijective (stableSymmetricProj R n d)
    ⟨stableSymmetricProj_injective hn, stableSymmetricProj_surjective d⟩

@[simp]
theorem stableSymmetricProjEquiv_apply {d : ℕ} (hn : n ≤ d) (f : stableSymmetricSubmodule R n) :
    stableSymmetricProjEquiv R hn f = stableSymmetricProj R n d f :=
  (rfl)

variable (R n) in
/-- *The Schur basis of the symmetric functions of degree {lean}`n`*: the Schur functions
$`s_{\mu}`, for all partitions $`\mu` of {lean}`n`, are an {lean}`R`-basis. The basis vectors are
read off by {forward}`TauCeti.stableSchurBasis_apply`. -/
noncomputable def stableSchurBasis :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  ((schurPolyBasis (Fin n) R n).reindex
      (partitionEquivSchurIndex (Fin n) n (by simp)).symm).map
    (stableSymmetricProjEquiv R le_rfl).symm

/-- *The vectors of the Schur basis are the Schur functions.* -/
@[simp]
theorem stableSchurBasis_apply (μ : n.Partition) : stableSchurBasis R n μ = stableSchur R μ := by
  refine (stableSymmetricProjEquiv R le_rfl).injective (Subtype.ext ?_)
  simp [stableSchurBasis]

/-- *The Schur coordinates of a Schur function*: $`s_{\mu}` is the basis vector of index {lean}`μ`.
-/
@[simp]
theorem stableSchurBasis_repr_stableSchur (μ : n.Partition) :
    (stableSchurBasis R n).repr (stableSchur R μ) = Finsupp.single μ 1 := by
  rw [← stableSchurBasis_apply, Module.Basis.repr_self]

/-- *The Schur coordinates of a symmetric function are the Schur coordinates of any of its
projections to an alphabet with at least {lean}`n` letters.* -/
theorem stableSchurBasis_repr_apply {d : ℕ} (hn : n ≤ d) (f : stableSymmetricSubmodule R n)
    (μ : n.Partition) :
    (stableSchurBasis R n).repr f μ =
      (schurPolyBasis (Fin d) R n).repr (stableSymmetricProj R n d f)
        (partitionEquivSchurIndex (Fin d) n (by simpa using hn) μ) := by
  have hb : (stableSchurBasis R n).map (stableSymmetricProjEquiv R hn) =
      (schurPolyBasis (Fin d) R n).reindex
        (partitionEquivSchurIndex (Fin d) n (by simpa using hn)).symm := by
    refine Module.Basis.eq_of_apply_eq fun μ => Subtype.ext ?_
    simp
  have := congrArg (fun b : Module.Basis _ _ _ => b.repr (stableSymmetricProjEquiv R hn f) μ) hb
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm] at this
  exact this

instance : Module.Free R (stableSymmetricSubmodule R n) :=
  .of_basis (stableSchurBasis R n)

instance : Module.Finite R (stableSymmetricSubmodule R n) :=
  .of_basis (stableSchurBasis R n)

/-- *The dimension of the symmetric functions of degree {lean}`n` is the number of partitions of
{lean}`n`.*
-/
theorem finrank_stableSymmetricSubmodule [Nontrivial R] :
    Module.finrank R (stableSymmetricSubmodule R n) = Fintype.card n.Partition :=
  Module.finrank_eq_card_basis (stableSchurBasis R n)

end CommRing

end TauCeti
