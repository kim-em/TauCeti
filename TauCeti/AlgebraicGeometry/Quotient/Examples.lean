/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Polynomial.EvenComp
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.Data.ZMod.Two
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples of invariant quotients

This file checks the invariant quotients $`X // G = \operatorname{Spec} O(X)^G` on three small
examples.

* *$`\mathbb{G}_m` on $`\mathbb{A}^2` with weights $`1` and $`-1`.* The invariants are the
  polynomials in $`xy`, so the quotient $`\mathbb{A}^2 // \mathbb{G}_m` is the line with coordinate
  $`xy` ({forward}`TauCeti.QuotientExamples.coinvariants_mvPolynomialWeight_one_neg_one_eq_adjoin`).
* *$`C_2` on $`\mathbb{A}^1` by $`x \mapsto -x`.* Over a ring without additive torsion, such as the
  $`2`-adic integers {lean}`ℤ_[2]`, the invariants of $`R[x]` are $`R[x^2]`
  ({forward}`TauCeti.QuotientExamples.fixedPoints_negX_eq_adjoin`). Over a ring of characteristic
  two, such as $`\mathbb{F}_2`, the action is trivial, so $`x` is invariant
  ({forward}`TauCeti.QuotientExamples.fixedPoints_negX_eq_top`), while $`x` does not lie in
  $`R[x^2]` ({name}`Polynomial.X_notMem_adjoin_X_sq`): the natural map
  $`\mathbb{F}_2[x^2] \to \mathbb{F}_2[x]` is not surjective. Hence reduction from {lean}`ℤ_[2]` to
  $`\mathbb{F}_2` does not carry the invariants onto the invariants: the image misses $`x`
  ({forward}`TauCeti.QuotientExamples.X_notMem_map_fixedPoints_padicInt`). Forming invariants does
  not commute with this non-flat base change. The group $`C_2` is not linearly reductive over
  {lean}`ℤ_[2]`, and this example does not treat it as reductive.
* *$`\mathbb{G}_a` acting on itself by conjugation.* $`\mathbb{G}_a` is commutative, so conjugation
  is trivial and every function on $`\mathbb{G}_a` is invariant
  ({forward}`TauCeti.QuotientExamples.conjugationInvariants_symmetricAlgebra_eq_top`): the
  conjugation quotient $`\mathbb{G}_a // \mathbb{G}_a` is $`\mathbb{A}^1` itself. Every conjugacy
  class $`\{x\}` is a closed orbit, although $`\mathbb{G}_a` is not reductive.
-/

public section

namespace TauCeti.QuotientExamples

/-! ## $`\mathbb{G}_m` acting on $`\mathbb{A}^2` with weights $`1` and $`-1` -/

section Gm

open _root_.MvPolynomial ComoduleAlgebra

variable (R : Type*) [CommSemiring R]

/-- *$`\mathbb{G}_m` acting on $`\mathbb{A}^2` with weights $`1` and $`-1`* has invariants the
polynomials in $`xy`: the affine quotient $`\mathbb{A}^2 // \mathbb{G}_m` is the line with
coordinate $`xy`. -/
theorem coinvariants_mvPolynomialWeight_one_neg_one_eq_adjoin :
    letI := mvPolynomialWeight (R := R)
      (![Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)] : Fin 2 → Multiplicative ℤ)
    coinvariants R (MonoidAlgebra R (Multiplicative ℤ)) (MvPolynomial (Fin 2) R) =
      Algebra.adjoin R {X 0 * X 1} := by
  let := mvPolynomialWeight (R := R)
    (![Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)] : Fin 2 → Multiplicative ℤ)
  have hw (s : Fin 2 →₀ ℕ) :
      Finsupp.weight (Additive.ofMul ∘ (![Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)] :
        Fin 2 → Multiplicative ℤ)) s = Additive.ofMul (Multiplicative.ofAdd ((s 0 : ℤ) - s 1)) := by
    rw [Finsupp.weight_eq_sum, Fin.sum_univ_two]
    apply Additive.toMul.injective
    apply Multiplicative.toAdd.injective
    simp [sub_eq_add_neg]
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [mem_coinvariants_mvPolynomialWeight_iff] at hp
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun s hs ↦ ?_
    have hs' : s 0 = s 1 := by
      have := hp (mem_support_iff.1 hs)
      rw [hw, ofMul_eq_zero, ofAdd_eq_one, sub_eq_zero] at this
      exact_mod_cast this
    have hmon : monomial s (p.coeff s) = MvPolynomial.C (p.coeff s) * (X 0 * X 1) ^ s 0 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, ← hs', mul_pow]
    rw [hmon]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _)
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_coinvariants_mvPolynomialWeight_iff]
    intro s hs
    have hX : (X 0 * X 1 : MvPolynomial (Fin 2) R) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [X, X, monomial_mul_monomial, one_mul]
    rw [hX] at hs
    rw [Finset.mem_singleton.1 (support_monomial_subset (mem_support_iff.2 hs)), hw]
    simp

end Gm

/-! ### $`C_2` acting on $`\mathbb{A}^1` by $`x \mapsto -x` -/

section C2

open Polynomial

variable (R : Type*) [CommRing R]

/-- The group {forward_lean}`C₂ = Multiplicative (ZMod 2)` acting on $`R[X]` by $`X \mapsto -X`, as
a homomorphism to the automorphisms of $`R[X]`: the generator acts by $`p(X) \mapsto p(-X)`. -/
noncomputable def negXHom : Multiplicative (ZMod 2) →* (R[X] ≃ₐ[R] R[X]) :=
  (zmodMonoidHomEquiv 2 _).symm ⟨algEquivAevalNegX, algEquivAevalNegX_sq⟩

/-- The action of {forward_lean}`C₂ = Multiplicative (ZMod 2)` on $`R[X]` by $`X \mapsto -X`.

This is not an instance: $`R[X]` carries other actions of groups of order two. -/
@[implicit_reducible]
noncomputable def negXAction : MulSemiringAction (Multiplicative (ZMod 2)) R[X] :=
  MulSemiringAction.compHom R[X] (negXHom R)

/-- The generator of $`C_2` maps to the automorphism $`p(X) \mapsto p(-X)`. -/
@[simp]
theorem negXHom_ofAdd_one : negXHom R (Multiplicative.ofAdd 1) = algEquivAevalNegX :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

variable {R}

/-- An element of $`C_2` acts on $`R[X]` through {name}`negXHom`. -/
theorem negXAction_smul_def (g : Multiplicative (ZMod 2)) (p : R[X]) :
    letI := negXAction R
    g • p = negXHom R g p :=
  (MulAction.compHom_smul_def (negXHom R) g p).trans (AlgEquiv.smul_def _ p)

/-- The generator of $`C_2` acts on $`R[X]` by $`p(X) \mapsto p(-X)`. -/
theorem negXAction_smul_ofAdd_one (p : R[X]) :
    letI := negXAction R
    Multiplicative.ofAdd (1 : ZMod 2) • p = p.comp (-X) := by
  rw [negXAction_smul_def, negXHom_ofAdd_one, algEquivAevalNegX_apply, comp_eq_aeval]

/-- A polynomial is invariant under $`C_2` exactly when it is even: $`p(-X) = p(X)`. -/
theorem mem_fixedPoints_negX_iff {p : R[X]} :
    letI := negXAction R
    p ∈ FixedPoints.subring R[X] (Multiplicative (ZMod 2)) ↔ p.comp (-X) = p := by
  let := negXAction R
  refine ⟨fun hp ↦ (negXAction_smul_ofAdd_one p).symm.trans (hp _), fun hp g ↦ ?_⟩
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact one_smul _ p
  · exact (negXAction_smul_ofAdd_one p).trans hp

/-- *Over a ring without additive torsion, the $`C_2`-invariants of $`R[X]` are $`R[X^2]`.* This
applies to the $`2`-adic integers {lean}`ℤ_[2]`. -/
theorem fixedPoints_negX_eq_adjoin [IsAddTorsionFree R] :
    letI := negXAction R
    FixedPoints.subring R[X] (Multiplicative (ZMod 2)) =
      (Algebra.adjoin R {(X ^ 2 : R[X])}).toSubring := by
  let := negXAction R
  ext p
  rw [mem_fixedPoints_negX_iff, Subalgebra.mem_toSubring, mem_adjoin_X_sq_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := exists_eq_comp_X_sq_of_comp_neg_X_eq hp
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    simp [comp_assoc]

/-- *In characteristic two, $`C_2` acts trivially on $`R[X]`*, since $`-X = X`: every polynomial,
in particular {name}`X`, is invariant. -/
theorem fixedPoints_negX_eq_top [CharP R 2] :
    letI := negXAction R
    FixedPoints.subring R[X] (Multiplicative (ZMod 2)) = ⊤ := by
  let := negXAction R
  refine eq_top_iff.2 fun p _ ↦ mem_fixedPoints_negX_iff.2 ?_
  rw [CharTwo.neg_eq, comp_X]

/-- *Invariants do not commute with reduction modulo $`2`.* The reduction modulo $`2` of the
$`C_2`-invariants of {lean}`ℤ_[2][X]` lies in $`\mathbb{F}_2[X^2]` and so misses {name}`X`, which is
invariant in $`\mathbb{F}_2[X]` by {name}`fixedPoints_negX_eq_top`. -/
theorem X_notMem_map_fixedPoints_padicInt :
    letI := negXAction ℤ_[2]
    (X : (ZMod 2)[X]) ∉ (FixedPoints.subring ℤ_[2][X] (Multiplicative (ZMod 2))).map
      (mapRingHom (PadicInt.toZMod (p := 2))) := by
  let := negXAction ℤ_[2]
  rw [fixedPoints_negX_eq_adjoin]
  rintro ⟨q, hq, hqX⟩
  obtain ⟨r, rfl⟩ := mem_adjoin_X_sq_iff.1 (Subalgebra.mem_toSubring.1 hq)
  refine X_notMem_adjoin_X_sq (R := ZMod 2) (mem_adjoin_X_sq_iff.2 ⟨r.map PadicInt.toZMod, ?_⟩)
  simpa [map_comp] using hqX

end C2

/-! ### $`\mathbb{G}_a` acting on itself by conjugation -/

section Ga

variable (R : Type*) [CommRing R]

/-- *Conjugation on $`\mathbb{G}_a` is trivial*: every function on
$`\mathbb{G}_a = \operatorname{Spec} R[X]` is conjugation invariant, so the conjugation quotient
$`\mathbb{G}_a // \mathbb{G}_a` is $`\mathbb{A}^1`, although $`\mathbb{G}_a` is not reductive. -/
theorem conjugationInvariants_symmetricAlgebra_eq_top :
    HopfAlgebra.conjugationInvariants R (SymmetricAlgebra R R) = ⊤ :=
  (HopfAlgebra.conjugationInvariants_eq_classFunctions R _).trans HopfAlgebra.classFunctions_eq_top

end Ga

end TauCeti.QuotientExamples
