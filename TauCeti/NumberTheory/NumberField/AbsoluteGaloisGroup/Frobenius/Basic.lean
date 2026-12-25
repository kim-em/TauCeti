/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
public import TauCeti.RingTheory.Invariant.Profinite.Frobenius
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements and the residue action in the absolute Galois group

Let $`F` be a perfect field (for instance a number field), $`G_F` =
{name}`Field.absoluteGaloisGroup` $`F`, $`O` the integral closure of $`\mathcal{O} F` in
$`F^{\mathrm{alg}}` = {name}`AlgebraicClosure` $`F`, and $`Q` a prime of $`O` over the prime
$`P = Q \cap \mathcal{O} F`. The group $`G_F` is profinite and acts continuously on the discrete
ring $`O` with invariant ring $`\mathcal{O} F`
({name}`TauCeti.GaloisRep.continuousSMul_integralClosure`,
{name}`TauCeti.GaloisRep.isInvariant_integralClosure`), so the profinite results of the profinite
invariant-theory module apply to the decomposition group $`D_Q`, the inertia group $`I_Q` and the
arithmetic Frobenius predicate of {name}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime`. This file
states them in that vocabulary, with no topology on $`O` in the statements.

* $`D_Q` and $`I_Q` are closed in $`G_F`.
* If the residue ring $`\mathcal{O} F / P` is finite, for instance if $`F` is a number field and
  $`Q \ne \bot`, then an arithmetic Frobenius at $`Q` exists, and the closure of the subgroup it
  generates together with $`I_Q` generates $`D_Q`.
* $`D_Q / I_Q \simeq_{*} \operatorname{Aut}((O / Q)/(\mathcal{O} F / P))`. For $`Q` maximal,
  $`O / Q` is an algebraic closure of $`\mathcal{O} F / P`, and a Galois extension of it when
  $`\mathcal{O} F / P` is perfect; so $`D_Q / I_Q` is the absolute Galois group
  $`\operatorname{Gal}(k_v^{\mathrm{alg}} / k_v)` of the residue field of the place $`v` below $`Q`.
* For a set $`\mathit{Pl}` of finite places of $`F`, the Frobenius set
  {forward}`TauCeti.GaloisRep.frobeniusSet` $`\mathit{Pl} \subseteq G_F` collects the arithmetic
  Frobenius lifts at the maximal ideals of $`O` above the places in $`\mathit{Pl}`; it is stable
  under conjugation.

Two arithmetic Frobenius lifts $`\sigma, \tau \in G_F` at $`Q` differ by an element of the inertia
group: $`\sigma \tau^{-1} \in I_Q` is Mathlib's {name}`IsArithFrobAt.mul_inv_mem_inertia`, applied
as {name}`IsArithFrobAt.mul_inv_mem_inertia` with the hypotheses hσ and hτ since
{name}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` and {name}`TauCeti.GaloisRep.inertiaGroup` are
abbreviations of Mathlib's notions. The inverse of an arithmetic Frobenius lift at a maximal ideal
$`Q` is never itself an arithmetic Frobenius lift at $`Q`: this is the ring-level
{name}`IsArithFrobAt.not_inv`, applied to $`O / Q`, which is algebraically closed, hence infinite.
So the arithmetic and geometric Frobenius conventions really differ.

Algebraic closedness of $`O / Q` needs no Galois theory: $`O` is absolutely integrally closed (a
root in $`F^{\mathrm{alg}}` of a monic polynomial over $`O` is integral over $`\mathcal{O} F`), and
so is every quotient of $`O`.

## Main definitions

* {forward}`TauCeti.GaloisRep.decompositionGroupQuotientInertiaEquiv`:
  $`D_Q / I_Q \simeq_{*} \operatorname{Aut}((O / Q)/(\mathcal{O} F / P))`.
* {forward}`TauCeti.GaloisRep.frobeniusSet` $`\mathit{Pl}`: the arithmetic Frobenius lifts in $`G_F`
  at the maximal ideals of $`O` above the places in $`\mathit{Pl}`.

## Main results

* {forward}`TauCeti.GaloisRep.isClosed_decompositionGroup`,
  {forward}`TauCeti.GaloisRep.isClosed_inertiaGroup`: $`D_Q` and $`I_Q` are closed.
* {forward}`TauCeti.GaloisRep.exists_isArithFrobAtIntegralPrime`: a Frobenius at $`Q` exists when
  $`\mathcal{O} F / P` is finite;
  {forward}`TauCeti.GaloisRep.exists_isArithFrobAtIntegralPrime_of_ne_bot` is the number-field form.
  {forward}`TauCeti.GaloisRep.exists_prime_and_isArithFrobAtIntegralPrime` chooses both a prime
  above a given prime of $`\mathcal{O} F` with finite residue ring and a Frobenius at that prime.
* {forward}`TauCeti.GaloisRep.topologicalClosure_zpowers_sup_inertiaGroup_eq_decompositionGroup`:
  $`D_Q = cl\langle\sigma\rangle \sqcup I_Q` for a Frobenius $`\sigma` at $`Q`.
* {forward}`TauCeti.GaloisRep.exists_mem_frobeniusSet_singleton`: the Frobenius set of a place with
  finite residue ring is nonempty (such a field has characteristic zero, hence is perfect).
* {forward}`TauCeti.GaloisRep.conj_mem_frobeniusSet`: the Frobenius set is stable under conjugation.
* {forward}`TauCeti.GaloisRep.isAlgClosure_quotient`: $`O / Q` is an algebraic closure of
  $`\mathcal{O} F / P`.
* {forward}`TauCeti.GaloisRep.isGalois_quotient`: $`O / Q` is Galois over a perfect
  $`\mathcal{O} F / P`.
* {forward}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.not_inv`: $`\sigma^{-1}` is not an
  arithmetic Frobenius at a maximal ideal $`Q` at which $`\sigma` is one.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9, and Chapter II, §9.
* P. Deligne, _Les constantes des équations fonctionnelles des fonctions L_, 1973, 3.12.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Pointwise

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- The discrete topology on $`O`, used only inside proofs. No statement of this file mentions a
topology on $`O`. -/
private abbrev topologicalSpaceIntegralClosure :
    TopologicalSpace (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
  ⊥

attribute [local instance] topologicalSpaceIntegralClosure

private theorem discreteTopology_integralClosure :
    DiscreteTopology (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
  ⟨rfl⟩

attribute [local instance] discreteTopology_integralClosure continuousSMul_integralClosure

/-! ### Closedness of decomposition and inertia groups -/

/-- The decomposition group $`D_Q` of an ideal {lean}`Q` of $`O` is closed in $`G_F`. -/
theorem isClosed_decompositionGroup (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) :
    IsClosed (decompositionGroup F Q : Set (Field.absoluteGaloisGroup F)) :=
  Q.isClosed_stabilizer

/-- The inertia group $`I_Q` of an ideal {lean}`Q` of $`O` is closed in $`G_F`. -/
theorem isClosed_inertiaGroup (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) :
    IsClosed (inertiaGroup F Q : Set (Field.absoluteGaloisGroup F)) :=
  Q.isClosed_inertia

/-! ### Arithmetic Frobenius elements -/

/-- *Arithmetic Frobenius elements exist in $`G_F`.* For a perfect field {lean}`F` and a prime
{lean}`Q` of $`O` whose residue ring $`\mathcal{O} F / Q \cap \mathcal{O} F` below is finite, some
$`\sigma \in G_F` is an arithmetic Frobenius at {lean}`Q`. -/
theorem exists_isArithFrobAtIntegralPrime [PerfectField F]
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) [Q.IsPrime]
    [Finite (𝓞 F ⧸ Q.under (𝓞 F))] :
    ∃ σ : Field.absoluteGaloisGroup F, IsArithFrobAtIntegralPrime σ Q :=
  IsArithFrobAt.exists_of_isInvariant_of_profinite _ _ Q

/-- *Arithmetic Frobenius elements exist in $`G_F` for a number field.* At every nonzero prime
{lean}`Q` of the ring $`O` of algebraic integers of $`F^{\mathrm{alg}}`, some $`\sigma \in G_F` is
an arithmetic Frobenius. -/
theorem exists_isArithFrobAtIntegralPrime_of_ne_bot [NumberField F]
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    ∃ σ : Field.absoluteGaloisGroup F, IsArithFrobAtIntegralPrime σ Q :=
  have := Ideal.finiteQuotientOfFreeOfNeBot _ (Ideal.under_ne_bot (𝓞 F) hQ)
  exists_isArithFrobAtIntegralPrime Q

/-- Above a prime of {lean}`𝓞 F` with finite residue ring, there is a prime together with an
arithmetic Frobenius lift at that prime. -/
theorem exists_prime_and_isArithFrobAtIntegralPrime [PerfectField F]
    (P : Ideal (𝓞 F)) [P.IsPrime] [Finite (𝓞 F ⧸ P)] :
    ∃ (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (_ : Q.IsPrime),
      Q.under (𝓞 F) = P ∧ ∃ σ : Field.absoluteGaloisGroup F, IsArithFrobAtIntegralPrime σ Q := by
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := integralClosure (𝓞 F) (AlgebraicClosure F)) P
  have hQP : Q.val.under (𝓞 F) = P := (Ideal.over_def Q.val P).symm
  have : Finite (𝓞 F ⧸ Q.val.under (𝓞 F)) := hQP.symm ▸ inferInstance
  exact ⟨Q.val, inferInstance, hQP, exists_isArithFrobAtIntegralPrime Q.val⟩

/-- *A Frobenius and inertia generate the decomposition group*, as a product of subsets: for an
arithmetic Frobenius {lean}`σ` at a prime {lean}`Q` of $`O`, every element of $`D_Q` is $`s \cdot i`
with $`s` in the closure of the powers of {lean}`σ` and $`i \in I_Q`. -/
theorem topologicalClosure_zpowers_mul_inertiaGroup_eq_decompositionGroup
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ((Subgroup.zpowers σ).topologicalClosure : Set (Field.absoluteGaloisGroup F)) *
      (inertiaGroup F Q : Set (Field.absoluteGaloisGroup F)) = decompositionGroup F Q :=
  Ideal.topologicalClosure_zpowers_mul_inertia_eq_stabilizer_of_isArithFrobAt Q hσ

/-- *A Frobenius and inertia generate the decomposition group*: for an arithmetic Frobenius
{lean}`σ` at a prime {lean}`Q` of $`O`, $`D_Q` is generated by the closure of
$`\langle\sigma\rangle` and $`I_Q`. -/
theorem topologicalClosure_zpowers_sup_inertiaGroup_eq_decompositionGroup
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (Subgroup.zpowers σ).topologicalClosure ⊔ inertiaGroup F Q = decompositionGroup F Q :=
  Ideal.topologicalClosure_zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt Q hσ

/-! ### Frobenius sets -/

/-- The *Frobenius set* of a set {lean}`Pl` of finite places of {lean}`F`: the arithmetic Frobenius
lifts $`\sigma \in G_F` at the maximal ideals $`Q` of the integral closure $`O` of {lean}`𝓞 F` in
$`F^{\mathrm{alg}}` lying over the places in {lean}`Pl`. -/
def frobeniusSet (Pl : Set (HeightOneSpectrum (𝓞 F))) : Set (Field.absoluteGaloisGroup F) :=
  {σ | ∃ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
    Q.under (𝓞 F) = v.asIdeal ∧ IsArithFrobAtIntegralPrime σ Q}

variable {Pl Pl' : Set (HeightOneSpectrum (𝓞 F))} {σ : Field.absoluteGaloisGroup F}

@[simp]
theorem mem_frobeniusSet :
    σ ∈ frobeniusSet Pl ↔ ∃ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)),
      Q.IsMaximal ∧ Q.under (𝓞 F) = v.asIdeal ∧ IsArithFrobAtIntegralPrime σ Q :=
  Iff.rfl

/-- *A Frobenius lift exists above every place with finite residue ring.* If the residue ring of a
finite place {lean}`v` is finite, some $`\sigma \in G_F` is an arithmetic Frobenius at some maximal
ideal of $`O` above {lean}`v`, that is, {lean}`frobeniusSet {v}` is nonempty. -/
theorem exists_mem_frobeniusSet_singleton (v : HeightOneSpectrum (𝓞 F))
    [Finite (𝓞 F ⧸ v.asIdeal)] : ∃ σ, σ ∈ frobeniusSet {v} := by
  have := RingOfIntegers.charZero_of_heightOneSpectrum v
  have := v.isPrime
  have : v.asIdeal.IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (𝓞 F ⧸ v.asIdeal))
  obtain ⟨Q, hQp, hQv, σ, hσ⟩ := exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  exact ⟨σ, mem_frobeniusSet.2 ⟨v, Set.mem_singleton v, Q,
    Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal, hQv, hσ⟩⟩

/-- A larger set of places has a larger Frobenius set. -/
theorem frobeniusSet_mono (h : Pl ⊆ Pl') : frobeniusSet Pl ⊆ frobeniusSet Pl' :=
  fun _ ⟨v, hv, hQ⟩ ↦ ⟨v, h hv, hQ⟩

@[simp]
theorem frobeniusSet_empty : frobeniusSet (∅ : Set (HeightOneSpectrum (𝓞 F))) = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- The Frobenius set of a union of sets of places is the union of their Frobenius sets. -/
theorem frobeniusSet_union : frobeniusSet (Pl ∪ Pl') = frobeniusSet Pl ∪ frobeniusSet Pl' := by
  ext σ
  simp only [mem_frobeniusSet, Set.mem_union, or_and_right, exists_or]

/-- *The Frobenius set is stable under conjugation.* If {lean}`σ` is an arithmetic Frobenius lift at
$`Q`, then $`\tau \sigma \tau^{-1}` is one at $`\tau \cdot Q`, which lies over the same place. -/
theorem conj_mem_frobeniusSet (hσ : σ ∈ frobeniusSet Pl) (τ : Field.absoluteGaloisGroup F) :
    τ * σ * τ⁻¹ ∈ frobeniusSet Pl := by
  obtain ⟨v, hv, Q, hQ, hQv, hσQ⟩ := hσ
  refine ⟨v, hv, τ • Q, ?_, by rw [Ideal.under_smul, hQv], hσQ.conj τ⟩
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

/-! ### The residue action -/

variable (P : Ideal (𝓞 F))
  (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) [Q.LiesOver P]

/-- *$`D_Q / I_Q` is the residue automorphism group*: for a prime {lean}`Q` of $`O` over a prime
{lean}`P` of {lean}`𝓞 F`, the action of $`D_Q` on $`O / Q` induces
$`D_Q / I_Q \simeq_{*} \operatorname{Aut}((O / Q)/(\mathcal{O} F / P))`. For {lean}`Q` maximal and
{lean}`𝓞 F ⧸ P` perfect this is $`\operatorname{Gal}(k_v^{\mathrm{alg}} / k_v)`
({forward}`TauCeti.GaloisRep.isGalois_quotient`,
{forward}`TauCeti.GaloisRep.isAlgClosure_quotient`). -/
def decompositionGroupQuotientInertiaEquiv [PerfectField F] [Q.IsPrime] :
    decompositionGroup F Q ⧸ Q.inertia (decompositionGroup F Q) ≃*
      ((integralClosure (𝓞 F) (AlgebraicClosure F) ⧸ Q) ≃ₐ[𝓞 F ⧸ P]
        (integralClosure (𝓞 F) (AlgebraicClosure F) ⧸ Q)) :=
  Ideal.Quotient.stabilizerQuotientInertiaEquivOfProfinite _ P Q

/-- {name}`decompositionGroupQuotientInertiaEquiv` sends the class of $`\sigma \in D_Q` to the
residue automorphism {name}`Ideal.Quotient.stabilizerHom` induced by {lean}`σ`. -/
@[simp]
theorem decompositionGroupQuotientInertiaEquiv_mk [PerfectField F] [Q.IsPrime]
    (σ : decompositionGroup F Q) :
    decompositionGroupQuotientInertiaEquiv P Q σ =
      Ideal.Quotient.stabilizerHom Q P (Field.absoluteGaloisGroup F) σ :=
  Ideal.Quotient.stabilizerQuotientInertiaEquivOfProfinite_mk _ P Q σ

/-- {name}`decompositionGroupQuotientInertiaEquiv` sends the class of $`\sigma \in D_Q` to the
automorphism $`x \bmod Q \mapsto \sigma x \bmod Q`. -/
theorem decompositionGroupQuotientInertiaEquiv_mk_apply [PerfectField F] [Q.IsPrime]
    (σ : decompositionGroup F Q) (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    decompositionGroupQuotientInertiaEquiv P Q σ (Ideal.Quotient.mk Q x) =
      Ideal.Quotient.mk Q ((σ : Field.absoluteGaloisGroup F) • x) := by
  rw [decompositionGroupQuotientInertiaEquiv_mk, Ideal.Quotient.stabilizerHom_apply,
    Subgroup.smul_def]

attribute [local instance] Ideal.Quotient.field in
/-- *The residue extension is an algebraic closure*: for a maximal ideal {lean}`Q` of $`O` over a
maximal ideal {lean}`P` of {lean}`𝓞 F`, $`O / Q` is an algebraic closure of {lean}`𝓞 F ⧸ P`. No
hypothesis on {lean}`F` is needed. -/
theorem isAlgClosure_quotient [P.IsMaximal] [Q.IsMaximal] :
    IsAlgClosure (𝓞 F ⧸ P) (integralClosure (𝓞 F) (AlgebraicClosure F) ⧸ Q) where
  isAlgClosed := isAbsolutelyIntegrallyClosed_iff_isAlgClosed.mp inferInstance
  isAlgebraic := Algebra.IsIntegral.isAlgebraic

attribute [local instance] Ideal.Quotient.field in
/-- *The residue extension is Galois over a perfect residue field*: for a maximal ideal {lean}`Q` of
$`O` over {lean}`P` with {lean}`𝓞 F ⧸ P` perfect, for instance finite, $`O / Q` is a Galois
extension of {lean}`𝓞 F ⧸ P`. -/
theorem isGalois_quotient [P.IsMaximal] [Q.IsMaximal] [PerfectField (𝓞 F ⧸ P)] :
    IsGalois (𝓞 F ⧸ P) (integralClosure (𝓞 F) (AlgebraicClosure F) ⧸ Q) :=
  have := isAlgClosure_quotient P Q
  IsGalois.mk

variable {Q} in
/-- *The inverse of an arithmetic Frobenius is not an arithmetic Frobenius* at a maximal ideal
{lean}`Q` of $`O`; equivalently, an arithmetic Frobenius lift is never a geometric one. -/
theorem IsArithFrobAtIntegralPrime.not_inv [Q.IsMaximal] (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ¬IsArithFrobAtIntegralPrime σ⁻¹ Q :=
  letI := Ideal.Quotient.field Q
  haveI := (isAlgClosure_quotient (Q.under (𝓞 F)) Q).isAlgClosed
  IsArithFrobAt.not_inv hσ

end TauCeti.GaloisRep
