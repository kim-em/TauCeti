/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition

import TauCeti.RingTheory.Huber.Completion.Noetherian
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Noetherianity of the ring of definition of $`A\langle X\rangle_T` modulo its ideal of definition

Let $`(A_0, I)` be a pair of definition of $`A` and $`T = (T_1, \ldots, T_k)` a weight family of
finite subsets of $`A`. The ring of definition $`A_0\langle X\rangle_T` of $`A\langle X\rangle_T` is
not noetherian in general, but modulo its ideal of definition $`I\langle X\rangle_T` it is a
quotient of the polynomial ring over $`A_0` in one variable for each weighted variable $`t X_i` with
$`t \in T_i`: the coefficients of a restricted series lie in the weights times $`I` for all but
finitely many indices, and the remaining finitely many monomials are polynomials in the weighted
variables. So if $`A_0` is noetherian, then so is $`A_0\langle X\rangle_T / I\langle X\rangle_T`,
and hence so is the completed ring of definition, being adically complete for a finitely generated
ideal with noetherian quotient (Huber, proof of Corollary 3.4; Wedhorn, proof of Proposition 6.35).

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.isNoetherianRing_weightedRingOfDefinition_quotient`: for
  finite weights and a noetherian $`A_0`, the ring $`A_0\langle X\rangle_T / I\langle X\rangle_T` is
  noetherian.
* {forward}`TauCeti.Huber.PairOfDefinition.isNoetherianRing_weighted_completion_ringOfDefinition`:
  the ring of definition of the completion of $`A\langle X\rangle_T` is then noetherian.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217
  (1994), §3, Corollary 3.4.
* T. Wedhorn, _Adic Spaces_, Proposition 6.35.
-/

public section

namespace TauCeti.Huber

namespace PairOfDefinition

variable {k : ℕ} {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  {T : Fin k → Set A} (P : PairOfDefinition A) (hT : IsWeightFamily T)

/-- The map from the polynomial ring over $`A_0` in one variable for each pair $`(i, t)` with
$`t \in T_i` to $`A_0\langle X\rangle_T`, sending that variable to the weighted variable $`t X_i`.
-/
private noncomputable def weightedVarHom :
    MvPolynomial (Σ i, T i) P.ringOfDefinition →+* P.weightedRingOfDefinition hT :=
  MvPolynomial.eval₂Hom (P.weightedRingOfDefinitionC hT)
    fun s ↦ ⟨_, P.weightedC_mul_weightedX_mem_weightedRingOfDefinition hT s.2.property⟩

/-- Modulo the ideal of definition $`I\langle X\rangle_T`, every element of $`A_0\langle X\rangle_T`
is a polynomial over $`A_0` in the weighted variables $`t X_i`, $`t \in T_i`: all but finitely many
coefficients of a restricted series lie in the weights times $`I`. -/
private theorem surjective_mk_comp_weightedVarHom :
    Function.Surjective
      ((Ideal.Quotient.mk (P.weightedIdeal hT 1)).comp (P.weightedVarHom hT)) := by
  set R := ((P.weightedRingOfDefinition hT).subtype.comp (P.weightedVarHom hT)).range
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  -- truncate `f` to a polynomial whose coefficients still meet the `A₀` bound
  obtain ⟨p, hp, hfp⟩ := exists_mvPolynomial_sub_mem_weightedNhd_of_mem_weightedSubring hT
    ((P.weightedRingOfDefinition_def hT).le f.property) ⟨P.idealImage 1, P.isOpen_idealImage 1⟩
  obtain ⟨q, hq⟩ : weightedPolynomialHom T hT p ∈ R := by
    rw [p.as_sum, map_sum]
    exact sum_mem fun ν _ ↦ weightedPolynomialHom_monomial_mem_of_mem_weightMul hT (Q := R)
      (fun a ha ↦ ⟨MvPolynomial.C ⟨a, ha⟩, by simp [weightedVarHom]⟩)
      (weightedPolynomialHom_monomial_mem hT (B := R) fun i t ht ↦
        ⟨MvPolynomial.X ⟨i, t, ht⟩, by simp [weightedVarHom]⟩) (hp ν)
  refine ⟨q, (Ideal.Quotient.eq.mpr ?_).symm⟩
  rw [RingHom.comp_apply, Subring.coe_subtype] at hq
  rw [mem_weightedIdeal, AddSubgroupClass.coe_sub, hq]
  exact hfp

/-- *$`A_0\langle X\rangle_T / I\langle X\rangle_T` is noetherian* for finite weights $`T_i` and a
noetherian ring of definition $`A_0`: it is generated over $`A_0` by the finitely many weighted
variables $`t X_i` with $`t \in T_i`. -/
theorem isNoetherianRing_weightedRingOfDefinition_quotient [IsNoetherianRing P.ringOfDefinition]
    (hTfin : ∀ i, (T i).Finite) :
    IsNoetherianRing (P.weightedRingOfDefinition hT ⧸ P.weightedIdeal hT 1) :=
  have : ∀ i, Finite (T i) := fun i ↦ (hTfin i).to_subtype
  isNoetherianRing_of_surjective _ _ _ (P.surjective_mk_comp_weightedVarHom hT)

/-- *The completed ring of definition of $`A\langle X\rangle_T` is noetherian* for finite weights
$`T_i` and a noetherian ring of definition $`A_0`. It is the ring of definition of the completion of
the pair of definition $`(A_0\langle X\rangle_T, I\langle X\rangle_T)`, complete for a finitely
generated ideal with quotient $`A_0\langle X\rangle_T / I\langle X\rangle_T`. -/
theorem isNoetherianRing_weighted_completion_ringOfDefinition
    [IsNoetherianRing P.ringOfDefinition] (hTfin : ∀ i, (T i).Finite) :
    IsNoetherianRing (P.weighted hT).completion.ringOfDefinition := by
  -- transport the quotient along `(P.weighted hT).ringOfDefinition = A₀⟨X⟩_T`
  let e : (P.weighted hT).ringOfDefinition ≃+* P.weightedRingOfDefinition hT :=
    RingEquiv.subringCongr (P.weighted_ringOfDefinition hT)
  have he : P.weightedIdeal hT 1 = (P.weighted hT).idealOfDefinition.map e := by
    ext x
    rw [← Ideal.comap_symm, Ideal.mem_comap, mem_weighted_idealOfDefinition]
    simp [e]
  have := P.isNoetherianRing_weightedRingOfDefinition_quotient hT hTfin
  have : IsNoetherianRing
      ((P.weighted hT).ringOfDefinition ⧸ (P.weighted hT).idealOfDefinition) :=
    isNoetherianRing_of_ringEquiv _ (Ideal.quotientEquiv _ _ e he).symm
  rw [completion_ringOfDefinition]
  exact (P.weighted hT).isNoetherianRing_completionRingOfDefinition_of_quotient

end PairOfDefinition

end TauCeti.Huber
