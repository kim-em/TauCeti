/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Group.AddSubgroup.NonnegativeCoset
public import TauCeti.Algebra.Group.AddSubgroup.PositiveWeights
public import TauCeti.LowDimTopology.Heegaard.Quadruple.Basic
import TauCeti.Algebra.Group.AddSubgroup.ZMultiplesOne
import scripts.DocRoles

set_option doc.verso true

/-!
# Heegaard quadruple diagrams: periodic domains and weak admissibility

Two rectangle domains of a pointed Heegaard quadruple diagram
$`(\Sigma, \alpha, \beta, \gamma, \delta, z)`
({name}`TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain`) with the same corners and
basepoint multiplicities differ by a _quadruply periodic domain_, one whose boundary is a sum of
whole curves. Among these are the sums of _doubly periodic domains_, the periodic domains of the six
Heegaard diagrams formed by two of the four families. Ozsváth and Szabó call a quadruple *weakly
admissible* when every nonzero sum of doubly periodic domains has both positive and negative
coefficients ({forward}`TauCeti.HeegaardQuadrupleRegionSystem.WeaklyAdmissible`); then each class of
domains modulo these sums contains only finitely many nonnegative domains
({forward}`TauCeti.HeegaardQuadrupleRegionSystem.WeaklyAdmissible.finite_setOf_nonneg_sub_mem`),
which is the finiteness behind the rectangle counts. As for triples, the condition quantifies over
all doubly periodic domains, without restricting to those with zero pairing against the first Chern
class of a spin^c structure.

## Main definitions

In the namespace {name}`TauCeti.HeegaardQuadrupleRegionSystem`:

* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.quadruplyPeriodicDomains)}`quadruplyPeriodicDomains`
  and
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.doublyPeriodicDomains)}`doublyPeriodicDomains`:
  the quadruply periodic domains and the sums of periodic domains of the six Heegaard diagrams of
  the quadruple.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.alphaBetaPeriodicDomains)}`alphaBetaPeriodicDomains`
  and its five counterparts: the periodic domains of the six Heegaard diagrams of the quadruple.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.WeaklyAdmissible)}`WeaklyAdmissible`:
  every nonzero sum of doubly periodic domains has both positive and negative coefficients.

## Main results

In the namespace {name}`TauCeti.HeegaardQuadrupleRegionSystem`:

* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.mem_quadruplyPeriodicDomains_iff_exists_curves)}`mem_quadruplyPeriodicDomains_iff_exists_curves`:
  a domain is quadruply periodic exactly when it avoids the basepoints and its boundary is a
  combination of whole curves.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain.sub_mem_quadruplyPeriodicDomains_iff)}`IsRectangleDomain.sub_mem_quadruplyPeriodicDomains_iff`:
  the rectangle domains with given corners and basepoint multiplicities form a coset of the
  quadruply periodic domains.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsAlphaBetaDomainBetween.sub_mem_alphaBetaPeriodicDomains_iff)}`IsAlphaBetaDomainBetween.sub_mem_alphaBetaPeriodicDomains_iff`
  and its three counterparts: the disk domains of each corner diagram with given ends and basepoint
  multiplicities form a coset of its periodic domains.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.IsRectangleDomain.sub_mem_doublyPeriodicDomains_sup_zmultiples_one)}`IsRectangleDomain.sub_mem_doublyPeriodicDomains_sup_zmultiples_one`:
  in a singly pointed quadruple whose quadruply periodic domains are sums of doubly periodic
  domains, the rectangle domains with given corners lie in one class, up to copies of the whole
  surface.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero)}`weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero`:
  weak admissibility is the existence of a strictly positive area form vanishing on doubly periodic
  domains.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.WeaklyAdmissible.finite_setOf_nonneg_sub_mem)}`WeaklyAdmissible.finite_setOf_nonneg_sub_mem`
  and
  {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.weaklyAdmissible_iff_forall_finite_setOf_nonneg_sub_mem)}`weaklyAdmissible_iff_forall_finite_setOf_nonneg_sub_mem`:
  weak admissibility is the finiteness of the nonnegative domains in each class.
* {forward (full := TauCeti.HeegaardQuadrupleRegionSystem.WeaklyAdmissible.finite_setOf_isRectangleDomain_basepoint_eq_nonneg)}`WeaklyAdmissible.finite_setOf_isRectangleDomain_basepoint_eq_nonneg`:
  in a weakly admissible quadruple whose quadruply periodic domains are sums of doubly periodic
  domains, only finitely many nonnegative rectangle domains have given corners and basepoint
  multiplicities.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.4 (Heegaard quadruples, Whitney
  rectangles, their admissibility and the associativity of the triangle maps).
-/

public section

open Finset

namespace TauCeti

universe u₁ u₂ u₃ u₄ u₅ u₆ v w

namespace HeegaardQuadrupleRegionSystem

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointCD : Type u₃} {PointAD : Type u₄}
  {PointAC : Type u₅} {PointBD : Type u₆} {Region : Type v} {Basepoint : Type w}
  (Q : HeegaardQuadrupleRegionSystem n PointAB PointBC PointCD PointAD PointAC PointBD Region
    Basepoint)

section Periodic

variable {Q}
variable {x : Q.alphaBeta.Generator} {y : Q.betaGamma.Generator} {v : Q.gammaDelta.Generator}
  {u : Q.alphaDelta.Generator} {D D' E P : Region → ℤ}

variable (Q) in
/-- The quadruply periodic domains: the domains with multiplicity zero at every basepoint whose
boundary is a sum of whole $`\alpha`-, $`\beta`-, $`\gamma`- and $`\delta`-curves. -/
def quadruplyPeriodicDomains : AddSubgroup (Region → ℤ) where
  carrier := {P | (∀ z, P (Q.basepoint z) = 0) ∧ Q.alphaArcBoundary (Q.alphaBoundary P) = 0 ∧
    Q.betaArcBoundary (Q.betaBoundary P) = 0 ∧ Q.gammaArcBoundary (Q.gammaBoundary P) = 0 ∧
    Q.deltaArcBoundary (Q.deltaBoundary P) = 0}
  add_mem' {P P'} hP hP' := ⟨fun z => by simp [hP.1 z, hP'.1 z], by simp [hP.2.1, hP'.2.1],
    by simp [hP.2.2.1, hP'.2.2.1], by simp [hP.2.2.2.1, hP'.2.2.2.1],
    by simp [hP.2.2.2.2, hP'.2.2.2.2]⟩
  zero_mem' := by simp
  neg_mem' {P} hP := ⟨fun z => by simp [hP.1 z], by simp [hP.2.1], by simp [hP.2.2.1],
    by simp [hP.2.2.2.1], by simp [hP.2.2.2.2]⟩

@[simp]
theorem mem_quadruplyPeriodicDomains_iff :
    P ∈ Q.quadruplyPeriodicDomains ↔ (∀ z, P (Q.basepoint z) = 0) ∧
      Q.alphaArcBoundary (Q.alphaBoundary P) = 0 ∧ Q.betaArcBoundary (Q.betaBoundary P) = 0 ∧
        Q.gammaArcBoundary (Q.gammaBoundary P) = 0 ∧ Q.deltaArcBoundary (Q.deltaBoundary P) = 0 :=
  Iff.rfl

/-- A domain is quadruply periodic exactly when it has multiplicity zero at every basepoint and its
boundary is $`\sum a_i \alpha_i + \sum b_j \beta_j + \sum c_k \gamma_k + \sum d_l \delta_l` for some
integers $`a_i`, $`b_j`, $`c_k`, $`d_l`. -/
theorem mem_quadruplyPeriodicDomains_iff_exists_curves :
    P ∈ Q.quadruplyPeriodicDomains ↔ (∀ z, P (Q.basepoint z) = 0) ∧
      (∃ a : Fin n → ℤ, ∀ p, P (Q.alphaLeft p) - P (Q.alphaRight p) =
        a (Sum.elim Q.alphaBeta.alpha (Sum.elim Q.alphaGamma.alpha Q.alphaDelta.alpha) p)) ∧
      (∃ b : Fin n → ℤ, ∀ p, P (Q.betaLeft p) - P (Q.betaRight p) =
        b (Sum.elim Q.alphaBeta.beta (Sum.elim Q.betaGamma.alpha Q.betaDelta.alpha) p)) ∧
      (∃ c : Fin n → ℤ, ∀ p, P (Q.gammaLeft p) - P (Q.gammaRight p) =
        c (Sum.elim Q.alphaGamma.beta (Sum.elim Q.betaGamma.beta Q.gammaDelta.alpha) p)) ∧
      ∃ d : Fin n → ℤ, ∀ p, P (Q.deltaLeft p) - P (Q.deltaRight p) =
        d (Sum.elim Q.alphaDelta.beta (Sum.elim Q.betaDelta.beta Q.gammaDelta.beta) p) := by
  simp [alphaArcBoundary_eq_zero_iff, betaArcBoundary_eq_zero_iff, gammaArcBoundary_eq_zero_iff,
    deltaArcBoundary_eq_zero_iff]

/-- Given a rectangle domain {lean}`D` with corners {lean}`x`, {lean}`y`, {lean}`v`, {lean}`u`,
another domain {lean}`D'` is a rectangle domain with the same corners and basepoint multiplicities
exactly when $`D' - D` is quadruply periodic. So these rectangle domains form a coset of the
quadruply periodic domains. -/
theorem IsRectangleDomain.sub_mem_quadruplyPeriodicDomains_iff
    (hD : Q.IsRectangleDomain x y v u D) :
    D' - D ∈ Q.quadruplyPeriodicDomains ↔
      Q.IsRectangleDomain x y v u D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) := by
  rw [isRectangleDomain_iff] at hD
  simp only [mem_quadruplyPeriodicDomains_iff, isRectangleDomain_iff, map_sub, hD.1, hD.2.1,
    hD.2.2.1, hD.2.2.2, Pi.sub_apply, sub_eq_zero]
  tauto

variable (Q) in
/-- The periodic domains of the Heegaard diagram $`(\Sigma, \alpha, \beta)`, read in the regions of
the quadruple: the domains with multiplicity zero at every basepoint and no $`\gamma`- or
$`\delta`-boundary whose $`\alpha`- and $`\beta`-boundaries are sums of whole curves. -/
def alphaBetaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.gammaBoundary.ker ⊓ Q.deltaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram $`(\Sigma, \beta, \gamma)`, read in the regions of
the quadruple: the quadruply periodic domains with no $`\alpha`- or $`\delta`-boundary. -/
def betaGammaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.alphaBoundary.ker ⊓ Q.deltaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram $`(\Sigma, \gamma, \delta)`, read in the regions of
the quadruple: the quadruply periodic domains with no $`\alpha`- or $`\beta`-boundary. -/
def gammaDeltaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.alphaBoundary.ker ⊓ Q.betaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram $`(\Sigma, \alpha, \delta)`, read in the regions of
the quadruple: the quadruply periodic domains with no $`\beta`- or $`\gamma`-boundary. -/
def alphaDeltaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.betaBoundary.ker ⊓ Q.gammaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram $`(\Sigma, \alpha, \gamma)`, read in the regions of
the quadruple: the quadruply periodic domains with no $`\beta`- or $`\delta`-boundary. -/
def alphaGammaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.betaBoundary.ker ⊓ Q.deltaBoundary.ker)

variable (Q) in
/-- The periodic domains of the Heegaard diagram $`(\Sigma, \beta, \delta)`, read in the regions of
the quadruple: the quadruply periodic domains with no $`\alpha`- or $`\gamma`-boundary. -/
def betaDeltaPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.quadruplyPeriodicDomains ⊓ (Q.alphaBoundary.ker ⊓ Q.gammaBoundary.ker)

@[simp]
theorem mem_alphaBetaPeriodicDomains_iff :
    P ∈ Q.alphaBetaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.gammaBoundary P = 0 ∧ Q.deltaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_betaGammaPeriodicDomains_iff :
    P ∈ Q.betaGammaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.alphaBoundary P = 0 ∧ Q.deltaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_gammaDeltaPeriodicDomains_iff :
    P ∈ Q.gammaDeltaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.alphaBoundary P = 0 ∧ Q.betaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_alphaDeltaPeriodicDomains_iff :
    P ∈ Q.alphaDeltaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.betaBoundary P = 0 ∧ Q.gammaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_alphaGammaPeriodicDomains_iff :
    P ∈ Q.alphaGammaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.betaBoundary P = 0 ∧ Q.deltaBoundary P = 0 :=
  Iff.rfl

@[simp]
theorem mem_betaDeltaPeriodicDomains_iff :
    P ∈ Q.betaDeltaPeriodicDomains ↔
      P ∈ Q.quadruplyPeriodicDomains ∧ Q.alphaBoundary P = 0 ∧ Q.gammaBoundary P = 0 :=
  Iff.rfl

/-- A domain from a generator {lean}`x` of $`(\Sigma, \alpha, \beta)` to itself avoiding the
basepoints is exactly a periodic domain of $`(\Sigma, \alpha, \beta)`. -/
theorem isAlphaBetaDomainBetween_self_iff :
    Q.IsAlphaBetaDomainBetween x x P ∧ (∀ z, P (Q.basepoint z) = 0) ↔
      P ∈ Q.alphaBetaPeriodicDomains := by
  simp only [isAlphaBetaDomainBetween_iff, sub_self, Sum.elim_zero_zero,
    mem_alphaBetaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff]
  constructor <;> intro h <;> simp_all

/-- A domain from a generator {lean}`y` of $`(\Sigma, \beta, \gamma)` to itself avoiding the
basepoints is exactly a periodic domain of $`(\Sigma, \beta, \gamma)`. -/
theorem isBetaGammaDomainBetween_self_iff :
    Q.IsBetaGammaDomainBetween y y P ∧ (∀ z, P (Q.basepoint z) = 0) ↔
      P ∈ Q.betaGammaPeriodicDomains := by
  simp only [isBetaGammaDomainBetween_iff, sub_self, Sum.elim_zero_zero,
    mem_betaGammaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff]
  constructor <;> intro h <;> simp_all

/-- A domain from a generator {lean}`v` of $`(\Sigma, \gamma, \delta)` to itself avoiding the
basepoints is exactly a periodic domain of $`(\Sigma, \gamma, \delta)`. -/
theorem isGammaDeltaDomainBetween_self_iff :
    Q.IsGammaDeltaDomainBetween v v P ∧ (∀ z, P (Q.basepoint z) = 0) ↔
      P ∈ Q.gammaDeltaPeriodicDomains := by
  simp only [isGammaDeltaDomainBetween_iff, sub_self, Sum.elim_zero_zero,
    mem_gammaDeltaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff]
  constructor <;> intro h <;> simp_all

/-- A domain from a generator {lean}`u` of $`(\Sigma, \alpha, \delta)` to itself avoiding the
basepoints is exactly a periodic domain of $`(\Sigma, \alpha, \delta)`. -/
theorem isAlphaDeltaDomainBetween_self_iff :
    Q.IsAlphaDeltaDomainBetween u u P ∧ (∀ z, P (Q.basepoint z) = 0) ↔
      P ∈ Q.alphaDeltaPeriodicDomains := by
  simp only [isAlphaDeltaDomainBetween_iff, sub_self, Sum.elim_zero_zero,
    mem_alphaDeltaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff]
  constructor <;> intro h <;> simp_all

/-- Given a domain {lean}`D` from {lean}`x` to {lean}`x'` in $`(\Sigma, \alpha, \beta)`, another
domain {lean}`D'` is a domain from {lean}`x` to {lean}`x'` with the same basepoint multiplicities
exactly when $`D' - D` is a periodic domain of $`(\Sigma, \alpha, \beta)`. -/
theorem IsAlphaBetaDomainBetween.sub_mem_alphaBetaPeriodicDomains_iff
    {x x' : Q.alphaBeta.Generator} (hD : Q.IsAlphaBetaDomainBetween x x' D) :
    D' - D ∈ Q.alphaBetaPeriodicDomains ↔
      Q.IsAlphaBetaDomainBetween x x' D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) := by
  rw [isAlphaBetaDomainBetween_iff] at hD
  simp only [mem_alphaBetaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff,
    isAlphaBetaDomainBetween_iff, map_sub, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, Pi.sub_apply,
    sub_eq_zero, sub_zero]
  constructor <;> intro h <;> simp_all

/-- Given a domain {lean}`D` from {lean}`y` to {lean}`y'` in $`(\Sigma, \beta, \gamma)`, another
domain {lean}`D'` is a domain from {lean}`y` to {lean}`y'` with the same basepoint multiplicities
exactly when $`D' - D` is a periodic domain of $`(\Sigma, \beta, \gamma)`. -/
theorem IsBetaGammaDomainBetween.sub_mem_betaGammaPeriodicDomains_iff
    {y y' : Q.betaGamma.Generator} (hD : Q.IsBetaGammaDomainBetween y y' D) :
    D' - D ∈ Q.betaGammaPeriodicDomains ↔
      Q.IsBetaGammaDomainBetween y y' D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) := by
  rw [isBetaGammaDomainBetween_iff] at hD
  simp only [mem_betaGammaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff,
    isBetaGammaDomainBetween_iff, map_sub, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, Pi.sub_apply,
    sub_eq_zero, sub_zero]
  constructor <;> intro h <;> simp_all

/-- Given a domain {lean}`D` from {lean}`v` to {lean}`v'` in $`(\Sigma, \gamma, \delta)`, another
domain {lean}`D'` is a domain from {lean}`v` to {lean}`v'` with the same basepoint multiplicities
exactly when $`D' - D` is a periodic domain of $`(\Sigma, \gamma, \delta)`. -/
theorem IsGammaDeltaDomainBetween.sub_mem_gammaDeltaPeriodicDomains_iff
    {v v' : Q.gammaDelta.Generator} (hD : Q.IsGammaDeltaDomainBetween v v' D) :
    D' - D ∈ Q.gammaDeltaPeriodicDomains ↔
      Q.IsGammaDeltaDomainBetween v v' D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) := by
  rw [isGammaDeltaDomainBetween_iff] at hD
  simp only [mem_gammaDeltaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff,
    isGammaDeltaDomainBetween_iff, map_sub, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, Pi.sub_apply,
    sub_eq_zero, sub_zero]
  constructor <;> intro h <;> simp_all

/-- Given a domain {lean}`D` from {lean}`u` to {lean}`u'` in $`(\Sigma, \alpha, \delta)`, another
domain {lean}`D'` is a domain from {lean}`u` to {lean}`u'` with the same basepoint multiplicities
exactly when $`D' - D` is a periodic domain of $`(\Sigma, \alpha, \delta)`. -/
theorem IsAlphaDeltaDomainBetween.sub_mem_alphaDeltaPeriodicDomains_iff
    {u u' : Q.alphaDelta.Generator} (hD : Q.IsAlphaDeltaDomainBetween u u' D) :
    D' - D ∈ Q.alphaDeltaPeriodicDomains ↔
      Q.IsAlphaDeltaDomainBetween u u' D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) := by
  rw [isAlphaDeltaDomainBetween_iff] at hD
  simp only [mem_alphaDeltaPeriodicDomains_iff, mem_quadruplyPeriodicDomains_iff,
    isAlphaDeltaDomainBetween_iff, map_sub, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, Pi.sub_apply,
    sub_eq_zero, sub_zero]
  constructor <;> intro h <;> simp_all

/-- Every periodic domain of $`(\Sigma, \alpha, \beta)` is quadruply periodic. -/
theorem alphaBetaPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.alphaBetaPeriodicDomains ≤ Q.quadruplyPeriodicDomains :=
  inf_le_left

/-- Every periodic domain of $`(\Sigma, \beta, \gamma)` is quadruply periodic. -/
theorem betaGammaPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.betaGammaPeriodicDomains ≤ Q.quadruplyPeriodicDomains :=
  inf_le_left

/-- Every periodic domain of $`(\Sigma, \gamma, \delta)` is quadruply periodic. -/
theorem gammaDeltaPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.gammaDeltaPeriodicDomains ≤ Q.quadruplyPeriodicDomains :=
  inf_le_left

/-- Every periodic domain of $`(\Sigma, \alpha, \delta)` is quadruply periodic. -/
theorem alphaDeltaPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.alphaDeltaPeriodicDomains ≤ Q.quadruplyPeriodicDomains :=
  inf_le_left

/-- Every periodic domain of $`(\Sigma, \alpha, \gamma)` is quadruply periodic. -/
theorem alphaGammaPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.alphaGammaPeriodicDomains ≤ Q.quadruplyPeriodicDomains :=
  inf_le_left

/-- Every periodic domain of $`(\Sigma, \beta, \delta)` is quadruply periodic. -/
theorem betaDeltaPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.betaDeltaPeriodicDomains ≤ Q.quadruplyPeriodicDomains :=
  inf_le_left

variable (Q) in
/-- The sums of doubly periodic domains: the subgroup generated by the periodic domains of the six
Heegaard diagrams $`(\Sigma, \alpha, \beta)`, $`(\Sigma, \beta, \gamma)`,
$`(\Sigma, \gamma, \delta)`, $`(\Sigma, \alpha, \delta)`, $`(\Sigma, \alpha, \gamma)` and
$`(\Sigma, \beta, \delta)` of the quadruple. -/
def doublyPeriodicDomains : AddSubgroup (Region → ℤ) :=
  Q.alphaBetaPeriodicDomains ⊔ Q.betaGammaPeriodicDomains ⊔ Q.gammaDeltaPeriodicDomains ⊔
    Q.alphaDeltaPeriodicDomains ⊔ Q.alphaGammaPeriodicDomains ⊔ Q.betaDeltaPeriodicDomains

/-- A domain is a sum of doubly periodic domains exactly when it is the sum of a periodic domain
of each of the six Heegaard diagrams of the quadruple. -/
theorem mem_doublyPeriodicDomains_iff :
    P ∈ Q.doublyPeriodicDomains ↔ ∃ P₁ ∈ Q.alphaBetaPeriodicDomains,
      ∃ P₂ ∈ Q.betaGammaPeriodicDomains, ∃ P₃ ∈ Q.gammaDeltaPeriodicDomains,
        ∃ P₄ ∈ Q.alphaDeltaPeriodicDomains, ∃ P₅ ∈ Q.alphaGammaPeriodicDomains,
          ∃ P₆ ∈ Q.betaDeltaPeriodicDomains, P₁ + P₂ + P₃ + P₄ + P₅ + P₆ = P := by
  simp only [doublyPeriodicDomains, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, P₃, hP₃, rfl⟩, P₄, hP₄, rfl⟩, P₅, hP₅, rfl⟩,
      P₆, hP₆, rfl⟩
    exact ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, P₅, hP₅, P₆, hP₆, rfl⟩
  · rintro ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, P₄, hP₄, P₅, hP₅, P₆, hP₆, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨P₁, hP₁, P₂, hP₂, rfl⟩, P₃, hP₃, rfl⟩, P₄, hP₄, rfl⟩, P₅, hP₅, rfl⟩,
      P₆, hP₆, rfl⟩

/-- Every periodic domain of $`(\Sigma, \alpha, \beta)` is a sum of doubly periodic domains. -/
theorem alphaBetaPeriodicDomains_le_doublyPeriodicDomains :
    Q.alphaBetaPeriodicDomains ≤ Q.doublyPeriodicDomains :=
  le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left

/-- Every periodic domain of $`(\Sigma, \beta, \gamma)` is a sum of doubly periodic domains. -/
theorem betaGammaPeriodicDomains_le_doublyPeriodicDomains :
    Q.betaGammaPeriodicDomains ≤ Q.doublyPeriodicDomains :=
  le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left

/-- Every periodic domain of $`(\Sigma, \gamma, \delta)` is a sum of doubly periodic domains. -/
theorem gammaDeltaPeriodicDomains_le_doublyPeriodicDomains :
    Q.gammaDeltaPeriodicDomains ≤ Q.doublyPeriodicDomains :=
  le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left

/-- Every periodic domain of $`(\Sigma, \alpha, \delta)` is a sum of doubly periodic domains. -/
theorem alphaDeltaPeriodicDomains_le_doublyPeriodicDomains :
    Q.alphaDeltaPeriodicDomains ≤ Q.doublyPeriodicDomains :=
  le_sup_right.trans <| le_sup_left.trans le_sup_left

/-- Every periodic domain of $`(\Sigma, \alpha, \gamma)` is a sum of doubly periodic domains. -/
theorem alphaGammaPeriodicDomains_le_doublyPeriodicDomains :
    Q.alphaGammaPeriodicDomains ≤ Q.doublyPeriodicDomains :=
  le_sup_right.trans le_sup_left

/-- Every periodic domain of $`(\Sigma, \beta, \delta)` is a sum of doubly periodic domains. -/
theorem betaDeltaPeriodicDomains_le_doublyPeriodicDomains :
    Q.betaDeltaPeriodicDomains ≤ Q.doublyPeriodicDomains :=
  le_sup_right

/-- Every sum of doubly periodic domains is quadruply periodic. -/
theorem doublyPeriodicDomains_le_quadruplyPeriodicDomains :
    Q.doublyPeriodicDomains ≤ Q.quadruplyPeriodicDomains := by
  simp only [doublyPeriodicDomains, alphaBetaPeriodicDomains, betaGammaPeriodicDomains,
    gammaDeltaPeriodicDomains, alphaDeltaPeriodicDomains, alphaGammaPeriodicDomains,
    betaDeltaPeriodicDomains, sup_le_iff]
  exact ⟨⟨⟨⟨⟨inf_le_left, inf_le_left⟩, inf_le_left⟩, inf_le_left⟩, inf_le_left⟩, inf_le_left⟩

/-- Adding a sum of doubly periodic domains to a rectangle domain gives a rectangle domain with the
same corners and basepoint multiplicities. -/
theorem IsRectangleDomain.of_sub_mem_doublyPeriodicDomains (hD : Q.IsRectangleDomain x y v u D)
    (h : D' - D ∈ Q.doublyPeriodicDomains) :
    Q.IsRectangleDomain x y v u D' ∧ ∀ z, D' (Q.basepoint z) = D (Q.basepoint z) :=
  hD.sub_mem_quadruplyPeriodicDomains_iff.mp (doublyPeriodicDomains_le_quadruplyPeriodicDomains h)

/-- When every quadruply periodic domain is a sum of doubly periodic domains, two rectangle domains
with the same corners and basepoint multiplicities differ by a sum of doubly periodic domains. -/
theorem IsRectangleDomain.sub_mem_doublyPeriodicDomains_of_quadruplyPeriodicDomains_le
    (hle : Q.quadruplyPeriodicDomains ≤ Q.doublyPeriodicDomains)
    (hD : Q.IsRectangleDomain x y v u D) (hE : Q.IsRectangleDomain x y v u E)
    (hz : ∀ z, E (Q.basepoint z) = D (Q.basepoint z)) :
    E - D ∈ Q.doublyPeriodicDomains :=
  hle (hD.sub_mem_quadruplyPeriodicDomains_iff.mpr ⟨hE, hz⟩)

/-- In a singly pointed quadruple, a rectangle domain {lean}`E` with the corners of a rectangle
domain {lean}`D` differs from it by a sum of doubly periodic domains and copies of the whole
surface, when every quadruply periodic domain is a sum of doubly periodic domains: $`E - k \Sigma`
has the basepoint multiplicity of {lean}`D` for $`k = n_z(E) - n_z(D)`. -/
theorem IsRectangleDomain.sub_mem_doublyPeriodicDomains_sup_zmultiples_one
    [Subsingleton Basepoint] (hle : Q.quadruplyPeriodicDomains ≤ Q.doublyPeriodicDomains)
    (hD : Q.IsRectangleDomain x y v u D) (hE : Q.IsRectangleDomain x y v u E) :
    E - D ∈ Q.doublyPeriodicDomains ⊔ AddSubgroup.zmultiples 1 :=
  sub_mem_sup_zmultiples_one Q.basepoint (fun _ hD k => hD.add_zsmul_one k)
    (fun _ _ hD hE => hD.sub_mem_doublyPeriodicDomains_of_quadruplyPeriodicDomains_le hle hE) hD hE

end Periodic

section Admissible

variable {Q}

variable (Q) in
/-- A Heegaard quadruple region system is weakly admissible when every nonzero sum of doubly
periodic domains has both positive and negative coefficients. -/
def WeaklyAdmissible : Prop :=
  ∀ P ∈ Q.doublyPeriodicDomains, P ≠ 0 → (∃ r, 0 < P r) ∧ ∃ r, P r < 0

/-- A quadruple is weakly admissible exactly when its only nonnegative sum of doubly periodic
domains is zero. -/
theorem weaklyAdmissible_iff :
    Q.WeaklyAdmissible ↔ ∀ P ∈ Q.doublyPeriodicDomains, 0 ≤ P → P = 0 :=
  Q.doublyPeriodicDomains.forall_exists_pos_and_neg_iff_forall_nonneg_eq_zero

variable (Q) in
/-- A quadruple is weakly admissible exactly when its regions carry strictly positive areas $`A` for
which every sum of doubly periodic domains has signed area $`\sum_r A(r) \cdot P(r)` equal to zero.
-/
theorem weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero [Fintype Region] :
    Q.WeaklyAdmissible ↔
      ∃ A : Region → ℝ, (∀ r, 0 < A r) ∧
        ∀ P ∈ Q.doublyPeriodicDomains, ∑ r, A r * P r = 0 :=
  weaklyAdmissible_iff.trans
    (Q.doublyPeriodicDomains.exists_pos_sum_mul_intCast_eq_zero_iff (K := ℝ)).symm

/-- In a weakly admissible quadruple with finitely many regions, each class $`D_0 + P`, with $`P`
ranging over the sums of doubly periodic domains, contains only finitely many nonnegative domains.
When {lean}`D₀` is a rectangle domain, these are rectangle domains with the corners and basepoint
multiplicities of {lean}`D₀` ({name}`IsRectangleDomain.of_sub_mem_doublyPeriodicDomains`). -/
theorem WeaklyAdmissible.finite_setOf_nonneg_sub_mem [Finite Region] (hQ : Q.WeaklyAdmissible)
    (D₀ : Region → ℤ) :
    {D : Region → ℤ | 0 ≤ D ∧ D - D₀ ∈ Q.doublyPeriodicDomains}.Finite :=
  (AddSubgroup.finite_setOf_nonneg_sub_mem_iff _).mpr (weaklyAdmissible_iff.mp hQ) D₀

/-- *Finiteness of the nonnegative rectangle domains.* In a weakly admissible quadruple whose
quadruply periodic domains are sums of doubly periodic domains, only finitely many nonnegative
rectangle domains have given corners {lean}`x`, {lean}`y`, {lean}`v`, {lean}`u` and given
multiplicities {lean}`m` at the basepoints. No condition on the Maslov index is needed. -/
theorem WeaklyAdmissible.finite_setOf_isRectangleDomain_basepoint_eq_nonneg [Finite Region]
    (hQ : Q.WeaklyAdmissible) (hle : Q.quadruplyPeriodicDomains ≤ Q.doublyPeriodicDomains)
    (x : Q.alphaBeta.Generator) (y : Q.betaGamma.Generator) (v : Q.gammaDelta.Generator)
    (u : Q.alphaDelta.Generator) (m : Basepoint → ℤ) :
    {D : Region → ℤ | Q.IsRectangleDomain x y v u D ∧ (∀ z, D (Q.basepoint z) = m z) ∧
      0 ≤ D}.Finite := by
  rcases Set.eq_empty_or_nonempty {D : Region → ℤ | Q.IsRectangleDomain x y v u D ∧
      (∀ z, D (Q.basepoint z) = m z) ∧ 0 ≤ D} with h | ⟨D₀, hD₀, hz₀, -⟩
  · rw [h]
    exact Set.finite_empty
  refine (hQ.finite_setOf_nonneg_sub_mem D₀).subset ?_
  rintro D ⟨hD, hz, hD0⟩
  exact ⟨hD0, hD₀.sub_mem_doublyPeriodicDomains_of_quadruplyPeriodicDomains_le hle hD
    fun z => by rw [hz z, hz₀ z]⟩

variable (Q) in
/-- A quadruple with finitely many regions is weakly admissible exactly when each class $`D_0 + P`,
with $`P` ranging over the sums of doubly periodic domains, contains only finitely many nonnegative
domains. -/
theorem weaklyAdmissible_iff_forall_finite_setOf_nonneg_sub_mem [Finite Region] :
    Q.WeaklyAdmissible ↔
      ∀ D₀ : Region → ℤ, {D : Region → ℤ | 0 ≤ D ∧ D - D₀ ∈ Q.doublyPeriodicDomains}.Finite := by
  rw [weaklyAdmissible_iff, AddSubgroup.finite_setOf_nonneg_sub_mem_iff]

end Admissible

end HeegaardQuadrupleRegionSystem

end TauCeti
