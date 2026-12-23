/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Basic
public import TauCeti.Analysis.Sobolev.Local.Multiplication
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import scripts.DocRoles

set_option doc.verso true

/-!
# The differentiated Cauchy–Riemann system with Sobolev coefficients

Write $`z = s + i t` on $`\mathbb{C}` and consider the operator
$`\xi \mapsto \partial_s \xi + J \partial_t \xi + S \xi` for coefficient fields $`J, S` mapping
$`\mathbb{C}` to continuous $`\mathbb{R}`-linear endomorphisms of $`V` on a finite-dimensional real
normed space $`V`, where, for a weak derivative $`D\xi` of $`\xi`,
$`\partial_s \xi = D\xi(\cdot)(1)` and $`\partial_t \xi = D\xi(\cdot)(I)`. Interior regularity for
this operator is proved by induction on the order (McDuff–Salamon, Proposition B.4.9, Steps 2 and
3): the pair $`\Xi = (\partial_s \xi, \partial_t \xi)` solves a system of the same shape,

$`\partial_s \Xi + J_2 \partial_t \Xi + S_2 \Xi = (\partial_s \eta - (\partial_s S) \xi, \partial_t \eta - (\partial_t S) \xi)`,

with $`J_2 = \operatorname{diag}(J, J)` and
$`S_2 = \begin{pmatrix} S & \partial_s J \\ 0 & S + \partial_t J \end{pmatrix}`. The classical
computation for $`C^2` maps is
{name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Examples")}`TauCeti.crOperator_differentiated_system`.
This file proves the strong form for Sobolev data: for $`p > 2`, $`1 < q \le p`,
$`J, S \in W^{1,p}_{\mathrm{loc}}`, $`\xi \in W^{2,q}_{\mathrm{loc}}` and
$`\eta \in W^{1,q}_{\mathrm{loc}}` with $`\partial_s \xi + J \partial_t \xi + S \xi = \eta` almost
everywhere on an open $`\Omega`, the pair $`\Xi` is in $`W^{1,q}_{\mathrm{loc}}` and every weak
derivative of $`\Xi` satisfies the differentiated system almost everywhere on $`\Omega`. The
products $`J \partial_t \xi` and $`S \xi` are differentiated by the weak Leibniz rule for mixed
exponents, and the mixed second weak derivatives of $`\xi` commute. Regularity of $`\xi` beyond
$`W^{2,q}_{\mathrm{loc}}` is not needed for the identity, so this covers every order $`k \ge 2` of
the induction.

The coefficients of the new system inherit the regularity the induction needs: $`J_2` has the
regularity of $`J`, and $`S_2` is in $`W^{k,p}_{\mathrm{loc}}` as soon as
$`S \in W^{k,p}_{\mathrm{loc}}` and $`J \in W^{k+1,p}_{\mathrm{loc}}`. The right side is locally
$`L^q`. Its higher regularity is a question about mixed-exponent products of higher order and is not
addressed here.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.memWkpLoc_partials_of_hasWeakFDerivOn`:
  $`\Xi = (\partial_s \xi, \partial_t \xi) \in W^{k,q}_{\mathrm{loc}}` for
  $`\xi \in W^{k+1,q}_{\mathrm{loc}}`.
* {forward}`TauCeti.ae_differentiated_cauchyRiemann`: the differentiated system, almost everywhere.
* {forward}`TauCeti.MemWkpLoc.differentiatedCRCoefficient`: the regularity of $`S_2`.
* {forward}`TauCeti.memLpLoc_differentiatedCR_rightSide`: the right side is locally $`L^q`.
* {forward}`TauCeti.ae_differentiated_cauchyRiemann_const`: for a constant coefficient $`J` and
  $`S = 0`, the system is the original operator applied to each component of $`\Xi`.

The coefficient $`S_2` is {name}`TauCeti.differentiatedCRCoefficient`, and
{name}`TauCeti.differentiatedCRCoefficient_ne_prodMap` shows $`S_2 \ne \operatorname{diag}(S, S)` as
soon as $`\partial_s J \ne 0`. The regularity of $`J_2` is {name}`TauCeti.MemWkpLoc.prodMap`, and
$`J_2^2 = -1` whenever $`J^2 = -1` is
{name (scope := "TauCeti.Analysis.Normed.Operator.Basic")}`TauCeti.prodMap_mul_self_eq_neg_one`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Proposition B.4.9.
-/

public noncomputable section

open Complex MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {Ω : Opens ℂ} {k : ℕ}

/-- *The partial derivatives of a $`W^{k+1,q}_{\mathrm{loc}}` map.* For a weak derivative {lean}`Dξ`
of $`\xi \in W^{k+1,q}_{\mathrm{loc}}`, the pair
$`\Xi = (\partial_s \xi, \partial_t \xi) = (D\xi(\cdot)(1), D\xi(\cdot)(I))` is in
$`W^{k,q}_{\mathrm{loc}}`. -/
theorem MemWkpLoc.memWkpLoc_partials_of_hasWeakFDerivOn {q : ℝ≥0∞} {ξ : ℂ → V}
    {Dξ : ℂ → ℂ →L[ℝ] V} (hξ : MemWkpLoc q Ω (k + 1) ξ) (hDξ : HasWeakFDerivOn volume Ω ξ Dξ) :
    MemWkpLoc q Ω k (fun z => (Dξ z 1, Dξ z I)) := by
  have := hξ.completeSpace
  have h := hξ.memWkpLoc_of_hasWeakFDerivOn hDξ
  exact (h.clm_comp (ContinuousLinearMap.apply ℝ V 1)).prodMk
    (h.clm_comp (ContinuousLinearMap.apply ℝ V I))

/-- *The differentiated system.* Let $`p > 2` and $`1 < q \le p`. Let
$`J, S \in W^{1,p}_{\mathrm{loc}}(\Omega)` have weak derivatives {lean}`DJ`, {lean}`DS`, let
$`\xi \in W^{2,q}_{\mathrm{loc}}(\Omega)` have weak derivative {lean}`Dξ`, and let {lean}`η` have
weak derivative {lean}`Dη`. If $`\partial_s \xi + J \partial_t \xi + S \xi = \eta` almost everywhere
on {lean}`Ω`, then every weak derivative {lean}`DΞ` of $`\Xi = (\partial_s \xi, \partial_t \xi)`
satisfies, almost everywhere on {lean}`Ω`,
$`\partial_s \Xi + J_2 \partial_t \Xi + S_2 \Xi = (\partial_s \eta - (\partial_s S) \xi, \partial_t \eta - (\partial_t S) \xi)`,
with $`J_2 = \operatorname{diag}(J, J)` and $`S_2` the function
{lean}`fun z => TauCeti.differentiatedCRCoefficient (S z) (DJ z)`. Such a {lean}`DΞ` exists by
{name}`TauCeti.MemWkpLoc.memWkpLoc_partials_of_hasWeakFDerivOn`. -/
theorem ae_differentiated_cauchyRiemann [FiniteDimensional ℝ V] {p q : ℝ≥0} (hp : 2 < p)
    (hq : 1 < q) (hqp : q ≤ p)
    {J S : ℂ → V →L[ℝ] V} {DJ DS : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}
    {Dξ Dη : ℂ → ℂ →L[ℝ] V} {DΞ : ℂ → ℂ →L[ℝ] V × V}
    (hJ : MemWkpLoc p Ω 1 J) (hDJ : HasWeakFDerivOn volume Ω J DJ)
    (hS : MemWkpLoc p Ω 1 S) (hDS : HasWeakFDerivOn volume Ω S DS)
    (hξ : MemWkpLoc q Ω 2 ξ) (hDξ : HasWeakFDerivOn volume Ω ξ Dξ)
    (hDη : HasWeakFDerivOn volume Ω η Dη)
    (heq : ∀ᵐ z ∂volume.restrict Ω, Dξ z 1 + J z (Dξ z I) + S z (ξ z) = η z)
    (hDΞ : HasWeakFDerivOn volume Ω (fun z => (Dξ z 1, Dξ z I)) DΞ) :
    ∀ᵐ z ∂volume.restrict Ω, DΞ z 1 + (J z).prodMap (J z) (DΞ z I) +
        differentiatedCRCoefficient (S z) (DJ z) (Dξ z 1, Dξ z I) =
      (Dη z 1 - DS z 1 (ξ z), Dη z I - DS z I (ξ z)) := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hq.le.trans hqp⟩
  have hDξ1 : MemWkpLoc q Ω 1 Dξ := hξ.memWkpLoc_of_hasWeakFDerivOn hDξ
  obtain ⟨D2, hD2, hD2q⟩ := hDξ1.exists_weakFDeriv_of_isOpen
  rw [memWkpLoc_zero_iff] at hD2q
  -- The partial derivatives `z ↦ Dξ z v` have weak derivatives `w ↦ D2 z w v`.
  have hpart (v : ℂ) : HasWeakFDerivOn volume Ω (fun z => Dξ z v)
      (fun z => (ContinuousLinearMap.apply ℝ V v).comp (D2 z)) :=
    hD2.clm_comp (ContinuousLinearMap.apply ℝ V v)
  have hpartLp (v : ℂ) : MemLpLoc q Ω (fun z => Dξ z v) :=
    hDξ1.memLpLoc.clm_comp (ContinuousLinearMap.apply ℝ V v)
  have hpartDLp (v : ℂ) :
      MemLpLoc q Ω (fun z => (ContinuousLinearMap.apply ℝ V v).comp (D2 z)) :=
    hD2q.clm_comp (ContinuousLinearMap.compL ℝ ℂ (ℂ →L[ℝ] V) V (ContinuousLinearMap.apply ℝ V v))
  -- The mixed second weak derivatives of `ξ` commute.
  have hsymm : (fun z => D2 z I 1) =ᵐ[volume.restrict Ω] fun z => D2 z 1 I :=
    ((hDξ.hasWeakLineDerivOn 1).comm ((hpart 1).hasWeakLineDerivOn I)
      (hDξ.hasWeakLineDerivOn I)).ae_eq ((hpart I).hasWeakLineDerivOn 1)
  -- The weak Leibniz rule for `J ∂_t ξ` and `S ξ`.
  have hJξ := hDJ.bilin_of_finrank_lt (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (by simpa using hp)
    hq hqp
    ((hJ.memLpLoc_of_holderTriple hp le_rfl).mono_exponent le_top)
    (hJ.memLpLoc_of_hasWeakFDerivOn hDJ) (hpart I) (hpartLp I) (hpartDLp I)
  have hSξ := hDS.bilin_of_finrank_lt (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (by simpa using hp)
    hq hqp
    ((hS.memLpLoc_of_holderTriple hp le_rfl).mono_exponent le_top)
    (hS.memLpLoc_of_hasWeakFDerivOn hDS) hDξ hξ.memLpLoc hDξ1.memLpLoc
  -- Differentiating the equation.
  have hsum := (((hpart 1).add hJξ).add hSξ).congr_ae (heq.mono fun z hz => by simpa using hz)
  have hη := hsum.ae_eq hDη
  have hΞ := hDΞ.ae_eq ((hpart 1).prodMk (hpart I))
  filter_upwards [hη, hΞ, hsymm] with z h1 h2 h3
  -- The `∂_s` and `∂_t` components of the differentiated equation.
  have e1 : D2 z 1 1 + (DJ z 1 (Dξ z I) + J z (D2 z 1 I)) + (DS z 1 (ξ z) + S z (Dξ z 1)) =
      Dη z 1 := by
    simpa using congr($h1 1)
  have eI : D2 z I 1 + (DJ z I (Dξ z I) + J z (D2 z I I)) + (DS z I (ξ z) + S z (Dξ z I)) =
      Dη z I := by
    simpa using congr($h1 I)
  rw [h2]
  ext
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      Prod.mk_add_mk, differentiatedCRCoefficient_apply, h3]
    rw [← e1]
    abel
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      Prod.mk_add_mk, differentiatedCRCoefficient_apply, ← h3]
    rw [← eI]
    abel

/-- *Regularity of $`S_2`.* If $`S \in W^{k,p}_{\mathrm{loc}}(\Omega)` and
$`J \in W^{k+1,p}_{\mathrm{loc}}(\Omega)` with weak derivative {lean}`DJ`, then
$`S_2 = \begin{pmatrix} S & \partial_s J \\ 0 & S + \partial_t J \end{pmatrix}` is in
$`W^{k,p}_{\mathrm{loc}}(\Omega)`. For $`S \in W^{m,p}_{\mathrm{loc}}` and
$`J \in W^{\ell,p}_{\mathrm{loc}}` this gives $`S_2 \in W^{\min(m, \ell - 1),p}_{\mathrm{loc}}`
after lowering the orders with {name}`TauCeti.MemWkpLoc.of_le`. -/
theorem MemWkpLoc.differentiatedCRCoefficient [CompleteSpace V] {p : ℝ≥0∞} {J S : ℂ → V →L[ℝ] V}
    {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} (hS : MemWkpLoc p Ω k S) (hJ : MemWkpLoc p Ω (k + 1) J)
    (hDJ : HasWeakFDerivOn volume Ω J DJ) :
    MemWkpLoc p Ω k (fun z => TauCeti.differentiatedCRCoefficient (S z) (DJ z)) := by
  simpa using (hS.prodMk (hJ.memWkpLoc_of_hasWeakFDerivOn hDJ)).clm_comp
    differentiatedCRCoefficientL

/-- *The right side of the differentiated system is locally $`L^q`.* For $`p > 2`, $`1 \le q \le p`,
$`S \in W^{1,p}_{\mathrm{loc}}(\Omega)` with weak derivative {lean}`DS` and
$`\xi, \eta \in W^{1,q}_{\mathrm{loc}}(\Omega)` with {lean}`η` having weak derivative {lean}`Dη`,
the map $`(\partial_s \eta - (\partial_s S) \xi, \partial_t \eta - (\partial_t S) \xi)` is in
$`L^q_{\mathrm{loc}}(\Omega)`. -/
theorem memLpLoc_differentiatedCR_rightSide [FiniteDimensional ℝ V] {p q : ℝ≥0} (hp : 2 < p)
    (hq : 1 ≤ q) (hqp : q ≤ p)
    {S : ℂ → V →L[ℝ] V} {DS : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V} {Dη : ℂ → ℂ →L[ℝ] V}
    (hS : MemWkpLoc p Ω 1 S) (hDS : HasWeakFDerivOn volume Ω S DS) (hξ : MemWkpLoc q Ω 1 ξ)
    (hη : MemWkpLoc q Ω 1 η) (hDη : HasWeakFDerivOn volume Ω η Dη) :
    MemLpLoc q Ω (fun z => (Dη z 1 - DS z 1 (ξ z), Dη z I - DS z I (ξ z))) := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  have hDSp := hS.memLpLoc_of_hasWeakFDerivOn hDS
  have hDηq := hη.memLpLoc_of_hasWeakFDerivOn hDη
  have hcomp (v : ℂ) : MemLpLoc q Ω (fun z => Dη z v - DS z v (ξ z)) :=
    (hDηq.clm_comp (ContinuousLinearMap.apply ℝ V v)).sub
      (MemLpLoc.bilin_of_memWkpLoc (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hp hqp
        (hDSp.clm_comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) v)) hξ)
  exact memWkpLoc_zero_iff.1
    ((memWkpLoc_zero_iff.2 (hcomp 1)).prodMk (memWkpLoc_zero_iff.2 (hcomp I)))

/-- *Check: the constant case.* For a constant structure $`J = A` and $`S = 0`, the differentiated
system is the original operator $`\partial_s + A \partial_t` applied to each component of
$`\Xi = (\partial_s \xi, \partial_t \xi)`: every weak derivative {lean}`DΞ` of $`\Xi` satisfies
$`\partial_s \Xi + \operatorname{diag}(A, A) \partial_t \Xi = (\partial_s \eta, \partial_t \eta)`
almost everywhere on {lean}`Ω`. -/
theorem ae_differentiated_cauchyRiemann_const {q : ℝ≥0∞}
    (A : V →L[ℝ] V) {ξ η : ℂ → V} {Dξ Dη : ℂ → ℂ →L[ℝ] V} {DΞ : ℂ → ℂ →L[ℝ] V × V}
    (hξ : MemWkpLoc q Ω 2 ξ) (hDξ : HasWeakFDerivOn volume Ω ξ Dξ)
    (hDη : HasWeakFDerivOn volume Ω η Dη)
    (heq : ∀ᵐ z ∂volume.restrict Ω, Dξ z 1 + A (Dξ z I) = η z)
    (hDΞ : HasWeakFDerivOn volume Ω (fun z => (Dξ z 1, Dξ z I)) DΞ) :
    ∀ᵐ z ∂volume.restrict Ω, DΞ z 1 + A.prodMap A (DΞ z I) = (Dη z 1, Dη z I) := by
  have := hξ.completeSpace
  obtain ⟨D2, hD2, -⟩ := (hξ.memWkpLoc_of_hasWeakFDerivOn hDξ).exists_weakFDeriv_of_isOpen
  -- The partial derivatives `z ↦ Dξ z v` have weak derivatives `w ↦ D2 z w v`.
  have hpart (v : ℂ) : HasWeakFDerivOn volume Ω (fun z => Dξ z v)
      (fun z => (ContinuousLinearMap.apply ℝ V v).comp (D2 z)) :=
    hD2.clm_comp (ContinuousLinearMap.apply ℝ V v)
  -- The mixed second weak derivatives of `ξ` commute.
  have hsymm : (fun z => D2 z I 1) =ᵐ[volume.restrict Ω] fun z => D2 z 1 I :=
    ((hDξ.hasWeakLineDerivOn 1).comm ((hpart 1).hasWeakLineDerivOn I)
      (hDξ.hasWeakLineDerivOn I)).ae_eq ((hpart I).hasWeakLineDerivOn 1)
  -- Differentiating the equation through the constant operator `A`.
  have hη := (((hpart 1).add ((hpart I).clm_comp A)).congr_ae heq).ae_eq hDη
  have hΞ := hDΞ.ae_eq ((hpart 1).prodMk (hpart I))
  filter_upwards [hη, hΞ, hsymm] with z h1 h2 h3
  have e1 : D2 z 1 1 + A (D2 z 1 I) = Dη z 1 := by simpa using congr($h1 1)
  have eI : D2 z I 1 + A (D2 z I I) = Dη z I := by simpa using congr($h1 I)
  rw [h2]
  ext
  · simpa [h3] using e1
  · simpa [← h3] using eI

end TauCeti
