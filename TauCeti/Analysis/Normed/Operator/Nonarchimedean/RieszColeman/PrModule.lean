/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.Decomposition
import TauCeti.RingTheory.Polynomial.Resultant.Coleman
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Riesz–Coleman projections on modules with property (Pr)

Over a complete ultrametric norm-one Tate commutative ring $`R`, a Banach module $`M` with property
$`(\Pr)` is a continuous linear retract $`r \circ i = id` of a model space $`C_0(J, R)`. Both the
Fredholm series $`H_u = \det(1 - T(u))` of a $`(\Pr)`-compact operator $`u`, a continuous
$`R`-linear map from $`M` to itself ({name}`ContinuousLinearMap.IsPrCompact.charPowerSeries_eq`) and
Riesz–Coleman projections
({name}`ContinuousLinearMap.IsRieszColemanProjection.comp_comp_of_retract`) transport along such a
retract. Consequently, every coprime polynomial factorisation

  $`H_u = Q \cdot S`

into a polynomial $`Q : R[X]` with the leading coefficient of $`Q` a unit and an entire power series
$`S` coprime to $`Q` in the subring {name}`PowerSeries.IsEntire.subring` of entire power series over
$`R` yields a unique Riesz–Coleman projector $`E` on $`M`
({forward}`ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection`).

When the leading coefficient of $`Q` is a unit, $`E` factors through $`u` and is therefore itself
$`(\Pr)`-compact ({forward}`ContinuousLinearMap.IsRieszColemanProjection.isPrCompact`), so its range
$`\ker Q\cdot(u)` is a finitely generated projective $`R`-module of constant stalk rank $`\deg Q` on
$`\operatorname{Spec} R` (and of dimension $`\deg Q` over a complete ultrametric field). Moreover,
extending $`E` back to $`C_0(J, R)` recovers the model-space Riesz–Coleman projector
$`E' = i \circ E \circ r`
({name}`ContinuousLinearMap.IsRieszColemanProjection.comp_comp_eq_of_retract`), identifying
$`\operatorname{range} E` topologically and linearly with $`\operatorname{range} E'`
({name}`ContinuousLinearMap.IsRieszColemanProjection.rangeEquivOfRetract`) and transporting the
Fredholm factors $`H_{uE} = C(\operatorname{Ring.inverse}(Q(0))) \cdot Q`,
$`H_{u(1-E)} = C(Q(0)) \cdot S`, the restricted Fredholm series
$`H_{u|_{\operatorname{range} E}} = C(\operatorname{Ring.inverse}(Q(0))) \cdot Q`,
$`H_{u|_{\ker E}} = C(Q(0)) \cdot S`, and
$`\det(1 - X\,u|_{\operatorname{range} E}) = C(\operatorname{Ring.inverse}(Q(0))) \cdot Q` to $`M`
(simplifying to $`Q` and $`S` when $`Q(0) = 1`).

## Main results

* {forward}`ContinuousLinearMap.IsRieszColemanProjection.isPrCompact`: when the leading coefficient
  of $`Q` is a unit, Riesz–Coleman projections of $`(\Pr)`-compact operators are $`(\Pr)`-compact.
* {forward}`ContinuousLinearMap.IsRieszColemanProjection.finite_range_of_isPrCompact`,
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.projective_range_of_isPrCompact`,
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.finite_ker_aeval_reverse_of_isPrCompact`,
  and
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.projective_ker_aeval_reverse_of_isPrCompact`:
  when the leading coefficient of $`Q` is a unit, $`\operatorname{range} E = \ker Q^{*}(u)` is
  finitely generated and projective over $`R`.
* {forward}`ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection`: existence of the
  Riesz–Coleman projection on modules with property $`(\Pr)` for a coprime factorisation
  $`H_u = Q \cdot S`.
* {forward}`ContinuousLinearMap.IsRieszColemanProjection.rankAtStalk_range_of_isPrCompact`,
  {forward}`ContinuousLinearMap.IsPrCompact.rankAtStalk_ker_aeval_reverse`,
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.finrank_range_of_isPrCompact`, and
  {forward}`ContinuousLinearMap.IsPrCompact.finrank_ker_aeval_reverse`: constant stalk rank
  $`\deg Q` on $`\operatorname{Spec} R` and dimension $`\deg Q` over a field.
* {forward}`ContinuousLinearMap.IsRieszColemanProjection.charPowerSeries_mul_of_isPrCompact`,
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.charPowerSeries_mul_one_sub_of_isPrCompact`,
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.charPowerSeries_restrict_range_of_isPrCompact`,
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.charPowerSeries_restrict_ker_of_isPrCompact`,
  and
  {forward}`ContinuousLinearMap.IsRieszColemanProjection.projectiveCharpolyRev_restrict_range_of_isPrCompact`
  give
  $`H_{uE} = H_{u|_{\operatorname{range} E}} = C(\operatorname{Ring.inverse}(Q(0))) \cdot Q`,
  $`H_{u(1-E)} = H_{u|_{\ker E}} = C(Q(0)) \cdot S`, and
  $`\det(1 - X\,u|_{\operatorname{range} E}) = C(\operatorname{Ring.inverse}(Q(0))) \cdot Q`
  (simplifying to $`Q` and $`S` when $`Q(0) = 1`).

## References

* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127* (1997),
  417–479, Appendix A, A4.
* C. Johansson and J. Newton, _Extended eigenvarieties for overconvergent cohomology_,
  arXiv:1604.07739, §2.2.
* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §7.
-/

public section

open Polynomial
open PowerSeries (IsEntire)
open scoped PowerSeries ZeroAtInfty TauCeti.RingOpNorm

namespace ContinuousLinearMap

section Compact

variable {R M : Type*} [NormedCommRing R] [IsUltrametricDist R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]
  {u E : M →L[R] M} {Q : R[X]}

/-- A Riesz–Coleman projection of a $`(\Pr)`-compact endomorphism is $`(\Pr)`-compact whenever
{lean}`Q.leadingCoeff` is a unit. -/
theorem IsRieszColemanProjection.isPrCompact (hE : IsRieszColemanProjection u Q E)
    (hQ : IsUnit Q.leadingCoeff) (hu : u.IsPrCompact) : E.IsPrCompact := by
  rw [← hE.mul_smul_aeval_divX_reverse_mul hQ]
  simpa only [mul_def] using hu.comp_clm _ hu.hasPr_source

variable [CompleteSpace R]

/-- On a module with property $`(\Pr)`, when {lean}`Q.leadingCoeff` is a unit, the range of a
Riesz–Coleman projection of a $`(\Pr)`-compact operator is finitely generated. -/
theorem IsRieszColemanProjection.finite_range_of_isPrCompact
    (hE : IsRieszColemanProjection u Q E) (hQ : IsUnit Q.leadingCoeff) (hu : u.IsPrCompact) :
    Module.Finite R E.range :=
  (hE.isPrCompact hQ hu).finite_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem

/-- On a module with property $`(\Pr)`, when {lean}`Q.leadingCoeff` is a unit, the range of a
Riesz–Coleman projection of a $`(\Pr)`-compact operator is projective over the coefficient ring. -/
theorem IsRieszColemanProjection.projective_range_of_isPrCompact
    (hE : IsRieszColemanProjection u Q E) (hQ : IsUnit Q.leadingCoeff) (hu : u.IsPrCompact) :
    Module.Projective R E.range :=
  (hE.isPrCompact hQ hu).projective_range_of_isIdempotentElem
    hE.toIsSpectralProjection.isIdempotentElem

/-- On a module with property $`(\Pr)`, when {lean}`Q.leadingCoeff` is a unit, $`\ker Q\cdot(u)` for
a Riesz–Coleman projection of a $`(\Pr)`-compact operator is finitely generated. -/
theorem IsRieszColemanProjection.finite_ker_aeval_reverse_of_isPrCompact
    (hE : IsRieszColemanProjection u Q E) (hQ : IsUnit Q.leadingCoeff) (hu : u.IsPrCompact) :
    Module.Finite R (Polynomial.aeval u Q.reverse : M →L[R] M).ker := by
  rw [← hE.toIsSpectralProjection.range_eq_ker_spectral]
  exact hE.finite_range_of_isPrCompact hQ hu

/-- On a module with property $`(\Pr)`, when {lean}`Q.leadingCoeff` is a unit, $`\ker Q\cdot(u)` for
a Riesz–Coleman projection of a $`(\Pr)`-compact operator is projective over the coefficient ring.
-/
theorem IsRieszColemanProjection.projective_ker_aeval_reverse_of_isPrCompact
    (hE : IsRieszColemanProjection u Q E) (hQ : IsUnit Q.leadingCoeff) (hu : u.IsPrCompact) :
    Module.Projective R (Polynomial.aeval u Q.reverse : M →L[R] M).ker := by
  rw [← hE.toIsSpectralProjection.range_eq_ker_spectral]
  exact hE.projective_range_of_isPrCompact hQ hu

end Compact

section KerRank

universe u

variable {R : Type*} {M : Type u} [NormedCommRing R] [IsUltrametricDist R]
  [CompleteSpace R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup M] [Module R M] [ContinuousConstSMul R M]

/-- *Constant stalk rank of $`\ker Q\cdot(u)` on a module with property $`(\Pr)`.* For a
$`(\Pr)`-compact operator {lean}`u` with a coprime factorisation $`H_u = Q \cdot S`, where
{lean}`IsUnit Q.leadingCoeff` and {lean}`S` is entire, the kernel $`\ker Q\cdot(u)` has rank
{lean}`Q.natDegree` at every prime ideal of {lean}`R`. -/
theorem IsPrCompact.rankAtStalk_ker_aeval_reverse {u : M →L[R] M} (hu : u.IsPrCompact)
    {Q : R[X]} {S : R⟦X⟧} (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩)
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (Polynomial.aeval u Q.reverse : M →L[R] M).ker p =
      Q.natDegree := by
  classical
  obtain ⟨J, _, _, i, r, hri⟩ := (TauCeti.hasPr_def R M).mp hu.hasPr_source
  have hv := hu.isRowCompact_comp i r
  rw [hu.charPowerSeries_eq hri] at hQS
  have heq := (ContinuousLinearMap.kerAevalEquivOfRetract hri u (P := Q.reverse)
    (by simpa only [coeff_zero_reverse] using hQ)).toLinearEquiv
  have hrank : Module.rankAtStalk (R := R) (Polynomial.aeval u Q.reverse : M →L[R] M).ker =
      Module.rankAtStalk (R := R)
        (Polynomial.aeval (i.comp (u.comp r)) Q.reverse : C₀(J, R) →L[R] C₀(J, R)).ker := by
    let : AddCommGroup (Polynomial.aeval u Q.reverse : M →L[R] M).ker := inferInstance
    let : AddCommGroup (Polynomial.aeval (i.comp (u.comp r)) Q.reverse :
      C₀(J, R) →L[R] C₀(J, R)).ker := inferInstance
    exact Module.rankAtStalk_eq_of_equiv heq.symm
  rw [hrank]
  exact hv.rankAtStalk_ker_aeval_reverse hQ hS hQS hcop p

end KerRank

section RetractHelper

universe u

variable {R : Type*} {M : Type u} [NormedCommRing R] [IsUltrametricDist R]
  [CompleteSpace R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup M] [Module R M]

/-- Packages a $`(\Pr)` retract presentation $`r \circ i = id` of {lean}`M` into a model space
$`C_0(J, R)` together with the row-compact extension $`i \circ u \circ r`, its Fredholm
factorisation, and its explicit Riesz–Coleman projection. -/
private theorem exists_retract_isRieszColemanProjection {u : M →L[R] M} (hu : u.IsPrCompact)
    {Q : R[X]} {S : R⟦X⟧} (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    ∃ (J : Type u) (_ : TopologicalSpace J) (_ : DiscreteTopology J) (_ : DecidableEq J)
      (i : M →L[R] C₀(J, R)) (r : C₀(J, R) →L[R] M),
      r.comp i = .id R M ∧
      (i.comp (u.comp r)).IsRowCompact ∧
      (i.comp (u.comp r)).matrixCoeff.charPowerSeries = (Q : R⟦X⟧) * S ∧
      IsRieszColemanProjection (i.comp (u.comp r)) Q
        ((i.comp (u.comp r)).rieszColemanProjection Q) := by
  classical
  obtain ⟨J, _, _, i, r, hri⟩ := (TauCeti.hasPr_def R M).mp hu.hasPr_source
  have hv := hu.isRowCompact_comp i r
  rw [hu.charPowerSeries_eq hri] at hQS
  exact ⟨J, inferInstance, inferInstance, inferInstance, i, r, hri, hv, hQS,
    hv.isRieszColemanProjection_rieszColemanProjection hQ hS hQS hcop⟩

end RetractHelper

section Decomposition

variable {R : Type*} {M : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [CompleteSpace R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]

/-- *The Riesz–Coleman projection at a coprime polynomial factor on $`(\Pr)` modules.* Let {lean}`u`
be a $`(\Pr)`-compact endomorphism of {lean}`M`, and suppose $`H_u = Q \cdot S` where
{lean}`Q.leadingCoeff` is a unit, {lean}`S` is entire, and {lean}`Q`, {lean}`S` are coprime entire
series. Then {lean}`u` admits a Riesz–Coleman projection for {lean}`Q`. -/
theorem IsPrCompact.exists_isRieszColemanProjection {u : M →L[R] M} (hu : u.IsPrCompact)
    {Q : R[X]} {S : R⟦X⟧} (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    ∃ E : M →L[R] M, IsRieszColemanProjection u Q E := by
  obtain ⟨J, _, _, _, i, r, hri, -, -, hE'⟩ :=
    exists_retract_isRieszColemanProjection hu hQ hS hQS hcop
  exact ⟨_, hE'.comp_comp_of_retract hri⟩

namespace IsRieszColemanProjection

/-- *Constant stalk rank of the Riesz–Coleman summand on a module with property $`(\Pr)`.* For a
$`(\Pr)`-compact operator {lean}`u` with a coprime factorisation $`H_u = Q \cdot S`, where
{lean}`IsUnit Q.leadingCoeff` and {lean}`S` is entire, the finite projective summand
$`\operatorname{range} E = \ker Q^{*}(u)` has rank {lean}`Q.natDegree` at every prime ideal of
{lean}`R`. -/
theorem rankAtStalk_range_of_isPrCompact {u E : M →L[R] M} {Q : R[X]} {S : R⟦X⟧}
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩)
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) E.range p = Q.natDegree := by
  rw [hE.toIsSpectralProjection.range_eq_ker_spectral]
  exact hu.rankAtStalk_ker_aeval_reverse hQ hS hQS hcop p

/-- *Fredholm factor on the finite Riesz–Coleman summand on a module with property $`(\Pr)`.* For a
$`(\Pr)`-compact operator {lean}`u` with a coprime factorisation $`H_u = Q \cdot S`, where
{lean}`IsUnit Q.leadingCoeff` and {lean}`S` is entire, the Fredholm series of $`u \cdot E` is the
normalised polynomial {lean}`C (Ring.inverse (Q.coeff 0)) * Q` (which simplifies to {lean}`Q` when
{lean}`Q.coeff 0 = 1`). -/
theorem charPowerSeries_mul_of_isPrCompact {u E : M →L[R] M} {Q : R[X]} {S : R⟦X⟧}
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    (u * E).charPowerSeries =
      ((Polynomial.C (Ring.inverse (Q.coeff 0)) * Q : R[X]) : R⟦X⟧) := by
  obtain ⟨J, _, _, _, i, r, hri, hv, hQS', hE'⟩ :=
    exists_retract_isRieszColemanProjection hu hQ hS hQS hcop
  have hri' (x : M) : r (i x) = x := by simpa using DFunLike.congr_fun hri x
  have hE'_eq := hE.comp_comp_eq_of_retract hri hE' hQ
  have huE : (u * E).IsPrCompact := by simpa only [mul_def] using hu.comp_clm E hu.hasPr_source
  have hext : i.comp ((u * E).comp r) =
      i.comp (u.comp r) * (i.comp (u.comp r)).rieszColemanProjection Q := by
    ext y : 1
    simp only [← hE'_eq, mul_apply_eq_comp, comp_apply, hri']
  rw [huE.charPowerSeries_eq hri, hext]
  exact hE'.charPowerSeries_matrixCoeff_mul hv hQ hS hQS' hcop

/-- *Fredholm factor on the complementary Riesz–Coleman summand on a module with property $`(\Pr)`.*
For a $`(\Pr)`-compact operator {lean}`u` with a coprime factorisation $`H_u = Q \cdot S`, where
{lean}`IsUnit Q.leadingCoeff` and {lean}`S` is entire, the Fredholm series of $`u \cdot (1 - E)` is
{lean}`C (Q.coeff 0) * S` (which simplifies to {lean}`S` when {lean}`Q.coeff 0 = 1`). -/
theorem charPowerSeries_mul_one_sub_of_isPrCompact {u E : M →L[R] M} {Q : R[X]} {S : R⟦X⟧}
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    (u * (1 - E)).charPowerSeries = PowerSeries.C (Q.coeff 0) * S := by
  obtain ⟨J, _, _, _, i, r, hri, hv, hQS', hE'⟩ :=
    exists_retract_isRieszColemanProjection hu hQ hS hQS hcop
  have hri' (x : M) : r (i x) = x := by simpa using DFunLike.congr_fun hri x
  have hE'_eq := hE.comp_comp_eq_of_retract hri hE' hQ
  have huE : (u * (1 - E)).IsPrCompact := by
    simpa only [mul_def] using hu.comp_clm (1 - E) hu.hasPr_source
  have hext : i.comp ((u * (1 - E)).comp r) =
      i.comp (u.comp r) * (1 - (i.comp (u.comp r)).rieszColemanProjection Q) := by
    ext y : 1
    simp only [← hE'_eq, mul_apply_eq_comp, comp_apply, sub_apply, one_apply_eq_self, map_sub,
      hri']
  rw [huE.charPowerSeries_eq hri, hext]
  exact hE'.charPowerSeries_matrixCoeff_mul_one_sub hv hQ hS hQS' hcop

/-- *Fredholm series of the restriction to $`\operatorname{range} E`.* For a $`(\Pr)`-compact
operator {lean}`u` with a Riesz–Coleman projection {lean}`E` for a coprime factorisation
$`H_u = Q \cdot S`, where {lean}`IsUnit Q.leadingCoeff` and {lean}`S` is entire, the restriction of
{lean}`u` to $`\operatorname{range} E` has Fredholm series {lean}`C (Ring.inverse (Q.coeff 0)) * Q`
(which simplifies to {lean}`Q` when {lean}`Q.coeff 0 = 1`). -/
theorem charPowerSeries_restrict_range_of_isPrCompact {u E : M →L[R] M} {Q : R[X]} {S : R⟦X⟧}
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    (u.restrict hE.toIsSpectralProjection.mapsTo_range).charPowerSeries =
      ((Polynomial.C (Ring.inverse (Q.coeff 0)) * Q : R[X]) : R⟦X⟧) := by
  have hSp := hE.toIsSpectralProjection
  rw [hu.charPowerSeries_restrict_of_isTopCompl
      (ContinuousLinearMap.IsIdempotentElem.isTopCompl hSp.isIdempotentElem) hSp.mapsTo_range,
    ← ContinuousLinearMap.IsIdempotentElem.eq_projectionL hSp.isIdempotentElem]
  exact hE.charPowerSeries_mul_of_isPrCompact hu hQ hS hQS hcop

/-- *Fredholm series of the restriction to $`\ker E`.* For a $`(\Pr)`-compact operator {lean}`u`
with a Riesz–Coleman projection {lean}`E` for a coprime factorisation $`H_u = Q \cdot S`, where
{lean}`IsUnit Q.leadingCoeff` and {lean}`S` is entire, the restriction of {lean}`u` to the
complementary summand $`\ker E` has Fredholm series {lean}`C (Q.coeff 0) * S` (which simplifies to
{lean}`S` when {lean}`Q.coeff 0 = 1`). -/
theorem charPowerSeries_restrict_ker_of_isPrCompact {u E : M →L[R] M} {Q : R[X]} {S : R⟦X⟧}
    (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    (u.restrict hE.toIsSpectralProjection.mapsTo_ker).charPowerSeries =
      PowerSeries.C (Q.coeff 0) * S := by
  have hSp := hE.toIsSpectralProjection
  have hcompl := ContinuousLinearMap.IsIdempotentElem.isTopCompl hSp.isIdempotentElem
  rw [hu.charPowerSeries_restrict_of_isTopCompl hcompl.symm hSp.mapsTo_ker,
    Submodule.projectionL_eq_id_sub_projectionL hcompl,
    ← ContinuousLinearMap.IsIdempotentElem.eq_projectionL hSp.isIdempotentElem, ← one_def]
  exact hE.charPowerSeries_mul_one_sub_of_isPrCompact hu hQ hS hQS hcop

/-- *Characteristic polynomial of {lean}`u` on the finite Riesz–Coleman summand.* For a
$`(\Pr)`-compact operator {lean}`u` with a coprime factorisation $`H_u = Q \cdot S`, where
{lean}`IsUnit Q.leadingCoeff` and {lean}`S` is entire, the reversed characteristic polynomial
$`\det(1 - X \cdot u|_{\operatorname{range} E})` equals {lean}`C (Ring.inverse (Q.coeff 0)) * Q`
(which simplifies to {lean}`Q` when {lean}`Q.coeff 0 = 1`). -/
theorem projectiveCharpolyRev_restrict_range_of_isPrCompact {u E : M →L[R] M} {Q : R[X]}
    {S : R⟦X⟧} (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : R⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    letI : AddCommGroup E.range := inferInstance
    haveI : Module.Finite R E.range := hE.finite_range_of_isPrCompact hQ hu
    haveI : Module.Projective R E.range := hE.projective_range_of_isPrCompact hQ hu
    (((u.restrict fun _ hx ↦
      hE.toIsSpectralProjection.mapsTo_range hx).toLinearMap).projectiveCharpolyRev) =
      Polynomial.C (Ring.inverse (Q.coeff 0)) * Q := by
  let : AddCommGroup E.range := inferInstance
  have := hE.finite_range_of_isPrCompact hQ hu
  have := hE.projective_range_of_isPrCompact hQ hu
  have hPr : TauCeti.HasPr R E.range :=
    hu.hasPr_source.of_isTopCompl
      (ContinuousLinearMap.IsIdempotentElem.isTopCompl hE.toIsSpectralProjection.isIdempotentElem)
  apply Polynomial.coe_inj.mp
  rw [← ContinuousLinearMap.charPowerSeries_eq_projectiveCharpolyRev hPr
    (u.restrict hE.toIsSpectralProjection.mapsTo_range)]
  exact hE.charPowerSeries_restrict_range_of_isPrCompact hu hQ hS hQS hcop

end IsRieszColemanProjection

end Decomposition

section FieldKer

variable {K M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup M] [Module K M] [ContinuousConstSMul K M]

/-- Over a complete ultrametric field, $`\ker Q\cdot(u)` on a module with property $`(\Pr)` has
dimension {lean}`Q.natDegree` whenever $`H_u = Q \cdot S` is a coprime factorisation into a
polynomial {lean}`Q` and an entire series {lean}`S`. -/
theorem IsPrCompact.finrank_ker_aeval_reverse {u : M →L[K] M} (hu : u.IsPrCompact)
    {Q : K[X]} {S : K⟦X⟧} (hS : S.IsEntire)
    (hQS : u.charPowerSeries = (Q : K⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    Module.finrank K (Polynomial.aeval u Q.reverse : M →L[K] M).ker = Q.natDegree := by
  have hQ := PowerSeries.isUnit_leadingCoeff_of_eq_coe_mul u.constantCoeff_charPowerSeries hQS
  have hr := hu.rankAtStalk_ker_aeval_reverse hQ hS hQS hcop ⟨⊥, Ideal.isPrime_bot⟩
  let : AddCommGroup (Polynomial.aeval u Q.reverse : M →L[K] M).ker := inferInstance
  rwa [Module.rankAtStalk_eq_finrank_of_free] at hr

end FieldKer

section FieldRange

variable {K M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]

/-- Over a complete ultrametric field, the finite Riesz–Coleman summand
$`\operatorname{range} E = \ker Q^{*}(u)` of a $`(\Pr)`-compact operator {lean}`u` has dimension
{lean}`Q.natDegree` under a coprime factorisation $`H_u = Q \cdot S` into a polynomial {lean}`Q` and
an entire series {lean}`S`. -/
theorem IsRieszColemanProjection.finrank_range_of_isPrCompact {u E : M →L[K] M} {Q : K[X]}
    {S : K⟦X⟧} (hE : IsRieszColemanProjection u Q E) (hu : u.IsPrCompact)
    (hS : S.IsEntire) (hQS : u.charPowerSeries = (Q : K⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    Module.finrank K E.range = Q.natDegree := by
  rw [hE.toIsSpectralProjection.range_eq_ker_spectral]
  exact hu.finrank_ker_aeval_reverse hS hQS hcop

end FieldRange

end ContinuousLinearMap
