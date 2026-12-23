/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszProjection.Splitting
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import TauCeti.Algebra.Ring.Commute
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of Riesz splittings

Functoriality of Riesz projections along arbitrary linear intertwiners—including intertwining of the
spectral summands and complementary inverses—follows by applying
{name}`ContinuousLinearMap.IsSpectralProjection.semiconj`,
{name}`ContinuousLinearMap.IsSpectralProjection.mapsTo_range_of_semiconj`,
{name}`ContinuousLinearMap.IsSpectralProjection.mapsTo_ker_of_semiconj`, and
{name}`ContinuousLinearMap.IsSpectralProjection.semiconj_inverse` to
{name}`ContinuousLinearMap.IsRieszProjection.toIsSpectralProjection` of $`hE` via
{name}`Function.Semiconj.one_sub_smul`.

This module records the specialized commutant corollaries: every bounded operator commuting with an
operator commutes with its Riesz projector
({forward}`ContinuousLinearMap.IsRieszProjection.commute_of_commute`) and its complementary inverse
({forward}`ContinuousLinearMap.IsRieszProjection.commute_inverse_of_commute`), without choosing
bases or assuming that the coefficient ring is a field.

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §7.
* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127*
  (1997), 417–479, Appendix A4.
-/

public section

open scoped TauCeti.RingOpNorm

namespace ContinuousLinearMap.IsRieszProjection

variable {R M : Type*} [SeminormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]
  {u E : M →L[R] M} {a : R} {h : ℕ}

/-- A bounded operator commuting with {lean}`u` commutes with every Riesz projector of {lean}`u`. -/
theorem commute_of_commute (hE : IsRieszProjection u a h E)
    {w : M →L[R] M} (hw : Commute w u) : Commute w E :=
  hE.toIsSpectralProjection.commute_of_commute
    (Commute.one_sub_smul_right (A := M →L[R] M) hw a)

/-- A bounded operator commuting with {lean}`u` commutes with the complementary inverse of any
Riesz projector of {lean}`u`. -/
theorem commute_inverse_of_commute (hE : IsRieszProjection u a h E)
    {w : M →L[R] M} (hw : Commute w u) :
    Commute w hE.toIsSpectralProjection.inverse :=
  hE.toIsSpectralProjection.commute_inverse_of_commute
    (Commute.one_sub_smul_right (A := M →L[R] M) hw a)

end ContinuousLinearMap.IsRieszProjection
