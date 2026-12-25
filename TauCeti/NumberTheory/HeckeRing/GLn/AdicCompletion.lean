/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{GL}_n` over the completion of a Dedekind domain at a finite place

Let $`R` be a Dedekind domain with fraction field $`K`, $`v` a height one prime of $`R` whose
completion $`K_v` is a nonarchimedean local field (for instance any finite place of a number field),
and $`\mathcal{O}_v` the integers of $`K_v`. This file records that
$`\operatorname{GL}_n(\mathcal{O}_v)` is a compact open subgroup of $`\operatorname{GL}_n(K_v)`, so
that it gives a Hecke triple.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.compactSpace_valuationSubring_adicCompletion`:
  $`\mathcal{O}_v` is compact, in the form {name}`Valuation.valuationSubring` of {name}`Valued.v`
  used by the lemmas on $`\operatorname{GL}_n` over a valued field.
* {forward}`IsDedekindDomain.HeightOneSpectrum.isHeckeTriple_integralGL_adicCompletionIntegers`:
  every double coset of $`\operatorname{GL}_n(\mathcal{O}_v)` in $`\operatorname{GL}_n(K_v)` is a
  finite union of left cosets.
* {forward}`IsDedekindDomain.HeightOneSpectrum.finite_support_indicator_doubleCoset_integralGL`: the
  indicator of any double coset of $`\operatorname{GL}_{\iota}(\mathcal{O}_v)` in
  $`\operatorname{GL}_{\iota}(K_v)` is supported on finitely many left cosets.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) [IsNonarchimedeanLocalField (v.adicCompletion K)]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- $`\mathcal{O}_v` is compact, stated for the valuation subring
{lean}`(Valued.v (R := v.adicCompletion K)).valuationSubring` of $`K_v` in which the lemmas on
$`\operatorname{GL}_n` over a valued field are phrased. {lean}`v.adicCompletionIntegers K` is
defined as that valuation subring, so the instance for $`\mathcal{O}_v` applies by
{name}`inferInstanceAs`. -/
instance compactSpace_valuationSubring_adicCompletion :
    CompactSpace (Valued.v (R := v.adicCompletion K)).valuationSubring :=
  inferInstanceAs (CompactSpace (v.adicCompletionIntegers K))

/-- $`\operatorname{GL}_n(\mathcal{O}_v)` is a compact open subgroup of $`\operatorname{GL}_n(K_v)`,
so every double coset of it is a finite union of left cosets. -/
instance isHeckeTriple_integralGL_adicCompletionIntegers :
    IsHeckeTriple (⊤ : Submonoid (GL ι (v.adicCompletion K)))
      (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
      (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι) :=
  .top_of_isCompact_of_isOpen (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _)
    (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)

/-- The indicator of any double coset of $`\operatorname{GL}_{\iota}(\mathcal{O}_v)` in
$`\operatorname{GL}_{\iota}(K_v)` is supported on finitely many left cosets of
$`\operatorname{GL}_{\iota}(\mathcal{O}_v)`. -/
theorem finite_support_indicator_doubleCoset_integralGL {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Zero B] [One B] (g : GL ι (v.adicCompletion K)) :
    (Function.support fun q : GL ι (v.adicCompletion K) ⧸
        HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι ↦
      (DoubleCoset.doubleCoset g
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)).indicator
        (1 : GL ι (v.adicCompletion K) → B) q.out).Finite :=
  QuotientGroup.finite_support_indicator_doubleCoset
    (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
    (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _) g

end IsDedekindDomain.HeightOneSpectrum
