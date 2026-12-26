/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`(p, [\varpi])`-adic topology depends only on the radical of $`(\varpi)`

Let $`R` be a commutative ring and $`\varpi, \varpi' : R`. If $`\varpi` and $`\varpi'` generate
ideals with the same radical, that is, each divides a power of the other, then the Teichmüller
representatives $`[\varpi]` and $`[\varpi']` divide powers of each other in $`\mathbb{W} R`. The
ideals $`(p, [\varpi])` and $`(p, [\varpi'])` of $`\mathbb{W} R` then have the same radical, so they
define the same adic topology. For the ring of integers $`\mathcal{O}_F` of a nonarchimedean field
$`F`, any two pseudouniformisers satisfy this hypothesis, so the topology of
$`A_{\mathrm{inf}} = W(\mathcal{O}_F)` does not depend on the choice of pseudouniformiser.

## Main results

* {forward}`WittVector.teichmuller_mem_radical_span_singleton` : $`[\varpi]` lies in the radical of
  $`([\varpi'])` when $`\varpi` lies in the radical of $`(\varpi')`.
* {forward}`WittVector.radical_span_p_teichmuller_eq` : $`(p, [\varpi])` and $`(p, [\varpi'])` have
  the same radical when $`(\varpi)` and $`(\varpi')` do.
* {forward}`TauCeti.WittVector.isAdic_span_p_teichmuller_iff` : a topology on $`\mathbb{W} R` is
  $`(p, [\varpi])`-adic exactly when it is $`(p, [\varpi'])`-adic.

## References

* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, lecture notes, Arizona Winter School 2017, §3.1.
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {ϖ ϖ' : R}

/-- If {lean}`ϖ` lies in the radical of $`(\varpi')`, then $`[\varpi]` lies in the radical of
$`([\varpi'])`: $`\varpi' \mid \varpi^n` gives $`[\varpi'] \mid [\varpi]^n`. -/
theorem teichmuller_mem_radical_span_singleton (h : ϖ ∈ (Ideal.span {ϖ'}).radical) :
    teichmuller p ϖ ∈ (Ideal.span {teichmuller p ϖ'}).radical := by
  obtain ⟨n, hn⟩ := h
  rw [Ideal.mem_span_singleton] at hn
  exact ⟨n, Ideal.mem_span_singleton.mpr (map_pow (teichmuller p) ϖ n ▸ map_dvd _ hn)⟩

/-- If {lean}`ϖ` lies in the radical of $`(\varpi')`, then $`(p, [\varpi])` lies in the radical of
$`(p, [\varpi'])`. -/
private theorem span_p_teichmuller_le_radical (h : ϖ ∈ (Ideal.span {ϖ'}).radical) :
    Ideal.span {(p : WittVector p R), teichmuller p ϖ} ≤
      (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}).radical := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.le_radical (Ideal.subset_span (by simp)),
    Ideal.radical_mono (Ideal.span_mono (by simp)) (teichmuller_mem_radical_span_singleton h)⟩

/-- *The radical of $`(p, [\varpi])` depends only on the radical of $`(\varpi)`.* If {lean}`ϖ` and
{lean}`ϖ'` generate ideals of {lean}`R` with the same radical, then $`(p, [\varpi])` and
$`(p, [\varpi'])` have the same radical in $`\mathbb{W} R`. -/
theorem radical_span_p_teichmuller_eq (h : (Ideal.span {ϖ}).radical = (Ideal.span {ϖ'}).radical) :
    (Ideal.span {(p : WittVector p R), teichmuller p ϖ}).radical =
      (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}).radical :=
  le_antisymm
    (Ideal.radical_le_radical_iff.mpr <| span_p_teichmuller_le_radical <|
      h.le <| Ideal.le_radical <| Ideal.mem_span_singleton_self ϖ)
    (Ideal.radical_le_radical_iff.mpr <| span_p_teichmuller_le_radical <|
      h.ge <| Ideal.le_radical <| Ideal.mem_span_singleton_self ϖ')

end WittVector

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [TopologicalSpace (WittVector p R)]
  {ϖ ϖ' : R}

/-- *The $`(p, [\varpi])`-adic topology depends only on the radical of $`(\varpi)`.* If {lean}`ϖ`
and {lean}`ϖ'` generate ideals of {lean}`R` with the same radical, then a topology on
$`\mathbb{W} R` is the $`(p, [\varpi])`-adic one exactly when it is the $`(p, [\varpi'])`-adic one.
-/
theorem isAdic_span_p_teichmuller_iff
    (h : (Ideal.span {ϖ}).radical = (Ideal.span {ϖ'}).radical) :
    IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}) ↔
      IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ'}) :=
  ⟨fun hI ↦ IsAdic.of_radical_eq hI (Submodule.fg_span (by simp)) (Submodule.fg_span (by simp))
      (radical_span_p_teichmuller_eq h),
    fun hI ↦ IsAdic.of_radical_eq hI (Submodule.fg_span (by simp)) (Submodule.fg_span (by simp))
      (radical_span_p_teichmuller_eq h.symm)⟩

end TauCeti.WittVector
