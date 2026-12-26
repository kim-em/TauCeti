/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Prime-complement intersections and torsion ideal classes in Dedekind domains

Let $`R` be a Dedekind domain and $`w` a term of {name}`IsDedekindDomain.HeightOneSpectrum` $`R` a
nonzero prime ideal. Using the characterization of torsion classes in {name}`ClassGroup` $`R` via
elements vanishing solely at $`w` ({module}`TauCeti.RingTheory.ClassGroup.HeightOneSpectrum`), we
show that subsets of {name (full := IsDedekindDomain.HeightOneSpectrum)}`HeightOneSpectrum` $`R` are
separated by the intersections of their prime complements $`\bigcap_{u,\ P(u)} (R \setminus u)`.

## Main results

* {forward}`TauCeti.HeightOneSpectrum.disjoint_iInf_primeCompl_iff_of_isOfFinOrder` and
  {forward}`TauCeti.HeightOneSpectrum.iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder`: when
  $`[w]` has finite order, $`\bigcap_{u,\ P(u)} (R \setminus u)` is disjoint from
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`w` (equivalently, contained in the
  {name}`Ideal.primeCompl` of {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`w`) iff
  $`P(w)` holds.
* {forward}`TauCeti.HeightOneSpectrum.disjoint_iInf_primeCompl_iff`: specialization to Dedekind
  domains with finite class group (in particular, rings of integers of number fields).
* {forward}`TauCeti.HeightOneSpectrum.iInf_primeCompl_injective`: when every height-one prime has
  finite order in {name}`ClassGroup` $`R`, subsets of
  {name (full := IsDedekindDomain.HeightOneSpectrum)}`HeightOneSpectrum` $`R` are uniquely
  determined by the intersection of their prime complements.

Adapted and generalized from [New.GaloisRep.disjoint\_iInf\_primeCompl\_iff][SeedRep-358] in
[src/Lib/GaloisRep/Main/SeedRepresentation.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/GaloisRep/Main/SeedRepresentation.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
[cf8d57980d503952316f62ee86a46790e7d60e8c][grh-commit], Apache 2.0, Copyright 2026 Anthropic, PBC).

[SeedRep-358]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/SeedRepresentation.lean#L358
[grh-commit]: https://github.com/lsernau/grh-lean/commit/cf8d57980d503952316f62ee86a46790e7d60e8c
-/

public section

namespace TauCeti.HeightOneSpectrum

open IsDedekindDomain
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- When $`[w]` has finite order in {lean}`ClassGroup R`, the submonoid of elements lying outside
every prime satisfying {lean}`P` is contained in {lean}`w.asIdeal.primeCompl` if and only if
{lean}`P w` holds. -/
@[simp]
theorem iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder {P : HeightOneSpectrum R → Prop}
    {w : HeightOneSpectrum R}
    (hw : IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) ≤
      w.asIdeal.primeCompl ↔ P w := by
  refine ⟨fun hle ↦ ?_, fun hPw ↦ iInf₂_le w hPw⟩
  by_contra hPw
  obtain ⟨y, -, hy⟩ := HeightOneSpectrum.exists_ne_zero_mem_iff_eq_of_isOfFinOrder hw
  have hy_mem :
      y ∈ (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R) := by
    simp only [Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
    exact fun u hPu hyu ↦ hPw ((hy u).mp hyu ▸ hPu)
  exact hle hy_mem ((hy w).mpr rfl)

/-- When $`[w]` has finite order in {lean}`ClassGroup R`, the submonoid of elements lying outside
every prime satisfying {lean}`P` is disjoint from {lean}`w.asIdeal` if and only if {lean}`P w`
holds. -/
@[simp]
theorem disjoint_iInf_primeCompl_iff_of_isOfFinOrder {P : HeightOneSpectrum R → Prop}
    {w : HeightOneSpectrum R}
    (hw : IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    Disjoint (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R).carrier
        (w.asIdeal : Set R) ↔ P w := by
  simp only [Set.disjoint_left, ← iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder (P := P) hw,
    le_iff_mem_imp_mem, Submonoid.mem_carrier, SetLike.mem_coe, Ideal.mem_primeCompl_iff]

/-- In a Dedekind domain with finite class group, the submonoid of elements lying outside every
prime satisfying {lean}`P` is disjoint from {lean}`w.asIdeal` if and only if {lean}`P w` holds. -/
@[simp]
theorem disjoint_iInf_primeCompl_iff [Finite (ClassGroup R)]
    (P : HeightOneSpectrum R → Prop) {w : HeightOneSpectrum R} :
    Disjoint (⨅ (u : HeightOneSpectrum R) (_ : P u), u.asIdeal.primeCompl : Submonoid R).carrier
        (w.asIdeal : Set R) ↔ P w :=
  disjoint_iInf_primeCompl_iff_of_isOfFinOrder (isOfFinOrder_of_finite _)

/-- When every height-one prime class has finite order in {lean}`ClassGroup R`, the map sending a
set of height-one primes to the intersection of their prime complements is injective. -/
theorem iInf_primeCompl_injective
    (hfin : ∀ w : HeightOneSpectrum R,
      IsOfFinOrder (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) :
    Function.Injective fun S : Set (HeightOneSpectrum R) ↦
      (⨅ u ∈ S, u.asIdeal.primeCompl : Submonoid R) := by
  intro S T hST
  have hge := hST.ge
  have hle := hST.le
  simp only [le_iInf_iff, iInf_primeCompl_le_primeCompl_iff_of_isOfFinOrder (hfin _)] at hge hle
  ext w
  exact ⟨hge w, hle w⟩

end TauCeti.HeightOneSpectrum
