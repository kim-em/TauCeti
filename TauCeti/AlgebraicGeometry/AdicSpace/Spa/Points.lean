/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of the adic spectrum with prescribed support

Wedhorn Proposition 7.51, for open prime ideals: an open prime ideal $`\mathfrak{p}` of $`A` is the
support of a point of $`\operatorname{Spa}(A, A^+)`, namely the point of its trivial valuation,
$`\operatorname{trivialSection}(\mathfrak{p})` (Wedhorn, Remark 4.6) — it is continuous because the
only value sets to check are $`\emptyset` and $`\mathfrak{p}`, and sub-unit on every subring because
the trivial valuation never exceeds $`1`. Proposition 7.52(2) follows: an element of $`A` on which
no point of $`\operatorname{Spa}(A, A^+)` vanishes is a unit, because a non-unit lies in some
maximal ideal, and openness of maximal ideals makes that ideal a support.

Openness of maximal ideals enters only as a hypothesis; for complete linearly topologized rings it
is supplied by
{name (scope := "TauCeti.Topology.Algebra.Nonarchimedean.MaximalIdeals")}`Ideal.isOpen_of_isMaximal_of_isOpen_isTopologicallyNilpotent`
({module -checked}`TauCeti.Topology.Algebra.Nonarchimedean.MaximalIdeals`).

## Main results

* {forward}`TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq` : Proposition 7.51 — an open prime
  ideal is the support of a point of the adic spectrum.
* {forward}`TauCeti.ValuationSpectrum.eq_trivialSection_of_supp_eq` : conversely, the only point of
  $`\operatorname{Spa}(A, A)` supported on a maximal ideal is its trivial valuation.
* {forward}`TauCeti.ValuationSpectrum.isUnit_of_forall_not_vle_zero` : Proposition 7.52(2) — if no
  point of $`\operatorname{Spa}(A, A^+)` vanishes on $`f`, then $`f` is a unit.
* {forward}`TauCeti.ValuationSpectrum.span_eq_top_of_forall_mem_spa_exists_not_vle_zero` : the
  converse half of Corollary 7.53 — if every point of $`\operatorname{Spa}(A, A^+)` is nonzero
  somewhere on $`T`, then $`T` generates the unit ideal.

## Provenance

Adapted from AINTLIB (see References), section Prop752 of the source file: the derivation of 7.52(2)
is that file's, with the valuation-spectrum vocabulary adapted to this repository's
Spv/{name}`ValuativeRel` interface
({name (full := TauCeti.ValuationSpectrum.trivialSection)}`trivialSection`,
{name (full := TauCeti.ValuationSpectrum.mem_spa_iff)}`mem_spa_iff`,
{name (full := TauCeti.ValuationSpectrum.supp)}`supp`) and the statement of 7.51 weakened from
maximal to prime ideals. The trivial-valuation witness is also that file's, but it no longer lives
here: it was factored out as
{name (full := TauCeti.ValuationSpectrum.trivialSection_mem_spa_iff)}`trivialSection_mem_spa_iff` in
{module}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic`, which carries the credit for it.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Remark 4.6, Propositions
  7.51, 7.52.
* [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), branch
  [dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
  [37bbdaeb][AINTLIB-37bbdae], [projects/AdicSpaces/Adic
  spaces/AdicSpectrum.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb/projects/AdicSpaces/Adic%20spaces/AdicSpectrum.lean).

[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

namespace TauCeti.ValuationSpectrum

public section

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- *Proposition 7.51*, for open prime ideals: an open prime ideal {lean}`𝔭` is the support of a
point of the adic spectrum — the point of its trivial valuation, {lean}`trivialSection ⟨𝔭, ‹_›⟩`.
Wedhorn states the proposition for maximal ideals; the proof needs only primality. -/
theorem exists_mem_spa_supp_eq (Aplus : Subring A) (𝔭 : Ideal A) [𝔭.IsPrime]
    (h𝔭 : IsOpen (𝔭 : Set A)) : ∃ v ∈ spa Aplus, supp v = 𝔭 := by
  refine ⟨trivialSection ⟨𝔭, ‹_›⟩, (trivialSection_mem_spa_iff Aplus _).mpr h𝔭, ?_⟩
  exact supp_trivialSection _

/-- *A point of $`\operatorname{Spa}(A, A)` supported on a maximal ideal is the trivial valuation
there.* Such a point is at most $`1` on all of {lean}`A`, hence trivial on the residue field: an
element outside the maximal ideal is invertible modulo it, and two values at most $`1` with product
$`1` are both $`1`.
-/
theorem eq_trivialSection_of_supp_eq {v : Spv A} (hv : v ∈ spa (⊤ : Subring A))
    (p : PrimeSpectrum A) (hp : p.asIdeal.IsMaximal) (hsupp : v.supp = p.asIdeal) :
    v = trivialSection p := by
  have hle (a : A) : v.valuation a ≤ 1 := valuation_le_one_of_mem_spa hv trivial
  have hzero {a : A} (ha : a ∈ p.asIdeal) : v.valuation a = 0 := by
    rwa [← hsupp, supp_eq_valuation_supp, Valuation.mem_supp_iff] at ha
  have hone {a : A} (ha : a ∉ p.asIdeal) : v.valuation a = 1 := by
    obtain ⟨b, i, hi, hab⟩ := hp.exists_inv ha
    have hi' : i ∈ v.valuation.supp := by rwa [← supp_eq_valuation_supp, hsupp]
    have h1 : v.valuation a * v.valuation b = 1 := by
      rw [← map_mul, mul_comm, ← Valuation.map_add_supp _ _ hi', hab, map_one]
    exact (hle a).antisymm (not_lt.mp fun hlt ↦ (mul_lt_one_of_lt_of_le hlt (hle b)).ne h1)
  refine ext' fun x y ↦ ?_
  rw [trivialSection_vle_iff, ← valuation_le_iff]
  by_cases hx : x ∈ p.asIdeal
  · simp [hx, hzero hx]
  by_cases hy : y ∈ p.asIdeal
  · simp [hx, hy, hone hx, hzero hy]
  · simp [hy, hone hy, hle]

/-- *The converse half of Wedhorn Corollary 7.53.* If every maximal ideal of {lean}`A` is open and
every point of $`\operatorname{Spa}(A, A^+)` is nonzero on some member of {lean}`T`, then {lean}`T`
generates the unit ideal.

Wedhorn states this for a complete affinoid ring, where every maximal ideal is automatically open;
the openness hypothesis is what replaces completeness here, matching the generality the forward half
already has in
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic")}`TauCeti.ValuationSpectrum.mem_rationalSubset_of_span_eq_top_of_mem_spa`.
{lean}`T` is an arbitrary set: finiteness plays no part, and enters only in the rational-cover
corollary. -/
theorem span_eq_top_of_forall_mem_spa_exists_not_vle_zero (Aplus : Subring A)
    (hmax : ∀ (𝔪 : Ideal A), 𝔪.IsMaximal → IsOpen (𝔪 : Set A)) {T : Set A}
    (h : ∀ v ∈ spa Aplus, ∃ t ∈ T, ¬ v.toValuativeRel.vle t 0) :
    Ideal.span T = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨v, hv, rfl⟩ := exists_mem_spa_supp_eq Aplus 𝔪 (hmax 𝔪 h𝔪)
  obtain ⟨t, ht, hvt⟩ := h v hv
  exact hvt ((mem_supp_iff v t).mp (hle (Ideal.subset_span ht)))

/-- *Proposition 7.52(2)*: if every maximal ideal of {lean}`A` is open and no point of
$`\operatorname{Spa}(A, A^+)` vanishes on {lean}`f`, then {lean}`f` is a unit.

Wedhorn states this for a complete affinoid ring; as with the converse above, openness of the
maximal ideals is what replaces completeness.

⚠ That replacement is not innocent: {lean}`hmax` is unsatisfiable over a nonzero Tate ring, so this
statement and the converse above are vacuous on the affinoid rings Wedhorn applies them to. In a
Tate ring an ideal is open exactly when it is {lean}`(⊤ : Ideal A)`, so no proper ideal is open; see
{name (scope := "TauCeti.RingTheory.Huber.OpenIdeal")}`TauCeti.Huber.IsTateRing.not_isOpen_of_isMaximal`,
and its consequence
{name (scope := "TauCeti.RingTheory.Huber.OpenIdeal")}`TauCeti.Huber.IsTateRing.subsingleton_of_forall_isMaximal_isOpen`.
A form usable for Tate rings has to reach the point of Proposition 7.51 without going through an
open maximal ideal —
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral")}`TauCeti.ValuationSpectrum.mem_of_forall_vle_one`,
which is 7.52(1), avoids the problem entirely. -/
theorem isUnit_of_forall_not_vle_zero (Aplus : Subring A)
    (hmax : ∀ (𝔪 : Ideal A), 𝔪.IsMaximal → IsOpen (𝔪 : Set A)) {f : A}
    (h : ∀ v ∈ spa Aplus, ¬ v.toValuativeRel.vle f 0) : IsUnit f := by
  rw [← Ideal.span_singleton_eq_top]
  simpa using span_eq_top_of_forall_mem_spa_exists_not_vle_zero Aplus hmax
    (T := {f}) fun v hv ↦ ⟨f, Set.mem_singleton f, h v hv⟩

end

end TauCeti.ValuationSpectrum
