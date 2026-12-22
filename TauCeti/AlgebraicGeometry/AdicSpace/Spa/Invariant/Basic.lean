/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Generalizing
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Invariant
import Mathlib.Algebra.Polynomial.Lifts
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.LyingOver
import TauCeti.RingTheory.Valuation.Root.Monic
import scripts.DocRoles

set_option doc.verso true

/-!
# The adic spectrum over the invariants of a finite group

Let a finite group $`G` act on a topological ring $`A` by continuous ring automorphisms preserving a
subring $`A^+`, and let $`R \to A` be an inducing ring map whose image contains every invariant
({name}`Algebra.IsInvariant` for $`R`, $`A` and $`G`), for instance the inclusion of the fixed
subring $`A^G` with the subspace topology. Write $`R^+` for the preimage of $`A^+` in $`R`, so
$`A^{+G} = A^+ \cap A^G` for the fixed subring. This file shows that
$`\operatorname{Spa}(A, A^+)` is the full preimage of $`\operatorname{Spa}(R, R^+)` in
$`\operatorname{Spv}(A)`
({forward}`TauCeti.ValuationSpectrum.mem_spa_iff_comap_mem_spa_comap_of_isInvariant`): continuity
can be tested on $`R`
({name}`TauCeti.ValuationSpectrum.isContinuous_comap_algebraMap_iff_of_isInvariant`), and every
element of $`A^+` is a root of its orbit polynomial, whose coefficients lie in $`A^+` and are
invariant, so lie in the image of $`R^+`.

For a morphism of Huber pairs $`(R, R^+) \to (A, A^+)` with underlying map {name}`algebraMap` from
$`R` to $`A`, the map $`\operatorname{Spa}(A, A^+) \to \operatorname{Spa}(R, R^+)` is therefore
surjective when $`R \to A` is injective. When moreover $`G` acts by $`R`-algebra automorphisms
({name}`SMulCommClass` for $`G`, $`R` and $`A`), its fibres are the intersections of
$`\operatorname{Spa}(A, A^+)` with the $`G`-orbits of $`\operatorname{Spv}(A)` for
$`(g \cdot y)(a) = y(g^{-1} \cdot a)`. When $`R` is a Tate ring, a morphism of Huber pairs out of
$`(R, R^+)` that is surjective on adic spectra induces a quotient map
({name}`TauCeti.Huber.Pair.Hom.isQuotientMap_spaComap_of_isTateRing`), so if $`G` acts by
$`R`-algebra automorphisms, $`\operatorname{Spa}(R, R^+)` is, as a topological space, the quotient
of $`\operatorname{Spa}(A, A^+)` by the relation of lying in one $`G`-orbit of
$`\operatorname{Spv}(A)`. The action is not assumed to preserve $`A^+`, so $`G` need not act on
$`\operatorname{Spa}(A, A^+)` itself. Nothing is assumed about the order of $`G`, which may be
divisible by the residue characteristic. When $`A^+` is $`G`-stable ({name}`IsInvariantSubring` for
$`G` and $`A^+`), so that $`G` acts on $`\operatorname{Spa}(A, A^+)`, the identification of
$`\operatorname{Spa}(R, R^+)` with the orbit space $`\operatorname{Spa}(A, A^+) / G` is in
{module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient`.

## Main results

* {forward}`TauCeti.ValuationSpectrum.mem_spa_iff_comap_mem_spa_comap_of_isInvariant`:
  $`\operatorname{Spa}(A, A^+)` is the preimage of $`\operatorname{Spa}(R, R^+)` in
  $`\operatorname{Spv}(A)`.
* {forward}`TauCeti.Huber.Pair.Hom.spaComap_eq_spaComap_iff_of_isInvariant`: the fibres of
  $`\operatorname{Spa}(A, A^+) \to \operatorname{Spa}(R, R^+)` are the intersections of
  $`\operatorname{Spa}(A, A^+)` with the $`G`-orbits of $`\operatorname{Spv}(A)` when $`G` acts by
  $`R`-algebra automorphisms.
* {forward}`TauCeti.Huber.Pair.Hom.surjective_spaComap_of_isInvariant`: the map is surjective.
* {forward}`TauCeti.Huber.Pair.Hom.isQuotientMap_spaComap_of_isInvariant`: over a Tate ring $`R`, it
  is a quotient map.

## References

* D. Hansen, _Quotients of adic spaces by finite groups_, Math. Res. Lett. 28 (2021),
  Theorem 3.1.
-/

public section

open Polynomial

namespace TauCeti.ValuationSpectrum

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (G : Type*) [Group G] [Finite G]
  [MulSemiringAction G A] [Algebra.IsInvariant R A G] [TopologicalSpace R] [TopologicalSpace A]
  [IsTopologicalRing A] [ContinuousConstSMul G A]

include G in
/-- *$`\operatorname{Spa}(A, A^+)` is the preimage of the adic spectrum of the invariants.* If a
finite group {lean}`G` acts on a topological ring {lean}`A` by continuous ring automorphisms
preserving a subring $`A^+`, and $`R \to A` is an inducing ring map whose image contains every
invariant, then a point of {lean}`Spv A` lies in $`\operatorname{Spa}(A, A^+)` exactly when its
restriction lies in $`\operatorname{Spa}(R, R^+)`, where $`R^+` is the preimage of $`A^+`. -/
theorem mem_spa_iff_comap_mem_spa_comap_of_isInvariant (hι : Topology.IsInducing (algebraMap R A))
    {Aplus : Subring A} (hplus : ∀ g : G, ∀ a ∈ Aplus, g • a ∈ Aplus) {y : Spv A} :
    y ∈ spa Aplus ↔ comap (algebraMap R A) y ∈ spa (Aplus.comap (algebraMap R A)) := by
  classical
  refine ⟨comap_mem_spa hι.continuous fun _ ha ↦ ha, fun hy ↦ ?_⟩
  refine (mem_spa_iff _ _).mpr ⟨(isContinuous_comap_algebraMap_iff_of_isInvariant G hι).mp
    ((mem_spa_iff _ _).mp hy).1, fun a ha ↦ ?_⟩
  cases nonempty_fintype G
  -- the orbit polynomial of `a` has coefficients in `A⁺`, which are invariant, so come from `R⁺`
  have hlift : MulSemiringAction.charpoly G a ∈ lifts Aplus.subtype :=
    mem_lifts _ |>.mpr ⟨∏ g : G, (X - C (⟨g • a, hplus g a ha⟩ : Aplus)), by
      simp [Polynomial.map_prod, MulSemiringAction.charpoly_eq]⟩
  have hcoeff (l : ℕ) : y.valuation ((MulSemiringAction.charpoly G a).coeff l) ≤ 1 := by
    obtain ⟨⟨b, hb⟩, hbl⟩ := (lifts_iff_coeff_lifts _).mp hlift l
    obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G) _
      (MulSemiringAction.smul_coeff_charpoly a l)
    rw [← hr, valuation_map_le_one_iff rfl]
    refine valuation_le_one_of_mem_spa hy ?_
    rw [Subring.mem_comap, hr, ← hbl]
    exact hb
  have hle : y.valuation a ≤ 1 := y.valuation.le_one_of_root_monic
    (MulSemiringAction.monic_charpoly G a) (fun l _ ↦ hcoeff l)
    (MulSemiringAction.eval_charpoly G a)
  rwa [← valuation_le_iff, map_one]

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber.Pair.Hom

open ValuationSpectrum

variable {R A : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CommRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] [Algebra R A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [Algebra.IsInvariant R A G]

section Huber

variable [IsHuberRing R] {S : Pair R} {T : Pair A}

/-- *The fibres of $`\operatorname{Spa}(A, A^+) \to \operatorname{Spa}(R, R^+)` are the traces of
{lean}`G`-orbits of {lean}`Spv A`.* For a finite group {lean}`G` acting on {lean}`A` by
{lean}`R`-algebra automorphisms with every invariant coming from {lean}`R`, and a morphism of Huber
pairs $`\varphi : (R, R^+) \to (A, A^+)` with underlying map {lean}`algebraMap R A`, two points
{lean}`x` and {lean}`y` of $`\operatorname{Spa}(A, A^+)` have the same image in
$`\operatorname{Spa}(R, R^+)` exactly when $`y = g \cdot x` in {lean}`Spv A` for some $`g \in G`,
where $`(g \cdot x)(a) = x(g^{-1} \cdot a)`. The action is not assumed to preserve
$`\operatorname{Spa}(A, A^+)`; when it does, the fibres are the orbits of the action on
$`\operatorname{Spa}(A, A^+)` itself
({name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient")}`TauCeti.Huber.Pair.Hom.spaComap_eq_spaComap_iff_mem_orbit_of_isInvariant`).
-/
theorem spaComap_eq_spaComap_iff_of_isInvariant [SMulCommClass G R A] {φ : Hom S T}
    (hφ : φ.toRingHom = algebraMap R A) {x y : spa T.plus} :
    φ.spaComap x = φ.spaComap y ↔
      ∃ g : G, (y : Spv A) = g • (x : Spv A) := by
  rw [← comap_algebraMap_eq_comap_algebraMap_iff_of_isInvariant (R := R), Subtype.ext_iff,
    spaComap_val, spaComap_val, hφ]

variable [ContinuousConstSMul G A]

include G in
/-- *$`\operatorname{Spa}(A, A^+)` surjects onto the adic spectrum of the invariants.* Let a finite
group {lean}`G` act on {lean}`A` by continuous ring automorphisms preserving $`A^+`, and let
$`R \to A` be an injective inducing ring map whose image contains every invariant. A morphism of
Huber pairs $`\varphi : (R, R^+) \to (A, A^+)` with underlying map {lean}`algebraMap R A` and
$`R^+ \supseteq A^+ \cap R` (hence $`R^+ = A^+ \cap R`) induces a surjection
$`\operatorname{Spa}(A, A^+) \to \operatorname{Spa}(R, R^+)`. -/
theorem surjective_spaComap_of_isInvariant [FaithfulSMul R A] {φ : Hom S T}
    (hφ : φ.toRingHom = algebraMap R A) (hι : Topology.IsInducing (algebraMap R A))
    (hS : T.plus.comap (algebraMap R A) ≤ S.plus) (hT : ∀ g : G, ∀ a ∈ T.plus, g • a ∈ T.plus) :
    Function.Surjective φ.spaComap := by
  intro x
  have := Algebra.IsInvariant.isIntegral R A G
  obtain ⟨y, hy⟩ := comap_algebraMap_surjective_of_isIntegral (A := R) (B := A) x.val
  have hmem : y ∈ spa T.plus := (mem_spa_iff_comap_mem_spa_comap_of_isInvariant G hι hT).mpr
    (spa_antitone hS (hy ▸ x.property))
  exact ⟨⟨y, hmem⟩, Subtype.ext <| by rw [spaComap_val, hφ, hy]⟩

end Huber

variable [IsTateRing R] [ContinuousConstSMul G A] {S : Pair R} {T : Pair A}

include G in
/-- *The adic spectrum of the invariants is the quotient of $`\operatorname{Spa}(A, A^+)`.* Let a
finite group {lean}`G` act on {lean}`A` by continuous ring automorphisms preserving $`A^+`, and let
$`R \to A` be an injective inducing ring map from a Tate ring whose image contains every invariant.
A morphism of Huber pairs $`\varphi : (R, R^+) \to (A, A^+)` with underlying map
{lean}`algebraMap R A` and $`R^+ \supseteq A^+ \cap R` induces a quotient map
$`\operatorname{Spa}(A, A^+) \to \operatorname{Spa}(R, R^+)`. When {lean}`G` moreover acts by
{lean}`R`-algebra automorphisms, its fibres are the {lean}`G`-orbits
({name}`spaComap_eq_spaComap_iff_of_isInvariant`). -/
theorem isQuotientMap_spaComap_of_isInvariant [FaithfulSMul R A] {φ : Hom S T}
    (hφ : φ.toRingHom = algebraMap R A) (hι : Topology.IsInducing (algebraMap R A))
    (hS : T.plus.comap (algebraMap R A) ≤ S.plus) (hT : ∀ g : G, ∀ a ∈ T.plus, g • a ∈ T.plus) :
    Topology.IsQuotientMap φ.spaComap :=
  φ.isQuotientMap_spaComap_of_isTateRing (surjective_spaComap_of_isInvariant hφ hι hS hT)

end TauCeti.Huber.Pair.Hom
