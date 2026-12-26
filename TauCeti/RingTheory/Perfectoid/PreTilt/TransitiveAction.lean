/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitivity of compact families of homomorphisms on the tilt

Let $`C` be a compact set indexing ring homomorphisms $`\varphi(g)` from $`A` to $`B` between
$`p`-adically complete rings. Two tilt elements match under one of these homomorphisms if at every
level the set of indices matching the corresponding untilt roots is nonempty and closed in $`C`. The
index may depend on the level in the hypothesis, but the conclusion gives a single index for the
entire tower.

For endomorphisms of $`A`, one can instead check transitivity on roots of an element $`\pi` in
another type $`F`. The diagram $`A \hookrightarrow K \leftarrow F` lets us compare roots and their
images under the two families of maps. For example, a Kummer chart uses
$`O_C \hookrightarrow \mathbb{C}_p \leftarrow \mathbb{Q}_p^{\mathrm{alg}}`.

## Main results

* {forward}`IsCompact.exists_mem_preTilt_map_eq_of_forall_untilt` gives the compactness criterion.
* {forward}`IsCompact.exists_mem_preTilt_map_eq_of_transitive` applies it to root towers.
* {forward}`IsCompact.exists_mem_wittVector_map_teichmuller_eq_of_transitive` applies to
  Teichmüller lifts.
* {forward}`IsCompact.exists_mem_preTilt_map_eq_pow_mul_of_untilt_eq_one` and
  {forward}`IsCompact.exists_mem_wittVector_map_teichmuller_eq_pow_mul_of_untilt_eq_one` specialize
  to the target $`\varepsilon^l \cdot u` with the untilt of $`\varepsilon` equal to $`1`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progress in Mathematics 253, Birkhäuser,
  2006, §1.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/KummerChartExistence.lean][KummerChartExistence]
(the source's lemma on Teichmüller lifts and the source's chart lemma for transitive actions).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[KummerChartExistence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean
-/

public section

open Ideal

namespace IsCompact

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]
  {G : Type*} [TopologicalSpace G] {C : Set G} (hC : IsCompact C)

include hC

/-- If the indices in {lean}`C` matching the untilts of the $`p^n`-th roots of {lean}`u` and
{lean}`v` form a nonempty closed subset of {lean}`C` for every $`n`, some index matches {lean}`u`
and {lean}`v` on the tilt. -/
theorem exists_mem_preTilt_map_eq_of_forall_untilt
    {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)] [IsAdicComplete (span {(p : B)}) B]
    (φ : G → A →+* B) {u : PreTilt A p} {v : PreTilt B p}
    (hlevel : ∀ n : ℕ,
      IsClosed {g : C | φ g (((frobeniusEquiv (PreTilt A p) p).symm^[n] u).untilt) =
        ((frobeniusEquiv (PreTilt B p) p).symm^[n] v).untilt} ∧
      {g : C | φ g (((frobeniusEquiv (PreTilt A p) p).symm^[n] u).untilt) =
        ((frobeniusEquiv (PreTilt B p) p).symm^[n] v).untilt}.Nonempty) :
    ∃ g ∈ C, PreTilt.map p (φ g) u = v := by
  let X (n : ℕ) := {g : C | φ g (((frobeniusEquiv (PreTilt A p) p).symm^[n] u).untilt) =
    ((frobeniusEquiv (PreTilt B p) p).symm^[n] v).untilt}
  have hanti (n : ℕ) : X (n + 1) ⊆ X n := by
    intro g hg
    simp only [X, Set.mem_ofPred_eq] at hg ⊢
    rw [← u.untilt_iterate_frobeniusEquiv_symm_succ_pow n,
      ← v.untilt_iterate_frobeniusEquiv_symm_succ_pow n, map_pow, hg]
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨g, hg⟩ := Set.nonempty_iInter.mp
    (nonempty_iInter_of_sequence_nonempty_isCompact_isClosed X hanti (fun n ↦ (hlevel n).2)
      (hlevel 0).1.isCompact (fun n ↦ (hlevel n).1))
  refine ⟨g, g.property, PreTilt.ext_untilt_iterate fun n ↦ ?_⟩
  rw [← RingHom.map_iterate_frobeniusEquiv_symm, PreTilt.untilt_natural]
  exact hg n

section RootTower

variable {K F : Type*} [Pow F ℕ] (j : A ↪ K) (ι : F → K)
  (φA : G → A →+* A) (φF : G → F → F)
  (hcompat : ∀ g ∈ C, ∀ (a : F) (b : A), ι a = j b → ι (φF g a) = j (φA g b))
  {u : PreTilt A p} {π : F} {e : ℕ}
  (hlift : ∀ (n : ℕ) (y : A), y ^ (p ^ n * e) = u.untilt ^ e →
    ∃ x : F, x ^ (p ^ n * e) = π ∧ ι x = j y)
  (htrans : ∀ (n : ℕ) {x y : F}, x ^ (p ^ n * e) = π → y ^ (p ^ n * e) = π →
    IsClosed {g : C | ι (φF g x) = ι y} ∧ {g : C | ι (φF g x) = ι y}.Nonempty)

include hcompat hlift htrans

/-- Suppose the $`(p^n \cdot e)`-th roots of {lean}`u.untilt ^ e` in {lean}`A` lift to roots of
{lean}`π` in {lean}`F` along $`A \hookrightarrow K \leftarrow F`. Assume the two families of maps
agree on matching elements, and for each pair of roots in {lean}`F` at the same level the indices
carrying one to the other after applying {lean}`ι` form a nonempty closed subset of {lean}`C`. Then
some index carries {lean}`u` to {lean}`v` on the tilt if their untilts have the same {lean}`e`-th
power. -/
theorem exists_mem_preTilt_map_eq_of_transitive {v : PreTilt A p}
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g ∈ C, PreTilt.map p (φA g) u = v := by
  refine hC.exists_mem_preTilt_map_eq_of_forall_untilt φA fun n ↦ ?_
  have hpow (w : PreTilt A p) :
      ((frobeniusEquiv (PreTilt A p) p).symm^[n] w).untilt ^ (p ^ n * e) = w.untilt ^ e := by
    rw [pow_mul, PreTilt.untilt_iterate_frobeniusEquiv_symm_pow]
  obtain ⟨a, ha, ha'⟩ := hlift n _ (hpow u)
  obtain ⟨b, hb, hb'⟩ := hlift n _ ((hpow v).trans hv)
  have hset : {g : C | ι (φF g a) = ι b} =
      {g : C | φA g (((frobeniusEquiv (PreTilt A p) p).symm^[n] u).untilt) =
        ((frobeniusEquiv (PreTilt A p) p).symm^[n] v).untilt} := by
    ext g
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcompat g g.property a _ ha', hb', j.injective.eq_iff]
  simpa only [hset] using htrans n ha hb

/-- Under the root transitivity criterion, some index carries {lean}`u` to $`\varepsilon^l \cdot u`
whenever {lean}`ε.untilt = 1`. -/
theorem exists_mem_preTilt_map_eq_pow_mul_of_untilt_eq_one {ε : PreTilt A p}
    (hε : ε.untilt = 1) (l : ℕ) :
    ∃ g ∈ C, PreTilt.map p (φA g) u = ε ^ l * u := by
  refine hC.exists_mem_preTilt_map_eq_of_transitive j ι φA φF hcompat hlift htrans ?_
  rw [map_mul, map_pow, hε, one_pow, one_mul]

/-- The root transitivity criterion also matches the Teichmüller lifts of {lean}`u` and {lean}`v`.
-/
theorem exists_mem_wittVector_map_teichmuller_eq_of_transitive {v : PreTilt A p}
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g ∈ C,
      WittVector.map (PreTilt.map p (φA g)) (WittVector.teichmuller p u) =
        WittVector.teichmuller p v := by
  obtain ⟨g, hgC, hmap⟩ :=
    hC.exists_mem_preTilt_map_eq_of_transitive j ι φA φF hcompat hlift htrans hv
  exact ⟨g, hgC, by rw [WittVector.map_teichmuller, hmap]⟩

/-- Under the root transitivity criterion, some index carries the Teichmüller lift of {lean}`u`
to $`[\varepsilon]^l \cdot [u]` whenever {lean}`ε.untilt = 1`. -/
theorem exists_mem_wittVector_map_teichmuller_eq_pow_mul_of_untilt_eq_one {ε : PreTilt A p}
    (hε : ε.untilt = 1) (l : ℕ) :
    ∃ g ∈ C,
      WittVector.map (PreTilt.map p (φA g)) (WittVector.teichmuller p u) =
        WittVector.teichmuller p ε ^ l * WittVector.teichmuller p u := by
  obtain ⟨g, hgC, hmap⟩ :=
    hC.exists_mem_preTilt_map_eq_pow_mul_of_untilt_eq_one j ι φA φF hcompat hlift htrans hε l
  exact ⟨g, hgC, by rw [WittVector.map_teichmuller, hmap, map_mul, map_pow]⟩

end RootTower

end IsCompact

end
