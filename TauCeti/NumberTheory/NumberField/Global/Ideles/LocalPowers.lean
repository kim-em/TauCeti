/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.LocalPowers
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.Analysis.Normed.Field.Powers
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the finite ideles that are $`n`-th powers at finitely many places

Let $`K` be a number field, $`n \ne 0` and $`S` a finite set of finite places of $`K`. The finite
ideles that are $`n`-th powers at the places of $`S`
({name}`IsDedekindDomain.FiniteAdeleRing.localPowerSubgroup`) have index
$`\prod_{v \in S} \#(K_v^\times / (K_v^\times)^n)`
({name}`IsDedekindDomain.FiniteAdeleRing.index_localPowerSubgroup`), and that product is at most
$`n^{2 \#S + [K : \mathbb{Q}]}`
({name}`TauCeti.GlobalNumberFields.prod_card_powerClasses_adicCompletion_le`). So the index is
finite and at most $`n^{2 \#S + [K : \mathbb{Q}]}`, with no assumption on the roots of unity in $`K`
or on the places in $`S`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.index_localPowerSubgroup_le`: for $`n \ne 0`, the
  finite ideles that are $`n`-th powers at the places of $`S` have index at most
  $`n^{2 \#S + [K : \mathbb{Q}]}`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.instFiniteIndexLocalPowerSubgroup`: for $`n \ne 0` they
  have finite index.
* {forward}`IsDedekindDomain.FiniteAdeleRing.isOpen_localPowerSubgroup`: for a finite set $`W` of
  finite places and $`n \ne 0`, $`\operatorname{localPowerSubgroup}(K, W, n)` is open in
  $`\mathbb{A}_{K,f}^\times`.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII, §5 (the index of local $`n`-th powers).
* Corresponding statements in the formalization https://github.com/lsernau/grh-lean (commit
  72fead102f663d5c7a407964a13dc0cf9d977207, the source's existence theorem file): the source's bound
  on the index of local powers, the source's statement that the index of the ideles that are powers
  at given places is nonzero and bounded.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace IsDedekindDomain.FiniteAdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- *The index of the finite ideles that are {lean}`n`-th powers at {lean}`S`.* For $`n \ne 0` and a
finite set {lean}`S` of finite places of a number field {lean}`K`, the finite ideles that are
{lean}`n`-th powers at the places of {lean}`S` have index at most $`n^{2 \#S + [K : \mathbb{Q}]}` in
the finite ideles. -/
theorem index_localPowerSubgroup_le (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ}
    (hn : n ≠ 0) :
    (localPowerSubgroup K (S : Set (HeightOneSpectrum (𝓞 K))) n).index ≤
      n ^ (2 * S.card + Module.finrank ℚ K) := by
  rw [index_localPowerSubgroup]
  exact prod_card_powerClasses_adicCompletion_le S hn

/-- For $`n \ne 0` and a finite set {lean}`S` of finite places of a number field, the finite ideles
that are {lean}`n`-th powers at the places of {lean}`S` have finite index. -/
instance instFiniteIndexLocalPowerSubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ)
    [NeZero n] : (localPowerSubgroup K (S : Set (HeightOneSpectrum (𝓞 K))) n).FiniteIndex := by
  refine ⟨?_⟩
  rw [index_localPowerSubgroup, Finset.prod_ne_zero_iff]
  intro v _
  rw [← Subgroup.index_eq_card]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- For a finite set {lean}`W` of finite places of a number field {lean}`K` and $`n \ne 0`, the
finite ideles that are {lean}`n`-th powers at every place of {lean}`W` form an open subgroup of
$`\mathbb{A}_{K,f}^\times`. -/
theorem isOpen_localPowerSubgroup {W : Set (HeightOneSpectrum (𝓞 K))} (hW : W.Finite)
    {n : ℕ} (hn : n ≠ 0) :
    IsOpen (localPowerSubgroup K W n : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  have hcoe : (localPowerSubgroup K W n : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      ⋂ v ∈ W, unitsProj K v ⁻¹'
        ((powMonoidHom n : (v.adicCompletion K)ˣ →* _).range : Set (v.adicCompletion K)ˣ) := by
    ext x
    simp [mem_localPowerSubgroup_iff]
  rw [hcoe]
  refine hW.isOpen_biInter fun v _ ↦ ?_
  refine (TauCeti.isOpen_range_powMonoidHom_units (K := v.adicCompletion K) ?_).preimage
    (continuous_unitsProj v)
  rw [← map_natCast (algebraMap K (v.adicCompletion K))]
  exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn)

end IsDedekindDomain.FiniteAdeleRing
