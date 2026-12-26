/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Surjective
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonunits and domination for valuation subrings

A valuation subring $`A` of a field is determined by its nonunits, and a valuation subring
dominating $`A` (containing it, with every nonunit of $`A` a nonunit) is $`A` itself. Pulling a
valuation subring back along a field homomorphism $`f` detects nonunits through $`f`, so a valuation
subring dominates its pullback, and conversely a valuation subring pulls back to any valuation
subring that it dominates through $`f`. An element of the pullback that $`a` divides after pushing
forward is already divisible by $`a` in the pullback. Units of a valuation subring stay units in any
valuation subring whose pullback contains it, and among finitely many elements of the field, not all
zero, one of largest valuation divides all the others in the valuation subring. A ring embedded in a
field is itself a field if no proper valuation subring contains its image. The valuation ring of a
surjective valuation is a proper subring once the units of its target are nontrivial. Two elements
of the valuation subring $`O` of a valuation $`v` have the same residue exactly when their
difference has valuation $`< 1`, and, for a ring endomorphism $`\tau` preserving $`O` and $`y \in O`
with $`y - \tau y` a unit, integrality of $`a + \tau a`, $`b + \tau b` and $`a + y b` forces
integrality of $`b`, as used for traces along an involution of a local field.

For a group acting on $`L` by ring automorphisms, the translate $`g \cdot A` of a valuation subring
is its pullback along $`g^{-1}`, with units and nonunits translated accordingly; automorphisms
fixing a subfield $`K` do not change the restriction to $`K`.

Membership in the subring of an additive valuation is equivalent to nonnegativity.

## Main results

* {forward}`AddValuation.mem_toValuation_valuationSubring_iff`: additive valuation subring
  membership.

* {forward}`ValuationSubring.comap_comap_algebraMap`: pullback along a tower of fields is
  transitive.
* {forward}`ValuationSubring.mem_nonunits_comap`: nonunits of a pulled-back valuation subring.
* {forward}`ValuationSubring.pow_mem_iff`, {forward}`ValuationSubring.pow_mem_nonunits_iff`:
  membership in a valuation subring and in its nonunits is detected by any nonzero power.
* {forward}`ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem`: a nonzero element has valuation
  $`1` exactly when it and its inverse lie in the valuation subring.
* {forward}`ValuationSubring.exists_mk0_valuation_eq`: every unit of the value group is the
  valuation of a nonzero element.
* {forward}`Valuation.monotone_iff_valuationSubring`: monotonicity under $`v` agrees with
  monotonicity under the valuation {name}`ValuationSubring.valuation` of the valuation subring
  {name}`Valuation.valuationSubring` of $`v`.
* {forward}`Valuation.mulArchimedean_valueGroup_units_valuationSubring`: {name}`MulArchimedean` on
  $`\Gamma_0^x` transfers to the units of the value group {name}`ValuationSubring.ValueGroup` of the
  valuation subring {name}`Valuation.valuationSubring` of $`v`.
* {forward}`Valuation.monotone_iff_valuationSubring`: monotonicity of a family of field elements
  under a valuation $`v` agrees with monotonicity under the valuation of the valuation subring
  {name}`Valuation.valuationSubring` of $`v`.
* {forward}`ValuationSubring.exists_ne_zero_and_div_mem`: among finitely many elements, not all
  zero, one is nonzero and divides all the others in $`O`.
* {forward}`ValuationSubring.eq_of_le_of_nonunits_le`: a valuation subring equals any valuation
  subring dominating it.
* {forward}`ValuationSubring.coe_mem_iff_of_le`: a nonzero element lies in a coarsening $`S` of $`A`
  exactly when it lies in $`A` or is a unit of $`S`.
* {forward}`ValuationSubring.valuation_eq_one_of_le`,
  {forward}`ValuationSubring.valuation_eq_one_of_mem_of_notMem`: units of $`A` are units of every
  coarsening $`B`, and so are the elements of $`B` outside $`A`.
* {forward}`ValuationSubring.isCoatom_toSubring`: a proper valuation subring of Krull dimension at
  most one is maximal among proper subrings, by Mathlib’s {name}`ValuationSubring.ofLE` and
  {name}`ValuationSubring.eq_of_lt`; {forward}`ValuationSubring.toSubring_ofLE` identifies the
  underlying overring.
* {forward}`ValuationSubring.isLocalHom_restrict`: a valuation subring dominates its pullback.
* {forward}`ValuationSubring.comap_span_singleton_restrict`: divisibility in a pulled-back valuation
  subring is detected after pushing forward, so its quotient by $`a` embeds into the quotient by
  $`f(a)`.
* {forward}`ValuationSubring.under_maximalIdeal_comap`: for the scoped algebra structure
  {forward}`ValuationSubring.algebraComap` of the pullback {name}`ValuationSubring.comap` of $`A`
  along $`f` on $`A`, the maximal ideal of $`A` lies over that of the pullback.
* {forward}`ValuationSubring.smulCommClass_comap`: if the actions of $`G` and $`K` on $`L` commute
  and $`G` preserves $`A`, then the actions of $`G` and $`A \cap K` on $`A` commute.
* {forward}`ValuationSubring.isInvariant_comap`: if every $`G`-invariant element of $`L` comes from
  $`K` and $`G` preserves $`A`, then every $`G`-invariant element of $`A` comes from $`A \cap K`.
* {forward}`ValuationSubring.continuousSMul_of_isOpen_stabilizer`: if $`G` acts on $`L` and
  preserves $`A`, and the stabilizers of the elements of $`A` are open, then $`G` acts continuously
  on the discrete $`A`.
* {forward}`ValuationSubring.comap_eq_of_map_maximalIdeal_le`: a valuation subring $`W` of $`L`
  pulls back to a valuation subring $`V` of $`K` when $`V` maps through a ring $`S` into $`W`, with
  its maximal ideal landing in an ideal of $`S` that is sent into the nonunits of $`W`.
* {forward}`RingHom.isField_of_forall_valuationSubring_eq_top`: a subring of a field lying in no
  proper valuation subring is a field.
* {forward}`RingHom.exists_valuationSubring_mem_and_image_subset_nonunits`: a ring map to a field
  whose kernel lies in a proper ideal $`Q` maps into a valuation subring with $`Q` sent to its
  nonunits.
* {forward}`RingHom.exists_valuationSubring_mem_and_mem_nonunits_iff`: for a ring map $`\varphi` to
  a field and a prime $`\mathfrak{p}` containing its kernel, some valuation subring contains
  $`\varphi(R)`, and $`\varphi r` is a nonunit of it exactly when $`r \in \mathfrak{p}`.
* {forward}`RingEquiv.valuationSubringComap`: a field isomorphism $`e` restricts to a ring
  isomorphism from the pullback {name}`ValuationSubring.comap` of a valuation subring $`O` along
  $`e` onto $`O`.
* {forward}`ValuationSubring.pointwise_smul_eq_comap`: the translate $`g \cdot A` is the pullback of
  $`A` along the action of $`g^{-1}`.
* {forward}`ValuationSubring.comap_algebraMap_pointwise_smul`: translates of $`A` by automorphisms
  fixing $`K` have the same restriction to $`K`.
* {forward}`ValuationSubring.valuation_algebraMap_le_iff`: values of elements of $`K` compare in a
  prolongation $`W` of $`V` to $`L` as they do in $`V`.
* {forward}`ValuationSubring.valuationSubringValuationEquiv`: the valuation subring of the valuation
  {name}`ValuationSubring.valuation` of $`A` is $`A`, as a ring isomorphism.
* {forward}`ValuationSubring.exists_comap_eq`: any valuation subring extends along a field
  embedding.
* {forward}`ValuationSubring.integralClosure_toSubring_le_iff`: containment of the integral closure
  is equivalent to containment of the base valuation subring upon restriction.
* {forward}`ValuationSubring.isIntegral_iff_forall_algebraMap_mem`: an element is integral over a
  ring $`R` exactly when it lies in every valuation subring containing the image of $`R`.
* {forward}`ValuationSubring.isIntegral_iff_forall_comap_le`: the integral closure is the
  intersection of valuation subrings whose restrictions contain the base valuation subring.
* {forward}`ValuationSubring.algebraMap_integralClosure_mem`: a valuation subring whose restriction
  contains the base valuation subring contains its integral closure.
* {forward}`ValuationSubring.mem_of_isAlgebraic`: a valuation subring containing a subfield contains
  every element algebraic over it.
* {forward}`ValuationSubring.eq_top_of_forall_algebraMap_mem`: for $`L` algebraic over $`k`, a
  valuation subring containing $`k` is all of $`L`.
* {forward}`ValuationSubring.valuation_algebraMap_integralClosure_le_one`: the valuation of a
  valuation subring is at most $`1` on the image of the integral closure of a ring integral
  over $`\mathbb{Z}`.
* {forward}`Valuation.valuationSubring_ne_top_of_surjective`: for a surjective valuation from a
  field into a linearly ordered commutative group with zero $`\Gamma_0` with $`\Gamma_0^x`
  nontrivial, the valuation ring is a proper subring.
* {forward}`Valuation.residue_eq_residue_iff_sub_lt_one`: two elements of the valuation subring of
  $`v` have the same reduction exactly when their difference has valuation $`< 1`.
* {forward}`Valuation.mem_valuationSubring_of_add_mul_mem`: for a ring endomorphism $`\tau`
  preserving the valuation subring $`O` and $`y \in O` with $`y - \tau y` a unit of $`O`, if
  $`a + \tau a`, $`b + \tau b` and $`a + y b` lie in $`O`, then so does $`b`.
* {forward}`TauCeti.exists_valuationRing_of_isPrime_le`: a prime $`P` and an ideal $`Q \supseteq P`
  of an algebra over a local ring $`V`, lying over the zero ideal and the maximal ideal of $`V`,
  yield a map from the algebra to a valuation domain that is injective and local on $`V`.
* {forward}`ValuationSubring.relIndex_leAddSubgroup_one`: the relative index of
  $`\{x \mid \operatorname{valuation}_A(x) \le 1\}` in $`A` is $`1`.
* {forward}`ValuationSubring.relIndex_leAddSubgroup_eq_card_residueField`: for a uniformizer
  $`\varpi` of $`A`, the relative index of
  $`\{x \mid \operatorname{valuation}_A(x) \le \operatorname{valuation}_A(\varpi)\}` in $`A` equals
  the cardinality {name}`Nat.card` of the residue field {name}`IsLocalRing.ResidueField` of $`A`.
* {forward}`ValuationSubring.residue_pow_eq_self_iff`: the residue of $`x \in A` satisfies
  $`x^q = x` exactly when $`|x^q - x| < 1`.
* {forward}`ValuationSubring.forall_pow_eq_self_residueField_iff`: the identity $`x^q = x` holds on
  the residue field of $`A` exactly when $`|x^q - x| < 1` for every $`x` with $`|x| \le 1`.

## References

* [Stacks Project, Tag 00IA](https://stacks.math.columbia.edu/tag/00IA) (valuation rings
  dominating a local ring).
* {forward}`ValuationSubring.isIntegral_iff_forall_algebraMap_mem` generalizes
  [New.Variety.isIntegralElem\_of\_valuationSubring][NoetherNormalization-133] in
  [grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean][NoetherNormalization] of grh-lean
  (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC) to an equivalence.
* {forward}`ValuationSubring.algebraComap`, {forward}`ValuationSubring.under_maximalIdeal_comap`,
  {forward}`ValuationSubring.finite_quotient_under_maximalIdeal`,
  {forward}`ValuationSubring.mulSemiringAction`, {forward}`ValuationSubring.smulCommClass_comap`,
  {forward}`ValuationSubring.isInvariant_comap` and
  {forward}`ValuationSubring.continuousSMul_of_isOpen_stabilizer` are the setup of the adaptation of
  [New.IsLocalGalois.frobenius\_spec][LocalFields-101] in
  [grh/src/Lib/ClassField/Places/LocalFields.lean][LocalFields] of
  [grh-lean](https://github.com/lsernau/grh-lean) (same commit and license) in
  {module -checked}`TauCeti.FieldTheory.Galois.IsLocalGaloisGroup.Frobenius`.

[NoetherNormalization]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[NoetherNormalization-133]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean#L133
[LocalFields-101]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/LocalFields.lean#L101
[LocalFields]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/LocalFields.lean
-/

public section

universe v

open IsLocalRing

namespace ValuationSubring

instance {K : Type*} [Field K] (V : ValuationSubring K) : IsLocalRing V.toSubring :=
  inferInstanceAs (IsLocalRing V)

variable {K L : Type*} [Field K] [Field L]

/-- Pulling a valuation subring back along the identity does not change it. -/
@[simp]
theorem comap_id (A : ValuationSubring K) : A.comap (RingHom.id K) = A :=
  ext _ _ fun _ ↦ mem_comap

/-- In a tower of fields $`L / M / K`, pulling a valuation subring of {lean}`L` back to {lean}`M`
and then to {lean}`K` gives its pullback to {lean}`K`. -/
theorem comap_comap_algebraMap {M : Type*} [Field M] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] (A : ValuationSubring L) :
    (A.comap (algebraMap M L)).comap (algebraMap K M) = A.comap (algebraMap K L) := by
  rw [comap_comap, ← IsScalarTower.algebraMap_eq]

/-- An element lies in the nonunits of a pulled-back valuation subring exactly when its image
lies in the nonunits of the original one. -/
@[simp]
theorem mem_nonunits_comap {A : ValuationSubring L} {f : K →+* L} {x : K} :
    x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits := by
  simp [mem_nonunits_iff_or, map_inv₀]

/-- A valuation subring contains an element as soon as it contains a nonzero power of it. -/
theorem pow_mem_iff (A : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ A ↔ x ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_pow, pow_le_one_iff hn]

/-- An element is a nonunit of a valuation subring exactly when a nonzero power of it is. -/
theorem pow_mem_nonunits_iff (A : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ A.nonunits ↔ x ∈ A.nonunits := by
  rw [mem_nonunits_iff, mem_nonunits_iff, map_pow, pow_lt_one_iff hn]

/-- A nonzero element has valuation $`1` exactly when it and its inverse both lie in the valuation
subring. -/
theorem valuation_eq_one_iff_mem_and_inv_mem (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ ((Valuation.pos_iff _).mpr hx), le_antisymm_iff]

/-- Every unit of the value group of {lean}`R` is the valuation $`|x|` of some nonzero $`x`. -/
theorem exists_mk0_valuation_eq {R : ValuationSubring K} (γ : R.ValueGroupˣ) :
    ∃ x : K, ∃ hx : x ≠ 0, Units.mk0 (R.valuation x) (by simpa using hx) = γ := by
  obtain ⟨x, hx⟩ := R.valuation_surjective γ
  exact ⟨x, (Valuation.ne_zero_iff _).mp (hx ▸ γ.ne_zero), Units.ext hx⟩

/-- Units of {lean}`O` are sent to units of every valuation subring {lean}`W` of {lean}`L` whose
pullback along {lean}`f : K →+* L` contains {lean}`O`. -/
theorem valuation_map_eq_one {O : ValuationSubring K} {W : ValuationSubring L} {f : K →+* L}
    (hW : O ≤ W.comap f) {a : K} (ha : O.valuation a = 1) : W.valuation (f a) = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h₁ : W.valuation (f a) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (hW ((O.valuation_le_one_iff a).mp ha.le))
  have h₂ : W.valuation (f a⁻¹) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr
      (hW ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, ha, inv_one])))
  have hmul : W.valuation (f a) * W.valuation (f a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  by_contra hne
  exact (mul_lt_one_of_lt_of_le (lt_of_le_of_ne h₁ hne) h₂).ne hmul

/-- *Clearing denominators in a valuation subring.* Among finitely many elements $`g(i)` of
{lean}`K`, $`i \in s`, not all zero, there is a nonzero $`g(k)` dividing all the others in
{lean}`O`, namely one of largest valuation. -/
theorem exists_ne_zero_and_div_mem (O : ValuationSubring K) {ι : Type*} {s : Finset ι}
    {g : ι → K} (h : ∃ i ∈ s, g i ≠ 0) : ∃ k ∈ s, g k ≠ 0 ∧ ∀ i ∈ s, g i / g k ∈ O := by
  obtain ⟨i₀, hi₀s, hi₀⟩ := h
  obtain ⟨k, hks, hkmax⟩ := s.exists_max_image (fun i ↦ O.valuation (g i)) ⟨i₀, hi₀s⟩
  have hgk : g k ≠ 0 := by
    intro hk
    have := hkmax i₀ hi₀s
    rw [hk, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    exact hi₀ this
  refine ⟨k, hks, hgk, fun i hi ↦ ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hkmax i hi) zero_le

/-- A valuation subring is determined by any valuation subring dominating it: if $`A \le B` and
every nonunit of {lean}`A` is a nonunit of {lean}`B`, then $`A = B`. -/
theorem eq_of_le_of_nonunits_le {A B : ValuationSubring K} (h : A ≤ B)
    (h' : A.nonunits ≤ B.nonunits) : A = B :=
  nonunits_injective (le_antisymm h' (nonunits_le_nonunits.mpr h))

/-- A nonzero element of {lean}`K` lies in a coarsening {lean}`S` of {lean}`A` exactly when it lies
in {lean}`A` or is a unit of {lean}`S`. -/
theorem coe_mem_iff_of_le {A S : ValuationSubring K} (h : A ≤ S) (x : Kˣ) :
    (x : K) ∈ S ↔ (x : K) ∈ A ∨ x ∈ S.unitGroup := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine (A.mem_or_inv_mem x).imp_right fun hinv ↦ ?_
    rw [mem_unitGroup_iff]
    refine le_antisymm ((valuation_le_one_iff S _).mpr hx) ?_
    have := (valuation_le_one_iff S _).mpr (h hinv)
    rwa [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr x.ne_zero))]
      at this
  · rintro (hx | hx)
    · exact h hx
    · exact (valuation_le_one_iff S _).mp ((mem_unitGroup_iff S x).mp hx).le

/-- A unit of a valuation subring {lean}`A` is a unit of every coarsening {lean}`B` of {lean}`A`. -/
theorem valuation_eq_one_of_le {A B : ValuationSubring K} (h : A ≤ B) {x : K}
    (hx : A.valuation x = 1) : B.valuation x = 1 :=
  valuation_map_eq_one (f := RingHom.id K) (by rwa [comap_id]) hx

/-- An element of a coarsening {lean}`B` of {lean}`A` that does not lie in {lean}`A` is a unit of
{lean}`B`. -/
theorem valuation_eq_one_of_mem_of_notMem {A B : ValuationSubring K} (h : A ≤ B) {x : K}
    (hxB : x ∈ B) (hxA : x ∉ A) : B.valuation x = 1 := by
  have hx0 : x ≠ 0 := fun hx ↦ hxA (hx ▸ A.zero_mem)
  exact (B.valuation_eq_one_iff_mem_and_inv_mem hx0).mpr
    ⟨hxB, h ((A.mem_or_inv_mem x).resolve_left hxA)⟩

/-- The subring underlying the valuation subring obtained by extending {lean}`R` to {lean}`S`. -/
@[simp] theorem toSubring_ofLE (R : ValuationSubring K) (S : Subring K) (h : R.toSubring ≤ S) :
    (R.ofLE S h).toSubring = S := rfl

/-- A proper valuation subring of Krull dimension at most one is maximal among proper subrings
of the ambient field. -/
theorem isCoatom_toSubring (A : ValuationSubring K) [Ring.KrullDimLE 1 A] (hA : A ≠ ⊤) :
    IsCoatom A.toSubring := by
  refine ⟨fun h ↦ hA (toSubring_injective (h.trans toSubring_top.symm)), fun S hS ↦ ?_⟩
  have hsub : A.toSubring < (A.ofLE S hS.le).toSubring := by
    rwa [toSubring_ofLE]
  have hlt : A < A.ofLE S hS.le :=
    SetLike.coe_ssubset_coe.mp (SetLike.coe_ssubset_coe.mpr hsub)
  rw [← toSubring_ofLE A S hS.le, A.eq_of_lt hlt, toSubring_top]

/-- The inclusion of a pulled-back valuation subring {lean}`A.comap f` into {lean}`A` is a local
homomorphism: a valuation subring dominates its pullback. -/
theorem isLocalHom_restrict (A : ValuationSubring L) (f : K →+* L) {B : ValuationSubring K}
    (hB : B = A.comap f) : IsLocalHom (f.restrict B A fun _ hx ↦ mem_comap.mp (hB ▸ hx)) := by
  refine ⟨fun ⟨x, hx⟩ ha ↦ ?_⟩
  subst hB
  rw [← notMem_maximalIdeal, ← coe_mem_nonunits_iff] at ha ⊢
  exact mem_nonunits_comap.not.mpr ha

/-- Divisibility in a pulled-back valuation subring {lean}`A.comap f` is detected in {lean}`A`: the
principal ideal of {lean}`A` generated by the image of {lean}`a` pulls back to the principal ideal
generated by {lean}`a`. So {lean}`(A.comap f) ⧸ Ideal.span {a}` embeds into $`A / (f a)`, by
{name}`Ideal.quotientMap_injective'`. -/
theorem comap_span_singleton_restrict (A : ValuationSubring L) (f : K →+* L) (a : A.comap f) :
    (Ideal.span {f.restrict (A.comap f) A (fun _ ↦ mem_comap.mp) a}).comap
        (f.restrict (A.comap f) A fun _ ↦ mem_comap.mp) = Ideal.span {a} := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, map_dvd _⟩
  have hc' : f x = f a * c := by simpa using congrArg Subtype.val hc
  by_cases ha : (a : K) = 0
  · rw [ha, map_zero, zero_mul, map_eq_zero] at hc'
    exact (Subtype.ext hc' : x = 0) ▸ dvd_zero a
  · have hd : (x : K) / a ∈ A.comap f := by
      rw [mem_comap, map_div₀, hc', mul_div_cancel_left₀ _ ((map_ne_zero f).mpr ha)]
      exact c.property
    exact ⟨⟨_, hd⟩, Subtype.ext (by rw [MulMemClass.coe_mul, mul_div_cancel₀ (x : K) ha])⟩

/-- Let {lean}`ψ : S →+* L` map into a valuation subring {lean}`W` of the field {lean}`L`, sending
an ideal {lean}`Q` into the nonunits of {lean}`W`. If a valuation subring {lean}`V` of {lean}`K`
maps to {lean}`S` with its maximal ideal in {lean}`Q`, compatibly with {lean}`g : K →+* L`, then
{lean}`W` dominates the image of {lean}`V`, so {lean}`W` pulls back to {lean}`V`. -/
theorem comap_eq_of_map_maximalIdeal_le {S : Type*} [CommRing S]
    {V : ValuationSubring K} {W : ValuationSubring L} (ι : V →+* S) (ψ : S →+* L) {Q : Ideal S}
    (hQ : (maximalIdeal V).map ι ≤ Q) (hmem : ∀ s, ψ s ∈ W) (hnon : ∀ s ∈ Q, ψ s ∈ W.nonunits)
    (g : K →+* L) (hg : ∀ v : V, g v = ψ (ι v)) : W.comap g = V := by
  refine (eq_of_le_of_nonunits_le (fun x hx ↦ ?_) fun x hx ↦ ?_).symm
  · simpa only [mem_comap, hg ⟨x, hx⟩] using hmem (ι ⟨x, hx⟩)
  · simpa only [mem_nonunits_comap, hg ⟨x, nonunits_subset hx⟩] using
      hnon _ (hQ (Ideal.mem_map_of_mem _ (coe_mem_nonunits_iff.mp hx)))

/-- The maximal ideal {lean}`A.nonunits` of a valuation subring absorbs multiplication by
elements of {lean}`A` on the right: if {lean}`y ∈ A.nonunits` and $`s \in A` then
{lean}`y * s ∈ A.nonunits`. -/
theorem mul_mem_nonunits_right (A : ValuationSubring K) {y s : K} (hy : y ∈ A.nonunits)
    (hs : s ∈ A) : y * s ∈ A.nonunits := by
  rw [mem_nonunits_iff_exists_mem_maximalIdeal] at hy ⊢
  obtain ⟨hyA, hy⟩ := hy
  exact ⟨A.mul_mem _ _ hyA hs, Ideal.mul_mem_right ⟨s, hs⟩ _ hy⟩

/-- The maximal ideal {lean}`A.nonunits` of a valuation subring absorbs multiplication by
elements of {lean}`A` on the left: if $`s \in A` and {lean}`y ∈ A.nonunits` then
{lean}`s * y ∈ A.nonunits`. -/
theorem mul_mem_nonunits_left (A : ValuationSubring K) {y s : K} (hs : s ∈ A)
    (hy : y ∈ A.nonunits) : s * y ∈ A.nonunits := by
  rw [mul_comm]
  exact A.mul_mem_nonunits_right hy hs

section Comap

variable (A : ValuationSubring L) (f : K →+* L)

/-- The pullback {lean}`A.comap f` is a subring of {lean}`A` through {lean}`f`: the algebra
structure of the restriction of {lean}`f`. Scoped, since it depends on the choice of {lean}`f`. -/
noncomputable scoped instance algebraComap : Algebra (A.comap f) A :=
  (f.restrict (A.comap f) A fun _ ↦ mem_comap.mp).toAlgebra

variable {A f} in
/-- The algebra map of {name}`algebraComap` is the restriction of {lean}`f`. -/
@[simp]
theorem coe_algebraMap_comap (x : A.comap f) : ((algebraMap (A.comap f) A x : A) : L) = f x :=
  (rfl)

/-- The maximal ideal of {lean}`A` lies over the maximal ideal of the pullback {lean}`A.comap f`. -/
theorem under_maximalIdeal_comap :
    (maximalIdeal A).under (A.comap f) = maximalIdeal (A.comap f) :=
  Ideal.ext fun x ↦ by
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, ← coe_mem_nonunits_iff]
    exact mem_nonunits_comap.symm

/-- The residue field of {lean}`A.comap f`, read as a quotient by the ideal below the maximal ideal
of {lean}`A`, is finite as soon as it is. -/
scoped instance finite_quotient_under_maximalIdeal [Finite (ResidueField (A.comap f))] :
    Finite (A.comap f ⧸ (maximalIdeal A).under (A.comap f)) :=
  A.under_maximalIdeal_comap f ▸ ‹Finite (ResidueField (A.comap f))›

end Comap

/-- The action of {lean}`G` on a {lean}`G`-invariant valuation subring {lean}`A`, by restriction.
Scoped, as the instance {name}`IsInvariantSubring.toMulSemiringAction` acts on {lean}`A.toSubring`
rather than on {lean}`A`. -/
scoped instance mulSemiringAction {G : Type*} [Monoid G] [MulSemiringAction G L]
    (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] : MulSemiringAction G A :=
  IsInvariantSubring.toMulSemiringAction G A.toSubring

/-- The action {name}`mulSemiringAction` of {lean}`G` on {lean}`A` is the restriction of its action
on {lean}`L`. -/
@[simp]
theorem coe_smul_of_isInvariantSubring {G : Type*} [Monoid G] [MulSemiringAction G L]
    (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] (g : G) (x : A) :
    ((g • x : A) : L) = g • (x : L) :=
  (rfl)

/-- If the actions of {lean}`G` and {lean}`K` on {lean}`L` commute, then so do those of {lean}`G`
and of $`A \cap K` on a {lean}`G`-invariant valuation subring {lean}`A`. -/
scoped instance smulCommClass_comap {G : Type*} [Monoid G] [MulSemiringAction G L] [Algebra K L]
    [SMulCommClass G K L] (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] :
    SMulCommClass G (A.comap (algebraMap K L)) A :=
  ⟨fun g r x ↦ Subtype.ext <| by
    -- both actions on `A` are restrictions of those on `L`
    simp only [Algebra.smul_def, MulMemClass.coe_mul, coe_smul_of_isInvariantSubring,
      coe_algebraMap_comap, smul_mul', smul_algebraMap]⟩

/-- If every {lean}`G`-invariant element of {lean}`L` comes from {lean}`K`, then every
{lean}`G`-invariant element of a {lean}`G`-invariant valuation subring {lean}`A` comes from
$`A \cap K`. -/
scoped instance isInvariant_comap {G : Type*} [Group G] [MulSemiringAction G L] [Algebra K L]
    [Algebra.IsInvariant K L G] (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] :
    Algebra.IsInvariant (A.comap (algebraMap K L)) A G :=
  ⟨fun x hx ↦ by
    obtain ⟨y, hy⟩ := Algebra.IsInvariant.isInvariant (A := K) (G := G) (x : L)
      fun g ↦ by rw [← coe_smul_of_isInvariantSubring, hx g]
    exact ⟨⟨y, mem_comap.2 (hy ▸ x.property)⟩,
      Subtype.ext <| (coe_algebraMap_comap _).trans hy⟩⟩

/-- A topological group {lean}`G` acts continuously on a {lean}`G`-invariant valuation subring
{lean}`A` with the discrete topology when the stabilizers in {lean}`G` of the elements of {lean}`A`
are open. -/
theorem continuousSMul_of_isOpen_stabilizer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G L] (A : ValuationSubring L)
    [IsInvariantSubring G A.toSubring] [TopologicalSpace A] [DiscreteTopology A]
    (h : ∀ x ∈ A, IsOpen (MulAction.stabilizer G x : Set G)) : ContinuousSMul G A :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    have hx : MulAction.stabilizer G x = MulAction.stabilizer G (x : L) := by
      ext g
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
        ← coe_smul_of_isInvariantSubring, Subtype.coe_inj]
    exact hx ▸ h x x.property

section Pointwise

open scoped Pointwise

variable {G : Type*} [Group G] [MulSemiringAction G L]

/-- The translate $`g \cdot A` of a valuation subring is its pullback along the action of $`g^{-1}`.
-/
theorem pointwise_smul_eq_comap (g : G) (A : ValuationSubring L) :
    g • A = A.comap (MulSemiringAction.toRingHom G L g⁻¹) := by
  ext x
  rw [mem_comap, mem_pointwise_smul_iff_inv_smul_mem, MulSemiringAction.toRingHom_apply]

/-- $`g \cdot x` is a nonunit of $`g \cdot A` exactly when {lean}`x` is a nonunit of {lean}`A`. -/
@[simp]
theorem smul_mem_nonunits_pointwise_smul_iff {g : G} {A : ValuationSubring L} {x : L} :
    g • x ∈ (g • A).nonunits ↔ x ∈ A.nonunits := by
  rw [pointwise_smul_eq_comap, mem_nonunits_comap, MulSemiringAction.toRingHom_apply,
    inv_smul_smul]

/-- $`g \cdot x` is a unit of $`g \cdot A` exactly when {lean}`x` is a unit of {lean}`A`. -/
@[simp]
theorem valuation_pointwise_smul_smul_eq_one_iff {g : G} {A : ValuationSubring L} {x : L} :
    (g • A).valuation (g • x) = 1 ↔ A.valuation x = 1 := by
  simp only [eq_iff_le_not_lt, valuation_le_one_iff, ← mem_nonunits_iff,
    smul_mem_pointwise_smul_iff, smul_mem_nonunits_pointwise_smul_iff]

/-- Automorphisms fixing {lean}`K` do not change the restriction of a valuation subring to
{lean}`K`. -/
@[simp]
theorem comap_algebraMap_pointwise_smul [Algebra K L] [SMulCommClass G K L] (g : G)
    (A : ValuationSubring L) :
    (g • A).comap (algebraMap K L) = A.comap (algebraMap K L) := by
  ext a
  rw [mem_comap, mem_comap, mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

end Pointwise

end ValuationSubring

namespace RingHom

/-- If {lean}`ψ : R →+* L` is a ring map to a field whose kernel lies in a proper ideal {lean}`Q`,
then some valuation subring of {lean}`L` contains the range of {lean}`ψ` and has the image of
{lean}`Q` among its nonunits. -/
theorem exists_valuationSubring_mem_and_image_subset_nonunits {R L : Type*} [CommRing R]
    [Field L] (ψ : R →+* L) {Q : Ideal R} (hQ : Q ≠ ⊤) (hker : RingHom.ker ψ ≤ Q) :
    ∃ W : ValuationSubring L, (∀ x, ψ x ∈ W) ∧ ∀ x ∈ Q, ψ x ∈ W.nonunits := by
  have hQ' : Q.map ψ.rangeRestrict ≠ ⊤ := fun htop ↦ hQ <| by
    have := Ideal.comap_map_of_surjective _ ψ.rangeRestrict_surjective Q
    rw [htop, Ideal.comap_top, sup_eq_left.mpr] at this
    · exact this.symm
    · intro x hx
      exact hker (congrArg Subtype.val (Ideal.mem_bot.mp hx))
  obtain ⟨W, hrange, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring _ hQ'
  exact ⟨W, fun x ↦ hrange ⟨x, rfl⟩, fun x hx ↦
    hnon ⟨ψ.rangeRestrict x, Ideal.mem_map_of_mem _ hx, rfl⟩⟩

/-- *A valuation subring dominating a prime.* Let {lean}`φ : R →+* L` be a ring map to a field and
{lean}`𝔭` a prime ideal of {lean}`R` containing the kernel of {lean}`φ`. Some valuation subring $`V`
of {lean}`L` contains $`\varphi(R)`, and $`\varphi r` is a nonunit of $`V` exactly when
$`r \in \mathfrak{p}`. -/
theorem exists_valuationSubring_mem_and_mem_nonunits_iff {R L : Type*} [CommRing R] [Field L]
    (φ : R →+* L) (𝔭 : Ideal R) [𝔭.IsPrime] (hker : RingHom.ker φ ≤ 𝔭) :
    ∃ V : ValuationSubring L, (∀ r, φ r ∈ V) ∧ ∀ r, φ r ∈ V.nonunits ↔ r ∈ 𝔭 := by
  -- the image `P` of `𝔭` in the range of `φ` is prime, and pulls back to `𝔭`
  have hφ : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have hker' : RingHom.ker φ.rangeRestrict ≤ 𝔭 := by rwa [RingHom.ker_rangeRestrict]
  let P : Ideal φ.range := 𝔭.map φ.rangeRestrict
  have : P.IsPrime := Ideal.map_isPrime_of_surjective hφ hker'
  have hP (r : R) : φ.rangeRestrict r ∈ P ↔ r ∈ 𝔭 := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ hφ, sup_eq_left.mpr hker']
  -- a valuation subring `V` dominating the localisation of the range of `φ` at `P`
  obtain ⟨V, hle, hloc⟩ := (LocalSubring.ofPrime φ.range P).exists_le_valuationSubring
  have hmem (r : R) : φ r ∈ V := hle (LocalSubring.le_ofPrime _ _ (φ.rangeRestrict r).property)
  -- domination: `φ r` is a unit of `V` exactly when `r ∉ 𝔭`
  have hunit (r : R) : IsUnit (⟨φ r, hmem r⟩ : V) ↔ r ∉ 𝔭 := by
    rw [← hP, ← Ideal.mem_primeCompl_iff, ← IsLocalization.AtPrime.isUnit_to_map_iff
      (LocalSubring.ofPrime φ.range P).toSubring P, ← isUnit_map_iff (Subring.inclusion hle)]
    -- both elements of `V` have underlying element `φ r` of `L`
    rfl
  refine ⟨V, hmem, fun r ↦ ?_⟩
  rw [ValuationSubring.coe_mem_nonunits_iff (a := ⟨φ r, hmem r⟩), IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, hunit, not_not]

/-- A ring embedded in a field {lean}`L` is a field if its image lies in no valuation subring of
{lean}`L` other than {lean}`L` itself. -/
theorem isField_of_forall_valuationSubring_eq_top {R L : Type*} [CommRing R] [Field L]
    (ψ : R →+* L) (hψ : Function.Injective ψ)
    (h : ∀ W : ValuationSubring L, (∀ x, ψ x ∈ W) → W = ⊤) : IsField R := by
  have : Nontrivial R := ψ.domain_nontrivial
  by_contra hR
  obtain ⟨I, hbot, htop⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp hR
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot.ne'
  obtain ⟨W, hrange, hnon⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits htop.ne
    (by simp [(injective_iff_ker_eq_bot ψ).mp hψ])
  have := (h W hrange ▸ hnon x hxI : ψ x ∈ (⊤ : ValuationSubring L).nonunits)
  rw [ValuationSubring.mem_nonunits_iff_or] at this
  exact this.elim (fun h0 ↦ hx0 (hψ (h0.trans (map_zero ψ).symm)))
    fun h' ↦ h' (ValuationSubring.mem_top _)

end RingHom

namespace RingEquiv

variable {K L : Type*} [Field K] [Field L]

/-- A field isomorphism {lean}`e : K ≃+* L` restricts to a ring isomorphism from the pullback
{lean}`O.comap (e : K →+* L)` of a valuation subring {lean}`O` of {lean}`L` onto {lean}`O`. -/
@[expose, simps!]
def valuationSubringComap (e : K ≃+* L) (O : ValuationSubring L) :
    O.comap (e : K →+* L) ≃+* O :=
  e.restrict _ _ fun _ ↦ ValuationSubring.mem_comap

end RingEquiv

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

/-- The valuation subring of {lean}`A.valuation` is {lean}`A` (Mathlib's
{name}`ValuationSubring.valuationSubring_valuation`), as a ring isomorphism. -/
noncomputable def valuationSubringValuationEquiv (A : ValuationSubring K) :
    A.valuation.valuationSubring ≃+* A :=
  RingEquiv.subringCongr (congrArg ValuationSubring.toSubring A.valuationSubring_valuation)

@[simp]
theorem coe_valuationSubringValuationEquiv_apply (A : ValuationSubring K)
    (x : A.valuation.valuationSubring) : (A.valuationSubringValuationEquiv x : K) = x := by
  rw [valuationSubringValuationEquiv]
  exact RingEquiv.coe_subringCongr_apply _ x

@[simp]
theorem coe_valuationSubringValuationEquiv_symm_apply (A : ValuationSubring K) (x : A) :
    (A.valuationSubringValuationEquiv.symm x : K) = x := by
  rw [valuationSubringValuationEquiv, RingEquiv.subringCongr_symm]
  exact RingEquiv.coe_subringCongr_apply _ x

/-- A valuation subring of {lean}`K` extends along any embedding into a field {lean}`L`. -/
theorem exists_comap_eq (A : ValuationSubring K) (f : K →+* L) :
    ∃ B : ValuationSubring L, B.comap f = A := by
  let ψ := f.comp A.subtype
  obtain ⟨B, hmem, hnon⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits
    (maximalIdeal.isMaximal A).ne_top (by
      rw [(RingHom.injective_iff_ker_eq_bot ψ).mp (f.injective.comp A.subtype_injective)]
      exact bot_le)
  have hmax : (maximalIdeal A).map (RingHom.id A) ≤ maximalIdeal A := by rw [Ideal.map_id]
  -- The composite `ψ` applies `f` to the underlying field element.
  exact ⟨B, comap_eq_of_map_maximalIdeal_le (RingHom.id A) ψ hmax hmem hnon f fun _ ↦ rfl⟩

/-- A valuation subring contains the integral closure of a base valuation subring exactly when
its restriction contains that base valuation subring. -/
theorem integralClosure_toSubring_le_iff [Algebra K L] (B : ValuationSubring L)
    {A : ValuationSubring K} :
    (integralClosure A L).toSubring ≤ B.toSubring ↔ A ≤ B.comap (algebraMap K L) := by
  have : IsIntegrallyClosedIn B.toSubring L := inferInstanceAs (IsIntegrallyClosedIn B L)
  rw [Subring.integralClosure_le_iff]
  simp only [mem_toSubring, IsScalarTower.algebraMap_apply A K L, algebraMap_apply, ← mem_comap,
    Subtype.forall, IsMemLE.le_iff_mem_imp_mem]

/-- An element of {lean}`L` is integral over a ring {lean}`R` exactly when it lies in every
valuation subring of {lean}`L` containing the image of {lean}`R`: the integral closure of {lean}`R`
in {lean}`L` is the intersection of these valuation subrings. -/
theorem isIntegral_iff_forall_algebraMap_mem {R : Type*} [CommRing R] [Algebra R L] {x : L} :
    IsIntegral R x ↔ ∀ V : ValuationSubring L, (∀ a : R, algebraMap R L a ∈ V) → x ∈ V := by
  refine ⟨fun hx V hV ↦ ?_, fun h ↦ ?_⟩
  · have : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
    exact Subring.integralClosure_le_iff.mpr hV hx
  · refine (integralClosure R L).toSubring.eq_iInf_of_isIntegrallyClosedIn.ge ?_
    simpa using fun V hV ↦ h V fun a ↦ hV isIntegral_algebraMap

/-- An element is integral over the base valuation subring exactly when it belongs to every
valuation subring whose restriction contains the base. -/
theorem isIntegral_iff_forall_comap_le [Algebra K L] (A : ValuationSubring K) {x : L} :
    IsIntegral A x ↔ ∀ B : ValuationSubring L, A ≤ B.comap (algebraMap K L) → x ∈ B :=
  isIntegral_iff_forall_algebraMap_mem.trans <| forall_congr' fun B ↦ by
    simp only [IsScalarTower.algebraMap_apply A K L, algebraMap_apply, ← mem_comap,
      Subtype.forall, IsMemLE.le_iff_mem_imp_mem]

/-- Every valuation subring of {lean}`L` whose restriction to {lean}`K` contains {lean}`O` contains
the integral closure of {lean}`O` in {lean}`L`. -/
theorem algebraMap_integralClosure_mem [Algebra K L] {O : ValuationSubring K}
    {A : ValuationSubring L} (hA : O ≤ A.comap (algebraMap K L)) (b : integralClosure O L) :
    algebraMap (integralClosure O L) L b ∈ A :=
  (isIntegral_iff_forall_comap_le O).mp b.property A hA

/-- An element integral over $`\mathbb{Z}` lies in every valuation subring, since a valuation
subring contains $`\mathbb{Z}` and is integrally closed. -/
theorem mem_of_isIntegral_int (A : ValuationSubring L) {x : L} (hx : IsIntegral ℤ x) : x ∈ A :=
  Subring.isIntegrallyClosed_iff.mp inferInstance (hx.tower_top (A := A))

/-- A valuation subring containing the image of a field {lean}`k` contains every element algebraic
over {lean}`k`, since a valuation subring is integrally closed. -/
theorem mem_of_isAlgebraic {k : Type*} [Field k] [Algebra k L] (A : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ A) {x : L} (hx : IsAlgebraic k x) : x ∈ A := by
  have : A.valuation.IsTrivialOn k := .of_le_one _ fun c ↦ (A.valuation_le_one_iff _).2 (hk c)
  exact Subring.isIntegrallyClosed_iff.mp inferInstance (hx.isIntegral.tower_top (A := A))

/-- *A valuation subring containing {lean}`k` is everything, for {lean}`L` algebraic over
{lean}`k`.* Every element of {lean}`L` is algebraic over {lean}`k`, so lies in {lean}`A` by
{name}`mem_of_isAlgebraic`. -/
theorem eq_top_of_forall_algebraMap_mem {k : Type*} [Field k] [Algebra k L]
    [Algebra.IsAlgebraic k L] (A : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ A) :
    A = ⊤ :=
  _root_.eq_top_iff.2 fun x _ ↦ A.mem_of_isAlgebraic hk (Algebra.IsAlgebraic.isAlgebraic x)

/-- The valuation of a valuation subring of {lean}`L` is at most $`1` on the image of the integral
closure in {lean}`L` of a ring {lean}`R` integral over $`\mathbb{Z}` (such as $`\mathbb{Z}` itself
or the ring of integers of a number field): an element integral over $`\mathbb{Z}` lies in every
valuation subring. -/
theorem valuation_algebraMap_integralClosure_le_one {R : Type*} [CommRing R] [Algebra R L]
    [Algebra.IsIntegral ℤ R] (A : ValuationSubring L) (b : integralClosure R L) :
    A.valuation (algebraMap (integralClosure R L) L b) ≤ 1 :=
  (A.valuation_le_one_iff _).mpr (A.mem_of_isIntegral_int (isIntegral_trans _ b.property))

end ValuationSubring

namespace Valuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation ring of a surjective valuation is a proper subring once $`\Gamma_0^x` is
nontrivial. -/
theorem valuationSubring_ne_top_of_surjective [Nontrivial Γ₀ˣ] (v : Valuation K Γ₀)
    (hv : Function.Surjective v) : v.valuationSubring ≠ ⊤ :=
  fun h ↦ (valuationSubring_eq_top_iff v).mp h (isNontrivial_of_surjective hv)

/-- The valuation subring of a valuation pulled back along a field homomorphism is the
pullback of its valuation subring. -/
@[simp]
theorem valuationSubring_comap {L : Type*} [Field L] (f : K →+* L) (w : Valuation L Γ₀) :
    (w.comap f).valuationSubring = w.valuationSubring.comap f :=
  rfl

/-- Two elements of the valuation subring of {lean}`v` have the same reduction in its residue field
exactly when their difference has valuation $`< 1`. -/
theorem residue_eq_residue_iff_sub_lt_one (v : Valuation K Γ₀) {x y : v.valuationSubring} :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ v ((x : K) - y) < 1 := by
  rw [← sub_eq_zero, ← _root_.map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff,
    AddSubgroupClass.coe_sub]

/-- *Integrality from a twisted sum.* Let {lean}`τ` be a ring endomorphism of {lean}`K` mapping the
valuation subring $`O` of {lean}`v` into itself, and $`y \in O` with {lean}`v (y - τ y) = 1`. If
{lean}`a + τ a`, {lean}`b + τ b` and $`a + y b` lie in $`O`, then so does {lean}`b`: applying
{lean}`τ` to $`a + y b` shows that $`a + (\tau y) b \in O`, so $`(y - \tau y) b \in O`. -/
theorem mem_valuationSubring_of_add_mul_mem {v : Valuation K Γ₀} {τ : K →+* K}
    (hτ : ∀ x ∈ v.valuationSubring, τ x ∈ v.valuationSubring) {y a b : K}
    (hy : y ∈ v.valuationSubring) (hyτ : v (y - τ y) = 1) (ha : a + τ a ∈ v.valuationSubring)
    (hb : b + τ b ∈ v.valuationSubring) (hab : a + y * b ∈ v.valuationSubring) :
    b ∈ v.valuationSubring := by
  have h₁ : a + τ y * b ∈ v.valuationSubring := by
    have e : a + τ y * b = (a + τ a) + τ y * (b + τ b) - τ (a + y * b) := by
      rw [map_add, map_mul]
      ring
    rw [e]
    exact sub_mem (add_mem ha (mul_mem (hτ y hy) hb)) (hτ _ hab)
  have h₂ : (y - τ y) * b ∈ v.valuationSubring := by
    have e : (y - τ y) * b = (a + y * b) - (a + τ y * b) := by ring
    rw [e]
    exact sub_mem hab h₁
  rw [mem_valuationSubring_iff, map_mul, hyτ, one_mul] at h₂
  exact (mem_valuationSubring_iff _ _).2 h₂

end Valuation

namespace ValuationSubring

section Pointwise

open scoped Pointwise

variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L]

/-- For {lean}`g` acting on {lean}`L` by ring automorphisms, the valuation of $`g \cdot A` pulled
back along {lean}`g` is equivalent to the valuation of {lean}`A`. -/
theorem isEquiv_comap_valuation_pointwise_smul (A : ValuationSubring L) (g : G) :
    ((g • A).valuation.comap (MulSemiringAction.toRingHom G L g)).IsEquiv A.valuation := by
  rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
    valuationSubring_valuation, valuationSubring_valuation]
  ext x
  rw [mem_comap, MulSemiringAction.toRingHom_apply, smul_mem_pointwise_smul_iff]

/-- *Translation preserves comparisons of valuations.* For {lean}`g` acting on {lean}`L` by ring
automorphisms, $`g \cdot a` and $`g \cdot b` have the same valuation for $`g \cdot A` exactly when
{lean}`a` and {lean}`b` have the same valuation for {lean}`A`. -/
@[simp]
theorem valuation_pointwise_smul_smul_eq_iff (A : ValuationSubring L) (g : G) {a b : L} :
    (g • A).valuation (g • a) = (g • A).valuation (g • b) ↔ A.valuation a = A.valuation b :=
  (isEquiv_comap_valuation_pointwise_smul A g).eq_iff (r := a) (s := b)

end Pointwise

/-- Values of elements of {lean}`K` compare in a prolongation {lean}`W` of {lean}`V` to {lean}`L` as
they do in {lean}`V`. -/
theorem valuation_algebraMap_le_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V : ValuationSubring K} {W : ValuationSubring L} (hVW : W.comap (algebraMap K L) = V)
    (a b : K) :
    W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) ↔
      V.valuation a ≤ V.valuation b := by
  have : (W.valuation.comap (algebraMap K L)).IsEquiv V.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
      W.valuationSubring_valuation, V.valuationSubring_valuation, hVW]
  exact this a b

end ValuationSubring

namespace TauCeti

/-- Let {lean}`T` be an algebra over a local ring {lean}`V`, let {lean}`P` be a prime of {lean}`T`
lying over the zero ideal of {lean}`V`, and let $`Q \supseteq P` be an ideal of {lean}`T` lying over
the maximal ideal of {lean}`V`. Then there is a valuation domain $`W` and a homomorphism
$`g` of rings from {lean}`T` to $`W` whose restriction to {lean}`V` is injective and local. -/
theorem exists_valuationRing_of_isPrime_le {V : Type*} {T : Type v} [CommRing V] [IsLocalRing V]
    [CommRing T] [Algebra V T] {P Q : Ideal T} [P.IsPrime] (hPQ : P ≤ Q)
    (hP : P.comap (algebraMap V T) = ⊥) (hQ : Q.comap (algebraMap V T) = maximalIdeal V) :
    ∃ (W : Type v) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (g : T →+* W),
      Function.Injective (g.comp (algebraMap V T)) ∧ IsLocalHom (g.comp (algebraMap V T)) := by
  -- `W` is a valuation subring of the fraction field of `T ⧸ P` containing the image of `T`
  -- and carrying the image of `Q` into its nonunits.
  let K := FractionRing (T ⧸ P)
  let ψ : T →+* K := (algebraMap (T ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hker : RingHom.ker ψ = P := by
    ext x
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have hQtop : Q ≠ ⊤ := by
    rintro rfl
    exact (maximalIdeal.isMaximal V).ne_top (by rw [← hQ, Ideal.comap_top])
  obtain ⟨W, hW, hnon⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits hQtop
    (hker.trans_le hPQ)
  let g : T →+* W := ψ.codRestrict W hW
  refine ⟨W, inferInstance, inferInstance, inferInstance, g, ?_, ⟨fun x hx => ?_⟩⟩
  · -- the kernel of `V → T → K` is the preimage of `P`, which is zero
    rw [injective_iff_map_eq_zero]
    intro x hx
    have : algebraMap V T x ∈ RingHom.ker ψ := RingHom.mem_ker.mpr <| by
      simpa [g, RingHom.codRestrict_apply] using congrArg Subtype.val hx
    rwa [hker, ← Ideal.mem_comap, hP, Ideal.mem_bot] at this
  · -- a nonunit of `V` lies in the maximal ideal, so maps into `Q` and then to a nonunit of `W`
    refine of_not_not fun hxu => ?_
    have hxQ : algebraMap V T x ∈ Q := by
      rw [← Ideal.mem_comap, hQ]
      exact (mem_maximalIdeal x).mpr hxu
    have hgx : g (algebraMap V T x) ∈ maximalIdeal W := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, RingHom.codRestrict_apply]
      exact hnon _ hxQ
    exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hgx) hx

end TauCeti

namespace AddValuation

/-- Membership in the valuation subring is nonnegativity of the additive valuation. -/
@[simp high] -- Apply before `Valuation.mem_valuationSubring_iff`.
theorem mem_toValuation_valuationSubring_iff {K Γ : Type*} [Field K]
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ) (x : K) :
    x ∈ v.toValuation.valuationSubring ↔ 0 ≤ v x := by
  rw [Valuation.mem_valuationSubring_iff, toValuation_apply,
    ← ofAdd_zero, Multiplicative.ofAdd_le, ← toDual_zero,
    OrderDual.toDual_le_toDual]


end AddValuation

namespace ValuationSubring

/-- If $`u : K^x` has valuation $`1` for {lean}`A : ValuationSubring K`, then every diagonal entry
of the torus element {lean}`(Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u : m → Kˣ)` (equal to
$`-u^{-1}` at {lean}`a` and {lean}`u` at {lean}`b` when $`a \ne b`, $`-1` at {lean}`a` when
$`a = b`, and $`1` elsewhere) has valuation $`1`. Adapted from grh-lean
([src/Lib/LocalGL/Iwahori/QuadraticRelation.lean][QuadraticRelation],
[New.v\_mulSingle\_neg\_inv\_mul\_mulSingle\_eq\_one][QuadraticRelation-198],
Apache 2.0, Copyright 2026 Anthropic PBC).

[QuadraticRelation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean
[QuadraticRelation-198]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean#L198
-/
theorem valuation_mulSingle_neg_inv_mul_mulSingle_eq_one {K m : Type*} [Field K] [DecidableEq m]
    (A : ValuationSubring K) (a b : m) {u : Kˣ} (hu : A.valuation (u : K) = 1) (i : m) :
    A.valuation ((Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u : m → Kˣ) i : K) = 1 := by
  simp only [Pi.mul_apply, Units.val_mul, map_mul, Pi.mulSingle_apply]
  split_ifs <;> simp [Units.val_inv_eq_inv_val, hu]

/-- The additive subgroup {lean}`{x : K | A.valuation x ≤ 1}` contains {lean}`A`, so its relative
index in {lean}`A` is $`1`. -/
@[simp]
theorem relIndex_leAddSubgroup_one {K : Type*} [Field K] (A : ValuationSubring K) :
    (A.valuation.leAddSubgroup 1).relIndex A.toSubring.toAddSubgroup = 1 :=
  AddSubgroup.relIndex_eq_one.mpr fun _ hx ↦ A.valuation_le_one ⟨_, hx⟩

/-- For a uniformizer $`\varpi : K` of a valuation subring {lean}`A`, the relative index of
{lean}`{x | A.valuation x ≤ A.valuation ϖ}` in {lean}`A` equals
{lean}`Nat.card (IsLocalRing.ResidueField A)`. -/
theorem relIndex_leAddSubgroup_eq_card_residueField {K : Type*} [Field K] (A : ValuationSubring K)
    {ϖ : K} (hϖ_lt : A.valuation ϖ < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation ϖ) :
    (A.valuation.leAddSubgroup (A.valuation ϖ)).relIndex A.toSubring.toAddSubgroup =
      Nat.card (IsLocalRing.ResidueField A) := by
  have hsub :
      (A.valuation.leAddSubgroup (A.valuation ϖ)).addSubgroupOf A.toSubring.toAddSubgroup =
        (IsLocalRing.residue A).toAddMonoidHom.ker := by
    ext a
    simp only [AddSubgroup.mem_addSubgroupOf, Valuation.mem_leAddSubgroup_iff,
      AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      IsLocalRing.residue_eq_zero_iff (R := A), A.valuation_lt_one_iff]
    exact ⟨fun h ↦ h.trans_lt hϖ_lt, hϖ_max a⟩
  rw [AddSubgroup.relIndex, hsub, AddSubgroup.index]
  exact Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (IsLocalRing.residue A).toAddMonoidHom
      IsLocalRing.residue_surjective).toEquiv

/-- The residue of $`x \in A` satisfies $`x^q = x` exactly when $`|x^q - x| < 1`. -/
theorem residue_pow_eq_self_iff {K : Type*} [Field K] (A : ValuationSubring K) (x : A) (q : ℕ) :
    residue A x ^ q = residue A x ↔ A.valuation ((x : K) ^ q - x) < 1 := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, A.valuation_lt_one_iff]
  simp

/-- Every element $`x` of the residue field of {lean}`A` satisfies $`x^q = x` exactly when
$`|x^q - x| < 1` for every $`x : K` with $`|x| \le 1`. -/
theorem forall_pow_eq_self_residueField_iff {K : Type*} [Field K] (A : ValuationSubring K)
    (q : ℕ) : (∀ x : ResidueField A, x ^ q = x) ↔
      ∀ x : K, A.valuation x ≤ 1 → A.valuation (x ^ q - x) < 1 := by
  rw [residue_surjective.forall]
  simp only [residue_pow_eq_self_iff]
  exact ⟨fun h x hx ↦ h ⟨x, (A.valuation_le_one_iff x).1 hx⟩, fun h x ↦ h x (A.valuation_le_one x)⟩

/-- The inclusion between two valuation subrings $`R \le S` commutes with coercion to the ambient
field {lean}`K`. -/
@[simp]
theorem coe_inclusion {K : Type*} [Field K] {R S : ValuationSubring K} (h : R ≤ S) (a : R) :
    ((R.inclusion S h a : S) : K) = (a : K) := by
  rw [ValuationSubring.inclusion]
  exact Subring.coe_inclusion h a

end ValuationSubring

namespace Valuation

/-- Monotonicity of a family of field elements under a valuation {lean}`v` agrees with monotonicity
under the valuation of {lean}`v.valuationSubring`. -/
theorem monotone_iff_valuationSubring {K Γ₀ m : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Preorder m] (v : Valuation K Γ₀) (f : m → K) :
    (Monotone fun i ↦ v (f i)) ↔ Monotone fun i ↦ v.valuationSubring.valuation (f i) :=
  (Valuation.isEquiv_valuation_valuationSubring v).monotone_valuation_comp_map_iff
    (ι := RingHom.id K) (t := f)

/-- If the units of the value group {lean}`Γ₀` of {lean}`v : Valuation K Γ₀` are multiplicatively
Archimedean, then so are the units of the value group of {lean}`v.valuationSubring`. -/
theorem mulArchimedean_valueGroup_units_valuationSubring {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ] (v : Valuation K Γ₀) :
    MulArchimedean v.valuationSubring.ValueGroupˣ := by
  refine ⟨fun x y hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := v.valuationSubring.valuation_surjective x
  obtain ⟨b, hb⟩ := v.valuationSubring.valuation_surjective y
  have heqv := Valuation.isEquiv_valuation_valuationSubring v
  have ha0 : v a ≠ 0 := fun h0 ↦ by
    have := heqv.eq_zero.mp h0; rw [ha] at this; exact Units.ne_zero x this
  have hb0 : v b ≠ 0 := fun h0 ↦ by
    have := heqv.eq_zero.mp h0; rw [hb] at this; exact Units.ne_zero y this
  have hb1 : (1 : Γ₀ˣ) < Units.mk0 (v b) hb0 := by
    rw [← Units.val_lt_val, Units.val_one, Units.val_mk0, ← map_one v]
    exact heqv.lt_iff_lt.mpr (by rw [map_one, hb]; exact Units.val_lt_val.mpr hy)
  obtain ⟨n, hn⟩ := MulArchimedean.arch (Units.mk0 (v a) ha0) hb1
  refine ⟨n, Units.val_le_val.mp ?_⟩
  rw [Units.val_pow_eq_pow_val, ← ha, ← hb, ← map_pow]
  exact heqv.le_iff_le.mp (by simpa [← Units.val_le_val, map_pow] using hn)

end Valuation

namespace RingHom

/-- Restricting a field homomorphism {lean}`l : K →+* L` to a smaller valuation subring
{lean}`O ≤ U.comap l` factors through {lean}`O.inclusion (U.comap l) h_le`. -/
theorem restrict_eq_comp_inclusion {K L : Type*} [Field K] [Field L]
    (l : K →+* L) (U : ValuationSubring L) (O : ValuationSubring K) (h_le : O ≤ U.comap l) :
    l.restrict O U h_le =
      (l.restrict (U.comap l) U (fun _ h ↦ h)).comp (O.inclusion (U.comap l) h_le) := by
  ext a
  rw [RingHom.comp_apply, RingHom.coe_restrict_apply l O U h_le,
    RingHom.coe_restrict_apply l (U.comap l) U (fun _ h ↦ h), ValuationSubring.coe_inclusion]

end RingHom
