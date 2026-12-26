/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.NthRoot
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental exact sequence of the Selmer group, and its finiteness

Let $`R` be a Dedekind domain with fraction field $`K`, let $`S` be a set of height-one primes of
$`R` and let $`n : \mathbb{N}`. Mathlib defines the Selmer group $`K(S, n)` as the subgroup of
$`K^x / (K^x)^n` of classes whose $`v`-adic valuation is divisible by $`n` for every $`v \notin S`,
and its module docstring records as TODO both _"maps in the sequence"_, _"proofs of exactness of
the sequence"_ and _"proofs of finiteness for global fields"_. This file supplies all three, in the
form
```
1 → 𝒪_S(K)ˣ / (𝒪_S(K)ˣ)ⁿ → K⟮S, n⟯ → Cl_S(R)[n] → 1
```
where $`\mathcal{O}_S(K)`, the ring {name}`Set.integer` of $`S` and $`K`, is the ring of
$`S`-integers and the $`S`-class group $`\operatorname{Cl}_S(R)` is {name}`ClassGroup` of the ring
{name}`Set.integer` of $`S` and $`K`.

## The dictionary that makes it work

The $`S`-integers are a Dedekind domain with fraction field $`K` whose height-one primes are exactly
the $`v \notin S` ({name}`IsDedekindDomain.integerHeightOneSpectrumEquiv`), valuation-compatibly
({name}`IsDedekindDomain.valuation_integerHeightOneSpectrumEquiv`). Under that dictionary the Selmer
condition on a class $`u(K^x)^n` says exactly that the principal fractional ideal $`(u)` of
$`\mathcal{O}_S` has all of its multiplicities divisible by $`n` — this is
{forward (full := IsDedekindDomain.mk_mem_selmerGroup_iff_mem_unitsNDivisible)}`mk_mem_selmerGroup_iff_mem_unitsNDivisible`
— so the right-hand map is the $`n`-th root class map
{name}`TauCeti.AlgebraicGeometry.WeilDivisor.nthRootClass` of the $`S`-integers, descended along the
surjection
{forward (full := IsDedekindDomain.selmerGroup.fromUnitsNDivisible)}`fromUnitsNDivisible`.

## Main definitions

Mathlib's {module}`Mathlib.RingTheory.DedekindDomain.SelmerGroup` already gives the $`S = \emptyset`
case of the left-hand map, as {name}`IsDedekindDomain.selmerGroup.fromUnit` and
{name (full := IsDedekindDomain.selmerGroup.fromUnitLift)}`fromUnitLift`. The general-$`S` maps
below therefore live in the same {name}`IsDedekindDomain.selmerGroup` namespace and follow the same
{lit}`from…`/$`to\ldots` scheme.

* {forward}`IsDedekindDomain.selmerGroup.fromSUnit`: the left-hand map, from the $`S`-units to
  $`K(S, n)`.
* {forward}`IsDedekindDomain.selmerGroup.fromSUnitLift`: the same map after dividing out $`n`-th
  powers of $`S`-units, which is the left-hand map of the exact sequence proper.
* {forward}`IsDedekindDomain.selmerGroup.fromUnitsNDivisible`: the surjection onto $`K(S, n)` from
  the units of $`K` whose principal $`\mathcal{O}_S`-ideal is $`n`-divisible.
* {forward}`IsDedekindDomain.selmerGroup.toClassGroup`: the right-hand map, to
  {name}`ClassGroup` of the ring {name}`Set.integer` of $`S` and $`K`.

## Main results

* {forward}`IsDedekindDomain.mk_mem_selmerGroup_iff_mem_unitsNDivisible`: the Selmer condition on a
  representative is $`n`-divisibility of its principal $`\mathcal{O}_S`-ideal;
  {forward}`IsDedekindDomain.mk_mem_selmerGroup_empty_iff_mem_unitsNDivisible` is the case
  $`S = \emptyset` read over $`R` itself.
* {forward}`IsDedekindDomain.selmerGroup.fromSUnitLift_injective`: *exactness on the left* — the
  left-hand map is injective, because an $`n`-th root in $`K` of an $`S`-unit is itself an
  $`S`-unit.
* {forward}`IsDedekindDomain.selmerGroup.ker_toClassGroup`: *exactness in the middle* — a Selmer
  class has trivial $`n`-th-root ideal class exactly when an $`S`-unit represents it.
* {forward}`IsDedekindDomain.selmerGroup.range_toClassGroup`: *exactness on the right* — the image
  is the $`n`-torsion of the $`S`-class group. (Surjectivity onto the whole class group is false in
  general.) Of the three, only this one needs $`n \ne 0`.
* {forward}`IsDedekindDomain.selmerGroup.fromSUnit_surjective` and
  {forward}`IsDedekindDomain.selmerGroup.exists_mul_pow_mem_unit`: when the classes of the primes in
  $`S` generate the class group of $`R`, every Selmer class comes from an $`S`-unit, so every
  representative is an $`S`-unit up to an $`n`-th power.
* {forward}`IsDedekindDomain.selmerGroup.finite`: *the Selmer group $`K(S, n)` is finite* when the
  $`S`-class group is finite, the $`S`-units are finitely generated and $`n \ne 0`.

Finiteness is not automatic for a general Dedekind domain — it already fails for $`R = K` a field
whose unit group is not $`n`-divisible of finite index — and the exact sequence isolates what is
needed: {name}`Group.FG` of the $`S`-units {name}`Set.unit` of $`S` and $`K`, and {name}`Finite`
of {name}`ClassGroup` of {name}`Set.integer` of $`S` and $`K`, which are exactly the instance
hypotheses {forward (full := IsDedekindDomain.selmerGroup.finite)}`selmerGroup.finite` takes. Both
are on hand over the base ring, as the {attr}`instance`s {name}`Set.unit_fg_of_units` and
{name}`IsDedekindDomain.finite_integer_classGroup`, so a caller holding {name}`Finite` of
{name}`ClassGroup` $`R`, {name}`Monoid.FG` of $`R^\times` and {forward_lean}`[Finite S]` gets
the finiteness by instance resolution. For $`R` the ring of integers of a number field those are
the class number theorem and Dirichlet's unit theorem.

## References

Adapted from Michael Stoll's elliptic-curves formalisation
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves],
[EllipticCurves/Mathlib/SelmerGroup.lean][SelmerGroup] at commit
[66889eada51a][EllipticCurves-66889ea], Apache 2.0, by Michael Stoll), whose treatment this follows.
The names differ: the substrate that source keeps in its own {name}`FractionalIdeal` file is already
here as {name}`TauCeti.AlgebraicGeometry.WeilDivisor.nthRootClass` and its neighbours, and the
$`S`-integer dictionary is already here as {name}`IsDedekindDomain.integerHeightOneSpectrumEquiv`
and its neighbours, so only the Selmer layer itself is adapted, and it is named after Mathlib's
{name (full := IsDedekindDomain.selmerGroup)}`selmerGroup` API rather than after the source.
Following this repository's convention for adapted material, the upstream authorship is credited
here rather than in the copyright header.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[SelmerGroup]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/SelmerGroup.lean
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
-/

public section

open FractionalIdeal IsDedekindDomain.HeightOneSpectrum TauCeti.AlgebraicGeometry.WeilDivisor
open scoped nonZeroDivisors

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R)) (n : ℕ)

/-! ### The Selmer condition as $`n`-divisibility of an ideal -/

/-- The class of {lean}`u` lies in the Selmer group
{lean}`selmerGroup (R := R) (K := K) (S := ∅) (n := n)` exactly when the principal fractional ideal
$`(u)` of {lean}`R` has all of its multiplicities divisible by {lean}`n`. -/
lemma mk_mem_selmerGroup_empty_iff_mem_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
        selmerGroup (R := R) (K := K) (S := ∅) (n := n) ↔
      u ∈ unitsNDivisible R K n := by
  rw [mem_unitsNDivisible_iff_forall_dvd]
  have key (v : HeightOneSpectrum R) :
      v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
        (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
    rw [valuationOfNeZeroMod_mk_eq_one_iff, toAdd_valuationOfNeZero_eq_log]
  exact ⟨fun h v ↦ (key v).mp (h v (Set.notMem_empty v)), fun h v _ ↦ (key v).mpr (h v)⟩

/-- The class of {lean}`u` lies in the Selmer group {lean}`K⟮S, n⟯` exactly when the principal
fractional ideal $`(u)` of the {lean}`S`-integers has all of its multiplicities divisible by
{lean}`n`. This is the dictionary that turns the Selmer condition into a statement about ideals of
$`\mathcal{O}_S`, and hence lets the {lean}`n`-th root class map act as the right-hand map of the
exact sequence. -/
lemma mk_mem_selmerGroup_iff_mem_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  have lhs : (QuotientGroup.mk u : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ Multiplicative.toAdd ((v : HeightOneSpectrum R).valuationOfNeZero u) :=
    forall₂_congr fun v _ ↦ by
      rw [valuationOfNeZeroMod_mk_eq_one_iff, toAdd_valuationOfNeZero_eq_log]
  rw [lhs, mem_unitsNDivisible_iff_forall_dvd]
  refine ⟨fun h w ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← (integerHeightOneSpectrumEquiv K S).apply_symm_apply w,
      valuationOfNeZero_integerHeightOneSpectrumEquiv K S _ u]
    exact h _ ((integerHeightOneSpectrumEquiv K S).symm w).property
  · have hw := h (integerHeightOneSpectrumEquiv K S ⟨v, hv⟩)
    rwa [valuationOfNeZero_integerHeightOneSpectrumEquiv K S ⟨v, hv⟩ u] at hw

namespace selmerGroup

/-! ### The left-hand map: $`S`-units into the Selmer group -/

/-- The class of an {lean}`S`-unit lies in the Selmer group {lean}`K⟮S, n⟯`: away from {lean}`S` an
{lean}`S`-unit has trivial valuation, so in particular a valuation divisible by {lean}`n`. -/
noncomputable def fromSUnit : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [valuationOfNeZeroMod_mk_eq_one_iff, ← toAdd_valuationOfNeZero_eq_log]
    simp [(valuationOfNeZero_eq_one_iff v (x : Kˣ)).mpr (x.property v hv)]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The Selmer class of an {lean}`S`-unit is, underneath the subtype, just its class in
$`K^x / (K^x)^n`. -/
@[simp]
lemma coe_fromSUnit (x : S.unit K) :
    (fromSUnit K S n x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      QuotientGroup.mk (x : Kˣ) :=
  (rfl)

/-- The left-hand map of the fundamental exact sequence: an {lean}`S`-unit modulo {lean}`n`-th
powers of {lean}`S`-units maps to the Selmer group {lean}`K⟮S, n⟯`. -/
noncomputable def fromSUnitLift :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (fromSUnit K S n) <| by
    rintro _ ⟨x, rfl⟩
    exact Subtype.ext <| (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

/-- The defining property of {name}`fromSUnitLift`: on the class of an {lean}`S`-unit it agrees with
the map {name}`fromSUnit` it descends from. -/
@[simp]
lemma fromSUnitLift_mk (x : S.unit K) :
    fromSUnitLift K S n (QuotientGroup.mk x) = fromSUnit K S n x :=
  (rfl)

/-- Dividing out the {lean}`n`-th powers of {lean}`S`-units does not change the image: the two
left-hand maps have the same range. -/
@[simp]
lemma range_fromSUnitLift : (fromSUnitLift K S n).range = (fromSUnit K S n).range := by
  ext
  refine ⟨?_, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, (fromSUnitLift_mk K S n y).trans hy⟩⟩
  rintro ⟨y, rfl⟩
  induction y using QuotientGroup.induction_on with
  | H y => exact ⟨y, (fromSUnitLift_mk K S n y).symm⟩

/-- *Exactness on the left of the fundamental exact sequence.* The left-hand map is injective: an
{lean}`S`-unit that becomes an {lean}`n`-th power in {lean}`K` is already the {lean}`n`-th power of
an {lean}`S`-unit ({name}`Set.range_powMonoidHom_subgroupOf_unit`), because an {lean}`n`-th root
$`y` of an {lean}`S`-unit is again an {lean}`S`-unit: away from {lean}`S` the relation
$`n \cdot \operatorname{ord}_v(y) = \operatorname{ord}_v(x) = 0` forces
$`\operatorname{ord}_v(y) = 0`.

Like {forward}`ker_toClassGroup`, and unlike the exactness on the right, this needs no $`n \ne 0`:
for $`n = 0` both sides divide out the trivial subgroup and the claim degenerates to the injectivity
of $`\operatorname{unit}_S(K) \le K^\times`. -/
theorem fromSUnitLift_injective : Function.Injective (fromSUnitLift K S n) := by
  rw [injective_iff_map_eq_one]
  intro c
  induction c using QuotientGroup.induction_on with
  | H x =>
    intro hx
    have hx' : x ∈ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf (S.unit K) :=
      (QuotientGroup.eq_one_iff (x : Kˣ)).mp (congrArg Subtype.val hx)
    rw [Set.range_powMonoidHom_subgroupOf_unit] at hx'
    exact (QuotientGroup.eq_one_iff x).mpr hx'

/-! ### The surjection from the $`n`-divisible units -/

/-- The surjection from the units of {lean}`K` whose principal $`\mathcal{O}_S`-ideal is
{lean}`n`-divisible onto the Selmer group {lean}`K⟮S, n⟯`, given by taking the class modulo
{lean}`n`-th powers. -/
noncomputable def fromUnitsNDivisible :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  ((QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).comp
    (unitsNDivisible (S.integer K) K n).subtype).codRestrict _
      fun u ↦ (mk_mem_selmerGroup_iff_mem_unitsNDivisible K S n (u : Kˣ)).mpr u.property

/-- Underneath the codomain restriction, {name}`fromUnitsNDivisible` is the quotient map. -/
@[simp]
lemma coe_fromUnitsNDivisible (u : unitsNDivisible (S.integer K) K n) :
    (fromUnitsNDivisible K S n u : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      QuotientGroup.mk (u : Kˣ) :=
  (rfl)

/-- *Every Selmer class is represented by an {lean}`n`-divisible unit.* This is what lets the
{lean}`n`-th root class map be transported from {name}`unitsNDivisible` to the Selmer group. -/
lemma fromUnitsNDivisible_surjective : Function.Surjective (fromUnitsNDivisible K S n) := by
  rintro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u => exact ⟨⟨u, (mk_mem_selmerGroup_iff_mem_unitsNDivisible K S n u).mp hc⟩, rfl⟩

/-- The kernel of {name}`fromUnitsNDivisible` is contained in that of the {lean}`n`-th root class
map: a unit that is an {lean}`n`-th power in $`K^x` has principal {lean}`n`-th root. This is what
lets the {lean}`n`-th root class map descend to the Selmer group. -/
private lemma ker_fromUnitsNDivisible_le :
    (fromUnitsNDivisible K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hu)
  exact (nthRootClass_eq_one_iff (S.integer K) K u).mpr
    ⟨1, w, by rw [map_one, one_mul]; exact hw⟩

/-! ### The right-hand map, and exactness -/

/-- The right-hand map of the fundamental exact sequence: a Selmer class is sent to the ideal class
of the {lean}`n`-th root of the principal ideal $`(u)` of any representative $`u`, in the class
group of the {lean}`S`-integers. Obtained by descending the {lean}`n`-th root class map along
{name}`fromUnitsNDivisible`. -/
noncomputable def toClassGroup :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (fromUnitsNDivisible K S n).liftOfSurjective (fromUnitsNDivisible_surjective K S n)
    ⟨nthRootClass (S.integer K) K n, ker_fromUnitsNDivisible_le K S n⟩

/-- The defining property of {name}`toClassGroup`: on the class of an {lean}`n`-divisible unit it
agrees with the {lean}`n`-th root class map it descends from. Every computation with the right-hand
map goes through this lemma, after {name}`fromUnitsNDivisible_surjective` supplies a representative.
-/
@[simp]
lemma toClassGroup_fromUnitsNDivisible (u : unitsNDivisible (S.integer K) K n) :
    toClassGroup K S n (fromUnitsNDivisible K S n u) = nthRootClass (S.integer K) K n u :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u

/-- *Exactness in the middle of the fundamental exact sequence.* A Selmer class has trivial
{lean}`n`-th-root ideal class exactly when it is represented by an {lean}`S`-unit.

No {lean}`[NeZero n]` is needed, unlike on the right-hand exactness below:
{name}`nthRootClass_eq_one_iff` is stated here for every {lean}`n`, degenerate $`n = 0` included. -/
theorem ker_toClassGroup : (toClassGroup K S n).ker = (fromSUnit K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
  rw [MonoidHom.mem_ker, toClassGroup_fromUnitsNDivisible,
    nthRootClass_eq_one_iff (S.integer K) K]
  constructor
  · rintro ⟨a, w, hw⟩
    refine ⟨(S.unitEquivUnitsInteger K).symm a, Subtype.ext ?_⟩
    rw [coe_fromSUnit, coe_fromUnitsNDivisible]
    have hcoe : ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
        Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := Units.ext rfl
    -- The two representatives differ by `w ^ n`, which is what the quotient divides out.
    refine QuotientGroup.eq.mpr ?_
    rw [hcoe, ← hw, inv_mul_cancel_left]
    exact ⟨w, rfl⟩
  · rintro ⟨s, hs⟩
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp (congrArg Subtype.val hs)
    refine ⟨S.unitEquivUnitsInteger K s, w, ?_⟩
    have hmap : Units.map (algebraMap (S.integer K) K : S.integer K →* K)
        (S.unitEquivUnitsInteger K s) = (s : Kˣ) := Units.ext rfl
    rw [powMonoidHom_apply] at hw
    rw [hmap, hw, mul_inv_cancel_left]
    rfl

/-- *Exactness on the right of the fundamental exact sequence.* The image of {name}`toClassGroup` is
the {lean}`n`-torsion of the class group of the {lean}`S`-integers; surjectivity onto the full class
group fails in general. -/
theorem range_toClassGroup [NeZero n] : (toClassGroup K S n).range =
    (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  ext c
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
    rw [toClassGroup_fromUnitsNDivisible]
    exact nthRootClass_pow _ _ _ _
  · intro hc
    obtain ⟨I, rfl⟩ : ∃ I, ClassGroup.mk K I = c :=
      ClassGroup.induction (K := K) (fun I ↦ ⟨I, rfl⟩) c
    rw [← map_pow, ClassGroup.mk_eq_one_iff_exists] at hc
    obtain ⟨x, hx⟩ := hc
    have hcount (v : HeightOneSpectrum (S.integer K)) :
        count K v (spanSingleton (S.integer K)⁰ (x : K)) =
          n * count K v ((I : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) := by
      rw [← coe_toPrincipalIdeal, hx, Units.val_pow_eq_pow_val, count_pow]
    have hmem : x ∈ unitsNDivisible (S.integer K) K n :=
      mem_unitsNDivisible.mpr fun v ↦ by rw [hcount v]; exact Dvd.intro _ rfl
    refine ⟨fromUnitsNDivisible K S n ⟨x, hmem⟩, ?_⟩
    rw [toClassGroup_fromUnitsNDivisible, nthRootClass_apply]
    congr 1
    refine FractionalIdeal.units_ext_count fun v ↦ ?_
    rw [count_nthRootHom, coe_unitsNDivisibleToNDivisible, coe_toPrincipalIdeal, hcount v,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne n))]

/-- *Every Selmer class comes from an {lean}`S`-unit when {lean}`S` generates the class group.* If
the classes of the primes in {lean}`S` generate the class group of {lean}`R`, {name}`fromSUnit` is
surjective: every Selmer class is represented by an {lean}`S`-unit. -/
theorem fromSUnit_surjective
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) = ⊤) :
    Function.Surjective (fromSUnit K S n) := by
  have := (subsingleton_integer_classGroup_iff K S).mpr hS
  intro x
  rw [← MonoidHom.mem_range, ← ker_toClassGroup]
  exact Subsingleton.elim _ _

/-- *A Selmer representative is an {lean}`S`-unit up to an {lean}`n`-th power* when the classes of
the primes in {lean}`S` generate the class group of {lean}`R`: if the class of {lean}`a` lies in
{lean}`K⟮S, n⟯`, then $`a \cdot c^n` is an {lean}`S`-unit for some $`c \in K^x`. -/
theorem exists_mul_pow_mem_unit
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk '' S) = ⊤) {a : Kˣ}
    (ha : (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
      selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    ∃ c : Kˣ, a * c ^ n ∈ S.unit K := by
  obtain ⟨u, hu⟩ := fromSUnit_surjective K S n hS ⟨_, ha⟩
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp (congrArg Subtype.val hu)
  refine ⟨c⁻¹, ?_⟩
  rw [powMonoidHom_apply] at hc
  rw [inv_pow, hc, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  exact u.property

/-! ### Finiteness -/

/-- *The Selmer group {lean}`K⟮S, n⟯` is finite* as soon as the {lean}`n`-torsion of the
{lean}`S`-class group is, the {lean}`S`-units are finitely generated and $`n \ne 0`.

Both halves of {name}`MonoidHom.finite_iff_finite_ker_range` for {name}`toClassGroup` are in hand.
The kernel is the image of {name}`fromSUnitLift` by {name}`ker_toClassGroup`, finite because its
source is the quotient of the finitely generated group of {lean}`S`-units by its {lean}`n`-th
powers. The range is the {lean}`n`-torsion of the class group by {name}`range_toClassGroup`, which
is exactly the hypothesis.

Only that {lean}`n`-torsion is needed, never the whole class group: {name}`range_toClassGroup` says
the image of {name}`toClassGroup` never exceeds it. {forward}`finite` below is this theorem for a
finite class group. -/
theorem finite_of_finite_ker_powMonoidHom
    [Finite ((powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker)]
    [Group.FG (S.unit K)] [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have hker : Finite (toClassGroup K S n).ker := by
    rw [ker_toClassGroup, ← range_fromSUnitLift]
    have : Finite (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp <|
        Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hrange : Finite (toClassGroup K S n).range := by
    rw [range_toClassGroup]; infer_instance
  exact (MonoidHom.finite_iff_finite_ker_range (toClassGroup K S n)).mpr ⟨hker, hrange⟩

/-- *The Selmer group {lean}`K⟮S, n⟯` is finite*, provided that the {lean}`S`-class group is finite,
that the {lean}`S`-units are finitely generated and that $`n \ne 0`. This discharges the TODO
_"proofs of finiteness for global fields"_ of
{module}`Mathlib.RingTheory.DedekindDomain.SelmerGroup`.

This is {name}`finite_of_finite_ker_powMonoidHom` for a finite class group, in which every subgroup
— the {lean}`n`-torsion included — is finite.

The two hypotheses are exactly what the proof consumes. They are in turn supplied by the arithmetic
over the base ring: {name}`IsDedekindDomain.finite_integer_classGroup` and
{name}`Set.unit_fg_of_units` are {attr}`instance`s, so a caller holding
{lean}`[Finite (ClassGroup R)]`, {lean}`[Monoid.FG Rˣ]` and {lean}`[Finite S]` — for {lean}`R` the
ring of integers of a number field, the class number theorem and Dirichlet's unit theorem — still
gets this by instance resolution. -/
instance finite [Finite (ClassGroup (S.integer K))] [Group.FG (S.unit K)] [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) :=
  finite_of_finite_ker_powMonoidHom K S n

end selmerGroup

end IsDedekindDomain

end
