/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Valuation.Coarsen
public import TauCeti.RingTheory.Valuation.Composite.ValueGroup
import TauCeti.Order.KrullDimension
import TauCeti.Order.ModularLattice.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# The height of a valuation subring

The height of a valuation subring $`A` of a field $`K` is its Krull dimension
$`\operatorname{ringKrullDim}(A)`. This file describes it through the coarsenings of $`A`, the
valuation subrings of $`K` containing $`A`, and through the convex subgroups of the value group
$`\Gamma_A` (the group of units of {name}`ValuationSubring.ValueGroup` of $`A`).

The coarsenings of $`A` correspond, reversing order, to the prime ideals of $`A`
({name}`ValuationSubring.primeSpectrumOrderEquiv`, in Mathlib), and they correspond, preserving
order, to the convex subgroups of $`\Gamma_A`: a coarsening $`S` goes to the kernel of
$`\Gamma_A \to \Gamma_S`, and a convex subgroup $`H` to the valuation subring
{forward}`ValuationSubring.ofConvexSubgroup` (applied to $`A` and $`H`) of the valuation obtained by
collapsing $`H` ({name}`Valuation.coarsenByUnits`). The coarsenings form a chain, so the height of
$`A` is finite exactly when $`A` has finitely many prime ideals, and then the height is their number
minus one, which is also the number of proper convex subgroups of $`\Gamma_A`.

The coarsenings of $`A` contained in a coarsening $`B` are the composites of $`B` with the valuation
subrings of its residue field containing the image of $`A`
({name}`ValuationSubring.comapResidueOrderIso`). Splitting the chain of coarsenings at $`B`
therefore gives the additivity of heights
$`\operatorname{ht}(A) = \operatorname{ht}(B) + \operatorname{ht}(\bar{A})`, where {forward_lean}`Ā`
is the image of $`A` in the residue field of $`B`. In particular, if $`A` has finite height $`d`,
then for every $`i \le d` it has exactly one coarsening $`A_i` of height $`i`, and the valuation
that $`A` induces on the residue field of $`A_i` has height $`d - i`. These are the coarsening chain
and the induced valuations used to argue by induction on the height.

## Main definitions and results

* {forward}`ValuationSubring.ofConvexSubgroup`: the coarsening of $`A` along a convex subgroup of
  $`\Gamma_A`; {forward}`ValuationSubring.coe_mem_ofConvexSubgroup_iff`: a nonzero element lies in
  it exactly when it lies in $`A` or its value lies in the convex subgroup;
  {forward}`ValuationSubring.ofConvexSubgroup_le_ofConvexSubgroup_iff`: it is ordered like the
  convex subgroups.
* {forward}`ValuationSubring.overringOrderIsoConvexSubgroup`: the coarsenings of $`A` correspond to
  the convex subgroups of $`\Gamma_A`.
* {forward}`ValuationSubring.ringKrullDim_eq_krullDim_convexSubgroup`: the height of $`A` is the
  Krull dimension of the lattice of convex subgroups of $`\Gamma_A`.
* {forward}`ValuationSubring.ringKrullDim_eq_natCast_iff_natCard_primeSpectrum`,
  {forward}`ValuationSubring.ringKrullDim_eq_natCast_iff_natCard_convexSubgroup`: $`A` has height
  $`d` exactly when it has $`d + 1` prime ideals, exactly when $`\Gamma_A` has $`d + 1` convex
  subgroups.
* {forward}`ValuationSubring.ringKrullDim_eq_one_iff`: $`A` has height one exactly when $`\Gamma_A`
  is nontrivial and {name}`MulArchimedean`.
* {forward}`ValuationSubring.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_mapResidue`: the height
  of $`A` is the height of a coarsening $`B` plus the height of the image of $`A` in the residue
  field of $`B`.
* {forward}`ValuationSubring.existsUnique_le_ringKrullDim_eq`: a valuation subring of height $`d`
  has exactly one coarsening of each height $`i \le d`.
* {forward}`ValuationSubring.ringKrullDim_mapResidue_eq`: the image in its residue field has height
  $`d - i`.

## References

* M. Temkin, _Tame distillation and desingularization by p-alterations_, Ann. of Math. 186
  (2017), §§2.6.1–2.6.2.
* A. J. Engler and A. Prestel, _Valued Fields_, Springer (2005), §2.3, for the correspondence
  between the coarsenings of a valuation and the convex subgroups of its value group.
-/

public section

open Order TauCeti

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K)

section ConvexSubgroup

variable {A}

variable (A) in
/-- The coarsening of a valuation subring {lean}`A` along a convex subgroup {lean}`H` of its value
group: the valuation subring of the valuation {lean}`A.valuation.coarsenByUnits H` obtained by
collapsing {lean}`H`. Its units are the elements whose value lies in {lean}`H`
({forward}`ValuationSubring.mem_unitGroup_ofConvexSubgroup`), and every coarsening of {lean}`A`
arises this way from exactly one {lean}`H`
({forward}`ValuationSubring.overringOrderIsoConvexSubgroup`). -/
noncomputable def ofConvexSubgroup (H : ConvexSubgroup A.ValueGroupˣ) : ValuationSubring K :=
  (A.valuation.coarsenByUnits H).valuationSubring

theorem le_ofConvexSubgroup (H : ConvexSubgroup A.ValueGroupˣ) : A ≤ A.ofConvexSubgroup H :=
  fun x hx ↦ by
    rw [ofConvexSubgroup, Valuation.mem_valuationSubring_iff, Valuation.coarsenByUnits_apply,
      ← map_one (coarsenMapOfValueGroup H)]
    exact coarsenMapOfValueGroup_monotone H ((valuation_le_one_iff A x).mpr hx)

/-- A unit of {lean}`K` is a unit of the coarsening {lean}`A.ofConvexSubgroup H` exactly when its
value lies in {lean}`H`. -/
theorem mem_unitGroup_ofConvexSubgroup (H : ConvexSubgroup A.ValueGroupˣ) (x : Kˣ) :
    x ∈ (A.ofConvexSubgroup H).unitGroup ↔
      Units.mk0 (A.valuation x) ((Valuation.ne_zero_iff _).mpr x.ne_zero) ∈ H := by
  rw [ofConvexSubgroup, Valuation.mem_unitGroup_iff, Valuation.coarsenByUnits_apply,
    ← coarsenMapOfValueGroup_coe_eq_one_iff, Units.val_mk0]

/-- An element of {lean}`K` lies in the coarsening {lean}`A.ofConvexSubgroup H` exactly when its
value under the coarsened valuation {lean}`A.valuation.coarsenByUnits H` is at most one. -/
theorem mem_ofConvexSubgroup_iff (H : ConvexSubgroup A.ValueGroupˣ) (x : K) :
    x ∈ A.ofConvexSubgroup H ↔ A.valuation.coarsenByUnits H x ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ _

/-- A nonzero element of {lean}`K` lies in the coarsening {lean}`A.ofConvexSubgroup H` exactly when
it lies in {lean}`A` or its value lies in {lean}`H`. -/
theorem coe_mem_ofConvexSubgroup_iff (H : ConvexSubgroup A.ValueGroupˣ) (x : Kˣ) :
    (x : K) ∈ A.ofConvexSubgroup H ↔
      (x : K) ∈ A ∨ Units.mk0 (A.valuation x) ((Valuation.ne_zero_iff _).mpr x.ne_zero) ∈ H := by
  rw [coe_mem_iff_of_le (le_ofConvexSubgroup H), mem_unitGroup_ofConvexSubgroup]

/-- Collapsing the trivial convex subgroup does not coarsen {lean}`A`. -/
@[simp]
theorem ofConvexSubgroup_bot : A.ofConvexSubgroup ⊥ = A :=
  eq_iff_unitGroup.mpr <| Subgroup.ext fun x ↦ by
    rw [mem_unitGroup_ofConvexSubgroup, ConvexSubgroup.mem_bot, mem_unitGroup_iff, Units.ext_iff,
      Units.val_mk0, Units.val_one]

/-- Collapsing the whole value group coarsens {lean}`A` to the trivial valuation subring. -/
@[simp]
theorem ofConvexSubgroup_top : A.ofConvexSubgroup ⊤ = ⊤ :=
  top_unique fun x _ ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact zero_mem _
    · exact (coe_mem_ofConvexSubgroup_iff ⊤ (Units.mk0 x hx)).mpr
        (.inr ConvexSubgroup.mem_top)

/-- The kernel of $`\Gamma_A \to \Gamma_S` for the coarsening $`S` = {lean}`A.ofConvexSubgroup H` is
{lean}`H`. -/
@[simp]
theorem convexKerMapOfLE_ofConvexSubgroup (H : ConvexSubgroup A.ValueGroupˣ) :
    convexKerMapOfLE A (A.ofConvexSubgroup H) (le_ofConvexSubgroup H) = H :=
  ConvexSubgroup.ext fun γ ↦ by
    obtain ⟨x, hx0, rfl⟩ := exists_mk0_valuation_eq γ
    exact (units_mk0_valuation_mem_convexKerMapOfLE_iff _ (Units.mk0 x hx0)).trans
      (mem_unitGroup_ofConvexSubgroup H (Units.mk0 x hx0))

/-- Every coarsening {lean}`S` of {lean}`A` is the coarsening along the kernel of
$`\Gamma_A \to \Gamma_S`. -/
@[simp]
theorem ofConvexSubgroup_convexKerMapOfLE {S : ValuationSubring K} (h : A ≤ S) :
    A.ofConvexSubgroup (convexKerMapOfLE A S h) = S :=
  eq_iff_unitGroup.mpr <| Subgroup.ext fun x ↦ by
    rw [mem_unitGroup_ofConvexSubgroup, units_mk0_valuation_mem_convexKerMapOfLE_iff]

/-- Coarsenings along convex subgroups are ordered like the convex subgroups. -/
@[simp]
theorem ofConvexSubgroup_le_ofConvexSubgroup_iff {H H' : ConvexSubgroup A.ValueGroupˣ} :
    A.ofConvexSubgroup H ≤ A.ofConvexSubgroup H' ↔ H ≤ H' := by
  rw [← convexKerMapOfLE_le_convexKerMapOfLE_iff (le_ofConvexSubgroup H) (le_ofConvexSubgroup H'),
    convexKerMapOfLE_ofConvexSubgroup, convexKerMapOfLE_ofConvexSubgroup]

variable (A) in
/-- A larger convex subgroup gives a strictly coarser valuation subring. -/
theorem ofConvexSubgroup_strictMono : StrictMono A.ofConvexSubgroup :=
  strictMono_of_le_iff_le fun _ _ ↦ ofConvexSubgroup_le_ofConvexSubgroup_iff.symm

variable (A) in
/-- Distinct convex subgroups give distinct coarsenings. -/
theorem ofConvexSubgroup_injective : Function.Injective A.ofConvexSubgroup :=
  (ofConvexSubgroup_strictMono A).injective

variable (A) in
/-- *The coarsenings of a valuation subring correspond to the convex subgroups of its value group.*
A coarsening $`S` of {lean}`A` goes to the kernel of $`\Gamma_A \to \Gamma_S`, and a convex subgroup
$`H` of $`\Gamma_A` to the coarsening {forward}`ValuationSubring.ofConvexSubgroup` (applied to $`A`
and $`H`). Composed with Mathlib's {name}`ValuationSubring.primeSpectrumOrderEquiv`, the prime
ideals of {lean}`A` correspond, reversing order, to the convex subgroups of $`\Gamma_A`. -/
noncomputable def overringOrderIsoConvexSubgroup :
    Set.Ici A ≃o ConvexSubgroup A.ValueGroupˣ where
  toFun S := convexKerMapOfLE A S S.property
  invFun H := ⟨A.ofConvexSubgroup H, le_ofConvexSubgroup H⟩
  left_inv S := Subtype.ext (ofConvexSubgroup_convexKerMapOfLE S.property)
  right_inv := convexKerMapOfLE_ofConvexSubgroup
  map_rel_iff' {S T} := convexKerMapOfLE_le_convexKerMapOfLE_iff S.property T.property

@[simp]
theorem overringOrderIsoConvexSubgroup_apply (S : Set.Ici A) :
    A.overringOrderIsoConvexSubgroup S = convexKerMapOfLE A S S.property :=
  (rfl)

@[simp]
theorem coe_overringOrderIsoConvexSubgroup_symm_apply (H : ConvexSubgroup A.ValueGroupˣ) :
    ((A.overringOrderIsoConvexSubgroup.symm H : Set.Ici A) : ValuationSubring K) =
      A.ofConvexSubgroup H :=
  (rfl)

end ConvexSubgroup

section Height

/-- The height of a valuation subring is the Krull dimension of its chain of coarsenings. -/
theorem ringKrullDim_eq_krullDim_overring : ringKrullDim A = krullDim (Set.Ici A) := by
  rw [ringKrullDim, ← krullDim_orderDual, krullDim_eq_of_orderIso (primeSpectrumOrderEquiv A)]

/-- *The height of a valuation subring is the Krull dimension of the lattice of convex subgroups
of its value group.* -/
theorem ringKrullDim_eq_krullDim_convexSubgroup :
    ringKrullDim A = krullDim (ConvexSubgroup A.ValueGroupˣ) := by
  rw [ringKrullDim_eq_krullDim_overring,
    krullDim_eq_of_orderIso A.overringOrderIsoConvexSubgroup]

/-- A valuation subring has height {lean}`d` exactly when it has $`d + 1` prime ideals. -/
theorem ringKrullDim_eq_natCast_iff_natCard_primeSpectrum {d : ℕ} :
    ringKrullDim A = d ↔ Nat.card (PrimeSpectrum A) = d + 1 := by
  rw [ringKrullDim_eq_krullDim_overring, krullDim_eq_natCast_iff_natCard_eq,
    Nat.card_congr (primeSpectrumEquiv A)]

/-- *Height as a number of convex subgroups.* A valuation subring has height {lean}`d` exactly when
its value group has $`d + 1` convex subgroups, that is, {lean}`d` proper ones. -/
theorem ringKrullDim_eq_natCast_iff_natCard_convexSubgroup {d : ℕ} :
    ringKrullDim A = d ↔ Nat.card (ConvexSubgroup A.ValueGroupˣ) = d + 1 := by
  rw [ringKrullDim_eq_krullDim_overring, krullDim_eq_natCast_iff_natCard_eq,
    Nat.card_congr A.overringOrderIsoConvexSubgroup.toEquiv]

/-- *Height one.* A valuation subring has height one exactly when its value group is nontrivial and
{name}`MulArchimedean`. By Hölder's theorem
({name (scope := "Mathlib.RingTheory.Valuation.RankOne")}`Valuation.nonempty_rankOne_iff_mulArchimedean`)
these are the valuation rings of the nontrivial valuations whose value group embeds into
$`\mathbb{R}`. -/
theorem ringKrullDim_eq_one_iff :
    ringKrullDim A = 1 ↔ Nontrivial A.ValueGroupˣ ∧ MulArchimedean A.ValueGroupˣ := by
  rw [ringKrullDim_eq_krullDim_convexSubgroup, krullDim_eq_one_iff_of_boundedOrder,
    ConvexSubgroup.mulArchimedean_iff_forall_eq_bot_or_eq_top]
  refine ⟨fun h ↦ ⟨?_, h.eq_bot_or_eq_top⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · obtain ⟨γ, -, hγ⟩ := exists_mem_notMem_of_lt (bot_lt_top (α := ConvexSubgroup A.ValueGroupˣ))
    exact ⟨γ, 1, fun h ↦ hγ (ConvexSubgroup.mem_bot.mpr h)⟩
  · have : Nontrivial (ConvexSubgroup A.ValueGroupˣ) := by
      obtain ⟨γ, hγ⟩ := exists_ne (1 : A.ValueGroupˣ)
      exact ⟨⊥, ⊤, fun h ↦ hγ (ConvexSubgroup.mem_bot.mp (h ▸ ConvexSubgroup.mem_top))⟩
    exact { eq_bot_or_eq_top := h }

end Height

section Chain

variable {A}

/-- The coarsenings of {lean}`A` above a coarsening {lean}`S` are the coarsenings of {lean}`S`. -/
private def overringIciOrderIso (S : Set.Ici A) : Set.Ici S ≃o Set.Ici S.val where
  toFun T := ⟨T.val.val, T.property⟩
  invFun T := ⟨⟨T.val, (Set.mem_Ici.1 S.property).trans T.property⟩, T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The coarsenings of {lean}`A` contained in a coarsening {lean}`B` are the composites of {lean}`B`
with the coarsenings of the image of {lean}`A` in $`\kappa(B)`. -/
private noncomputable def overringIicOrderIso {B : ValuationSubring K} (h : A ≤ B) :
    Set.Ici (B.mapResidue h) ≃o Set.Iic (⟨B, h⟩ : Set.Ici A) where
  toFun W := ⟨⟨B.comapResidue W.val, by
    simpa using comapResidue_le_comapResidue_iff.mpr W.property⟩, comapResidue_le⟩
  invFun T := ⟨B.mapResidue T.property,
    comapResidue_le_comapResidue_iff.mp (by simpa using Set.mem_Ici.1 T.val.property)⟩
  left_inv W := Subtype.ext (mapResidue_comapResidue W.val)
  right_inv T := Subtype.ext (Subtype.ext (comapResidue_mapResidue T.property))
  map_rel_iff' := comapResidue_le_comapResidue_iff

/-- The height of a coarsening {lean}`S` of {lean}`A` is its coheight in the chain of coarsenings of
{lean}`A`. -/
private theorem ringKrullDim_eq_coheight (S : Set.Ici A) : ringKrullDim S.val = coheight S := by
  rw [ringKrullDim_eq_krullDim_overring, coheight_eq_krullDim_Ici,
    krullDim_eq_of_orderIso (overringIciOrderIso S)]

/-- *Heights add up along a coarsening.* If {lean}`B` is a coarsening of {lean}`A`, the height of
{lean}`A` is the height of {lean}`B` plus the height of the image of {lean}`A` in the residue field
$`\kappa(B)`, the valuation subring of $`\kappa(B)` whose composite with {lean}`B` is {lean}`A`. -/
theorem ringKrullDim_eq_ringKrullDim_add_ringKrullDim_mapResidue {B : ValuationSubring K}
    (h : A ≤ B) : ringKrullDim A = ringKrullDim B + ringKrullDim (B.mapResidue h) := by
  rw [ringKrullDim_eq_krullDim_overring A, krullDim_eq_krullDim_Iic_add_krullDim_Ici ⟨B, h⟩,
    add_comm, krullDim_eq_of_orderIso (overringIciOrderIso ⟨B, h⟩),
    ← krullDim_eq_of_orderIso (overringIicOrderIso h), ← ringKrullDim_eq_krullDim_overring,
    ← ringKrullDim_eq_krullDim_overring]

/-- *The coarsening chain.* A valuation subring of finite height {lean}`d` has, for every
$`i \le d`, exactly one coarsening of height {lean}`i`. -/
theorem existsUnique_le_ringKrullDim_eq {d i : ℕ} (hA : ringKrullDim A = d) (hi : i ≤ d) :
    ∃! B : ValuationSubring K, A ≤ B ∧ ringKrullDim B = i := by
  obtain ⟨S, hS, huniq⟩ :=
    existsUnique_coheight_eq_of_krullDim_eq (ringKrullDim_eq_krullDim_overring A ▸ hA) hi
  refine ⟨S.val, ⟨S.property, by rw [ringKrullDim_eq_coheight, hS]; norm_cast⟩,
    fun B ⟨hB, hBi⟩ ↦ congrArg Subtype.val (huniq ⟨B, hB⟩ ?_)⟩
  have := ringKrullDim_eq_coheight ⟨B, hB⟩
  rw [hBi] at this
  exact_mod_cast this.symm

/-- *The induced valuation on the residue field of a coarsening.* If {lean}`A` has height {lean}`d`
and its coarsening {lean}`B` has height {lean}`i`, then the image of {lean}`A` in the residue field
$`\kappa(B)` has height $`d - i`. -/
theorem ringKrullDim_mapResidue_eq {B : ValuationSubring K} (h : A ≤ B) {d i : ℕ}
    (hA : ringKrullDim A = d) (hB : ringKrullDim B = i) :
    ringKrullDim (B.mapResidue h) = (d - i : ℕ) := by
  have hsum := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_mapResidue h
  rw [hA, hB] at hsum
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot (by simp) (ringKrullDim_nonneg_of_nontrivial (R := B.mapResidue h)))
  rw [← hr] at hsum ⊢
  have hr' : r ≠ ⊤ := by
    rintro rfl
    exact ENat.top_ne_natCast d (WithBot.coe_injective (by simpa using hsum.symm))
  rw [← ENat.natCast_toNat hr'] at hsum ⊢
  have : d = i + r.toNat := by exact_mod_cast hsum
  rw [this, Nat.add_sub_cancel_left]
  norm_cast

end Chain

end ValuationSubring
