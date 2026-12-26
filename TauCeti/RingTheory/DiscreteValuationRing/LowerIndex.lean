/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Invariant
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
public import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.RingTheory.LocalRing.FixedPoints.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower-index coset formulas on discrete valuation rings

Let a finite group $`G` act faithfully on a discrete valuation ring $`B` by $`A`-algebra
automorphisms over a local ring $`A` with separable residue extension, and let $`H` be a normal
subgroup. Serre's quotient formula compares Serre's lower index
$`i_G(\sigma) = \min_x v_B(\sigma x - x)` ({name}`TauCeti.IsLocalRing.lowerIndex`) on $`B` and on
$`B^H`:

$`e \cdot i_{G/H}(\sigma H) = \sum_{\tau \in H} i_G(\sigma \tau)`,

where $`e` is the ramification index of $`B` over $`B^H`. Neither completeness of $`A` nor
finiteness of its residue field is assumed. Adapts the coset formula and its counting form from
{module -checked}`TauCeti.NumberTheory.LocalField.LowerIndex` and
{module -checked}`TauCeti.NumberTheory.LocalField.Herbrand.Quotient`.

For invariant generators, the displacement formula also applies to nonnormal subgroups and
to automorphisms that do not preserve the invariant ring.

## Main results

* {forward}`TauCeti.IsLocalRing.addVal_smul_sub_eq_finsum_lowerIndex_of_adjoin_eq_top`: the
  valuation of the displacement of a generator of the invariants is the sum over the induced
  automorphism coset, expressed using representatives in the ambient action.
* {forward}`TauCeti.IsLocalRing.addVal_smul_sub_eq_finsum_of_invariant`: the same formula for an
  invariant element whose displacement divides every invariant displacement.
* {forward}`TauCeti.IsLocalRing.ramificationIdx_mul_lowerIndex_eq_finsum_of_adjoin_eq_top`: the
  quotient formula $`e \cdot i(\sigma|_C) = \sum_{\tau \in H} i(\sigma \tau)` for a tower of
  monogenic discrete valuation rings.
* {forward}`TauCeti.IsLocalRing.ramificationIdx_mul_lowerIndex_mk_eq_finsum` and
  {forward}`TauCeti.IsLocalRing.ramificationIdx_mul_lowerIndex_mk_eq_sum_card`: *Serre's quotient
  formula* $`e \cdot i_{G/H}(\sigma H) = \sum_{\tau \in H} i_G(\sigma \tau)` and its counting form
  $`e \cdot i_{G/H}(\sigma H) = \sum_{k < j} \#H_k` over a general local ring $`A`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §1, Proposition 3, and §3, Lemma 5.
-/

public section

open IsLocalRing

namespace TauCeti

namespace IsLocalRing

section Monogenic

variable {A C B : Type*} [CommSemiring A] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A C] [Algebra A B] [Algebra C B]
  {G G' H : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Group G'] [MulSemiringAction G' C] [SMulCommClass G' A C]
  [Group H] [Finite H] [MulSemiringAction H B] [SMulCommClass H C B]
  [FaithfulSMul H B] [Algebra.IsInvariant C B H]

/-- If {lean}`x` generates {lean}`B` over {lean}`A` and the displacement $`\sigma \cdot y - y` of an
{lean}`H`-invariant element divides every invariant displacement, its valuation is
{lean}`∑ᶠ τ : H, lowerIndex B (σ * ι τ)`. Here $`\iota \tau` induces the same automorphism of
{lean}`B` as $`\tau`. -/
theorem addVal_smul_sub_eq_finsum_of_invariant {x y : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hy : ∀ τ : H, τ • y = y) (σ : G) {ι : H → G}
    (hι : ∀ (τ : H) (b : B), ι τ • b = τ • b)
    (hdiv : ∀ c : B, (∀ τ : H, τ • c = c) → σ • y - y ∣ σ • c - c) :
    _root_.IsDiscreteValuationRing.addVal B (σ • y - y) =
      ∑ᶠ τ : H, lowerIndex B (σ * ι τ) := by
  have := Fintype.ofFinite H
  have : SMulCommClass H A B := ⟨fun τ a b ↦ by rw [← hι, smul_comm, hι]⟩
  -- The displacement and the transformed orbit polynomial evaluated at `x` divide each other.
  have hassoc : Associated (σ • y - y) ((σ • MulSemiringAction.charpoly H x).eval x) :=
    associated_of_dvd_dvd (MulSemiringAction.dvd_eval_smul_charpoly hdiv x)
      (dvd_sub_comm.1 (MulSemiringAction.eval_smul_charpoly_dvd_sub_smul
        (smul_left_injective_of_adjoin_singleton_eq_top hx) (hx ▸ Algebra.mem_top) hy σ))
  rw [(_root_.IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2 hassoc,
    MulSemiringAction.eval_smul_charpoly, AddValuation.map_prod, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hx, AddValuation.map_sub_swap, mul_smul,
    hι]

omit [IsDomain C] [IsDiscreteValuationRing C] in
/-- If {lean}`x` and {lean}`y` generate {lean}`B` and {lean}`C` over {lean}`A`, respectively, the
valuation of the displacement of {lean}`y` in {lean}`B` is {lean}`∑ᶠ τ : H, lowerIndex B (σ * ι τ)`.
This sum ranges over a coset in the group of induced automorphisms of {lean}`B`, where $`\iota \tau`
induces the same automorphism as $`\tau`. The formula also applies when {lean}`σ` does not preserve
the invariants. -/
theorem addVal_smul_sub_eq_finsum_lowerIndex_of_adjoin_eq_top [IsScalarTower A C B]
    {x : B} (hx : Algebra.adjoin A {x} = ⊤) {y : C} (hy : Algebra.adjoin A {y} = ⊤) (σ : G)
    {ι : H → G} (hι : ∀ (τ : H) (b : B), ι τ • b = τ • b) :
    _root_.IsDiscreteValuationRing.addVal B (σ • algebraMap C B y - algebraMap C B y) =
      ∑ᶠ τ : H, lowerIndex B (σ * ι τ) := by
  refine addVal_smul_sub_eq_finsum_of_invariant hx (fun τ ↦ smul_algebraMap τ y) σ hι ?_
  intro c hc
  obtain ⟨w, rfl⟩ := Algebra.IsInvariant.isInvariant (A := C) (G := H) c hc
  let incl := IsScalarTower.toAlgHom A C B
  simpa only [incl, AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply,
    IsScalarTower.coe_toAlgHom'] using
    ((MulSemiringAction.toAlgHom A B σ).comp incl).sub_dvd_sub_of_adjoin_singleton_eq_top incl hy w

/-- *Serre's quotient formula for the lower index, monogenic form.* Let $`C \to B` be an extension
of discrete valuation rings, generated over a common base {lean}`A` by single elements {lean}`y` and
{lean}`x`, with {lean}`C` the invariants of a finite group {lean}`H` acting faithfully on {lean}`B`
over {lean}`C` and {lean}`A`. Let {lean}`σ` act on {lean}`B` and {lean}`σ'` on {lean}`C`, compatibly
with $`C \to B`, and let $`\iota \tau` act on {lean}`B` as $`\tau` does. Then
$`e \cdot i(\sigma') = \sum_{\tau \in H} i(\sigma \iota(\tau))`, where $`e` is the ramification
index of {lean}`B` over {lean}`C`. -/
theorem ramificationIdx_mul_lowerIndex_eq_finsum_of_adjoin_eq_top {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) {y : C} (hy : Algebra.adjoin A {y} = ⊤) {σ : G} {σ' : G'}
    (hσ : ∀ c : C, σ • algebraMap C B c = algebraMap C B (σ' • c)) {ι : H → G}
    (hι : ∀ (τ : H) (b : B), ι τ • b = τ • b) :
    ((maximalIdeal B).ramificationIdx C : ℕ∞) * lowerIndex C σ' =
      ∑ᶠ τ : H, lowerIndex B (σ * ι τ) := by
  have := Algebra.IsInvariant.isIntegral C B H
  have := IsDiscreteValuationRing.faithfulSMul_of_isIntegral (R := C) (S := B)
  rw [lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hy, ← nsmul_eq_mul,
    ← IsDiscreteValuationRing.addVal_algebraMap, map_sub, ← hσ]
  refine addVal_smul_sub_eq_finsum_of_invariant hx (fun τ ↦ smul_algebraMap τ y) σ hι ?_
  intro c hc
  obtain ⟨w, rfl⟩ := Algebra.IsInvariant.isInvariant (A := C) (G := H) c hc
  rw [hσ, hσ, ← map_sub, ← map_sub]
  exact map_dvd _ (smul_sub_dvd_smul_sub_of_adjoin_singleton_eq_top hy σ' w)

end Monogenic

section

attribute [local instance] fixedPointsSubalgebraAlgebra isScalarTower_fixedPoints_subalgebra
  faithfulSMul_fixedPoints_subalgebra isLocalHom_algebraMap_fixedPoints_subalgebra
  FixedPoints.moduleFinite_subalgebra_of_isDiscreteValuationRing
  FixedPoints.moduleFinite_subalgebra_of_le
  isSeparable_residueField_fixedPoints_subalgebra
  isSeparable_residueField_fixedPoints_subalgebra_of_le

variable (A B G : Type*) [CommRing A] [IsLocalRing A] [CommRing B] [IsDomain B]
  [_root_.IsDiscreteValuationRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Group G]
  [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] [FaithfulSMul G B]
  [Algebra.IsSeparable (ResidueField A) (ResidueField B)]

/-- *Serre's quotient formula for the lower index*: for normal $`H \le G`,
$`e(B / B^H) \cdot i_{G / H}(\sigma H) = \sum_{\tau \in H} i_G(\sigma \tau)`. -/
theorem ramificationIdx_mul_lowerIndex_mk_eq_finsum (H : Subgroup G) [H.Normal] (σ : G) :
    ((maximalIdeal B).ramificationIdx (FixedPoints.subalgebra A B H) : ℕ∞) *
        lowerIndex (FixedPoints.subalgebra A B H) (σ : G ⧸ H) =
      ∑ᶠ τ : H, lowerIndex B (σ * τ) := by
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_adjoin_eq_top
    (R := FixedPoints.subalgebra A B G) (S := B)
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.exists_adjoin_eq_top
    (R := FixedPoints.subalgebra A B G) (S := FixedPoints.subalgebra A B H)
  exact ramificationIdx_mul_lowerIndex_eq_finsum_of_adjoin_eq_top (G := G)
    (G' := G ⧸ H) (H := H) (A := FixedPoints.subalgebra A B G)
    (C := FixedPoints.subalgebra A B H) (B := B) hx hy
    (fun c ↦ (H.coe_mk_smul σ c).symm) fun τ b ↦ (Subgroup.smul_def τ b).symm

/-- *Serre's lemma on the lower index of a quotient*, in counting form. If {lean}`σ` maximizes
{name}`lowerIndex` in $`\sigma H` with $`i_G(\sigma) = j`, then
$`e(B / B^H) \cdot i_{G / H}(\sigma H) = \sum_{k \in \operatorname{range}(j)} \#H_k`. -/
theorem ramificationIdx_mul_lowerIndex_mk_eq_sum_card (H : Subgroup G) [H.Normal]
    {σ : G} {j : ℕ} (hj : lowerIndex B σ = j)
    (hσ : ∀ τ ∈ H, lowerIndex B (σ * τ) ≤ lowerIndex B σ) :
    ((maximalIdeal B).ramificationIdx (FixedPoints.subalgebra A B H) : ℕ∞) *
        lowerIndex (FixedPoints.subalgebra A B H) (σ : G ⧸ H) =
      ∑ k ∈ Finset.range j, (Nat.card (ramificationGroup H B k) : ℕ∞) := by
  let _ := Fintype.ofFinite H
  rw [ramificationIdx_mul_lowerIndex_mk_eq_finsum A B G H σ, finsum_eq_sum_of_fintype]
  exact sum_lowerIndex_mul_eq_sum_card (↑) (fun τ : H ↦ lowerIndex_coe (S := B) τ) hj
    (fun τ : H ↦ hσ τ τ.property)

end

end IsLocalRing

end TauCeti
