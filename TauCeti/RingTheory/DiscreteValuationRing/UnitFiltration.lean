/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
public import TauCeti.RingTheory.LocalRing.UnitFiltration
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformizer coordinates on the unit filtration of a discrete valuation ring

Let $`S` be a discrete valuation ring with maximal ideal $`\mathfrak{m}` and residue field $`k`.
Fixing a uniformizer $`\pi` identifies each positive graded piece $`U_{n+1} / U_{n+2}` of
{name}`TauCeti.IsLocalRing.unitFiltration` with the additive group of $`k`: the class of a principal
unit $`u` with $`(u : S) - 1 = y \cdot \pi^{n + 1}` is sent to $`\operatorname{residue}(S, y)`. If
$`\pi' = \pi \cdot a` for a unit $`a`, the coordinate relative to $`\pi` equals
$`\operatorname{residue}(S, a)^{n + 1}` times the coordinate relative to $`\pi'` (equivalently,
replacing $`\pi` by $`\pi'` divides the coordinate by $`\operatorname{residue}(S, a)^{n + 1}`).

## Main definitions

* {forward}`TauCeti.IsDiscreteValuationRing.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer`:
  the additive isomorphism
  $`\operatorname{Additive}(\operatorname{UnitFiltrationGraded}(S, n + 1)) \simeq_{+} \operatorname{ResidueField}(S)`
  determined by a uniformizer $`\pi`.

## Main results

* {forward}`TauCeti.IsDiscreteValuationRing.mem_unitFiltration_iff_mul_irreducible_mem`: membership
  in $`U_i` read after multiplying $`(u : S) - 1` by a uniformizer.
* {forward (full := TauCeti.IsDiscreteValuationRing.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_eq_residue)}`unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_eq_residue`
  and
  {forward (full := TauCeti.IsDiscreteValuationRing.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_change)}`unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_change`
  (in TauCeti.IsDiscreteValuationRing): explicit representative evaluation and change-of-uniformizer
  scaling.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §2.
-/

public section

open IsLocalRing TauCeti.IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

variable {S : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S]

/-- A unit {lean}`u` lies in {lean}`unitFiltration S i` if and only if
$`((u : S) - 1) \cdot \varpi \in \mathfrak{m}^{i + 1}` for a uniformizer {lean}`ϖ`. -/
theorem mem_unitFiltration_iff_mul_irreducible_mem {ϖ : S} (hϖ : Irreducible ϖ) {i : ℕ} {u : Sˣ} :
    u ∈ unitFiltration S i ↔ ((u : S) - 1) * ϖ ∈ maximalIdeal S ^ (i + 1) := by
  rw [mem_unitFiltration_iff, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ,
    mul_dvd_mul_iff_right hϖ.ne_zero]

/-- Fixing a uniformizer {lean}`π` identifies the {lean}`n`-th positive graded piece
$`U_{n+1} / U_{n+2}` of the unit filtration with the additive residue field, sending the class of
$`u` with $`(u : S) - 1 = y \cdot \pi^{n + 1}` to $`\operatorname{residue}(S, y)`. -/
noncomputable def unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (n : ℕ) (π : S)
    (hπ : Irreducible π) :
    Additive (UnitFiltrationGraded S (n + 1)) ≃+ ResidueField S :=
  (unitFiltrationGradedSuccEquivMaximalIdealGraded S n).toAdditive.trans <|
    (AddEquiv.additiveMultiplicative _).trans <|
      (residueFieldEquivMaximalIdealGradedOfUniformizer π hπ (n + 1)).symm.toAddEquiv

/-- Multiplying the uniformizer coordinate of {lean}`u` by $`\pi^{n + 1}` recovers the class of
$`(u : S) - 1` in $`\mathfrak{m}^{n + 1} / (\mathfrak{m} \cdot \top)`. -/
@[simp]
theorem unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk (n : ℕ) (π : S)
    (hπ : Irreducible π) (u : unitFiltration S (n + 1)) :
    residueFieldEquivMaximalIdealGradedOfUniformizer π hπ (n + 1)
        (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ
          (Additive.ofMul (QuotientGroup.mk u))) =
      Submodule.Quotient.mk ⟨((u : Sˣ) : S) - 1, mem_unitFiltration_iff.mp u.property⟩ := by
  rw [unitFiltrationGradedSuccEquivResidueFieldOfUniformizer]
  simp only [AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
    unitFiltrationGradedSuccEquivMaximalIdealGraded_mk]
  exact LinearEquiv.apply_symm_apply _ _

/-- If $`(u : S) - 1 = y \cdot \pi^{n + 1}`, then the uniformizer coordinate of the class of
{lean}`u` in $`U_{n+1} / U_{n+2}` is {lean}`residue S y`. -/
theorem unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_eq_residue (n : ℕ) (π : S)
    (hπ : Irreducible π) (u : unitFiltration S (n + 1)) (y : S)
    (hy : ((u : Sˣ) : S) - 1 = y * π ^ (n + 1)) :
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ
        (Additive.ofMul (QuotientGroup.mk u)) =
      residue S y := by
  apply (residueFieldEquivMaximalIdealGradedOfUniformizer π hπ (n + 1)).injective
  rw [unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk,
    residueFieldEquivMaximalIdealGradedOfUniformizer_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hy)

/-- If $`\pi' = \pi \cdot a`, the positive-depth unit-filtration coordinate relative to {lean}`π`
equals $`\operatorname{residue}(S, a)^{n + 1}` times the coordinate relative to {lean}`π'`
(equivalently, replacing {lean}`π` by {lean}`π'` divides the coordinate by
$`\operatorname{residue}(S, a)^{n + 1}`). -/
theorem unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_change (n : ℕ) (π π' : S)
    (hπ : Irreducible π) (hπ' : Irreducible π')
    (x : Additive (UnitFiltrationGraded S (n + 1))) :
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ x =
      residue S (uniformizerChangeUnit π π' hπ hπ' : S) ^ (n + 1) *
        unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π' hπ' x :=
  residueFieldEquivMaximalIdealGradedOfUniformizer_symm_change π π' hπ hπ' (n + 1) _

end TauCeti.IsDiscreteValuationRing
