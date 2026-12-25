/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Grading
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov grading of the integral Heegaard Floer complexes

For signs $`\varepsilon(x, y, D) \in \mathbb{Z}^x` on domains, standing for an orientation system,
the signed hat, minus, infinity and plus differentials of a Heegaard diagram
({name}`TauCeti.HeegaardRegionSystem.signedHatDifferential` and
{module}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic`) count the same domains as the
differentials over $`\mathbb{F}_2`, now with signs. A grading $`\operatorname{gr}` of the generators
grades the integral chain groups $`\widehat{CF}`, $`CF^-`, $`CF^\infty` and $`CF^+`
({name}`TauCeti.HeegaardRegionSystem.hatGrading`, {name}`TauCeti.HeegaardRegionSystem.minusGrading`,
{name}`TauCeti.HeegaardRegionSystem.infinityGrading`,
{name}`TauCeti.HeegaardRegionSystem.plusGrading` with coefficients in $`\mathbb{Z}`), with $`U^k x`
in degree $`\operatorname{gr}(x) - 2k`. This file shows that the signed differentials have degree
$`-1`, and grades the integral homologies.

* *The differentials have degree $`-1`.* For a Maslov grading modulo a subgroup $`\Lambda` of
  $`\mathbb{Q}` ({name}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod`), the four signed
  differentials have degree $`-1` modulo $`\Lambda`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedHatDifferential)}`IsMaslovGradingMod.isHomogeneous_signedHatDifferential`
  and its three companions), and for a Maslov grading
  ({name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading`) they have degree $`-1`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedHatDifferential)}`IsMaslovGrading.isHomogeneous_signedHatDifferential`
  and its three companions). A nonzero coefficient of $`U^k` from $`x` to $`y` is a sum of signs of
  counted domains $`D` with $`n_z(D) = k`, so there is such a domain; it has Maslov index one, so
  $`\operatorname{gr}(x) - \operatorname{gr}(y) = 1 - 2k`. A sum of signs may vanish, but a
  vanishing coefficient imposes nothing, so the cancellations of an orientation system do not affect
  the degree. The degrees of the signed infinity and plus differentials follow from that of the
  signed minus differential, which they extend.
* *The integral homologies are graded.* When the signed minus differential squares to zero, the
  integral $`HF^-`, $`HF^\infty` and $`HF^+`
  ({module}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`) are graded by
  $`\mathbb{Q}`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedMinusHomologyGrading)}`IsMaslovGrading.signedMinusHomologyGrading`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedInfinityHomologyGrading)}`IsMaslovGrading.signedInfinityHomologyGrading`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedPlusHomologyGrading)}`IsMaslovGrading.signedPlusHomologyGrading`),
  and so is the integral $`\widehat{HF}` when its differential squares to zero
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedHatHomologyGrading)}`IsMaslovGrading.signedHatHomologyGrading`):
  a class has degree $`q` when it is the class of a cycle of degree $`q`. On $`HF^-`, $`HF^\infty`
  and $`HF^+`, $`U` lowers the degree by two
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedMinusHomologyGrading_piece)}`IsMaslovGrading.X_smul_mem_signedMinusHomologyGrading_piece`
  and its two companions).
* *The degrees of the maps of the long exact sequences.* In the three integral long exact sequences
  of {module}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`, the map
  $`HF^- \to \widehat{HF}` (setting $`U = 0`), $`HF^- \to HF^\infty` and $`HF^\infty \to HF^+` have
  degree $`0`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedMinusToHat_mem_signedHatHomologyGrading_piece)}`IsMaslovGrading.signedMinusToHat_mem_signedHatHomologyGrading_piece`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedMinusToInfinity)}`IsMaslovGrading.isHomogeneous_signedMinusToInfinity`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedInfinityToPlus)}`IsMaslovGrading.isHomogeneous_signedInfinityToPlus`),
  the Bockstein map $`\widehat{HF} \to HF^-` has degree $`1`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedHatToMinus)}`IsMaslovGrading.isHomogeneous_signedHatToMinus`),
  $`\widehat{HF} \to HF^+` has degree $`2`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedHatToPlusHomology)}`IsMaslovGrading.isHomogeneous_signedHatToPlusHomology`),
  and the connecting maps $`HF^+ \to \widehat{HF}` and $`HF^+ \to HF^-` have degree $`-1`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedPlusToHat)}`IsMaslovGrading.isHomogeneous_signedPlusToHat`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedPlusToMinus)}`IsMaslovGrading.isHomogeneous_signedPlusToMinus`).
  So, as over $`\mathbb{F}_2`, the part of the sequence through $`\widehat{HF}_q` reads
  $`HF^-_{q+2} \to HF^-_q \to \widehat{HF}_q \to HF^-_{q+1} \to HF^-_{q-1}`. A class of $`HF^+` of
  degree $`q` killed by $`U` comes from a class of $`\widehat{HF}` of degree $`q - 2`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq)}`IsMaslovGrading.exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq`).

The chain-level statements are instances of the degree computations of
{module}`TauCeti.LowDimTopology.Heegaard.Grading` for any coefficients and any matrix, of which the
mod-two differentials are the other instances. Likewise the degrees of the maps of the long exact
sequences are instances of those of
{module}`TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence` for any coefficients. As
for the signed differentials themselves, the signs $`\varepsilon` are arbitrary, domains are counted
in place of holomorphic disks, and $`\partial \circ \partial = 0` is a hypothesis where it is
needed.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedHatHomologyGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedMinusHomologyGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedInfinityHomologyGrading` and
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedPlusHomologyGrading`: the gradings of
  the integral $`\widehat{HF}`, $`HF^-`, $`HF^\infty` and $`HF^+`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedHatDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedMinusDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedInfinityDifferential`
  and
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedPlusDifferential`:
  the signed differentials have degree $`-1` modulo $`\Lambda`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedHatDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedMinusDifferential`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedInfinityDifferential`
  and {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedPlusDifferential`:
  the signed differentials have degree $`-1`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_signedMinusHomologyGrading_piece_iff`
  and its companions: a class has degree $`q` exactly when it is the class of a cycle of degree
  $`q`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedMinusHomologyGrading_piece`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedInfinityHomologyGrading_piece`
  and
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedPlusHomologyGrading_piece`:
  $`U` lowers the degree of the integral $`HF^-`, $`HF^\infty` and $`HF^+` by two.
* In the namespace {name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedMinusToHat_mem_signedHatHomologyGrading_piece)}`signedMinusToHat_mem_signedHatHomologyGrading_piece`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedHatToMinus)}`isHomogeneous_signedHatToMinus`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedHatToPlusHomology)}`isHomogeneous_signedHatToPlusHomology`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedPlusToHat)}`isHomogeneous_signedPlusToHat`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedMinusToInfinity)}`isHomogeneous_signedMinusToInfinity`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedInfinityToPlus)}`isHomogeneous_signedInfinityToPlus`
  and
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedPlusToMinus)}`isHomogeneous_signedPlusToMinus`:
  the degrees of the maps of the integral long exact sequences.
* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq)}`IsMaslovGrading.exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq`:
  a class of the integral $`HF^+` killed by $`U` comes from $`\widehat{HF}`, in degree two less.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems) and
  §4.1 (the complexes $`CF^\infty`, $`CF^-`, $`CF^+` and $`\widehat{CF}`, the grading
  $`\operatorname{gr}([x, i]) = \operatorname{gr}(x) + 2i` for torsion spin^c structures, and the
  long exact sequences relating them).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ} {gr : H.Generator → ℚ}
  {Λ : AddSubgroup ℚ}

/-! ### The signed differentials have degree $`-1` -/

namespace IsMaslovGradingMod

/-- *The signed hat differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo
{lean}`Λ`, for any signs {lean}`ε`. -/
theorem isHomogeneous_signedHatDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedHatDifferential ε χ)
      (coarsenGrading (H.hatGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.hatGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_hat_of_apply_single_ne_zero fun x y hxy => by
    rw [signedHatDifferential_single_apply, one_mul] at hxy
    obtain ⟨D, hD⟩ := nonempty_hatDomains_of_signedHatCoefficient_ne_zero hxy
    obtain ⟨hD, hz, -, hμ⟩ := mem_hatDomains_iff.mp hD
    simp [h.coe_sub_eq hD, hμ, hz]

/-- *The signed minus differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo
{lean}`Λ`, for any signs {lean}`ε`: a term $`U^k y` of the signed minus differential of {lean}`x`
has $`gr(x) - gr(y) \equiv 1 - 2 k (\operatorname{mod}(\Lambda))`. -/
theorem isHomogeneous_signedMinusDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedMinusDifferential ε χ)
      (coarsenGrading (H.minusGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.minusGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_minus_of_coeff_apply_single_ne_zero fun x y _ hk => by
    rw [signedMinusDifferential_single_apply, one_mul] at hk
    obtain ⟨D, hD, hk⟩ := exists_mem_minusDomains_of_coeff_signedMinusCoefficient_ne_zero hk
    obtain ⟨hD, -, hμ⟩ := mem_minusDomains_iff.mp hD
    rw [h.coe_sub_eq hD, hμ, ← Int.cast_sum, hk, Int.cast_natCast]

/-- *The signed infinity differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo
{lean}`Λ`, for any signs {lean}`ε`. -/
theorem isHomogeneous_signedInfinityDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedInfinityDifferential ε χ)
      (coarsenGrading (H.infinityGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.infinityGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_infinity_of_apply_mapRange_toLaurent signedInfinityDifferential_mapRange_toLaurent
    h.isHomogeneous_signedMinusDifferential

/-- *The signed plus differential has degree $`-1` modulo {lean}`Λ`* for a Maslov grading modulo
{lean}`Λ`, for any signs {lean}`ε`. -/
theorem isHomogeneous_signedPlusDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusDifferential ε χ)
      (coarsenGrading (H.plusGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.plusGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_plus_of_apply_mk signedPlusDifferential_mk
    h.isHomogeneous_signedInfinityDifferential

end IsMaslovGradingMod

namespace IsMaslovGrading

/-! Coarsening along the quotient map of $`\mathbb{Q}` by $`\bot`, which is injective
({name}`QuotientAddGroup.mk'_bot_injective`), merges no degrees, so these are the case
$`\Lambda = \bot` of the statements modulo $`\Lambda`. -/

/-- *The signed hat differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_signedHatDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedHatDifferential ε χ) (H.hatGrading ℤ gr).piece
      (H.hatGrading ℤ gr).piece (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedHatDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- *The signed minus differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_signedMinusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedMinusDifferential ε χ) (H.minusGradedPiece ℤ gr)
      (H.minusGradedPiece ℤ gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedMinusDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- *The signed infinity differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_signedInfinityDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedInfinityDifferential ε χ) (H.infinityGradedPiece ℤ gr)
      (H.infinityGradedPiece ℤ gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedInfinityDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- *The signed plus differential has degree $`-1`* for a Maslov grading. -/
theorem isHomogeneous_signedPlusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusDifferential ε χ) (H.plusGrading ℤ gr).piece
      (H.plusGrading ℤ gr).piece (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedPlusDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-! ### The graded integral homologies -/

section HomologyGrading

variable {hd : H.signedHatDifferential ε χ ∘ₗ H.signedHatDifferential ε χ = 0}
  {hm : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0}

variable (ε hd) in
/-- The *grading of the integral $`\widehat{HF}`* by a Maslov grading {lean}`gr`: its piece of
degree $`q` consists of the classes of cycles of $`\widehat{CF}` supported on the generators of
degree $`q`. -/
noncomputable def signedHatHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedHatHomology ε χ hd) ℚ :=
  (H.hatGrading ℤ gr).homology h.isHomogeneous_signedHatDifferential hd

variable (ε hm) in
/-- The *grading of the integral $`HF^-`* by a Maslov grading {lean}`gr`: its piece of degree $`q`
consists of the classes of cycles of $`CF^-` of degree $`q`, in which $`U^k x` has degree
$`\operatorname{gr}(x) - 2k`. -/
noncomputable def signedMinusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedMinusHomology ε χ hm) ℚ :=
  (H.minusGrading ℤ gr).homology
    (by rw [minusGrading_piece]; exact h.isHomogeneous_signedMinusDifferential) hm

variable (ε hm) in
/-- The *grading of the integral $`HF^\infty`* by a Maslov grading {lean}`gr`: its piece of degree
$`q` consists of the classes of cycles of $`CF^\infty` of degree $`q`, in which $`U^k x` has degree
$`\operatorname{gr}(x) - 2k` for every integer $`k`. -/
noncomputable def signedInfinityHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedInfinityHomology ε χ hm) ℚ :=
  (H.infinityGrading ℤ gr).homology
    (by
      rw [infinityGrading_piece]
      exact h.isHomogeneous_signedInfinityDifferential.restrictScalars _)
    (restrictScalars_signedInfinityDifferential_comp_self_eq_zero hm)

variable (ε hm) in
/-- The *grading of the integral $`HF^+`* by a Maslov grading {lean}`gr`: its piece of degree $`q`
consists of the classes of cycles of $`CF^+ = CF^\infty / CF^-` of degree $`q`, in which the class
of $`U^k x`, $`k < 0`, has degree $`\operatorname{gr}(x) - 2k`. -/
noncomputable def signedPlusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedPlusHomology ε χ hm) ℚ :=
  (H.plusGrading ℤ gr).homology h.isHomogeneous_signedPlusDifferential
    (signedPlusDifferential_comp_self_eq_zero hm)

/-- A class of the integral $`\widehat{HF}` has degree {lean}`q` exactly when it is the class of a
cycle of degree {lean}`q`. -/
theorem mem_signedHatHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedHatHomology ε χ hd} :
    y ∈ (h.signedHatHomologyGrading ε hd).piece q ↔
      ∃ c : LinearMap.ker (H.signedHatDifferential ε χ),
        (c : H.Generator →₀ ℤ) ∈ (H.hatGrading ℤ gr).piece q ∧
          (H.signedHatDifferential ε χ).homologyπ hd c = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- A class of the integral $`HF^-` has degree {lean}`q` exactly when it is the class of a cycle of
degree {lean}`q`. -/
theorem mem_signedMinusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedMinusHomology ε χ hm} :
    y ∈ (h.signedMinusHomologyGrading ε hm).piece q ↔
      ∃ c : LinearMap.ker (H.signedMinusDifferential ε χ),
        (c : H.Generator →₀ ℤ[X]) ∈ H.minusGradedPiece ℤ gr q ∧
          (H.signedMinusDifferential ε χ).homologyπ hm c = y := by
  rw [signedMinusHomologyGrading, InternalGrading.mem_homology_piece_iff, minusGrading_piece]

/-- A class of the integral $`HF^\infty` has degree {lean}`q` exactly when it is the class of a
cycle of degree {lean}`q`. -/
theorem mem_signedInfinityHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedInfinityHomology ε χ hm} :
    y ∈ (h.signedInfinityHomologyGrading ε hm).piece q ↔
      ∃ c : LinearMap.ker ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X]),
        (c : H.Generator →₀ ℤ[T;T⁻¹]) ∈ H.infinityGradedPiece ℤ gr q ∧
          ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X]).homologyπ
            (restrictScalars_signedInfinityDifferential_comp_self_eq_zero hm) c = y := by
  rw [signedInfinityHomologyGrading, InternalGrading.mem_homology_piece_iff,
    infinityGrading_piece]

/-- A class of the integral $`HF^+` has degree {lean}`q` exactly when it is the class of a cycle of
degree {lean}`q`. -/
theorem mem_signedPlusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedPlusHomology ε χ hm} :
    y ∈ (h.signedPlusHomologyGrading ε hm).piece q ↔
      ∃ c : LinearMap.ker (H.signedPlusDifferential ε χ),
        (c : (H.Generator →₀ ℤ[T;T⁻¹]) ⧸ H.minusLattice ℤ) ∈ (H.plusGrading ℤ gr).piece q ∧
          (H.signedPlusDifferential ε χ).homologyπ
            (signedPlusDifferential_comp_self_eq_zero hm) c = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- *$`U` lowers the degree of the integral $`HF^-` by two.* -/
theorem X_smul_mem_signedMinusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedMinusHomology ε χ hm} (hy : y ∈ (h.signedMinusHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedMinusHomologyGrading ε hm).piece (q - 2) :=
  X_smul_mem_minusGrading_homology_piece _ _ hy

/-- *$`U` lowers the degree of the integral $`HF^\infty` by two.* -/
theorem X_smul_mem_signedInfinityHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedInfinityHomology ε χ hm}
    (hy : y ∈ (h.signedInfinityHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedInfinityHomologyGrading ε hm).piece (q - 2) :=
  X_smul_mem_infinityGrading_homology_piece _ _ hy

/-- *$`U` lowers the degree of the integral $`HF^+` by two.* -/
theorem X_smul_mem_signedPlusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedPlusHomology ε χ hm} (hy : y ∈ (h.signedPlusHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedPlusHomologyGrading ε hm).piece (q - 2) :=
  X_smul_mem_plusGrading_homology_piece _ _ hy

end HomologyGrading

/-! ### The degrees of the maps of the integral long exact sequences -/

section LongExactSequence

variable {hfin : ∀ x y, (H.minusDomains χ x y).Finite}
  {hm : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0}

/-- *Setting $`U = 0` preserves degrees*: the map $`HF^- \to \widehat{HF}` on integral homology
sends classes of degree {lean}`q` to classes of degree {lean}`q`. It is only semilinear, along the
constant coefficient, so this is stated on elements. -/
theorem signedMinusToHat_mem_signedHatHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedMinusHomology ε χ hm} (hy : y ∈ (h.signedMinusHomologyGrading ε hm).piece q) :
    H.signedMinusToHat hfin hm y ∈
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece q := by
  rw [← homologyMap_reduceU_eq_signedMinusToHat]
  exact homologyMap_reduceU_mem_homology_piece
    (mapRange_constantCoeff_signedMinusDifferential hfin) hm _
    h.isHomogeneous_signedHatDifferential hy

/-- *The integral Bockstein map $`\widehat{HF} \to HF^-` raises degrees by one*: if
$`\partial^- b = U a` with $`b` of degree $`q`, then $`a` has degree $`q + 1`. -/
theorem isHomogeneous_signedHatToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedHatToMinus hfin hm)
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
      (h.signedMinusHomologyGrading ε hm).piece 1 := by
  rw [← homologyHatToMinus_eq_signedHatToMinus]
  exact isHomogeneous_homologyHatToMinus (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    _ h.isHomogeneous_signedHatDifferential

/-- *The map $`\widehat{HF} \to HF^+` on integral homology raises degrees by two*: it sends the
class of {lean}`x` to the class of $`U^{-1} x`, of degree $`\operatorname{gr}(x) + 2`. -/
theorem isHomogeneous_signedHatToPlusHomology (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedHatToPlusHomology hfin hm)
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
      (h.signedPlusHomologyGrading ε hm).piece 2 := by
  rw [← homologyHatToPlus_eq_signedHatToPlusHomology]
  exact isHomogeneous_homologyHatToPlus signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    h.isHomogeneous_signedPlusDifferential h.isHomogeneous_signedHatDifferential

/-- *The integral connecting map $`HF^+ \to \widehat{HF}` lowers degrees by one*: if $`\partial^+ b`
is the class of $`U^{-1} a` and $`U b` has degree $`q`, then $`a` has degree $`q - 1`. -/
theorem isHomogeneous_signedPlusToHat (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusToHat hfin hm) (h.signedPlusHomologyGrading ε hm).piece
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
      (-1) := by
  rw [← homologyPlusToHat_eq_signedPlusToHat]
  exact isHomogeneous_homologyPlusToHat signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    h.isHomogeneous_signedPlusDifferential h.isHomogeneous_signedHatDifferential

/-- *The map $`HF^- \to HF^\infty` on integral homology has degree $`0`*: the inclusion
$`CF^- \to CF^\infty` preserves degrees. -/
theorem isHomogeneous_signedMinusToInfinity (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedMinusToInfinity hm) (h.signedMinusHomologyGrading ε hm).piece
      (h.signedInfinityHomologyGrading ε hm).piece 0 := by
  rw [← homologyMap_mapRange_eq_signedMinusToInfinity]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    isHomogeneous_mapRange_toLaurent_minusGrading

/-- *The map $`HF^\infty \to HF^+` on integral homology has degree $`0`*: the quotient map
$`CF^\infty \to CF^+` preserves degrees. -/
theorem isHomogeneous_signedInfinityToPlus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedInfinityToPlus hm)
      (h.signedInfinityHomologyGrading ε hm).piece (h.signedPlusHomologyGrading ε hm).piece 0 := by
  rw [← homologyMap_mkQ_eq_signedInfinityToPlus]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    isHomogeneous_mkQ_plusGrading

/-- *The integral connecting map $`HF^+ \to HF^-` lowers degrees by one*: if the class of $`b` in
$`CF^+` has degree $`q` and $`\partial^\infty b = a` has polynomial coefficients, then $`a` has
degree $`q - 1`. -/
theorem isHomogeneous_signedPlusToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusToMinus hm) (h.signedPlusHomologyGrading ε hm).piece
      (h.signedMinusHomologyGrading ε hm).piece (-1) := by
  rw [← homologyPlusToMinus_eq_signedPlusToMinus]
  exact isHomogeneous_homologyPlusToMinus signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk hm _ h.isHomogeneous_signedPlusDifferential
    h.isHomogeneous_signedInfinityDifferential

/-- *Exactness at the source of $`U` on the integral $`HF^+`, degree by degree.* A class of $`HF^+`
of degree {lean}`q` killed by $`U` is the image of a class of $`\widehat{HF}` of degree $`q - 2`. -/
theorem exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq
    (h : H.IsMaslovGrading χ gr) {q : ℚ} {y : H.signedPlusHomology ε χ hm}
    (hy : y ∈ (h.signedPlusHomologyGrading ε hm).piece q) (hXy : (X : ℤ[X]) • y = 0) :
    ∃ x ∈ (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
        (q - 2),
      H.signedHatToPlusHomology hfin hm x = y := by
  rw [← homologyHatToPlus_eq_signedHatToPlusHomology]
  exact exists_mem_homology_piece_homologyHatToPlus_eq
    signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    h.isHomogeneous_signedPlusDifferential h.isHomogeneous_signedHatDifferential hy hXy

end LongExactSequence

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
