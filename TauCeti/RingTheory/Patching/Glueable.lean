/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
public import TauCeti.RingTheory.Patching.GlueingPair
import Mathlib.RingTheory.Localization.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Glueable modules

Let $`R \to R'` be a map of commutative rings and $`f \in R`. Write $`M[f^{\infty}]` for the
$`f`-power torsion of an $`R`-module $`M`, $`R_f` for a localization of $`R` away from $`f` and
$`R'_f` for a localization of $`R'` away from the image $`f'` of $`f`. Following the Stacks project,
$`M` is _glueable_ for $`(R \to R', f)` when $`m \mapsto 1 \otimes m` is injective on
$`M[f^{\infty}]` ({forward}`TauCeti.IsGlueable`).

Since the kernel of $`M \to R_f \otimes_{R} M` is $`M[f^{\infty}]`, glueability says exactly that
the diagonal $`M \to (R' \otimes_{R} M) \times (R_f \otimes_{R} M)` is injective. When
$`(R \to R', f)` is a glueing pair, the square $`R \to R'`, $`R_f \to R'_f` is exact, and over an
exact square the patching sequence
$`M \to (R' \otimes_{R} M) \times (R_f \otimes_{R} M) \to R'_f \otimes_{R} M \to 0` of every module
is exact. So for a glueing pair, $`M` is glueable exactly when the sequence

$`0 \to M \to (R' \otimes_{R} M) \times (R_f \otimes_{R} M) \to R'_f \otimes_{R} M \to 0`

is exact, and exactly when $`M` is recovered as the module of sections of its canonical patching
datum $`\operatorname{Can} M = (R' \otimes_R M, R_f \otimes_R M, \operatorname{can})`. Glueable
modules are the source category of the Beauville–Laszlo theorem, which identifies them with patching
data over the square.

Exactness in the middle also makes $`M[f^{\infty}] \to (R' \otimes_{R} M)[f^{\infty}]` surjective,
so for a glueing pair $`M` is glueable exactly when this map of torsion submodules is bijective
(Stacks, Lemma 15.92.10). Flat modules are glueable (Stacks, Remark 15.92.11), and so is every
module without $`f`-power torsion, for instance every module on which $`f` acts injectively or every
module over $`R` when $`f` is a unit.

## Main definitions

* {forward}`TauCeti.IsGlueable` $`R'` $`f` $`M`: $`M` is glueable for $`(R \to R', f)`.

## Main results

* {forward}`TauCeti.isGlueable_iff_injective_patchingDiagonal`: $`M` is glueable if and only if the
  diagonal $`M \to (R' \otimes_{R} M) \times (R_f \otimes_{R} M)` is injective.
* {forward}`TauCeti.GlueingPair.isGlueable_iff_bijOn`: for a glueing pair, $`M` is glueable if and
  only if $`M[f^{\infty}] \to (R' \otimes_{R} M)[f^{\infty}]` is bijective (Stacks, Lemma 15.92.10).
* {forward}`TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`: over an exact square with one
  side $`R_f`, $`M` is glueable if and only if it is recovered from its canonical patching datum.
* {forward}`TauCeti.GlueingPair.isGlueable_of_flat`: flat modules are glueable (Stacks, Remark
  15.92.11).
* {forward}`TauCeti.isGlueable_of_isSMulRegular`: a module on which $`f` acts injectively is
  glueable.

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), glueable
  modules: Lemma 15.92.10 (Tag 0BNW) and Remark 15.92.11 (Tag 0BNX).
-/

public section

open TensorProduct

namespace TauCeti

universe u v

section Definition

variable {R : Type*} (R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] (f : R)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- An {lean}`R`-module {lean}`M` is _glueable_ for the pair $`(R \to R', f)` when the map
$`m \mapsto 1 \otimes m` from {lean}`M` to $`R' \otimes_{R} M` is injective on the {lean}`f`-power
torsion of {lean}`M`. Equivalently, the diagonal $`M \to (R' \otimes_{R} M) \times M_f` is injective
({forward}`TauCeti.isGlueable_iff_injective_patchingDiagonal`); for a glueing pair, whose square is
exact, this says that $`0 \to M \to (R' \otimes_{R} M) \times M_f \to R'_f \otimes_{R} M \to 0` is
exact. -/
def IsGlueable : Prop :=
  Set.InjOn (TensorProduct.mk R R' M 1) (Submodule.torsion' R M (Submonoid.powers f))

variable {R' f M}

/-- {lean}`M` is glueable for $`(R \to R', f)` exactly when no nonzero {lean}`f`-power torsion
element $`m` of {lean}`M` has $`1 \otimes m = 0` in $`R' \otimes_{R} M`. -/
theorem isGlueable_iff :
    IsGlueable R' f M ↔ ∀ m ∈ Submodule.torsion' R M (Submonoid.powers f),
      (1 : R') ⊗ₜ[R] m = 0 → m = 0 := by
  rw [IsGlueable, ← LinearMap.disjoint_ker_iff_injOn, LinearMap.disjoint_ker]
  simp only [TensorProduct.mk_apply]

/-- A module without {lean}`f`-power torsion is glueable for every $`R \to R'`; this covers every
module when {lean}`f` is a unit. -/
theorem isGlueable_of_isSMulRegular (hf : IsSMulRegular M f) : IsGlueable R' f M :=
  isGlueable_iff.mpr fun m hm _ ↦ by rwa [hf.torsion'_powers_eq_bot, Submodule.mem_bot] at hm

end Definition

section Localization

variable {R R' R₂ : Type*} [CommRing R] [CommRing R'] [CommRing R₂] [Algebra R R'] [Algebra R R₂]
  {f : R} [IsLocalization.Away f R₂] {M : Type*} [AddCommGroup M] [Module R M]

variable (R₂) in
/-- {lean}`M` is glueable for $`(R \to R', f)` if and only if the diagonal
$`M \to (R' \otimes_{R} M) \times (R_f \otimes_{R} M)`, $`m \mapsto (1 \otimes m, 1 \otimes m)`, is
injective: its kernel consists of the {lean}`f`-power torsion elements $`m` with $`1 \otimes m = 0`
in $`R' \otimes_{R} M`. -/
theorem isGlueable_iff_injective_patchingDiagonal :
    IsGlueable R' f M ↔ Function.Injective (patchingDiagonal R R' R₂ M) := by
  rw [isGlueable_iff, injective_iff_map_eq_zero,
    ← IsLocalizedModule.ker_eq_torsion' (Submonoid.powers f) (TensorProduct.mk R R₂ M 1)]
  simp only [LinearMap.mem_ker, TensorProduct.mk_apply, patchingDiagonal_apply, Prod.mk_eq_zero]
  exact ⟨fun h m hm ↦ h m hm.2 hm.1, fun h m hm hm' ↦ h m ⟨hm', hm⟩⟩

end Localization

section GlueingPair

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A glueing pair has an exact square of localizations $`R \to R'`, $`R_f \to R'_f`. This lets the
statements below avoid choosing the two localizations. -/
private theorem GlueingPair.exists_exactSquare (h : GlueingPair R' f) :
    ∃ (R₂ : Type u) (L : Type v) (_ : CommRing R₂) (_ : CommRing L) (_ : Algebra R R₂)
      (_ : Algebra R L) (_ : Algebra R' L) (_ : Algebra R₂ L) (_ : IsScalarTower R R' L)
      (_ : IsScalarTower R R₂ L) (_ : IsLocalization.Away f R₂)
      (_ : IsLocalization.Away (algebraMap R R' f) L), ExactSquare R R' R₂ L := by
  let : Algebra (Localization.Away f) (Localization.Away (algebraMap R R' f)) :=
    (IsLocalization.Away.map (Localization.Away f) (Localization.Away (algebraMap R R' f))
      (algebraMap R R') f).toAlgebra
  have : IsScalarTower R (Localization.Away f) (Localization.Away (algebraMap R R' f)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq,
        IsScalarTower.algebraMap_apply R R' (Localization.Away (algebraMap R R' f))]
  exact ⟨Localization.Away f, Localization.Away (algebraMap R R' f), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h.exactSquare _ _⟩

/-- *The torsion criterion for glueable modules* (Stacks, Lemma 15.92.10). For a glueing pair
$`(R \to R', f)`, an {lean}`R`-module {lean}`M` is glueable if and only if $`m \mapsto 1 \otimes m`
restricts to a bijection from the {lean}`f`-power torsion of {lean}`M` onto the {lean}`f`-power
torsion of $`R' \otimes_{R} M`. Surjectivity holds for every module
({name}`TauCeti.ExactSquare.surjOn_torsion'`). -/
theorem GlueingPair.isGlueable_iff_bijOn (h : GlueingPair R' f) :
    IsGlueable R' f M ↔ Set.BijOn (TensorProduct.mk R R' M 1)
      (Submodule.torsion' R M (Submonoid.powers f))
      (Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f)) := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  refine ⟨fun hM ↦ ⟨fun m ⟨s, hs⟩ ↦ ⟨s, ?_⟩, hM, hsq.surjOn_torsion' M⟩, fun hb ↦ hb.injOn⟩
  rw [Submonoid.smul_def] at hs ⊢
  rw [← LinearMap.map_smul, hs, map_zero]

/-- For a glueing pair $`(R \to R', f)`, every flat {lean}`R`-module is glueable
(Stacks, Remark 15.92.11). -/
theorem GlueingPair.isGlueable_of_flat (h : GlueingPair R' f) [Module.Flat R M] :
    IsGlueable R' f M := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  exact (isGlueable_iff_injective_patchingDiagonal R₂).mpr (hsq.injective_patchingDiagonal M)

end GlueingPair

section Recovery

variable {R R' : Type u} (R₂ L : Type u) [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L]
  [IsScalarTower R R' L] [IsScalarTower R R₂ L] {f : R} [IsLocalization.Away f R₂]
  (M : Type u) [AddCommGroup M] [Module R M]

/-- Over an exact square $`R \to R'`, $`R_f \to L`, an {lean}`R`-module {lean}`M` is glueable if and
only if it is recovered from its canonical patching datum
$`\operatorname{Can} M = (R' \otimes_R M, R_f \otimes_R M, \operatorname{can})`: the unit
$`M \to \operatorname{sections}(\operatorname{Can} M)`, $`m \mapsto (1 \otimes m, 1 \otimes m)`, is
bijective. -/
theorem ExactSquare.isGlueable_iff_bijective_canUnit (h : ExactSquare R R' R₂ L) :
    IsGlueable R' f M ↔ Function.Bijective (PatchingData.canUnit R R' R₂ L M) := by
  rw [isGlueable_iff_injective_patchingDiagonal R₂]
  refine ⟨h.bijective_canUnit M, fun hb m n hmn ↦ hb.1 (Subtype.ext ?_)⟩
  rw [PatchingData.coe_canUnit_apply, PatchingData.coe_canUnit_apply]
  simpa only [patchingDiagonal_apply] using hmn

end Recovery

end TauCeti
