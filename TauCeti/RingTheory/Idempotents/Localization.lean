/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.Exactness
public import TauCeti.RingTheory.Idempotents.Module
public import TauCeti.RingTheory.Idempotents.Prime
import scripts.DocRoles

set_option doc.verso true

/-!
# Idempotents and localization

Let $`e` be an idempotent of a commutative ring $`R` and $`M` an $`R`-module. On the localization of
$`M` at a submonoid, $`e` acts as the identity when the submonoid contains $`e`, and as zero when it
contains $`1 - e`. A prime ideal contains exactly one of $`e` and $`1 - e`
({name}`IsIdempotentElem.one_sub_mem_iff_notMem`), so at every prime $`e` acts on
$`M_{\mathfrak{p}}` either as the identity or as zero. By the local–global principle the piece
$`e \cdot M` is therefore the part of $`M` living where $`e` does not vanish: an element lies in
$`e \cdot M` exactly when it vanishes at every maximal ideal containing $`e`.

If moreover $`M_{\mathfrak{n}} = 0` at every maximal ideal $`\mathfrak{n} \ne \mathfrak{m}` not
containing $`e`, where $`\mathfrak{m}` is a maximal ideal not containing $`e`, then $`e \cdot M` is
the localization of $`M` at $`\mathfrak{m}`, with localization map the retraction
$`x \mapsto e \cdot x`. This is how a projector built from Hecke operators, such as a Taylor–Wiles
projector, cuts the localization of a module at a single maximal ideal out of the module itself.

## Main results

* {forward}`IsIdempotentElem.smul_localizedModule_eq_self`,
  {forward}`IsIdempotentElem.smul_localizedModule_eq_zero`: on a localization at a submonoid
  containing $`e`, respectively $`1 - e`, the idempotent $`e` acts as the identity, respectively as
  zero; {forward}`IsIdempotentElem.smul_localizedModule_primeCompl_eq_zero` is the latter at a prime
  ideal containing $`e`.
* {forward}`IsIdempotentElem.mem_smul_top_iff_forall_isMaximal`: $`x \in e \cdot M` if and only if
  $`x` maps to zero in $`M_{\mathfrak{n}}` for every maximal ideal $`\mathfrak{n}` containing $`e`.
* {forward}`IsIdempotentElem.isLocalizedModule_smulTopRetraction`: if $`e \notin \mathfrak{m}` and
  $`M_{\mathfrak{n}} = 0` at every other maximal ideal $`\mathfrak{n}` not containing $`e`, then
  $`x \mapsto e \cdot x` is a localization of $`M` at $`\mathfrak{m}`.
-/

public section

open scoped Pointwise

namespace IsIdempotentElem

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {e : R}

/-- *An idempotent inverted by a localization acts as the identity on it.* If the submonoid
{lean}`S` contains the idempotent {lean}`e`, then {lean}`e` acts as the identity on the localization
$`S^{-1}M`. -/
theorem smul_localizedModule_eq_self (he : IsIdempotentElem e) {S : Submonoid R} (heS : e ∈ S)
    (y : LocalizedModule S M) : e • y = y := by
  induction y using LocalizedModule.induction_on with
  | h m s =>
    -- `e • (m / s) = m / s` because `e * (e • m) = e • m`.
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨⟨e, heS⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_smul]
    rw [mul_left_comm, he.eq, mul_comm]

end CommSemiring

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M] {e : R}

/-- *An idempotent whose complement is inverted by a localization acts as zero on it.* If the
submonoid {lean}`S` contains $`1 - e` for an idempotent {lean}`e`, then {lean}`e` acts as zero on
the localization $`S^{-1}M`. -/
theorem smul_localizedModule_eq_zero (he : IsIdempotentElem e) {S : Submonoid R}
    (heS : 1 - e ∈ S) (y : LocalizedModule S M) : e • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h m s =>
    -- `e • (m / s) = 0` because `(1 - e) * (e • m) = 0`.
    rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    refine ⟨⟨1 - e, heS⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_smul, smul_zero]
    rw [mul_left_comm, he.one_sub_mul_self, mul_zero, zero_smul]

/-- *An idempotent acts as zero at a prime containing it.* If the prime ideal {lean}`𝔭` contains the
idempotent {lean}`e`, then {lean}`e` acts as zero on the localization $`M_{\mathfrak{p}}`. -/
theorem smul_localizedModule_primeCompl_eq_zero (he : IsIdempotentElem e) (𝔭 : Ideal R)
    [𝔭.IsPrime] (he𝔭 : e ∈ 𝔭) (y : LocalizedModule 𝔭.primeCompl M) : e • y = 0 :=
  he.smul_localizedModule_eq_zero (he.one_sub_mem_iff_notMem.not.2 (not_not.2 he𝔭)) y

/-- *The piece cut out by an idempotent, by localization.* An element {lean}`x` of {lean}`M` lies in
$`e \cdot M` if and only if it maps to zero in the localization $`M_{\mathfrak{n}}` at every maximal
ideal $`\mathfrak{n}` containing {lean}`e`. -/
theorem mem_smul_top_iff_forall_isMaximal (he : IsIdempotentElem e) {x : M} :
    x ∈ e • (⊤ : Submodule R M) ↔
      ∀ (𝔫 : Ideal R) [𝔫.IsMaximal], e ∈ 𝔫 → LocalizedModule.mk x (1 : 𝔫.primeCompl) = 0 := by
  rw [he.mem_smul_top_iff_smul_eq_self]
  refine ⟨fun hx 𝔫 _ he𝔫 ↦ ?_, fun h ↦ ?_⟩
  · rw [← hx, ← LocalizedModule.smul'_mk, he.smul_localizedModule_primeCompl_eq_zero 𝔫 he𝔫]
  · refine Module.eq_of_localization_maximal _
      (fun (𝔫 : Ideal R) _ ↦ LocalizedModule.mkLinearMap 𝔫.primeCompl M) _ _ fun 𝔫 _ ↦ ?_
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply,
      ← LocalizedModule.smul'_mk]
    by_cases he𝔫 : e ∈ 𝔫
    · rw [he.smul_localizedModule_primeCompl_eq_zero 𝔫 he𝔫, h 𝔫 he𝔫]
    · exact he.smul_localizedModule_eq_self he𝔫 _

/-- *An idempotent supported at a single maximal ideal cuts out the localization there.* Let
{lean}`𝔪` be a maximal ideal not containing the idempotent {lean}`e`, such that
$`M_{\mathfrak{n}} = 0` at every other maximal ideal $`\mathfrak{n}` not containing {lean}`e`. Then
the retraction $`x \mapsto e \cdot x` of {lean}`M` onto $`e \cdot M` is a localization of {lean}`M`
at {lean}`𝔪`; in particular $`e \cdot M \simeq M_{\mathfrak{m}}`. -/
theorem isLocalizedModule_smulTopRetraction (he : IsIdempotentElem e) (𝔪 : Ideal R)
    [𝔪.IsMaximal] (he𝔪 : e ∉ 𝔪)
    (h : ∀ (𝔫 : Ideal R) [𝔫.IsMaximal], e ∉ 𝔫 → 𝔫 ≠ 𝔪 →
      Subsingleton (LocalizedModule 𝔫.primeCompl M)) :
    IsLocalizedModule 𝔪.primeCompl
      (TauCeti.smulTopRetraction (S := R) e : M →ₗ[R] ↥(e • (⊤ : Submodule R M))) where
  map_units s := by
    -- Multiplication by `s ∉ 𝔪` is bijective on `e • M`: check this at every maximal ideal.
    rw [Module.End.isUnit_iff]
    refine bijective_of_localized_maximal _ fun 𝔫 _ ↦ ?_
    -- The localized map is again multiplication by `s`.
    rw [Module.algebraMap_end_eq_smul_id, map_smul, LocalizedModule.map_id]
    by_cases hs𝔫 : (s : R) ∈ 𝔫
    · -- Here `𝔫 ≠ 𝔪`, so the localization of `e • M` at `𝔫` vanishes.
      suffices Subsingleton (LocalizedModule 𝔫.primeCompl ↥(e • (⊤ : Submodule R M))) from
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
      by_cases he𝔫 : e ∈ 𝔫
      · exact he.subsingleton_localizedModule_smul_top he𝔫
      have hM := h 𝔫 he𝔫 (by rintro rfl; exact s.property hs𝔫)
      rw [LocalizedModule.subsingleton_iff] at hM
      rw [LocalizedModule.subsingleton_iff]
      intro x
      obtain ⟨r, hr, hrx⟩ := hM x
      exact ⟨r, hr, Subtype.ext hrx⟩
    · have hs := (Module.End.isUnit_iff _).1 <| IsLocalizedModule.map_units
        (LocalizedModule.mkLinearMap 𝔫.primeCompl ↥(e • (⊤ : Submodule R M)))
        (⟨s, hs𝔫⟩ : 𝔫.primeCompl)
      rwa [Module.algebraMap_end_eq_smul_id] at hs
  surj y := ⟨⟨y, 1⟩, Subtype.ext <| by simp [he.smul_eq_self_of_mem_smul_top y.property]⟩
  exists_of_eq {x₁ x₂} hx :=
    ⟨⟨e, he𝔪⟩, by simpa [Submonoid.smul_def] using congrArg Subtype.val hx⟩

end IsIdempotentElem
