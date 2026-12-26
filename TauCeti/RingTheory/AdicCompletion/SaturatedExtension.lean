/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Module.LocalizedModule.Away
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.Submodule.Saturation
import TauCeti.RingTheory.AdicCompletion.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Adic and localized extensions from $`r`-saturated dense submodules

Let $`S` be a commutative ring, $`r : S`, and $`i \colon A \to M`, $`g \colon A \to C` be
$`S`-linear maps. Suppose $`C` is $`r`-torsion-free ({name}`IsSMulRegular` $`C` $`r`) and
$`(r)`-adically complete (or separated), the $`r`-saturation of $`i(A)` is dense in $`M` modulo
$`r` (every $`y : M` satisfies $`i a = r^d \cdot (y - r \cdot w)`), and $`g` preserves $`r`-power
divisibility. Then $`g` extends uniquely along $`i` to an $`S`-linear map $`G \colon M \to C` via
{name}`Ideal.exists_linearMap_comp_eq_of_comap_le` on the $`r`-saturation of the graph of $`(i, g)`.
Localizing $`M` and $`C` at {name}`Submonoid.powers` $`r` gives the unique $`S`-linear map
$`M_r \to C_r` mapping {name}`Set.range` $`lM` into {name}`Set.range` $`lC` and agreeing with $`g`
on $`lM \circ i`. Uniqueness follows from a density vanishing principle for additive maps commuting
with $`r \cdot \cdot`.

## Main results

* {forward}`TauCeti.eq_zero_of_comp_eq_zero_of_saturated_dense`: additive density vanishing on
  additive maps $`M \to C`.
* {forward}`TauCeti.ext_of_comp_eq_of_saturated_dense`: uniqueness of $`S`-linear extensions
  $`M \to C`.
* {forward}`TauCeti.existsUnique_linearMap_comp_eq_of_saturated_dense`: unique extension
  $`M \to C`.
* {forward}`IsLocalizedModule.eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense`: localized
  density vanishing.
* {forward}`IsLocalizedModule.eq_zero_of_mapsTo_range_of_comp_eq_zero_of_natCast`: localized density
  vanishing for a natural-number localization scalar $`n : \mathbb{N}`.
* {forward}`IsLocalizedModule.ext_of_comp_eq_of_saturated_dense`: uniqueness of localized
  $`S`-linear extensions $`M_r \to C_r`.
* {forward}`IsLocalizedModule.existsUnique_linearMap_comp_eq_of_saturated_dense`: localized
  extension.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic, PBC), the file Bicommutant.lean in its Kisin directory (the source's vanishing lemma
for $`p`-power multiples on the $`A_{\max}` image, the source's graph approximation lemma modulo
$`p`, the source's lemma transferring $`p`-power divisibility from the graph, the source's extension
lemma to $`A_{\max}`, the source's extension lemma to $`B^+`, the source's vanishing lemma along the
map from $`A_{\inf}` to $`B^+`).
-/

public section
open Submodule
open scoped Pointwise

namespace TauCeti

variable {S A M C : Type*} [CommRing S] [AddCommGroup A] [Module S A]
  [AddCommGroup M] [Module S M] [AddCommGroup C] [Module S C]

/-- Density vanishing on {lean}`M`: if {lean}`C` is $`(r)`-adically separated and
{lean}`r`-torsion-free and the {lean}`r`-saturation of $`i(A)` is dense in {lean}`M` modulo
{lean}`r`, any {lean}`G : M →+ C` commuting with $`r \cdot \cdot` and vanishing on $`i(A)` is zero.
-/
theorem eq_zero_of_comp_eq_zero_of_saturated_dense {r : S} [IsHausdorff (Ideal.span {r}) C]
    (hr : IsSMulRegular C r) {i : A →ₗ[S] M}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
    {G : M →+ C} (hG_smul : ∀ x : M, G (r • x) = r • G x) (hGi : ∀ a : A, G (i a) = 0) :
    G = 0 := by
  have hmem : ∀ (n : ℕ) (y : M), G y ∈ (Ideal.span {r} ^ n • ⊤ : Submodule S C) :=
    Nat.rec (fun _ ↦ by simp) fun n ih y ↦ by
      obtain ⟨d, a, w, haw⟩ := hdense y
      have hG_pow : G (r ^ d • (y - r • w)) = r ^ d • G (y - r • w) := by
        simpa only [smul_iterate_apply] using Function.Semiconj.iterate_right
          (f := G) (ga := (r • ·)) (gb := (r • ·)) hG_smul d (y - r • w)
      have h0 : r ^ d • (G y - r • G w) = 0 := by
        simpa [hGi, map_sub, hG_smul, hG_pow] using (congrArg G haw).symm
      rw [sub_eq_zero.mp ((hr.pow d) (h0.trans (smul_zero _).symm)), pow_succ', mul_smul]
      exact smul_mem_smul (Ideal.subset_span rfl) (ih w)
  exact AddMonoidHom.ext fun y ↦
    IsHausdorff.haus' (I := Ideal.span {r}) (G y) fun n ↦ SModEq.zero.mpr (hmem n y)

/-- Two {lean}`S`-linear maps {lean}`M →ₗ[S] C` agreeing on $`i(A)` are equal under the hypotheses
of {name}`TauCeti.eq_zero_of_comp_eq_zero_of_saturated_dense`. -/
theorem ext_of_comp_eq_of_saturated_dense {r : S} [IsHausdorff (Ideal.span {r}) C]
    (hr : IsSMulRegular C r) {i : A →ₗ[S] M}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
    {G₁ G₂ : M →ₗ[S] C} (h : G₁ ∘ₗ i = G₂ ∘ₗ i) : G₁ = G₂ := by
  have h0 := eq_zero_of_comp_eq_zero_of_saturated_dense hr hdense (G := (G₁ - G₂).toAddMonoidHom)
    (fun y ↦ by simp [LinearMap.toAddMonoidHom_coe])
    (fun a ↦ by
      have ha := LinearMap.congr_fun h a
      simp only [LinearMap.comp_apply] at ha
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sub_apply]
      exact sub_eq_zero.mpr ha)
  ext x
  have hx := DFunLike.congr_fun h0 x
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sub_apply, AddMonoidHom.zero_apply] at hx
  exact sub_eq_zero.mp hx

/-- If {lean}`C` is $`(r)`-adically complete and {lean}`r`-torsion-free, the {lean}`r`-saturation of
$`i(A)` is dense in {lean}`M` modulo {lean}`r`, and {lean}`g : A →ₗ[S] C` preserves {lean}`r`-power
divisibility, then {lean}`g` extends uniquely to an $`S`-linear map $`G \colon M \to C` with
$`G \circ i = g`. -/
theorem existsUnique_linearMap_comp_eq_of_saturated_dense {r : S}
    [IsAdicComplete (Ideal.span {r}) C] (hr : IsSMulRegular C r) {i : A →ₗ[S] M} {g : A →ₗ[S] C}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
    (hdvd : ∀ (n : ℕ) (a : A) (x : M), i a = r ^ n • x → ∃ z : C, g a = r ^ n • z) :
    ∃! G : M →ₗ[S] C, G ∘ₗ i = g := by
  let sat : Submodule S (M × C) := (LinearMap.range (i.prod g)).saturation (.powers r)
  let p₁ : sat →ₗ[S] M := LinearMap.fst S M C ∘ₗ sat.subtype
  let p₂ : sat →ₗ[S] C := LinearMap.snd S M C ∘ₗ sat.subtype
  have hmem_sat (x : M) (z : C) :
      (x, z) ∈ sat ↔ ∃ (d : ℕ) (a : A), i a = r ^ d • x ∧ g a = r ^ d • z := by
    simp only [sat, mem_saturation_iff, Submonoid.mem_powers_iff, LinearMap.mem_range,
      LinearMap.prod_apply, Prod.smul_mk]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, a, ha⟩
      exact ⟨d, a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    · rintro ⟨d, a, h1, h2⟩
      exact ⟨r ^ d, ⟨d, rfl⟩, a, Prod.ext h1 h2⟩
  have hsat_surj : Function.Surjective (mkQ (Ideal.span {r} • ⊤) ∘ₗ p₁) := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨d, a, w, haw⟩ := hdense y; obtain ⟨z, hz⟩ := hdvd d a (y - r • w) haw
    refine ⟨⟨(y - r • w, z), (hmem_sat _ _).mpr ⟨d, a, haw, hz⟩⟩, ?_⟩
    simp only [p₁, LinearMap.comp_apply, subtype_apply, LinearMap.fst_apply, mkQ_apply]
    rw [Submodule.Quotient.eq]
    have hsub : (y - r • w) - y = r • (-w) := by simp [smul_neg]
    rw [hsub]
    exact smul_mem_smul (Ideal.subset_span rfl) trivial
  have hsat_cont (n : ℕ) : Submodule.comap p₁ (Ideal.span {r} ^ n • ⊤) ≤
      Submodule.comap p₂ (Ideal.span {r} ^ n • ⊤) := fun ⟨⟨x, z⟩, hmem⟩ hx ↦ by
    obtain ⟨d, a, ha1, ha2⟩ := (hmem_sat x z).mp hmem
    have hx' : x ∈ r ^ n • (⊤ : Submodule S M) := by
      simpa [p₁, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] using hx
    obtain ⟨x', -, hx'⟩ := (Submodule.mem_smul_pointwise_iff_exists x (r ^ n) ⊤).mp hx'
    obtain ⟨z', hz'⟩ := hdvd (d + n) a x' (by rw [ha1, ← hx', pow_add, mul_smul])
    have hz_mul : r ^ d • (r ^ n • z') = r ^ d • z := by
      rw [← mul_smul, ← pow_add, ← hz', ha2]
    simp only [p₂, Submodule.mem_comap, LinearMap.comp_apply, subtype_apply, LinearMap.snd_apply,
      Ideal.span_singleton_pow]
    rw [← hr.pow d hz_mul]
    exact smul_mem_smul (Ideal.subset_span rfl) trivial
  obtain ⟨G, hG⟩ := Ideal.exists_linearMap_comp_eq_of_comap_le (Ideal.span {r}) p₁ p₂ hsat_surj
    fun n ↦ ⟨n, hsat_cont n⟩
  have hGi : G ∘ₗ i = g := LinearMap.ext fun a ↦ by
    have hmem : (i a, g a) ∈ sat := (hmem_sat _ _).mpr ⟨0, a, by simp, by simp⟩
    simpa [p₁, p₂, LinearMap.comp_apply, subtype_apply, LinearMap.fst_apply,
      LinearMap.snd_apply] using LinearMap.congr_fun hG ⟨(i a, g a), hmem⟩
  exact ⟨G, hGi, fun G' hG' ↦ ext_of_comp_eq_of_saturated_dense hr hdense (hG'.trans hGi.symm)⟩

end TauCeti
namespace IsLocalizedModule

variable {S A M C Mᵣ Cᵣ : Type*} [CommRing S] [AddCommGroup A] [Module S A]
  [AddCommGroup M] [Module S M] [AddCommGroup C] [Module S C]
  [AddCommGroup Mᵣ] [Module S Mᵣ] [AddCommGroup Cᵣ] [Module S Cᵣ]

/-- Localized density principle: for {lean}`r`-localizations {lean}`lM`, {lean}`lC` with {lean}`C`
$`(r)`-adically separated and {lean}`r`-torsion-free, any {lean}`H : Mᵣ →+ Cᵣ` commuting with
$`r \cdot \cdot` that maps {lean}`Set.range lM` into {lean}`Set.range lC` and vanishes on
{lean}`lM ∘ i` is zero. -/
theorem eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense {r : S} (lM : M →ₗ[S] Mᵣ)
    (lC : C →ₗ[S] Cᵣ) [IsLocalizedModule (.powers r) lM] [IsLocalizedModule (.powers r) lC]
    [IsHausdorff (Ideal.span {r}) C] (hr : IsSMulRegular C r) {i : A →ₗ[S] M}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
    {H : Mᵣ →+ Cᵣ} (hH_smul : ∀ x : Mᵣ, H (r • x) = r • H x)
    (hmaps : Set.MapsTo H (Set.range lM) (Set.range lC)) (hHi : ∀ a : A, H (lM (i a)) = 0) :
    H = 0 := by
  have hlC_inj : Function.Injective lC := injective_of_isSMulRegular_powers lC hr
  choose f hf using fun y : M ↦ hmaps ⟨y, rfl⟩
  let H₀ : M →+ C := AddMonoidHom.mk' f fun x y ↦ hlC_inj (by simp [hf])
  have hH₀_map (y : M) : lC (H₀ y) = H (lM y) := hf y
  have hH₀ : H₀ = 0 := TauCeti.eq_zero_of_comp_eq_zero_of_saturated_dense hr hdense (G := H₀)
    (fun x ↦ hlC_inj (by simp [hH₀_map, hH_smul]))
    (fun a ↦ hlC_inj (by simp [hH₀_map, hHi]))
  ext x
  obtain ⟨d, y, hx⟩ := IsLocalizedModule.Away.surj lM r x
  have hH_pow : H (r ^ d • x) = r ^ d • H x := by
    simpa only [smul_iterate_apply] using
      Function.Semiconj.iterate_right (f := H) (ga := (r • ·)) (gb := (r • ·)) hH_smul d x
  have h0 : (⟨r ^ d, (Submonoid.mem_powers_iff _ _).mpr ⟨d, rfl⟩⟩ : Submonoid.powers r) •
      H x = 0 := by
    rw [Submonoid.smul_def, ← hH_pow, hx, ← hH₀_map, hH₀, AddMonoidHom.zero_apply, map_zero]
  exact smul_injective (S := .powers r) lC _ (h0.trans (smul_zero _).symm)

/-- Additive density vanishing for a natural-number localization scalar $`n : \mathbb{N}`: if
{lean}`C` is $`(n)`-adically separated and {lean}`n`-torsion-free and the {lean}`n`-saturation of
$`i(A)` is dense in {lean}`M` modulo {lean}`n`, then every additive map {lean}`H : Mᵣ →+ Cᵣ`
preserving {lean}`Set.range lM → Set.range lC` and vanishing on {lean}`lM ∘ i` is zero; the
$`n \cdot \cdot`-commutation hypothesis of
{name}`eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense` holds automatically. -/
theorem eq_zero_of_mapsTo_range_of_comp_eq_zero_of_natCast {n : ℕ} (lM : M →ₗ[S] Mᵣ)
    (lC : C →ₗ[S] Cᵣ) [IsLocalizedModule (.powers (n : S)) lM]
    [IsLocalizedModule (.powers (n : S)) lC] [IsHausdorff (Ideal.span {(n : S)}) C]
    (hn : IsSMulRegular C (n : S)) {i : A →ₗ[S] M}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = (n : S) ^ d • (y - (n : S) • w))
    {H : Mᵣ →+ Cᵣ} (hmaps : Set.MapsTo H (Set.range lM) (Set.range lC))
    (hHi : ∀ a : A, H (lM (i a)) = 0) : H = 0 :=
  eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense lM lC hn hdense
    (fun _ ↦ by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]) hmaps hHi

/-- Two {lean}`S`-linear maps {lean}`Mᵣ →ₗ[S] Cᵣ` that map {lean}`Set.range lM` into
{lean}`Set.range lC` and agree on {lean}`lM ∘ₗ i` are equal under the hypotheses of
{name}`IsLocalizedModule.eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense`. -/
theorem ext_of_comp_eq_of_saturated_dense {r : S} (lM : M →ₗ[S] Mᵣ) (lC : C →ₗ[S] Cᵣ)
    [IsLocalizedModule (.powers r) lM] [IsLocalizedModule (.powers r) lC]
    [IsHausdorff (Ideal.span {r}) C] (hr : IsSMulRegular C r) {i : A →ₗ[S] M}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
    {G₁ G₂ : Mᵣ →ₗ[S] Cᵣ} (hG₁ : Set.MapsTo G₁ (Set.range lM) (Set.range lC))
    (hG₂ : Set.MapsTo G₂ (Set.range lM) (Set.range lC))
    (h : G₁ ∘ₗ lM ∘ₗ i = G₂ ∘ₗ lM ∘ₗ i) : G₁ = G₂ := by
  have h0 := eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense lM lC hr hdense
    (H := (G₁ - G₂).toAddMonoidHom)
    (fun x ↦ by simp [LinearMap.toAddMonoidHom_coe])
    (fun _ ⟨y, hy⟩ ↦ by
      obtain ⟨z₁, hz₁⟩ := hG₁ ⟨y, rfl⟩
      obtain ⟨z₂, hz₂⟩ := hG₂ ⟨y, rfl⟩
      exact ⟨z₁ - z₂, by simp [← hy, hz₁, hz₂, LinearMap.toAddMonoidHom_coe, LinearMap.sub_apply]⟩)
    (fun a ↦ by
      have ha := LinearMap.congr_fun h a
      simp only [LinearMap.comp_apply] at ha
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sub_apply]
      exact sub_eq_zero.mpr ha)
  ext x
  have hx := DFunLike.congr_fun h0 x
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.sub_apply, AddMonoidHom.zero_apply] at hx
  exact sub_eq_zero.mp hx

/-- Under the hypotheses of {name}`TauCeti.existsUnique_linearMap_comp_eq_of_saturated_dense`,
{lean}`g` extends uniquely to an $`S`-linear map $`G \colon M_r \to C_r` mapping
{lean}`Set.range lM` into {lean}`Set.range lC` with $`G \circ lM \circ i = lC \circ g`. -/
theorem existsUnique_linearMap_comp_eq_of_saturated_dense {r : S} (lM : M →ₗ[S] Mᵣ)
    (lC : C →ₗ[S] Cᵣ) [IsLocalizedModule (.powers r) lM] [IsLocalizedModule (.powers r) lC]
    [IsAdicComplete (Ideal.span {r}) C] (hr : IsSMulRegular C r) {i : A →ₗ[S] M} {g : A →ₗ[S] C}
    (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
    (hdvd : ∀ (n : ℕ) (a : A) (x : M), i a = r ^ n • x → ∃ z : C, g a = r ^ n • z) :
    ∃! G : Mᵣ →ₗ[S] Cᵣ, G ∘ₗ lM ∘ₗ i = lC ∘ₗ g ∧ Set.MapsTo G (Set.range lM) (Set.range lC) := by
  obtain ⟨G₀, hG₀, -⟩ := TauCeti.existsUnique_linearMap_comp_eq_of_saturated_dense hr hdense hdvd
  let G : Mᵣ →ₗ[S] Cᵣ := map (.powers r) lM lC G₀
  have hGlM (y : M) : G (lM y) = lC (G₀ y) := map_apply (.powers r) lM lC G₀ y
  have hGi : G ∘ₗ lM ∘ₗ i = lC ∘ₗ g :=
    LinearMap.ext fun a ↦ by simpa [hGlM] using congrArg lC (LinearMap.congr_fun hG₀ a)
  have hGmaps : Set.MapsTo G (Set.range lM) (Set.range lC) :=
    fun _ ⟨y, hy⟩ ↦ ⟨G₀ y, by rw [← hy, hGlM]⟩
  exact ⟨G, ⟨hGi, hGmaps⟩, fun G' ⟨hG'i, hG'maps⟩ ↦
    ext_of_comp_eq_of_saturated_dense lM lC hr hdense hG'maps hGmaps (hG'i.trans hGi.symm)⟩

end IsLocalizedModule
