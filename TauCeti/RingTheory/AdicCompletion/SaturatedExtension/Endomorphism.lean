/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.SaturatedExtension

import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphism extension algebra from $`r`-saturated dense submodules

Let $`S` be a commutative ring, $`r : S`, an ideal $`I` of $`S`, and $`i : A \to M` an $`S`-linear
map into an $`(r)`-adically complete, $`r`-torsion-free $`S`-module $`M` such that the
$`r`-saturation of $`i(A)` is dense in $`M` modulo $`r`, and
$`(\exists x \in M,\ i(a) = r^n x) \iff a \in I^n \cdot A` (with $`I^n \cdot A` the submodule
$`I^n \cdot \top` of $`A`). Then every $`S`-linear endomorphism $`f` of $`A` preserves
$`r^n`-divisibility along $`i` and extends uniquely to an $`S`-linear endomorphism of $`M` and to a
{forward_lean}`Set.range l`-preserving endomorphism of any $`r`-localization $`l : M \to M_r`,
giving $`S`-algebra homomorphisms {forward}`TauCeti.extendEnd` and
{forward}`IsLocalizedModule.extendEnd`.

## Main definitions and results

* {forward}`TauCeti.exists_apply_eq_smul_of_ideal_smul_iff`: $`S`-linear endomorphisms preserve
  $`s`-divisibility along $`i` whenever $`s`-divisibility is detected by $`J \cdot \top`.
* {forward}`TauCeti.existsUnique_end_comp_eq_of_ideal_pow_iff`, {forward}`TauCeti.extendEnd`,
  {forward}`TauCeti.extendEnd_comp_eq`, {forward}`TauCeti.extendEnd_apply`,
  {forward}`TauCeti.eq_extendEnd_of_comp_eq`, {forward}`TauCeti.extendEnd_injective`: unique
  endomorphism extension algebra on $`M`.
* {forward}`IsLocalizedModule.existsUnique_end_comp_eq_of_ideal_pow_iff`,
  {forward}`IsLocalizedModule.extendEnd`, {forward}`IsLocalizedModule.extendEnd_apply_localized`,
  {forward}`IsLocalizedModule.extendEnd_apply`, {forward}`IsLocalizedModule.extendEnd_comp_eq`,
  {forward}`IsLocalizedModule.extendEnd_mapsTo_range`,
  {forward}`IsLocalizedModule.eq_extendEnd_of_comp_eq`,
  {forward}`IsLocalizedModule.extendEnd_injective`: unique {forward_lean}`Set.range l`-preserving
  extension algebra on $`M_r`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicHodge/Kisin/Bicommutant.lean][Bicommutant] (p\_pow\_dvd\_map\_of\_dvd,
exists\_extendToAmax, exists\_extendToBPlus, extendToBPlus,
eq\_zero\_of\_map\_ainfToBPlus\_eq\_zero).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Bicommutant]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Bicommutant.lean
-/

public section

open Submodule

namespace TauCeti

/-- If {lean}`s`-divisibility along {lean}`i : A →ₗ[S] M` is characterized by membership in
$`J \cdot \top` for an ideal {lean}`J : Ideal S`, then every {lean}`S`-linear endomorphism {lean}`f`
of {lean}`A` preserves {lean}`s`-divisibility. -/
theorem exists_apply_eq_smul_of_ideal_smul_iff {S A M : Type*} [CommSemiring S] [AddCommMonoid A]
    [Module S A] [AddCommMonoid M] [Module S M] {s : S} {J : Ideal S} {i : A →ₗ[S] M}
    (hJ : ∀ a : A, (∃ x : M, i a = s • x) ↔ a ∈ (J • ⊤ : Submodule S A))
    (f : Module.End S A) {a : A} {x : M} (ha : i a = s • x) :
    ∃ z : M, i (f a) = s • z :=
  (hJ (f a)).mpr (Submodule.smul_top_le_comap_smul_top J f ((hJ a).mp ⟨x, ha⟩))

section ExtendEnd

variable {S A M : Type*} [CommRing S] [AddCommGroup A] [Module S A] [AddCommGroup M] [Module S M]
  {r : S} {I : Ideal S} [IsAdicComplete (Ideal.span {r}) M] (hr : IsSMulRegular M r)
  {i : A →ₗ[S] M} (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
  (hpow : ∀ (n : ℕ) (a : A), (∃ x : M, i a = r ^ n • x) ↔ a ∈ (I ^ n • ⊤ : Submodule S A))

include hr hdense hpow in
/-- Every {lean}`S`-linear endomorphism {lean}`f` of {lean}`A` extends uniquely along {lean}`i` to
{lean}`Module.End S M`. -/
theorem existsUnique_end_comp_eq_of_ideal_pow_iff (f : Module.End S A) :
    ∃! G : Module.End S M, G ∘ₗ i = i ∘ₗ f :=
  existsUnique_linearMap_comp_eq_of_saturated_dense hr hdense
    fun n _ _ ha ↦ exists_apply_eq_smul_of_ideal_smul_iff (hpow n) f ha

/-- The unique {lean}`S`-algebra homomorphism {lean}`Module.End S A →ₐ[S] Module.End S M` extending
each {lean}`S`-linear endomorphism of {lean}`A` along {lean}`i`. -/
noncomputable def extendEnd : Module.End S A →ₐ[S] Module.End S M :=
  let ext := fun f ↦ (existsUnique_end_comp_eq_of_ideal_pow_iff hr hdense hpow f).choose
  have hext (f : Module.End S A) (a : A) : ext f (i a) = i (f a) := LinearMap.congr_fun
    (existsUnique_end_comp_eq_of_ideal_pow_iff hr hdense hpow f).choose_spec.left a
  { toFun := ext
    map_one' := ext_of_comp_eq_of_saturated_dense hr hdense (by ext a; simp [hext])
    map_mul' f g := ext_of_comp_eq_of_saturated_dense hr hdense (by
      ext a; simp [mul_apply_eq_comp, hext])
    map_zero' := ext_of_comp_eq_of_saturated_dense hr hdense (by ext a; simp [hext])
    map_add' f g := ext_of_comp_eq_of_saturated_dense hr hdense (by ext a; simp [hext])
    commutes' s := ext_of_comp_eq_of_saturated_dense hr hdense (by
      ext a; simp [hext, Module.algebraMap_end_apply]) }

/-- {name}`TauCeti.extendEnd` satisfies {lean}`extendEnd hr hdense hpow f ∘ₗ i = i ∘ₗ f`. -/
theorem extendEnd_comp_eq (f : Module.End S A) : extendEnd hr hdense hpow f ∘ₗ i = i ∘ₗ f :=
  (existsUnique_end_comp_eq_of_ideal_pow_iff hr hdense hpow f).choose_spec.left

/-- {name}`TauCeti.extendEnd` agrees with {lean}`f` on $`i(A)`. -/
@[simp]
theorem extendEnd_apply (f : Module.End S A) (a : A) :
    extendEnd hr hdense hpow f (i a) = i (f a) :=
  LinearMap.congr_fun (extendEnd_comp_eq hr hdense hpow f) a

/-- Any {lean}`S`-linear endomorphism {lean}`G` of {lean}`M` satisfying {lean}`G ∘ₗ i = i ∘ₗ f`
equals {lean}`TauCeti.extendEnd hr hdense hpow f`. -/
theorem eq_extendEnd_of_comp_eq {f : Module.End S A} {G : Module.End S M}
    (hG : G ∘ₗ i = i ∘ₗ f) : G = extendEnd hr hdense hpow f :=
  ext_of_comp_eq_of_saturated_dense hr hdense (hG.trans (extendEnd_comp_eq hr hdense hpow f).symm)

/-- If {lean}`i` is injective, then {name}`TauCeti.extendEnd` is injective. -/
theorem extendEnd_injective (hi : Function.Injective i) :
    Function.Injective (extendEnd hr hdense hpow) := fun f₁ f₂ h ↦ LinearMap.ext fun a ↦ hi <| by
  rw [← extendEnd_apply hr hdense hpow f₁ a, h, extendEnd_apply hr hdense hpow f₂ a]

end ExtendEnd
end TauCeti

namespace IsLocalizedModule

variable {S A M Mᵣ : Type*} [CommRing S] [AddCommGroup A] [Module S A]
  [AddCommGroup M] [Module S M] [AddCommGroup Mᵣ] [Module S Mᵣ]

section ExtendEnd

variable {r : S} {I : Ideal S} (l : M →ₗ[S] Mᵣ) [IsLocalizedModule (.powers r) l]
  [IsAdicComplete (Ideal.span {r}) M] (hr : IsSMulRegular M r) {i : A →ₗ[S] M}
  (hdense : ∀ y : M, ∃ (d : ℕ) (a : A) (w : M), i a = r ^ d • (y - r • w))
  (hpow : ∀ (n : ℕ) (a : A), (∃ x : M, i a = r ^ n • x) ↔ a ∈ (I ^ n • ⊤ : Submodule S A))

include hr hdense hpow in
/-- Every {lean}`S`-linear endomorphism {lean}`f` of {lean}`A` extends uniquely to a
{lean}`Set.range l`-preserving endomorphism $`G` in {lean}`Module.End S Mᵣ` with
$`G \circ l \circ i = l \circ i \circ f`.
-/
theorem existsUnique_end_comp_eq_of_ideal_pow_iff (f : Module.End S A) :
    ∃! G : Module.End S Mᵣ,
      G ∘ₗ l ∘ₗ i = l ∘ₗ i ∘ₗ f ∧ Set.MapsTo G (Set.range l) (Set.range l) :=
  existsUnique_linearMap_comp_eq_of_saturated_dense l l hr hdense
    fun n _ _ ha ↦ TauCeti.exists_apply_eq_smul_of_ideal_smul_iff (hpow n) f ha

/-- The unique {lean}`S`-algebra homomorphism {lean}`Module.End S A →ₐ[S] Module.End S Mᵣ` extending
each {lean}`S`-linear endomorphism of {lean}`A` to a {lean}`Set.range l`-preserving endomorphism of
{lean}`Mᵣ`. -/
noncomputable def extendEnd : Module.End S A →ₐ[S] Module.End S Mᵣ :=
  (AlgHom.ofLinearMap (map (.powers r) l l) (map_id (.powers r) l)
    (fun f g ↦ map_comp' (.powers r) l l l g f)).comp (TauCeti.extendEnd hr hdense hpow)

/-- On {lean}`Set.range l`, {name}`IsLocalizedModule.extendEnd` agrees with
{name}`TauCeti.extendEnd`. -/
@[simp]
theorem extendEnd_apply_localized (f : Module.End S A) (x : M) :
    extendEnd l hr hdense hpow f (l x) = l (TauCeti.extendEnd hr hdense hpow f x) :=
  map_apply (.powers r) l l (TauCeti.extendEnd hr hdense hpow f) x

/-- {name}`IsLocalizedModule.extendEnd` agrees with {lean}`f` on $`l(i(A))`. -/
theorem extendEnd_apply (f : Module.End S A) (a : A) :
    extendEnd l hr hdense hpow f (l (i a)) = l (i (f a)) := by
  rw [extendEnd_apply_localized, TauCeti.extendEnd_apply]

/-- {name}`IsLocalizedModule.extendEnd` satisfies
{lean}`extendEnd l hr hdense hpow f ∘ₗ l ∘ₗ i = l ∘ₗ i ∘ₗ f`. -/
theorem extendEnd_comp_eq (f : Module.End S A) :
    extendEnd l hr hdense hpow f ∘ₗ l ∘ₗ i = l ∘ₗ i ∘ₗ f :=
  LinearMap.ext fun a ↦ extendEnd_apply l hr hdense hpow f a

/-- {name}`IsLocalizedModule.extendEnd` maps {lean}`Set.range l` into itself. -/
theorem extendEnd_mapsTo_range (f : Module.End S A) :
    Set.MapsTo (extendEnd l hr hdense hpow f) (Set.range l) (Set.range l) :=
  fun _ ⟨x, hx⟩ ↦ ⟨TauCeti.extendEnd hr hdense hpow f x, by rw [← hx, extendEnd_apply_localized]⟩

/-- Any {lean}`Set.range l`-preserving {lean}`S`-linear endomorphism {lean}`G` of {lean}`Mᵣ`
satisfying {lean}`G ∘ₗ l ∘ₗ i = l ∘ₗ i ∘ₗ f` equals
{lean}`IsLocalizedModule.extendEnd l hr hdense hpow f`. -/
theorem eq_extendEnd_of_comp_eq {f : Module.End S A} {G : Module.End S Mᵣ}
    (hG : G ∘ₗ l ∘ₗ i = l ∘ₗ i ∘ₗ f) (hGm : Set.MapsTo G (Set.range l) (Set.range l)) :
    G = extendEnd l hr hdense hpow f :=
  ext_of_comp_eq_of_saturated_dense l l hr hdense hGm (extendEnd_mapsTo_range l hr hdense hpow f)
    (hG.trans (extendEnd_comp_eq l hr hdense hpow f).symm)

/-- If {lean}`i` is injective, then {name}`IsLocalizedModule.extendEnd` is injective. -/
theorem extendEnd_injective (hi : Function.Injective i) :
    Function.Injective (extendEnd l hr hdense hpow) := fun f₁ f₂ h ↦
  LinearMap.ext fun a ↦ hi (injective_of_isSMulRegular_powers l hr <| by
    rw [← extendEnd_apply l hr hdense hpow f₁ a, h, extendEnd_apply l hr hdense hpow f₂ a])

end ExtendEnd
end IsLocalizedModule
