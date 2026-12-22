/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms inducing bijections on Ext with fixed coefficients

Let $`F` be an object of an abelian category.

* {forward}`CategoryTheory.IsExtEquivFor` (applied to $`F` and $`\alpha`): a morphism
  $`\alpha \colon X' \to X` is an _equivalence for F_ if precomposition with $`\alpha` is
  bijective on $`\operatorname{Ext}^n(-, F)` for every $`n`. Such morphisms compose and satisfy two
  out of three, and the first map of a short exact sequence is an equivalence for $`F` exactly
  when $`\operatorname{Ext}^*(-, F)` vanishes on the third term
  ({forward}`CategoryTheory.isExtEquivFor_iff_of_shortExact`).
* {forward}`CategoryTheory.IsExtEquivForBelow` (applied to $`F`, $`n` and $`\alpha`): the
  truncation of this notion below degree $`n`, with the corresponding statements for composites
  and short exact sequences ({forward}`CategoryTheory.isExtEquivForBelow_iff_of_shortExact`).
* The objects on which $`\operatorname{Ext}^*(-, F)` vanishes form a closed class
  ({forward}`CategoryTheory.isClosedClass_forall_subsingleton_ext`, for
  {name}`CategoryTheory.ObjectProperty.IsClosedClass`).
* For a monomorphism $`g` and an exact functor $`\Phi` with
  $`\operatorname{Ext}^*(\Phi(\operatorname{coker} g), F) = 0`, the image $`\Phi(g)` is an
  equivalence for $`F` ({forward}`CategoryTheory.isExtEquivFor_map_of_mono`).

The statements about short exact sequences are read off the contravariant long exact Ext
sequence.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, files
  src/Lib/Cohomology/Etale/Basic.lean (the source's predicate of being a cohomological
  equivalence, with its lemmas for isomorphisms and for composites),
  src/Lib/Cohomology/Etale/BijectiveComparisons.lean (the source's closed classes) and
  src/Lib/General/Algebra/LongExactSequences.lean (the source's characterisation of cohomological
  equivalences by vanishing);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations
  and stated for an arbitrary abelian category.
-/

public section

open CategoryTheory Limits Abelian

universe t

namespace CategoryTheory

/-! # Equivalences for a coefficient object -/

section IsExtEquivFor

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜] (F : 𝒜)

/-- A morphism $`\alpha : X' \longrightarrow X` is an _equivalence for_ {lean}`F` if precomposition
with {lean}`α` is a bijection
$`\operatorname{Ext}^n(X, F) \longrightarrow \operatorname{Ext}^n(X', F)` for every $`n`. -/
def IsExtEquivFor {X X' : 𝒜} (α : X' ⟶ X) : Prop :=
  ∀ n : ℕ, Function.Bijective ((Ext.mk₀ α).precomp F (zero_add n))

variable {F} {X X' X'' : 𝒜}

/-- An equivalence {lean}`α` for {lean}`F` induces a bijection on $`\operatorname{Ext}^n(-, F)` in
every degree {lean}`n`. -/
lemma IsExtEquivFor.bijective {α : X' ⟶ X} (h : IsExtEquivFor F α) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ α).precomp F (zero_add n)) :=
  h n

/-- A morphism {lean}`α` is an {name}`Ext`-equivalence for {lean}`F` if and only if precomposition
with {lean}`Ext.mk₀ α` is bijective in every degree. -/
lemma isExtEquivFor_iff (α : X' ⟶ X) :
    IsExtEquivFor.{t} F α ↔ ∀ n : ℕ, Function.Bijective ((Ext.mk₀ α).precomp F (zero_add n)) :=
  Iff.rfl

/-- A morphism {lean}`α` is an {name}`Ext`-equivalence for {lean}`F` if and only if left
multiplication by {lean}`TotalExt.mk₀ α` is bijective on $`\operatorname{TotalExt}(-, F)`. -/
lemma isExtEquivFor_iff_bijective_totalExt_mk₀_comp (α : X' ⟶ X) :
    IsExtEquivFor.{t} F α ↔
      Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀.{t} α)) := by
  rw [TotalExt.coe_mk₀_comp, Function.Bijective, DirectSum.map_injective,
    DirectSum.map_surjective, ← forall_and, isExtEquivFor_iff]
  rfl

/-- An isomorphism is an equivalence for every coefficient object. -/
lemma isExtEquivFor_of_isIso (α : X' ⟶ X) [IsIso α] : IsExtEquivFor F α := fun n ↦ by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(Ext.mk₀ (inv α)).precomp F (zero_add n), fun x ↦ ?_, fun x ↦ ?_⟩ <;>
  simp only [Ext.precomp, Ext.bilinearComp_apply_apply,
    Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, IsIso.hom_inv_id, Ext.mk₀_id_comp]

/-- Equivalences for {lean}`F` compose. -/
lemma IsExtEquivFor.comp {α' : X'' ⟶ X'} {α : X' ⟶ X} (h' : IsExtEquivFor F α')
    (h : IsExtEquivFor F α) : IsExtEquivFor F (α' ≫ α) := fun n ↦ by
  rw [Ext.precomp_mk₀_comp]
  exact (h' n).comp (h n)

/-- If {lean}`α'` is an equivalence for {lean}`F`, then $`\alpha' \gg \alpha` is one exactly when
{lean}`α` is. -/
lemma IsExtEquivFor.comp_iff_right {α' : X'' ⟶ X'} (h' : IsExtEquivFor F α') (α : X' ⟶ X) :
    IsExtEquivFor F (α' ≫ α) ↔ IsExtEquivFor F α :=
  forall_congr' fun n ↦ by rw [Ext.precomp_mk₀_comp]; exact (h' n).of_comp_iff' _

/-- If {lean}`α` is an equivalence for {lean}`F`, then $`\alpha' \gg \alpha` is one exactly when
{lean}`α'` is. -/
lemma IsExtEquivFor.comp_iff_left (α' : X'' ⟶ X') {α : X' ⟶ X} (h : IsExtEquivFor F α) :
    IsExtEquivFor F (α' ≫ α) ↔ IsExtEquivFor F α' :=
  forall_congr' fun n ↦ by rw [Ext.precomp_mk₀_comp]; exact Function.Bijective.of_comp_iff _ (h n)

variable {S : ShortComplex 𝒜}

/-- If $`\operatorname{Ext}^*(S.X_3, F)` vanishes, the first map of the short exact sequence
{lean}`S` is an equivalence for {lean}`F`, by the long exact sequence in the first variable. -/
private lemma isExtEquivFor_of_shortExact (hS : S.ShortExact)
    (h : ∀ n, Subsingleton (Ext.{t} S.X₃ F n)) : IsExtEquivFor F S.f := fun n ↦ by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS F x hx
    rw [Subsingleton.elim z 0, Ext.comp_zero]
  · exact Ext.contravariant_sequence_exact₁ hS F x (add_comm 1 n) (Subsingleton.elim _ _)

/-- If the first map of the short exact sequence {lean}`S` is an equivalence for {lean}`F`, then
$`\operatorname{Ext}^*(S.X_3, F)` vanishes: precomposition with {lean}`S.g` is then injective, and
its composite with the bijective precomposition with {lean}`S.f` is zero. -/
private lemma subsingleton_ext_of_isExtEquivFor (hS : S.ShortExact) (h : IsExtEquivFor F S.f)
    (n : ℕ) : Subsingleton (Ext.{t} S.X₃ F n) := by
  have hinj := hS.precomp_mk₀_g_injective F (n := n) fun m _ ↦ (h m).2
  refine ⟨fun x x' ↦ hinj ((h n).1 ?_)⟩
  simp [Ext.mk₀_comp_mk₀_assoc, S.zero]

/-- The first map of a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` is an equivalence
for {lean}`F` exactly when $`\operatorname{Ext}^n(X_3, F)` vanishes for every $`n`. -/
lemma isExtEquivFor_iff_of_shortExact (hS : S.ShortExact) :
    IsExtEquivFor F S.f ↔ ∀ n, Subsingleton (Ext.{t} S.X₃ F n) :=
  ⟨subsingleton_ext_of_isExtEquivFor hS, isExtEquivFor_of_shortExact hS⟩

/-- If $`\operatorname{Ext}^*(S.X_1, F)` vanishes, the second map of the short exact sequence
{lean}`S` is an equivalence for {lean}`F`, by the long exact sequence in the first variable. -/
lemma isExtEquivFor_g_of_shortExact (hS : S.ShortExact)
    (h : ∀ n, Subsingleton (Ext.{t} S.X₁ F n)) : IsExtEquivFor F S.g := fun n ↦
  ⟨hS.precomp_mk₀_g_injective F fun m _ _ ↦ ⟨0, @Subsingleton.elim _ (h m) _ _⟩,
    fun x ↦ Ext.contravariant_sequence_exact₂ hS F x (@Subsingleton.elim _ (h n) _ _)⟩

/-- If $`\operatorname{Ext}\cdot(\operatorname{kernel}(\alpha), F)` and
$`\operatorname{Ext}\cdot(\operatorname{cokernel}(\alpha), F)` both vanish, then {lean}`α` is an
{name}`Ext`-equivalence for {lean}`F`. -/
lemma isExtEquivFor_of_subsingleton_ext_kernel_cokernel {X Y : 𝒜} (α : X ⟶ Y)
    (hK : ∀ n, Subsingleton (Ext.{t} (kernel α) F n))
    (hC : ∀ n, Subsingleton (Ext.{t} (cokernel α) F n)) :
    IsExtEquivFor F α := by
  have hK' (n : ℕ) : Subsingleton (Ext.{t} (kernel (factorThruImage α)) F n) := by
    have := hK n
    exact ((isExtEquivFor_of_isIso (kernelFactorThruImage α).inv).bijective n).injective
      |>.subsingleton
  have h₁ : IsExtEquivFor F (factorThruImage α) :=
    isExtEquivFor_g_of_shortExact (TauCeti.kernelSequence_shortExact (factorThruImage α)) hK'
  have h₂ : IsExtEquivFor F (Limits.image.ι α) :=
    (isExtEquivFor_iff_of_shortExact (ShortComplex.shortExact_image_ι_cokernel_π α)).mpr hC
  rw [← Limits.image.fac α]
  exact h₁.comp h₂

/-- The objects $`X` with $`\operatorname{Ext}^n(X, F) = 0` for every $`n` form a closed class. -/
instance isClosedClass_forall_subsingleton_ext :
    ObjectProperty.IsClosedClass fun X : 𝒜 ↦ ∀ n, Subsingleton (Ext.{t} X F n) where
  prop_of_isZero hX n := TauCeti.subsingleton_ext_of_isZero_left hX F n
  prop_X₂_iff_prop_X₃ {S} hS h₁ := by
    have hb := isExtEquivFor_g_of_shortExact hS h₁
    exact forall_congr' fun n ↦ ⟨fun _ ↦ (hb n).1.subsingleton,
      fun _ ↦ (Equiv.ofBijective _ (hb n)).symm.subsingleton⟩

end IsExtEquivFor

/-! # Equivalences below a degree -/

section IsExtEquivForBelow

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜] (F : 𝒜)

/-- A morphism $`\alpha : X' \longrightarrow X` is an _equivalence for_ {lean}`F` _below degree_
{lean}`n` if precomposition with {lean}`α` is injective on $`\operatorname{Ext}^k(-, F)` for
$`k < n` and surjective for $`k + 1 < n`. For $`n > 0` this asks for bijectivity in every degree
below $`n - 1` and for injectivity in degree $`n - 1`, where surjectivity is not required; for
$`n = 0` the condition is vacuous ({forward}`CategoryTheory.isExtEquivForBelow_zero`). For the first
map {lean}`α` of a short exact sequence
$`0 \longrightarrow X' \longrightarrow X \longrightarrow X'' \longrightarrow 0`, this is exactly
what the long exact sequence gives when $`\operatorname{Ext}^k(X'', F)` vanishes for $`k < n`
({forward}`CategoryTheory.isExtEquivForBelow_iff_of_shortExact`). -/
def IsExtEquivForBelow (n : ℕ) {X X' : 𝒜} (α : X' ⟶ X) : Prop :=
  (∀ k < n, Function.Injective ((Ext.mk₀ α).precomp F (zero_add k))) ∧
    ∀ k, k + 1 < n → Function.Surjective ((Ext.mk₀ α).precomp F (zero_add k))

variable {F} {n : ℕ} {X X' X'' : 𝒜}

/-- Unfolding {name}`CategoryTheory.IsExtEquivForBelow`. -/
lemma isExtEquivForBelow_iff (α : X' ⟶ X) :
    IsExtEquivForBelow.{t} F n α ↔
      (∀ k < n, Function.Injective ((Ext.mk₀ α).precomp F (zero_add k))) ∧
        ∀ k, k + 1 < n → Function.Surjective ((Ext.mk₀ α).precomp F (zero_add k)) :=
  Iff.rfl

/-- Every morphism is an equivalence for {lean}`F` below degree $`0`. -/
@[simp]
lemma isExtEquivForBelow_zero (α : X' ⟶ X) : IsExtEquivForBelow.{t} F 0 α :=
  ⟨fun k hk ↦ absurd hk k.not_lt_zero, fun k hk ↦ absurd hk (by lia)⟩

/-- An equivalence for {lean}`F` below degree {lean}`n` is one below every smaller degree. -/
lemma IsExtEquivForBelow.of_le {m : ℕ} {α : X' ⟶ X} (h : IsExtEquivForBelow F n α) (hm : m ≤ n) :
    IsExtEquivForBelow F m α :=
  ⟨fun k hk ↦ h.1 k (by lia), fun k hk ↦ h.2 k (by lia)⟩

/-- An equivalence for {lean}`F` is an equivalence for {lean}`F` below every degree. -/
lemma IsExtEquivFor.isExtEquivForBelow {α : X' ⟶ X} (h : IsExtEquivFor F α) :
    IsExtEquivForBelow F n α :=
  ⟨fun k _ ↦ (h.bijective k).1, fun k _ ↦ (h.bijective k).2⟩

/-- A morphism is an equivalence for {lean}`F` exactly when it is one below every degree. -/
lemma isExtEquivFor_iff_forall_isExtEquivForBelow (α : X' ⟶ X) :
    IsExtEquivFor.{t} F α ↔ ∀ n, IsExtEquivForBelow F n α :=
  ⟨fun h _ ↦ h.isExtEquivForBelow,
    fun h k ↦ ⟨(h (k + 2)).1 k (by lia), (h (k + 2)).2 k (by lia)⟩⟩

/-- An isomorphism is an equivalence below every degree for every coefficient object. -/
lemma isExtEquivForBelow_of_isIso (α : X' ⟶ X) [IsIso α] : IsExtEquivForBelow F n α :=
  (isExtEquivFor_of_isIso α).isExtEquivForBelow

/-- Equivalences for {lean}`F` below degree {lean}`n` compose. -/
lemma IsExtEquivForBelow.comp {α' : X'' ⟶ X'} {α : X' ⟶ X} (h' : IsExtEquivForBelow F n α')
    (h : IsExtEquivForBelow F n α) : IsExtEquivForBelow F n (α' ≫ α) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> rw [Ext.precomp_mk₀_comp]
  exacts [(h'.1 k hk).comp (h.1 k hk), (h'.2 k hk).comp (h.2 k hk)]

/-- If {lean}`α'` is an equivalence for {lean}`F` below degree {lean}`n`, then $`\alpha' \gg \alpha`
is one exactly when {lean}`α` is. -/
lemma IsExtEquivForBelow.comp_iff_right {α' : X'' ⟶ X'} (h' : IsExtEquivForBelow F n α')
    (α : X' ⟶ X) : IsExtEquivForBelow F n (α' ≫ α) ↔ IsExtEquivForBelow F n α := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, fun k hk x ↦ ?_⟩, h'.comp⟩
  · have hinj := h.1 k hk
    rw [Ext.precomp_mk₀_comp] at hinj
    exact hinj.of_comp
  · -- correct a preimage of the pull-back of `x` along the composite by the injectivity of `α'`
    obtain ⟨z, hz⟩ := h.2 k hk ((Ext.mk₀ α').precomp F (zero_add k) x)
    refine ⟨z, h'.1 k (by lia) ?_⟩
    rw [← hz, Ext.precomp_mk₀_comp, Function.comp_apply]

/-- The first map of a short exact sequence
$`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` is an equivalence
for {lean}`F` below degree {lean}`n` exactly when $`\operatorname{Ext}^k(X_3, F)` vanishes for
$`k < n`. -/
lemma isExtEquivForBelow_iff_of_shortExact {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    IsExtEquivForBelow F n S.f ↔ ∀ k < n, Subsingleton (Ext.{t} S.X₃ F k) := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun k hk x ↦ ?_⟩⟩
  · -- pull-back along `S.g` is injective, and its composite with pull-back along `S.f` is zero
    have hinj := hS.precomp_mk₀_g_injective F (n := k) fun m hm ↦ h.2 m (by lia)
    refine ⟨fun x x' ↦ hinj (h.1 k hk ?_)⟩
    simp [Ext.mk₀_comp_mk₀_assoc, S.zero]
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS F x hx
    rw [@Subsingleton.elim _ (h k hk) z 0, Ext.comp_zero]
  · exact Ext.contravariant_sequence_exact₁ hS F x (add_comm 1 k)
      (@Subsingleton.elim _ (h (k + 1) hk) _ _)

end IsExtEquivForBelow

/-- For any monomorphism {lean}`g` and exact functor {lean}`Φ` with
$`\operatorname{Ext}\cdot(\Phi(\operatorname{cokernel}(g)), G) = 0` (in every degree, including
$`\operatorname{Hom}`), {lean}`Φ.map g` is an {name}`Ext`-equivalence for {lean}`G`. -/
theorem isExtEquivFor_map_of_mono {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [Category* ℬ]
    [Abelian ℬ] [HasExt.{t} ℬ] {M N : 𝒜} (g : M ⟶ N) [Mono g] (Φ : 𝒜 ⥤ ℬ) [Φ.PreservesZeroMorphisms]
    [Limits.PreservesFiniteLimits Φ] [Limits.PreservesFiniteColimits Φ] {G : ℬ}
    (hg : ∀ n : ℕ, Subsingleton (Ext.{t} (Φ.obj (Limits.cokernel g)) G n)) :
    IsExtEquivFor.{t} G (Φ.map g) :=
  (isExtEquivFor_iff_of_shortExact
    ((ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel g)).map_of_exact Φ)).mpr hg

end CategoryTheory
