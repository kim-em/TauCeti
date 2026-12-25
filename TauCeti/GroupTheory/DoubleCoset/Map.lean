/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps between double-coset quotients

Enlarging either subgroup coarsens the double-coset relation. This file packages the resulting
surjections, records their values on representatives, and proves their identity and composition
laws. It also maps double-coset spaces along a group homomorphism
({forward}`DoubleCoset.quotientMap`, with its identity and composition laws, criteria for
injectivity and surjectivity, and the maps above as the case of the identity homomorphism),
transports them along an isomorphism, identifies the quotients by conjugate right subgroups by right
translation, identifies $`H \backslash G / K` with $`G / K` when $`H` lies in the normal core of
$`K` ({forward}`DoubleCoset.quotientEquivOfLENormalCore`), and carries a single double coset along a
multiplicative map: {forward}`DoubleCoset.image_doubleCoset` computes the image,
{forward}`DoubleCoset.map_mem_doubleCoset` transports membership when the left and right factors map
into target sets, {forward}`DoubleCoset.mem_doubleCoset_image_iff` transports membership along an
injective multiplicative map, and {forward}`DoubleCoset.image_doubleCoset_subgroupOf` and
{forward}`DoubleCoset.mem_doubleCoset_subgroupOf_iff` specialize these to double cosets of
restricted subgroups {name}`Subgroup.subgroupOf` of $`H` in $`E` (written H.subgroupOf E) and
{name}`Subgroup.subgroupOf` of $`K` in $`E` (written K.subgroupOf E).
{forward}`Subgroup.mem_doubleCoset_subgroupOf_iff` compares double cosets in a subgroup $`P` with
double cosets in the ambient group.

These are the double-coset analogues of {name}`Subgroup.quotientMapOfLE`, {name}`QuotientGroup.map`
and {name}`QuotientGroup.congr` for ordinary coset spaces.
-/

public section

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- The map $`H \backslash G / K \to H' \backslash G / K` induced by an inclusion $`H \le H'`. -/
def quotientMapOfLELeft {H H' : Subgroup G} (h : H ≤ H') (K : Subgroup G) :
    Quotient (H : Set G) K → Quotient (H' : Set G) K :=
  Quotient.map' id fun _ _ hab ↦ by
    rw [rel_iff] at hab ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := hab
    exact ⟨a, h ha, b, hb, hab⟩

/-- The map induced by $`H \le H'` sends the double coset of {lean}`g` to the double coset of
{lean}`g`. -/
@[simp]
theorem quotientMapOfLELeft_apply_mk {H H' : Subgroup G} (h : H ≤ H')
    (K : Subgroup G) (g : G) :
    quotientMapOfLELeft h K (mk H K g) = mk H' K g :=
  (rfl)

/-- The double-coset quotient map induced by reflexivity is the identity. -/
@[simp]
theorem quotientMapOfLELeft_refl (H K : Subgroup G) :
    quotientMapOfLELeft (le_refl H) K = id :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Double-coset quotient maps compose along inclusions of left subgroups. -/
theorem quotientMapOfLELeft_trans {H H' H'' : Subgroup G} (h : H ≤ H') (h' : H' ≤ H'')
    (K : Subgroup G) :
    quotientMapOfLELeft (h.trans h') K =
      quotientMapOfLELeft h' K ∘ quotientMapOfLELeft h K :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Enlarging the left subgroup gives a surjection on double-coset quotients. -/
theorem quotientMapOfLELeft_surjective {H H' : Subgroup G} (h : H ≤ H') (K : Subgroup G) :
    Function.Surjective (quotientMapOfLELeft h K) :=
  fun q ↦ q.inductionOn fun g ↦ ⟨mk H K g, rfl⟩

/-- The map $`H \backslash G / K \to H \backslash G / K'` induced by an inclusion $`K \le K'`. -/
def quotientMapOfLERight (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K') :
    Quotient (H : Set G) K → Quotient (H : Set G) K' :=
  Quotient.map' id fun _ _ hab ↦ by
    rw [rel_iff] at hab ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := hab
    exact ⟨a, ha, b, h hb, hab⟩

/-- The map induced by $`K \le K'` sends the double coset of {lean}`g` to the double coset of
{lean}`g`. -/
@[simp]
theorem quotientMapOfLERight_apply_mk (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K')
    (g : G) : quotientMapOfLERight H h (mk H K g) = mk H K' g :=
  (rfl)

/-- The right double-coset quotient map induced by reflexivity is the identity. -/
@[simp]
theorem quotientMapOfLERight_refl (H K : Subgroup G) :
    quotientMapOfLERight H (le_refl K) = id :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Double-coset quotient maps compose along inclusions of right subgroups. -/
theorem quotientMapOfLERight_trans {K K' K'' : Subgroup G} (H : Subgroup G)
    (h : K ≤ K') (h' : K' ≤ K'') :
    quotientMapOfLERight H (h.trans h') =
      quotientMapOfLERight H h' ∘ quotientMapOfLERight H h :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- Enlarging the right subgroup gives a surjection on double-coset quotients. -/
theorem quotientMapOfLERight_surjective (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K') :
    Function.Surjective (quotientMapOfLERight H h) :=
  fun q ↦ q.inductionOn fun g ↦ ⟨mk H K g, rfl⟩

/-- Right translation by {lean}`g` identifies quotients by {lean}`K` and by the conjugate
$`g^{-1} K g`.
-/
def quotientConjRight (H K : Subgroup G) (g : G) :
    Quotient (H : Set G) K ≃
      Quotient (H : Set G)
        (↑(K.map ((MulAut.conj g).symm : G →* G)) : Set G) :=
  Quotient.congr (Equiv.mulRight g) fun x y ↦ by
    rw [rel_iff, rel_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ha, (MulAut.conj g).symm b, Subgroup.mem_map_of_mem _ hb, ?_⟩
      simp only [Equiv.coe_mulRight, MulAut.conj_symm_apply]
      group
    · rintro ⟨a, ha, b, hb, hxy⟩
      obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp hb
      refine ⟨a, ha, c, hc, ?_⟩
      simp only [Equiv.coe_mulRight, MonoidHom.coe_ofClass, MulAut.conj_symm_apply] at hxy
      rw [← mul_left_inj g, hxy]
      group

/-- Right translation sends the double coset of {lean}`x` to the double coset of $`x \cdot g`.

Not a {tactic}`simp` lemma: the codomain contains a coerced mapped subgroup, which {tactic}`simp`
rewrites to a set image in the dependent type. -/
theorem quotientConjRight_apply_mk (H K : Subgroup G) (g x : G) :
    quotientConjRight H K g (mk H K x) =
      mk H (K.map (MulAut.conj g).symm) (x * g) :=
  (rfl)

/-- The inverse conjugation equivalence sends the double coset of {lean}`y` to that of
$`y \cdot g^{-1}`.

Not a {tactic}`simp` lemma, for the same dependent-type reason as
{name}`quotientConjRight_apply_mk`. -/
theorem quotientConjRight_symm_apply_mk (H K : Subgroup G) (g y : G) :
    (quotientConjRight H K g).symm
        (mk H (K.map (MulAut.conj g).symm) y) = mk H K (y * g⁻¹) :=
  (rfl)

/-- If {lean}`H` lies in the normal core of {lean}`K`, the double cosets $`H g K` are the left
cosets $`g K`, so $`H \backslash G / K` is $`G / K`. -/
def quotientEquivOfLENormalCore {H K : Subgroup G} (hH : H ≤ K.normalCore) :
    Quotient (H : Set G) K ≃ G ⧸ K :=
  Quotient.congrRight fun a b ↦ by
    rw [rel_iff, QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨c, hc, d, hd, rfl⟩
      simpa [mul_assoc] using K.mul_mem (hH hc a⁻¹) hd
    · exact fun hab ↦ ⟨1, H.one_mem, a⁻¹ * b, hab, by group⟩

/-- The double coset of {lean}`g` corresponds to the left coset $`g K`. -/
@[simp]
theorem quotientEquivOfLENormalCore_apply_mk {H K : Subgroup G} (hH : H ≤ K.normalCore)
    (g : G) : quotientEquivOfLENormalCore hH (mk H K g) = (g : G ⧸ K) :=
  (rfl)

/-- The left coset $`g K` corresponds to the double coset of {lean}`g`. -/
@[simp]
theorem quotientEquivOfLENormalCore_symm_apply_mk {H K : Subgroup G} (hH : H ≤ K.normalCore)
    (g : G) : (quotientEquivOfLENormalCore hH).symm (g : G ⧸ K) = mk H K g :=
  (rfl)

variable {G' : Type*} [Group G']

/-- Transport of a double-coset space along a group isomorphism {lean}`e : G ≃* G'`: the equivalence
$`H \backslash G / K \simeq H' \backslash G' / K'` when {lean}`H'` and {lean}`K'` are the images of
{lean}`H` and {lean}`K` under {lean}`e`. -/
def quotientCongr (H K : Subgroup G) {H' K' : Subgroup G'} (e : G ≃* G')
    (hH : H.map e = H') (hK : K.map e = K') :
    Quotient (H : Set G) K ≃ Quotient (H' : Set G') K' :=
  Quotient.congr e.toEquiv fun a b ↦ by
    subst hH hK
    rw [rel_iff, rel_iff]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨e h, Subgroup.mem_map_of_mem _ hh, e k, Subgroup.mem_map_of_mem _ hk, by simp⟩
    · rintro ⟨h', hh', k', hk', hb⟩
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hh'
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hk'
      exact ⟨h, hh, k, hk, e.injective (by simpa using hb)⟩

/-- The transported double-coset space sends the double coset of {lean}`g` to that of {lean}`e g`.
-/
@[simp]
theorem quotientCongr_apply_mk (H K : Subgroup G) {H' K' : Subgroup G'} (e : G ≃* G')
    (hH : H.map e = H') (hK : K.map e = K') (g : G) :
    quotientCongr H K e hH hK (mk H K g) = mk H' K' (e g) :=
  (rfl)

/-- The inverse of the transported double-coset space sends the double coset of {lean}`g` to that of
{lean}`e.symm g`. -/
@[simp]
theorem quotientCongr_symm_apply_mk (H K : Subgroup G) {H' K' : Subgroup G'} (e : G ≃* G')
    (hH : H.map e = H') (hK : K.map e = K') (g : G') :
    (quotientCongr H K e hH hK).symm (mk H' K' g) = mk H K (e.symm g) :=
  (rfl)

section QuotientMap

variable {H K : Subgroup G} {H' K' : Subgroup G'} {φ : G →* G'}

/-- The map $`H \backslash G / K \to H' \backslash G' / K'` induced by a homomorphism
{lean}`φ : G →* G'` that carries {lean}`H` into {lean}`H'` and {lean}`K` into {lean}`K'`. -/
def quotientMap (φ : G →* G') (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) :
    Quotient (H : Set G) K → Quotient (H' : Set G') K' :=
  Quotient.map' φ fun _ _ hab ↦ by
    rw [rel_iff] at hab ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hab
    exact ⟨φ a, hH ha, φ b, hK hb, by simp⟩

/-- The map induced by {lean}`φ` sends the double coset of {lean}`g` to the double coset of
{lean}`φ g`. -/
@[simp]
theorem quotientMap_apply_mk (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) (g : G) :
    quotientMap φ hH hK (mk H K g) = mk H' K' (φ g) :=
  (rfl)

variable (H K) in
/-- The map induced by the identity homomorphism is the identity. -/
@[simp]
theorem quotientMap_id (hH : H ≤ H.comap (MonoidHom.id G) := (Subgroup.comap_id H).ge)
    (hK : K ≤ K.comap (MonoidHom.id G) := (Subgroup.comap_id K).ge) :
    quotientMap (MonoidHom.id G) hH hK = id :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- The map induced by {lean}`ψ.comp φ` is the map induced by {lean}`φ` followed by the one induced
by {lean}`ψ`. -/
theorem quotientMap_comp {G'' : Type*} [Group G''] {H'' K'' : Subgroup G''} {ψ : G' →* G''}
    (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) (hH' : H' ≤ H''.comap ψ)
    (hK' : K' ≤ K''.comap ψ)
    (hH'' : H ≤ H''.comap (ψ.comp φ) :=
      hH.trans ((Subgroup.comap_mono hH').trans_eq (Subgroup.comap_comap _ _ _)))
    (hK'' : K ≤ K''.comap (ψ.comp φ) :=
      hK.trans ((Subgroup.comap_mono hK').trans_eq (Subgroup.comap_comap _ _ _))) :
    quotientMap (ψ.comp φ) hH'' hK'' = quotientMap ψ hH' hK' ∘ quotientMap φ hH hK :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- The map induced by {lean}`φ` is injective when {lean}`H` is the preimage of {lean}`H'` and
{lean}`K'` is the image of {lean}`K`. -/
theorem quotientMap_injective (hH : H'.comap φ = H) (hK : K.map φ = K') :
    Function.Injective (quotientMap φ hH.ge (Subgroup.map_le_iff_le_comap.1 hK.le)) := fun p q ↦
  p.inductionOn₂ q fun x y h ↦ by
    subst hH hK
    obtain ⟨a, ha, b', hb', hy⟩ := DoubleCoset.eq.1 h
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.1 hb'
    refine DoubleCoset.eq.2 ⟨y * b⁻¹ * x⁻¹, ?_, b, hb, by group⟩
    rw [Subgroup.mem_comap, map_mul, map_mul, hy]
    simpa [mul_assoc] using ha

open scoped Pointwise in
/-- The map induced by {lean}`φ` is surjective exactly when $`G' = H' \varphi(G) K'`. -/
theorem quotientMap_surjective_iff (hH : H ≤ H'.comap φ) (hK : K ≤ K'.comap φ) :
    Function.Surjective (quotientMap φ hH hK) ↔
      (H' : Set G') * (φ.range : Set G') * (K' : Set G') = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun g ↦ ?_, fun h q ↦ q.inductionOn fun g ↦ ?_⟩
  · obtain ⟨p, hp⟩ := h (mk H' K' g)
    induction p using Quotient.inductionOn with | _ x
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.eq.1 hp
    exact Set.mul_mem_mul (Set.mul_mem_mul ha ⟨x, rfl⟩) hb
  · obtain ⟨_, ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩, b, hb, rfl⟩ := Set.eq_univ_iff_forall.1 h g
    exact ⟨mk H K x, DoubleCoset.eq.2 ⟨a, ha, b, hb, rfl⟩⟩

end QuotientMap

/-- The map induced by an inclusion $`H \le H'` of left subgroups is the map induced by the identity
homomorphism. -/
theorem quotientMapOfLELeft_eq_quotientMap {H H' : Subgroup G} (h : H ≤ H') (K : Subgroup G)
    (hH : H ≤ H'.comap (MonoidHom.id G) := h.trans (Subgroup.comap_id H').ge)
    (hK : K ≤ K.comap (MonoidHom.id G) := (Subgroup.comap_id K).ge) :
    quotientMapOfLELeft h K = quotientMap (MonoidHom.id G) hH hK :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

/-- The map induced by an inclusion $`K \le K'` of right subgroups is the map induced by the
identity homomorphism. -/
theorem quotientMapOfLERight_eq_quotientMap (H : Subgroup G) {K K' : Subgroup G} (h : K ≤ K')
    (hH : H ≤ H.comap (MonoidHom.id G) := (Subgroup.comap_id H).ge)
    (hK : K ≤ K'.comap (MonoidHom.id G) := h.trans (Subgroup.comap_id K').ge) :
    quotientMapOfLERight H h = quotientMap (MonoidHom.id G) hH hK :=
  funext fun q ↦ q.inductionOn fun _ ↦ rfl

variable {α β F : Type*} [Mul α] [Mul β] [FunLike F α β] [MulHomClass F α β]

/-- A multiplicative map sends the double coset of {lean}`a` by {lean}`s` and {lean}`t` onto the
double coset of {lean}`f a` by the images of {lean}`s` and {lean}`t`. -/
theorem image_doubleCoset (f : F) (a : α) (s t : Set α) :
    f '' doubleCoset a s t = doubleCoset (f a) (f '' s) (f '' t) := by
  simp only [doubleCoset, Set.image_mul, Set.image_singleton]

/-- A multiplicative map sending {lean}`s` into {lean}`s'` and {lean}`t` into {lean}`t'` maps the
double coset $`s a t` into $`s' f(a) t'`. -/
theorem map_mem_doubleCoset (f : F) {s t : Set α} {s' t' : Set β} {a b : α}
    (hs : ∀ x ∈ s, f x ∈ s') (ht : ∀ y ∈ t, f y ∈ t') (hb : b ∈ doubleCoset a s t) :
    f b ∈ doubleCoset (f a) s' t' := by
  have hmem : f b ∈ doubleCoset (f a) (f '' s) (f '' t) :=
    image_doubleCoset f a s t ▸ Set.mem_image_of_mem f hb
  exact Set.mul_subset_mul (Set.mul_subset_mul (Set.image_subset_iff.mpr hs) le_rfl)
    (Set.image_subset_iff.mpr ht) hmem

/-- An injective multiplicative map transports membership in a double coset. -/
theorem mem_doubleCoset_image_iff {f : F} (hf : Function.Injective f) (a : α) (s t : Set α)
    (x : α) :
    f x ∈ doubleCoset (f a) (f '' s) (f '' t) ↔ x ∈ doubleCoset a s t := by
  rw [← image_doubleCoset, hf.mem_set_image]

/-- Pushing a double coset of restricted subgroups {lean}`H.subgroupOf E` and {lean}`K.subgroupOf E`
forward along {lean}`Subtype.val : E → G` recovers the ambient double coset of $`H \sqcap E` and
$`K \sqcap E`. -/
theorem image_doubleCoset_subgroupOf {E H K : Subgroup G} (x : E) :
    Subtype.val '' doubleCoset x (H.subgroupOf E : Set E) (K.subgroupOf E : Set E) =
      doubleCoset (x : G) ((H ⊓ E : Subgroup G) : Set G) ((K ⊓ E : Subgroup G) : Set G) := by
  have himg (L : Subgroup G) :
      Subtype.val '' (L.subgroupOf E : Set E) = ((L ⊓ E : Subgroup G) : Set G) := by
    rw [← Subgroup.coe_subtype, ← Subgroup.coe_map, Subgroup.subgroupOf_map_subtype]
  simpa only [Subgroup.coe_subtype, himg] using
    image_doubleCoset E.subtype x (H.subgroupOf E : Set E) (K.subgroupOf E : Set E)

/-- Membership in a double coset of restricted subgroups {lean}`H.subgroupOf E` and
{lean}`K.subgroupOf E` is equivalent to ambient membership in the double coset of $`H \sqcap E` and
$`K \sqcap E`. -/
theorem mem_doubleCoset_subgroupOf_iff {E H K : Subgroup G} (a x : E) :
    x ∈ doubleCoset a (H.subgroupOf E : Set E) (K.subgroupOf E : Set E) ↔
      (x : G) ∈ doubleCoset (a : G) ((H ⊓ E : Subgroup G) : Set G)
        ((K ⊓ E : Subgroup G) : Set G) := by
  rw [← E.subtype_injective.mem_set_image, Subgroup.coe_subtype, image_doubleCoset_subgroupOf]

end DoubleCoset

namespace Subgroup

variable {G : Type*} [Group G]

/-- For $`T \le P` and $`x, y \in P`, the double coset $`T x Q` of {lean}`G` contains {lean}`y`
exactly when the double coset $`(T \cap P) x (Q \cap P)` of {lean}`P` does. -/
theorem mem_doubleCoset_subgroupOf_iff {T Q P : Subgroup G} (hTP : T ≤ P) {x y : P} :
    y ∈ DoubleCoset.doubleCoset x (T.subgroupOf P) (Q.subgroupOf P) ↔
      (y : G) ∈ DoubleCoset.doubleCoset (x : G) T Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, ht, k, hk, he⟩ := DoubleCoset.mem_doubleCoset.1 h
    exact DoubleCoset.mem_doubleCoset.2 ⟨t, ht, k, hk, congrArg Subtype.val he⟩
  · obtain ⟨t, ht, k, hk, he⟩ := DoubleCoset.mem_doubleCoset.1 h
    have hkP : k ∈ P := by
      rw [show k = (x : G)⁻¹ * t⁻¹ * y by rw [he]; group]
      exact P.mul_mem (P.mul_mem (P.inv_mem x.property) (P.inv_mem (hTP ht))) y.property
    exact DoubleCoset.mem_doubleCoset.2 ⟨⟨t, hTP ht⟩, by simpa [mem_subgroupOf] using ht,
      ⟨k, hkP⟩, by simpa [mem_subgroupOf] using hk, Subtype.ext he⟩

end Subgroup
