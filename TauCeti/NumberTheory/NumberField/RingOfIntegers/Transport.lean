/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting ideals of a ring of integers along an isomorphism of fields

An isomorphism of fields $`e \colon K \simeq_{+*} L` restricts to $`\operatorname{mapRingEquiv}(e)`
between the rings of integers, and pulling ideals back along it identifies the ideals of
$`\mathcal{O} L` with those of $`\mathcal{O} K`. This file records that this identification is
functorial and reflects the zero ideal, which is what a construction transported along $`e` needs in
order to be well defined on nonzero ideals. If $`e` carries a subfield $`A` of $`K` onto a subfield
$`B` of $`L`, it also restricts to an isomorphism $`\mathcal{O} A \simeq_{+*} \mathcal{O} B`
compatible with $`\operatorname{mapRingEquiv}(e)`, along which the ideal of $`\mathcal{O} A` under
an ideal of $`\mathcal{O} K` is carried to the ideal of $`\mathcal{O} B` under its image.

## Main results

* {forward}`NumberField.RingOfIntegers.mapAlgHom_apply`,
  {forward}`NumberField.RingOfIntegers.mapAlgHom_injective`: evaluation and injectivity of
  {name (full := NumberField.RingOfIntegers.mapAlgHom)}`mapAlgHom`.
* {forward}`NumberField.RingOfIntegers.mapAlgEquiv_apply`,
  {forward}`NumberField.RingOfIntegers.mapAlgEquiv_refl_apply`,
  {forward}`NumberField.RingOfIntegers.mapAlgEquiv_one_apply`: evaluation and identity behavior of
  {name (full := NumberField.RingOfIntegers.mapAlgEquiv)}`mapAlgEquiv`.
* {forward}`NumberField.RingOfIntegers.mapRingEquiv_refl_apply`,
  {forward}`NumberField.RingOfIntegers.mapRingEquiv_trans_apply`: functoriality on elements.
* {forward}`NumberField.RingOfIntegers.mapRingEquiv_refl`,
  {forward}`NumberField.RingOfIntegers.mapRingEquiv_symm`,
  {forward}`NumberField.RingOfIntegers.mapRingEquiv_trans`: the same functoriality for the bundled
  isomorphisms, including inverses.
* {forward}`NumberField.RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv`: extending
  $`\operatorname{mapRingEquiv}(e)` from the rings of integers back to their fraction fields
  recovers $`e`.
* {forward}`NumberField.RingOfIntegers.subfieldMapRingEquiv`: the isomorphism
  $`\mathcal{O} A \simeq_{+*} \mathcal{O} B` induced by $`e` when it carries a subfield $`A` onto a
  subfield $`B`, with {forward}`NumberField.RingOfIntegers.algebraMap_subfieldMapRingEquiv`
  (compatibility with $`\operatorname{mapRingEquiv}(e)`) and
  {forward}`NumberField.RingOfIntegers.subfieldMapRingEquiv_symm`.
* {forward}`Ideal.under_map_mapRingEquiv`: the ideal of $`\mathcal{O} B` under the image of $`P` is
  the image of the ideal of $`\mathcal{O} A` under $`P`.
* {forward}`Ideal.comap_mapRingEquiv_refl`, {forward}`Ideal.comap_mapRingEquiv_trans`: functoriality
  on ideals.
* {forward}`Ideal.comap_mapRingEquiv_eq_bot_iff`: the pullback is the zero ideal only for the zero
  ideal.
-/

public section

namespace NumberField.RingOfIntegers

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- A field homomorphism commutes with the canonical inclusions of the rings of integers. -/
theorem algebraMap_comp_mapRingHom (f : K →+* L) :
    (algebraMap (𝓞 L) L).comp (mapRingHom f) = f.comp (algebraMap (𝓞 K) K) := by
  ext x
  simp only [RingHom.comp_apply, ← coe_eq_algebraMap, mapRingHom_apply]

/-- Restricting an algebra homomorphism {lean}`f : K →ₐ[k] L` to rings of integers acts as {lean}`f`
on underlying field elements. -/
@[simp]
theorem mapAlgHom_apply {k F : Type*} [Field k] [Algebra k K] [Algebra k L]
    [FunLike F K L] [AlgHomClass F k K L] (f : F) (x : 𝓞 K) :
    (mapAlgHom f x : L) = f (x : K) :=
  (rfl)

/-- Restricting an algebra homomorphism of fields to rings of integers yields an injective map. -/
theorem mapAlgHom_injective {k F : Type*} [Field k] [Algebra k K] [Algebra k L]
    [FunLike F K L] [AlgHomClass F k K L] (f : F) :
    Function.Injective (mapAlgHom f) :=
  fun _ _ h ↦ RingOfIntegers.ext <| (RingHomClass.toRingHom f).injective <| by
    simpa only [RingOfIntegers.ext_iff, mapAlgHom_apply, RingHom.coe_coe] using h

/-- Restricting an algebra equivalence {lean}`e : K ≃ₐ[k] L` to rings of integers acts as {lean}`e`
on underlying field elements. -/
@[simp]
theorem mapAlgEquiv_apply {k F : Type*} [Field k] [Algebra k K] [Algebra k L]
    [EquivLike F K L] [AlgEquivClass F k K L] (e : F) (x : 𝓞 K) :
    (mapAlgEquiv e x : L) = e (x : K) :=
  (rfl)

/-- The identity algebra equivalence of fields restricts to the identity on integers. -/
@[simp]
theorem mapAlgEquiv_refl_apply {k : Type*} [Field k] [Algebra k K] (x : 𝓞 K) :
    mapAlgEquiv (AlgEquiv.refl : K ≃ₐ[k] K) x = x :=
  RingOfIntegers.ext rfl

/-- The identity algebra automorphism {lean}`1 : K ≃ₐ[k] K` restricts to the identity on integers.
-/
@[simp]
theorem mapAlgEquiv_one_apply {k : Type*} [Field k] [Algebra k K] (x : 𝓞 K) :
    mapAlgEquiv (1 : K ≃ₐ[k] K) x = x :=
  RingOfIntegers.ext rfl

/-- As a ring hom, the restriction {lean}`mapRingEquiv e` of a ring isomorphism is the restriction
$`\operatorname{mapRingHom}(e)` of the underlying ring hom. -/
@[simp]
theorem mapRingEquiv_toRingHom (e : K ≃+* L) :
    (mapRingEquiv e : 𝓞 K →+* 𝓞 L) = mapRingHom (e : K →+* L) :=
  RingHom.ext fun _ ↦ RingOfIntegers.ext (by
    simp only [RingHom.coe_coe, mapRingEquiv_apply, mapRingHom_apply])

/-- The identity isomorphism of fields restricts to the identity on integers. -/
@[simp]
theorem mapRingEquiv_refl_apply (x : 𝓞 K) : mapRingEquiv (RingEquiv.refl K) x = x :=
  RingOfIntegers.ext rfl

/-- Restricting to integers is compatible with composing isomorphisms of fields. -/
@[simp]
theorem mapRingEquiv_trans_apply (e : K ≃+* L) (e' : L ≃+* M) (x : 𝓞 K) :
    mapRingEquiv e' (mapRingEquiv e x) = mapRingEquiv (e.trans e') x :=
  RingOfIntegers.ext rfl

/-- The identity isomorphism of fields restricts to the identity isomorphism of the ring of
integers. This is not a simp lemma: {name}`mapRingEquiv_refl_apply` is the simp form, and rewriting
the bundled isomorphism would take {forward}`Ideal.comap_mapRingEquiv_refl` out of simp normal form.
-/
theorem mapRingEquiv_refl : mapRingEquiv (RingEquiv.refl K) = RingEquiv.refl (𝓞 K) :=
  RingEquiv.ext mapRingEquiv_refl_apply

/-- Restricting to integers commutes with inverting an isomorphism of fields. -/
@[simp]
theorem mapRingEquiv_symm (e : K ≃+* L) : (mapRingEquiv e).symm = mapRingEquiv e.symm :=
  RingEquiv.ext fun _ ↦ RingOfIntegers.ext rfl

/-- Restricting to integers is compatible with composing isomorphisms of fields, as bundled
isomorphisms. This is not a simp lemma: {name}`mapRingEquiv_trans_apply` is the simp form, which
rewrites in the opposite direction. -/
theorem mapRingEquiv_trans (e : K ≃+* L) (e' : L ≃+* M) :
    mapRingEquiv (e.trans e') = (mapRingEquiv e).trans (mapRingEquiv e') :=
  RingEquiv.ext fun x ↦ (mapRingEquiv_trans_apply e e' x).symm

/-- Extending {lean}`mapRingEquiv e` from the rings of integers back to their fraction fields
recovers {lean}`e`. -/
@[simp]
theorem ringEquivOfRingEquiv_mapRingEquiv [IsFractionRing (𝓞 K) K] [IsFractionRing (𝓞 L) L]
    (e : K ≃+* L) :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) (mapRingEquiv e) = e := by
  apply RingEquiv.toRingHom_injective
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) ?_
  ext x
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := L) (mapRingEquiv e) x

/-- The isomorphism of rings of integers of subfields {lean}`A` of {lean}`K` and {lean}`B` of
{lean}`L` induced by an isomorphism {lean}`e : K ≃+* L` carrying {lean}`A` onto {lean}`B`. -/
noncomputable def subfieldMapRingEquiv (e : K ≃+* L) {A : Subfield K} {B : Subfield L}
    (h : A.map (e : K →+* L) = B) : 𝓞 A ≃+* 𝓞 B :=
  mapRingEquiv <| e.restrict A B fun x ↦ by
    rw [← h, Subfield.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩

/-- {lean}`subfieldMapRingEquiv e h` acts as {lean}`e` on underlying field elements. -/
@[simp]
theorem subfieldMapRingEquiv_apply (e : K ≃+* L) {A : Subfield K} {B : Subfield L}
    (h : A.map (e : K →+* L) = B) (x : 𝓞 A) :
    ((subfieldMapRingEquiv e h x : B) : L) = e ((x : A) : K) :=
  (rfl)

/-- {lean}`subfieldMapRingEquiv e h` is compatible with {lean}`mapRingEquiv e` along the inclusions
of the rings of integers of the subfields. -/
@[simp]
theorem algebraMap_subfieldMapRingEquiv (e : K ≃+* L) {A : Subfield K} {B : Subfield L}
    (h : A.map (e : K →+* L) = B) (x : 𝓞 A) :
    algebraMap (𝓞 B) (𝓞 L) (subfieldMapRingEquiv e h x) =
      mapRingEquiv e (algebraMap (𝓞 A) (𝓞 K) x) :=
  (rfl)

/-- The inverse of {lean}`subfieldMapRingEquiv e h` is the same construction for {lean}`e.symm`. -/
theorem subfieldMapRingEquiv_symm (e : K ≃+* L) {A : Subfield K} {B : Subfield L}
    (h : A.map (e : K →+* L) = B) (h' : B.map (e.symm : L →+* K) = A) :
    (subfieldMapRingEquiv e h).symm = subfieldMapRingEquiv e.symm h' :=
  RingEquiv.ext fun _ ↦ RingOfIntegers.ext rfl

end NumberField.RingOfIntegers

namespace Ideal

open NumberField

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- Pulling back along the identity isomorphism is the identity on ideals. -/
theorem comap_mapRingEquiv_refl (I : Ideal (𝓞 K)) :
    Ideal.comap (RingOfIntegers.mapRingEquiv (RingEquiv.refl K)) I = I := by
  ext x
  rw [Ideal.mem_comap, RingHom.coe_coe, RingOfIntegers.mapRingEquiv_refl_apply]

/-- Pulling back along {lean}`e` and then {lean}`e'` is pulling back along {lean}`e.trans e'`. -/
theorem comap_mapRingEquiv_trans (I : Ideal (𝓞 M)) (e : K ≃+* L) (e' : L ≃+* M) :
    Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 L)
        (Ideal.comap (RingOfIntegers.mapRingEquiv e' : 𝓞 L →+* 𝓞 M) I) =
      Ideal.comap (RingOfIntegers.mapRingEquiv (e.trans e') : 𝓞 K →+* 𝓞 M) I :=
  (Ideal.comap_comap (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv e' : 𝓞 L →+* 𝓞 M)).trans
    (congrArg (Ideal.comap · I) (RingHom.ext (RingOfIntegers.mapRingEquiv_trans_apply e e')))

/-- The pullback of an ideal along an isomorphism of fields is the zero ideal exactly when the
ideal is.  This is what keeps a transported construction on the nonzero ideals. -/
theorem comap_mapRingEquiv_eq_bot_iff (I : Ideal (𝓞 L)) (e : K ≃+* L) :
    Ideal.comap (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 L) I = ⊥ ↔ I = ⊥ := by
  rw [← Ideal.map_symm]
  exact Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.mapRingEquiv e).symm.injective

/-- If {lean}`e : K ≃+* L` carries a subfield {lean}`A` onto a subfield {lean}`B`, the ideal of
{lean}`𝓞 B` under the image of an ideal {lean}`P` of {lean}`𝓞 K` is the image of the ideal of
{lean}`𝓞 A` under {lean}`P`. -/
theorem under_map_mapRingEquiv (e : K ≃+* L) {A : Subfield K} {B : Subfield L}
    (h : A.map (e : K →+* L) = B) (P : Ideal (𝓞 K)) :
    (P.map (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 L)).under (𝓞 B) =
      (P.under (𝓞 A)).map (RingOfIntegers.subfieldMapRingEquiv e h : 𝓞 A →+* 𝓞 B) := by
  ext y
  obtain ⟨x, rfl⟩ := (RingOfIntegers.subfieldMapRingEquiv e h).surjective y
  rw [Ideal.apply_mem_of_equiv_iff, Ideal.mem_under, Ideal.mem_under,
    RingOfIntegers.algebraMap_subfieldMapRingEquiv, Ideal.apply_mem_of_equiv_iff]

end Ideal
