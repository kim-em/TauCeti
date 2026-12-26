/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import TauCeti.RepresentationTheory.HarishChandra.Basic
public import TauCeti.RepresentationTheory.Induction.InnerConjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Harish-Chandra induction and restriction for conjugate parabolic subgroups

Let $`P` be a subgroup of a group $`G` and $`\pi`, a homomorphism from $`P` to $`L`, a surjective
homomorphism, as in {module}`TauCeti.RepresentationTheory.HarishChandra.Basic`; the motivating case
is a parabolic subgroup $`P = L \ltimes U` of a finite reductive group with its projection onto a
Levi factor. For $`s : G`, the conjugate subgroup $`sPs^{-1}` carries the conjugate projection

the homomorphism from $`sPs^{-1}` to $`L`, $`x \mapsto \pi (s^{-1}xs)`,

whose kernel is $`sUs^{-1}`. This file shows that Harish-Chandra induction and restriction do not
change when $`(P, \pi)` is replaced by this conjugate datum:

* $`R^G_{L\subset sPs^{-1}} \cong R^G_{L\subset P}`, by
  $`[g \otimes m] \mapsto [s^{-1} g \otimes m]` in Mathlib's convention for induced representations;
* $`{}^*R^G_{L\subset sPs^{-1}} \cong {}^*R^G_{L\subset P}`, sending a vector $`v` fixed by
  $`sUs^{-1}` to the vector $`s^{-1} \cdot v` fixed by $`U`.

The second isomorphism is the one determined by the first through uniqueness of right adjoints, so
the two are compatible with the adjunctions $`R^G_{L\subset P} \dashv {}^*R^G_{L\subset P}` for $`P`
and for $`sPs^{-1}`.

Here the Levi quotient $`L` is an abstract group, so conjugation by $`s` is absorbed into the
projection and no transport of representations of $`L` appears. For a Levi factor realized as a
subgroup $`L` of $`G`, the usual form
$`R^G_{L\subset P} \cong R^G_{sLs^{-1}\subset sPs^{-1}} \circ \operatorname{ad}_s` differs from the
first isomorphism by transport of structure along $`sLs^{-1} \simeq_{*} L`; that form is not stated
in this file.

## Main definitions

* {forward}`Rep.harishChandraIndConjIso`: the natural isomorphism
  $`R^G_{L\subset sPs^{-1}} \cong R^G_{L\subset P}`.
* {forward}`Rep.harishChandraResConjIso`: the natural isomorphism
  $`{}^*R^G_{L\subset sPs^{-1}} \cong {}^*R^G_{L\subset P}`.

## Main statements

* {forward}`Rep.harishChandraIndConjIso_hom_app_hom_apply_mk`,
  {forward}`Rep.harishChandraIndConjIso_inv_app_hom_apply_mk`: the induction isomorphism on
  generators.
* {forward}`Rep.coe_harishChandraResConjIso_hom_app_hom_apply`,
  {forward}`Rep.coe_harishChandraResConjIso_inv_app_hom_apply`: the restriction isomorphism on
  invariant vectors.
* {forward}`Rep.harishChandraIndResAdjunction_homEquiv_comp_harishChandraResConjIso_hom_app`: the
  hom-set bijections of the two adjunctions correspond under the two isomorphisms.

## References

* O. Dudas and J. Michel, _Lectures on finite reductive groups and their representations_
  (2015), §9.
* F. Digne and J. Michel, _Representations of Finite Groups of Lie Type_, 2nd ed. (2020), §5.1.
-/

public section

open CategoryTheory TauCeti
open scoped Pointwise

universe w u v v'

namespace Rep

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (P : Subgroup G)
  {L : Type v'} [Group L] (π : P →* L) (hπ : Function.Surjective π) (s : G)

/-- *Harish-Chandra induction for a conjugate parabolic subgroup.* For $`s : G`, Harish-Chandra
induction through $`sPs^{-1}` with the conjugate projection $`x \mapsto \pi (s^{-1}xs)` is naturally
isomorphic to Harish-Chandra induction through {lean}`P` with the projection {lean}`π`. -/
noncomputable def harishChandraIndConjIso :
    harishChandraInd.{w} k (MulAut.conj s • P) (π.comp (conjSubgroupEquiv s P).toMonoidHom) ≅
      harishChandraInd.{w} k P π :=
  Functor.isoWhiskerLeft (resFunctor π) (indConjRepIso s P)

/-- The isomorphism {name}`Rep.harishChandraIndConjIso` sends $`[g \otimes m]` to
$`[s^{-1} g \otimes m]`. -/
@[simp↓]
theorem harishChandraIndConjIso_hom_app_hom_apply_mk (M : Rep.{max w u v} k L) (g : G) (m : M) :
    ((harishChandraIndConjIso.{w} k P π s).hom.app M).hom
        (Representation.IndV.mk (MulAut.conj s • P : Subgroup G).subtype
          (res (π.comp (conjSubgroupEquiv s P).toMonoidHom) M).ρ g m) =
      Representation.IndV.mk P.subtype (res π M).ρ (s⁻¹ * g) m :=
  indConjRepIso_hom_app_hom_apply_mk s (res π M) g m

/-- The inverse of {name}`Rep.harishChandraIndConjIso` sends $`[g \otimes m]` to $`[s g \otimes m]`.
-/
@[simp↓]
theorem harishChandraIndConjIso_inv_app_hom_apply_mk (M : Rep.{max w u v} k L) (g : G) (m : M) :
    ((harishChandraIndConjIso.{w} k P π s).inv.app M).hom
        (Representation.IndV.mk P.subtype (res π M).ρ g m) =
      Representation.IndV.mk (MulAut.conj s • P : Subgroup G).subtype
        (res (π.comp (conjSubgroupEquiv s P).toMonoidHom) M).ρ (s * g) m :=
  indConjRepIso_inv_app_hom_apply_mk s (res π M) g m

/-- *Harish-Chandra restriction for a conjugate parabolic subgroup.* For $`s : G`, Harish-Chandra
restriction through $`sPs^{-1}` with the conjugate projection $`x \mapsto \pi (s^{-1}xs)` is
naturally isomorphic to Harish-Chandra restriction through {lean}`P` with the projection {lean}`π`.
It is the isomorphism of right adjoints determined by {name}`Rep.harishChandraIndConjIso`. -/
noncomputable def harishChandraResConjIso :
    harishChandraRes.{w} k (MulAut.conj s • P) (π.comp (conjSubgroupEquiv s P).toMonoidHom)
        (surjective_comp_conjSubgroupEquiv hπ s) ≅
      harishChandraRes.{w} k P π hπ :=
  ((harishChandraIndResAdjunction.{w} k (MulAut.conj s • P)
      (π.comp (conjSubgroupEquiv s P).toMonoidHom)
      (surjective_comp_conjSubgroupEquiv hπ s)).ofNatIsoLeft
    (harishChandraIndConjIso.{w} k P π s)).rightAdjointUniq
      (harishChandraIndResAdjunction.{w} k P π hπ)

/-- *The adjunctions for {lean}`P` and for $`sPs^{-1}` correspond.* A morphism
$`f : R^G_{L\subset P}(M) \longrightarrow N` corresponds under
{name}`Rep.harishChandraIndResAdjunction` for {lean}`P` to the composite of
{name}`Rep.harishChandraResConjIso` with the morphism corresponding, under the adjunction for
$`sPs^{-1}`, to the composite of {name}`Rep.harishChandraIndConjIso` with {lean}`f`. -/
theorem harishChandraIndResAdjunction_homEquiv_comp_harishChandraResConjIso_hom_app
    {M : Rep.{max w u v} k L} {N : Rep.{max w u v} k G}
    (f : (harishChandraInd.{w} k P π).obj M ⟶ N) :
    (harishChandraIndResAdjunction.{w} k (MulAut.conj s • P)
        (π.comp (conjSubgroupEquiv s P).toMonoidHom)
        (surjective_comp_conjSubgroupEquiv hπ s)).homEquiv M N
          ((harishChandraIndConjIso.{w} k P π s).hom.app M ≫ f) ≫
        (harishChandraResConjIso.{w} k P π hπ s).hom.app N =
      (harishChandraIndResAdjunction.{w} k P π hπ).homEquiv M N f := by
  rw [← Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Category.assoc, (harishChandraResConjIso.{w} k P π hπ s).hom.naturality, ← Category.assoc]
  exact congrArg (· ≫ _) (Adjunction.unit_rightAdjointUniq_hom_app _ _ M)

/-- The isomorphism {name}`Rep.harishChandraResConjIso` sends a vector {lean}`v` fixed by the kernel
of the conjugate projection to $`s^{-1} \cdot v`. -/
@[simp↓]
theorem coe_harishChandraResConjIso_hom_app_hom_apply (N : Rep.{max w u v} k G)
    (v : Representation.invariants ((res (MulAut.conj s • P : Subgroup G).subtype N).ρ.comp
      (π.comp (conjSubgroupEquiv s P).toMonoidHom).ker.subtype)) :
    Subtype.val (((harishChandraResConjIso.{w} k P π hπ s).hom.app N).hom v) = N.ρ s⁻¹ v := by
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    ((harishChandraIndResAdjunction.{w} k (MulAut.conj s • P)
      (π.comp (conjSubgroupEquiv s P).toMonoidHom)
      (surjective_comp_conjSubgroupEquiv hπ s)).ofNatIsoLeft
        (harishChandraIndConjIso.{w} k P π s))
    (harishChandraIndResAdjunction.{w} k P π hπ) N
  rw [Equiv.symm_apply_eq, ← Adjunction.homEquiv_symm_id,
    Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.homEquiv_symm_id] at h
  rw [harishChandraResConjIso, h]
  refine (coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply k P π hπ _ _).trans ?_
  refine (congrArg _ (harishChandraIndConjIso_inv_app_hom_apply_mk k P π s
    ((harishChandraRes.{w} k (MulAut.conj s • P) (π.comp (conjSubgroupEquiv s P).toMonoidHom)
      (surjective_comp_conjSubgroupEquiv hπ s)).obj N) 1 v)).trans ?_
  refine (harishChandraIndResAdjunction_counit_app_hom_apply_mk k _ _ _ N (s * 1) v).trans ?_
  rw [mul_one]

/-- The inverse of {name}`Rep.harishChandraResConjIso` sends a vector {lean}`v` fixed by the kernel
of {lean}`π` to $`s \cdot v`. -/
@[simp↓]
theorem coe_harishChandraResConjIso_inv_app_hom_apply (N : Rep.{max w u v} k G)
    (v : Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype)) :
    Subtype.val (((harishChandraResConjIso.{w} k P π hπ s).inv.app N).hom v) = N.ρ s v := by
  have h := coe_harishChandraResConjIso_hom_app_hom_apply k P π hπ s N
    (((harishChandraResConjIso.{w} k P π hπ s).inv.app N).hom v)
  have hv := congrArg Subtype.val
    (hom_inv_apply _ _ ((harishChandraResConjIso.{w} k P π hπ s).app N) v)
  exact (N.ρ.self_inv_apply s _).symm.trans (congrArg (N.ρ s) (h.symm.trans hv))

end Rep
