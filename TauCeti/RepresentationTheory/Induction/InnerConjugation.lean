/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.Conjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction along conjugate homomorphisms

Induction along a group homomorphism depends on the homomorphism only up to conjugation in the
target group, and on the source group only up to a surjection that the homomorphism and the
representation factor through. Precisely, let $`\varphi : G \to H` and $`\psi : G' \to H` be group
homomorphisms, $`e : G' \to G` a surjective homomorphism and $`s` an element of $`H` with
$`\psi(x) = s \cdot \varphi(e(x)) \cdot s^{-1}` for all $`x`. Then for every representation $`\rho`
of $`G`, inducing $`\rho \circ e` along $`\psi` and inducing $`\rho` along $`\varphi` give
equivalent representations of $`H`, by

$`[h \otimes a] \mapsto [s^{-1} \cdot h \otimes a]`,

in Mathlib's convention that $`h' : H` acts on the induced representation by
$`[h \otimes a] \mapsto [h \cdot h'^{-1} \otimes a]`.

The case of a subgroup $`K` of $`H` and its conjugate $`sKs^{-1}`, with $`e` the isomorphism
{name}`TauCeti.conjSubgroupEquiv` $`sKs^{-1} \simeq K` of $`s` and $`K`, is the classical
statement that the conjugate representation $`{}^s A` of $`sKs^{-1}` and the representation $`A`
of $`K` induce the same representation of $`H`. Mackey's formula and Clifford theory use it to pass
between the representatives of a double coset, and it makes parabolic induction independent of the
choice of a parabolic subgroup within its conjugacy class.

## Main definitions

* {forward}`Representation.indEquivOfConj`: the equivalence of representations
  $`\operatorname{Ind}_{\psi} (\rho \circ e) \simeq \operatorname{Ind}_{\varphi} \rho` for
  $`\psi(x) = s \cdot \varphi(e(x)) \cdot s^{-1}` and $`e` surjective.
* {forward}`Rep.indFunctorIsoOfConj`: the same statement as a natural isomorphism of functors
  $`\operatorname{Rep}(k, G) \to \operatorname{Rep}(k, H)`.
* {forward}`TauCeti.indConjRepIso`: for a subgroup $`K` of $`H` and $`s : H`, the natural
  isomorphism $`\operatorname{Ind}_{sKs^{-1}}^H {}^s A \cong \operatorname{Ind}_K^H A`.

## Implementation notes

As in {module}`TauCeti.RepresentationTheory.Induction.Basic`, the generator lemmas
{forward}`Representation.indEquivOfConj_mk` and {forward}`Representation.indEquivOfConj_symm_mk` are
stated with the reducible abbreviation {name}`Representation.IndV.mk`, which {tactic}`simp` unfolds,
so they are not {tactic}`simp` lemmas and are applied by {tactic}`rw`. Their {name}`Rep` forms are
tagged {attr}`@[simp↓]`, like {name}`Rep.indMap_hom_mk` there.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, §7.3.
* C. W. Curtis and I. Reiner, _Methods of Representation Theory, Vol. I_, §10.
-/

public section

open CategoryTheory
open scoped Pointwise

universe t u v v' w

namespace Representation

variable {k G G' H A : Type*} [CommRing k] [Group G] [Group G'] [Group H]
  [AddCommGroup A] [Module k A] {φ : G →* H} {ψ : G' →* H} {e : G' →* G}
  (he : Function.Surjective e) (s : H) (hs : ∀ x, ψ x = s * φ (e x) * s⁻¹)
  (ρ : Representation k G A)

include hs in
/-- If {lean}`ψ x = s * φ (e x) * s⁻¹`, the generator map $`a \mapsto [s^{-1} \otimes a]` into
$`\operatorname{Ind}_{\varphi} \rho` carries the action of {lean}`x` on $`a` through $`\rho \circ e`
to the induced action of {lean}`ψ x`. -/
private theorem indV_mk_inv_comp_apply_of_conj (x : G') :
    IndV.mk φ ρ s⁻¹ ∘ₗ ρ.comp e x = ind φ ρ (ψ x) ∘ₗ IndV.mk φ ρ s⁻¹ :=
  LinearMap.ext fun a ↦ by
    have h := indV_mk_apply_eq_ind φ ρ (e x) s⁻¹ a
    rw [inv_inv, ← hs] at h
    exact h

include he hs in
/-- If $`\psi(x) = s \cdot \varphi(e(x)) \cdot s^{-1}` and {lean}`e` is surjective, the generator
map $`a \mapsto [s \otimes a]` into $`\operatorname{Ind}_{\psi} (\rho \circ e)` carries the action
of {lean}`g` on $`a` to the induced action of {lean}`φ g`. -/
private theorem indV_mk_comp_apply_of_conj (g : G) :
    IndV.mk ψ (ρ.comp e) s ∘ₗ ρ g = ind ψ (ρ.comp e) (φ g) ∘ₗ IndV.mk ψ (ρ.comp e) s :=
  LinearMap.ext fun a ↦ by
    obtain ⟨x, rfl⟩ := he g
    have hx : s⁻¹ * ψ x * s = φ (e x) := by
      rw [hs]
      group
    have h := indV_mk_apply_eq_ind ψ (ρ.comp e) x s a
    rw [hx, MonoidHom.comp_apply] at h
    exact h

/-- *Induction along conjugate homomorphisms.* Let {lean}`φ : G →* H` and {lean}`ψ : G' →* H` be
group homomorphisms with $`\psi(x) = s \cdot \varphi(e(x)) \cdot s^{-1}` for a surjective
homomorphism {lean}`e : G' →* G` and an element $`s : H`. Then the representation induced from
$`\rho \circ e` along {lean}`ψ` is equivalent to the representation induced from {lean}`ρ` along
{lean}`φ`, by $`[h \otimes a] \mapsto [s^{-1} \cdot h \otimes a]`. -/
noncomputable def indEquivOfConj : (ind ψ (ρ.comp e)).Equiv (ind φ ρ) :=
  .mk (LinearEquiv.ofLinearMap
      (IndV.lift ψ (τ := ind φ ρ) (IndV.mk φ ρ s⁻¹) (indV_mk_inv_comp_apply_of_conj s hs ρ))
      (IndV.lift φ (τ := ind ψ (ρ.comp e)) (IndV.mk ψ (ρ.comp e) s)
        (indV_mk_comp_apply_of_conj he s hs ρ))
      (IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, IndV.lift_mk, ind_mk, inv_inv,
          IndV.lift_mk, ind_mk, inv_inv, inv_mul_cancel_left, LinearMap.id_comp])
      (IndV.hom_ext ψ _ fun h ↦ LinearMap.ext fun a ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, IndV.lift_mk, ind_mk, inv_inv,
          IndV.lift_mk, ind_mk, inv_inv, mul_inv_cancel_left, LinearMap.id_comp]))
    (IndV.lift_comp_ind ψ (IndV.mk φ ρ s⁻¹) (indV_mk_inv_comp_apply_of_conj s hs ρ))

/-- The equivalence {name}`Representation.indEquivOfConj` sends $`[h \otimes a]` to
$`[s^{-1} \cdot h \otimes a]`. -/
theorem indEquivOfConj_mk (h : H) (a : A) :
    indEquivOfConj he s hs ρ (IndV.mk ψ (ρ.comp e) h a) = IndV.mk φ ρ (s⁻¹ * h) a :=
  (IndV.lift_mk ψ (IndV.mk φ ρ s⁻¹) (indV_mk_inv_comp_apply_of_conj s hs ρ) h a).trans
    (by rw [ind_mk, inv_inv])

/-- The inverse of {name}`Representation.indEquivOfConj` sends $`[h \otimes a]` to
$`[s \cdot h \otimes a]`. -/
theorem indEquivOfConj_symm_mk (h : H) (a : A) :
    (indEquivOfConj he s hs ρ).symm (IndV.mk φ ρ h a) = IndV.mk ψ (ρ.comp e) (s * h) a :=
  (IndV.lift_mk φ (IndV.mk ψ (ρ.comp e) s) (indV_mk_comp_apply_of_conj he s hs ρ) h a).trans
    (by rw [ind_mk, inv_inv])

end Representation

namespace Rep

variable {k : Type u} [CommRing k] {G : Type v} {G' : Type v'} {H : Type w} [Group G] [Group G']
  [Group H] {φ : G →* H} {ψ : G' →* H} {e : G' →* G} (he : Function.Surjective e) (s : H)
  (hs : ∀ x, ψ x = s * φ (e x) * s⁻¹)

/-- *Induction along conjugate homomorphisms, functorially.* For group homomorphisms
{lean}`φ : G →* H` and {lean}`ψ : G' →* H` with $`\psi(x) = s \cdot \varphi(e(x)) \cdot s^{-1}` for
a surjective homomorphism {lean}`e : G' →* G`, restricting along {lean}`e` and then inducing along
{lean}`ψ` is naturally isomorphic to inducing along {lean}`φ`. -/
noncomputable def indFunctorIsoOfConj : resFunctor e ⋙ indFunctor k ψ ≅ indFunctor.{t} k φ :=
  NatIso.ofComponents (fun A ↦ mkIso (A.ρ.indEquivOfConj he s hs)) fun {A B} f ↦ by
    refine hom_ext (Representation.IntertwiningMap.ext
      (Representation.IndV.hom_ext ψ _ fun h ↦ LinearMap.ext fun a ↦ ?_))
    -- Both composites send `⟦h ⊗ₜ a⟧` to `⟦s⁻¹ * h ⊗ₜ f a⟧`.
    trans Representation.IndV.mk φ B.ρ (s⁻¹ * h) (f.hom a)
    · exact (congrArg _ (indMap_hom_mk ψ ((resFunctor e).map f) h a)).trans
        (Representation.indEquivOfConj_mk he s hs B.ρ h (f.hom a))
    · exact ((congrArg _ (Representation.indEquivOfConj_mk he s hs A.ρ h a)).trans
        (indMap_hom_mk φ f (s⁻¹ * h) a)).symm

/-- The isomorphism {name}`Rep.indFunctorIsoOfConj` sends $`[h \otimes a]` to
$`[s^{-1} \cdot h \otimes a]`. -/
@[simp↓]
theorem indFunctorIsoOfConj_hom_app_hom_apply_mk (A : Rep.{t} k G) (h : H) (a : A) :
    ((indFunctorIsoOfConj he s hs).hom.app A).hom
        (Representation.IndV.mk ψ (A.ρ.comp e) h a) =
      Representation.IndV.mk φ A.ρ (s⁻¹ * h) a :=
  Representation.indEquivOfConj_mk he s hs A.ρ h a

/-- The inverse of {name}`Rep.indFunctorIsoOfConj` sends $`[h \otimes a]` to
$`[s \cdot h \otimes a]`. -/
@[simp↓]
theorem indFunctorIsoOfConj_inv_app_hom_apply_mk (A : Rep.{t} k G) (h : H) (a : A) :
    ((indFunctorIsoOfConj he s hs).inv.app A).hom (Representation.IndV.mk φ A.ρ h a) =
      Representation.IndV.mk ψ (A.ρ.comp e) (s * h) a :=
  Representation.indEquivOfConj_symm_mk he s hs A.ρ h a

end Rep

namespace TauCeti

variable {k : Type u} [CommRing k] {H : Type w} [Group H]

/-- *Induction from a conjugate subgroup.* For a subgroup {lean}`K` of {lean}`H` and $`s : H`,
inducing the conjugate representation $`{}^s A` from $`sKs^{-1}` to {lean}`H` is naturally
isomorphic to inducing $`A` from {lean}`K` to {lean}`H`, by
$`[h \otimes a] \mapsto [s^{-1} \cdot h \otimes a]`. -/
noncomputable def indConjRepIso (s : H) (K : Subgroup H) :
    conjRepFunctor s K ⋙ Rep.indFunctor k (MulAut.conj s • K : Subgroup H).subtype ≅
      Rep.indFunctor.{t} k K.subtype :=
  Rep.indFunctorIsoOfConj (conjSubgroupEquiv s K).surjective s fun x ↦ by
    rw [MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply, Subgroup.subtype_apply,
      coe_conjSubgroupEquiv_apply]
    group

/-- The isomorphism {name}`TauCeti.indConjRepIso` sends $`[h \otimes a]` to
$`[s^{-1} \cdot h \otimes a]`. -/
@[simp↓]
theorem indConjRepIso_hom_app_hom_apply_mk (s : H) {K : Subgroup H} (A : Rep.{t} k K) (h : H)
    (a : A) :
    ((indConjRepIso s K).hom.app A).hom
        (Representation.IndV.mk (MulAut.conj s • K : Subgroup H).subtype (conjRep s A).ρ h a) =
      Representation.IndV.mk K.subtype A.ρ (s⁻¹ * h) a :=
  Rep.indFunctorIsoOfConj_hom_app_hom_apply_mk _ s _ A h a

/-- The inverse of {name}`TauCeti.indConjRepIso` sends $`[h \otimes a]` to $`[s \cdot h \otimes a]`.
-/
@[simp↓]
theorem indConjRepIso_inv_app_hom_apply_mk (s : H) {K : Subgroup H} (A : Rep.{t} k K) (h : H)
    (a : A) :
    ((indConjRepIso s K).inv.app A).hom (Representation.IndV.mk K.subtype A.ρ h a) =
      Representation.IndV.mk (MulAut.conj s • K : Subgroup H).subtype (conjRep s A).ρ (s * h) a :=
  Rep.indFunctorIsoOfConj_inv_app_hom_apply_mk _ s _ A h a

end TauCeti
