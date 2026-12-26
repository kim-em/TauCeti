/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous surjections of abelian profinite groups onto $`\mathbb{Z}_p^X` split

Let $`A` be a commutative profinite group and $`X` a finite type. Every continuous surjective
homomorphism $`f : A \to \mathbb{Z}_p^X` has a continuous homomorphic section
({forward}`ContinuousMonoidHom.exists_continuousMonoidHom_comp_eq_id_pi_padicInt`). Consequently
every quotient $`A / T \simeq_{\mathrm{t}*} \mathbb{Z}_p^X` (a topological group isomorphism)
splits: $`A` is topologically isomorphic to $`T \times \mathbb{Z}_p^X`, by an isomorphism that is
the inclusion on $`T` and the quotient map on the second coordinate
({forward}`ContinuousMulEquiv.exists_continuousMulEquiv_prod_pi_padicInt_of_quotient`, through the
splitting {name}`ContinuousMulEquiv.kerProdOfRightInverse` along the section). Applied to the
torsion subgroup $`T` of $`A`, it chooses a complement $`\Gamma \cong \mathbb{Z}_p^X` of the
torsion. When moreover $`T` is finite and $`O` is a commutative $`\mathbb{Z}_p`-algebra that is
finite and free over $`\mathbb{Z}_p`, this is how the Iwasawa algebra $`O[[A]]` acquires a
presentation $`O[T][\![X_1, \ldots, X_r]\!]` once $`A / T` is known to be $`\mathbb{Z}_p^r`.

The group $`A` need not be pro-$`p`, so the $`p`-adic powers of $`A` are not available. They are
replaced by the powers $`a^z` with exponents $`z` in the profinite integers $`\hat{\mathbb{Z}}`
({name}`TauCeti.zHat.lift`), restricted to the $`p`-adic factor of
$`\hat{\mathbb{Z}} = \prod_{\mathcal{l}} \mathbb{Z}_{\mathcal{l}}`
({name}`TauCeti.zHat.ringEquivPiPadicInt`). If $`f a_x` is the coordinate vector $`e_x`, then
$`f (a_x^z) = z_p \cdot e_x` for the $`p`-adic component $`z_p` of $`z`, so
$`t \mapsto \prod_x a_x^{\iota(t_x)}`, for the inclusion
$`\iota : \mathbb{Z}_p \to \hat{\mathbb{Z}}` of the $`p`-adic factor
({name}`TauCeti.zHat.ofPadicInt`), is the section.

## Main results

* {forward}`ContinuousMonoidHom.exists_continuousMonoidHom_comp_eq_id_pi_padicInt`: a continuous
  surjection from a commutative profinite group onto $`\mathbb{Z}_p^X` has a continuous homomorphic
  section.
* {forward}`ContinuousMulEquiv.exists_continuousMulEquiv_prod_pi_padicInt_of_quotient`: if
  $`A / T \simeq_{\mathrm{t}*} \mathbb{Z}_p^X` (a topological group isomorphism), then
  $`A \simeq_{\mathrm{t}*} T \times \mathbb{Z}_p^X` (a topological group isomorphism), compatibly
  with the inclusion of $`T` and the quotient map.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Sections 2.3 and 7.6.
-/

public section

open Additive Multiplicative

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommGroup A] [TopologicalSpace A]
  [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] {X : Type*} [Finite X]

namespace ContinuousMonoidHom

/-- *Continuous surjections onto $`\mathbb{Z}_p^X` split.* Let {lean}`A` be a commutative compact
totally disconnected group and {lean}`X` a finite type. Every continuous surjective homomorphism
$`f : A \to \mathbb{Z}_p^X` has a continuous homomorphic section. -/
theorem exists_continuousMonoidHom_comp_eq_id_pi_padicInt (f : A →ₜ* Multiplicative (X → ℤ_[p]))
    (hf : Function.Surjective f) :
    ∃ s : Multiplicative (X → ℤ_[p]) →ₜ* A, f.comp s = ContinuousMonoidHom.id _ := by
  classical
  have := Fintype.ofFinite X
  -- Lifts `a x` of the coordinate vectors, and the values of `f` on the powers `a x ^ z`, `z ∈ ℤ̂`.
  choose a ha using fun x : X ↦ hf (ofAdd (Pi.single x 1))
  have hlift (x : X) (z : zHat.{0}) :
      f (zHat.lift (a x) z) = ofAdd (zHat.component p (ofMul z) • Pi.single x 1) := by
    rw [zHat.map_lift, ha, ← toMul_ofMul z, ← zpowHat_def,
      zpowHat_eq_padicPow_component (isProP_multiplicative_pi_padicInt p X),
      IsProP.padicPow_ofAdd_pi, toMul_ofMul]
  -- The section `t ↦ ∏ₓ (a x) ^ ι(tₓ)`, for the inclusion `ι = zHat.ofPadicInt p` of the
  -- `p`-adic factor.
  let s : Multiplicative (X → ℤ_[p]) →ₜ* A :=
    { toFun t := ∏ x, zHat.lift (a x) (toMul (zHat.ofPadicInt p (t.toAdd x)))
      map_one' := by simp
      map_mul' t t' := by
        simp only [toAdd_mul, Pi.add_apply, map_add, toMul_add, map_mul, Finset.prod_mul_distrib]
      continuous_toFun := continuous_finsetProd _ fun x _ ↦ (zHat.lift (a x)).continuous.comp
        (continuous_toMul.comp ((zHat.continuous_ofPadicInt p).comp
          ((continuous_apply x).comp continuous_toAdd))) }
  have hs_apply (t) : s t = ∏ x, zHat.lift (a x) (toMul (zHat.ofPadicInt p (t.toAdd x))) := rfl
  refine ⟨s, continuousMonoidHom_ext_multiplicative_pi_padicInt p X fun x ↦ ?_⟩
  have hs : s (ofAdd (Pi.single x 1)) = zHat.lift (a x) (toMul (zHat.ofPadicInt p 1)) := by
    rw [hs_apply, toAdd_ofAdd,
      Finset.prod_eq_single x (fun y _ hyx ↦ by simp [Pi.single_eq_of_ne hyx]) (by simp),
      Pi.single_eq_same]
  rw [coe_comp, Function.comp_apply, hs, hlift, ofMul_toMul, zHat.component_ofPadicInt, one_smul,
    coe_id, id_eq]

end ContinuousMonoidHom

namespace ContinuousMulEquiv

/-- *A quotient $`A / T \cong \mathbb{Z}_p^X` splits off.* Let {lean}`A` be a commutative compact
totally disconnected group, and {lean}`T` a subgroup with
$`e : A / T \simeq_{\mathrm{t}*} \mathbb{Z}_p^X` for a finite type {lean}`X`. Then {lean}`A` is
topologically isomorphic to $`T \times \mathbb{Z}_p^X`, by an isomorphism that is the inclusion on
{lean}`T` and {lean}`e` composed with the quotient map on the second coordinate. -/
theorem exists_continuousMulEquiv_prod_pi_padicInt_of_quotient {T : Subgroup A}
    (e : A ⧸ T ≃ₜ* Multiplicative (X → ℤ_[p])) :
    ∃ g : A ≃ₜ* T × Multiplicative (X → ℤ_[p]),
      (∀ t : T, g t = (t, 1)) ∧ ∀ a, (g a).2 = e a := by
  let f : A →ₜ* Multiplicative (X → ℤ_[p]) :=
    e.toContinuousMonoidHom.comp ⟨QuotientGroup.mk' T, QuotientGroup.continuous_mk⟩
  have hf (a : A) : f a = e a := rfl
  have hfT (a : A) : f a = 1 ↔ a ∈ T := by
    rw [hf, map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  obtain ⟨s, hs⟩ := f.exists_continuousMonoidHom_comp_eq_id_pi_padicInt
    (e.surjective.comp (QuotientGroup.mk'_surjective T))
  have hfs (t : Multiplicative (X → ℤ_[p])) : f (s t) = t := DFunLike.congr_fun hs t
  refine ⟨kerProdOfRightInverse f s hfs fun a ↦ (hfT a).symm, fun t ↦ ?_, fun a ↦ ?_⟩
  · have ht : f t = 1 := (hfT t).mpr t.property
    ext <;> simp [ht]
  · rw [kerProdOfRightInverse_apply_snd, hf]

end ContinuousMulEquiv
