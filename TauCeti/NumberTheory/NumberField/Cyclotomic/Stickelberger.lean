/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Smoothing
public import TauCeti.NumberTheory.NumberField.Cyclotomic.ClassGroupAction
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Smoothing
import scripts.DocRoles

set_option doc.verso true

/-!
# Stickelberger's theorem: the integral Stickelberger ideal annihilates the class group

Let $`K` be the $`m`-th cyclotomic field, $`m \ge 2`, and let
$`\operatorname{ZMod}(m)^\times \simeq_{*} \operatorname{Gal}(K/\mathbb{Q})` act covariantly on its
ideal class group by $`\sigma_a [\mathfrak{a}] = [\sigma_a \mathfrak{a}]`
({name}`TauCeti.cyclotomicClassGroupAction`). An element $`x = \sum_a n_a [a]` of the integral group
ring $`\mathbb{Z}[\operatorname{ZMod}(m)^\times]` acts on an ideal class $`c` by
$`c \mapsto \prod_a (\sigma_a c)^{n_a}`. *Stickelberger's theorem* says that every element of the
integral Stickelberger ideal $`I_m = \mathbb{Z}[G] \theta_m \cap \mathbb{Z}[G]`
({name}`TauCeti.stickelbergerIdeal`) acts trivially on the whole class group, not only on its odd
part, and for every conductor $`m \ge 2`, not only for primes.

The proof combines two earlier results. The positive smoothings $`s_{m,b} = (b - [b]) \theta_m`, for
$`b` prime to $`m`, generate $`I_m` as an ideal ({name}`TauCeti.stickelbergerIdeal_eq_span`), and
each of them annihilates the class group, because the smoothed Gauss sum $`\Psi_b(A)` generates the
ideal $`\prod_\sigma (\sigma^{-1} A)^{\lfloor b\, c(\sigma) / m \rfloor}`
({name}`Ideal.isPrincipal_prod_inv_smul_pow_mul_div`). The elements of
$`\mathbb{Z}[\operatorname{ZMod}(m)^\times]` acting trivially form an ideal, the kernel of the
action of the group ring, so the whole of $`I_m` annihilates.

The statement is also given for the scalar extension
$`R \otimes_{\mathbb{Z}} \operatorname{Additive}(\operatorname{ClassGroup}(\mathcal{O}_K))` with its
Galois action {name}`TauCeti.cyclotomicClassAction` applied to $`R`, $`m` and $`K`, the module in
which the $`p`-adic character components of the class group are cut out: there $`I_m` acts by zero
through {name}`MonoidAlgebra.lift`.

## Main results

* {forward}`TauCeti.lift_cyclotomicClassAction_eq_zero`: every element of $`I_m` acts by zero on
  $`R \otimes_{\mathbb{Z}} \operatorname{Additive}(\operatorname{ClassGroup}(\mathcal{O}_K))`.
* {forward}`TauCeti.stickelbergerIdeal_annihilates`: *Stickelberger's theorem*. For
  $`x = \sum_a n_a [a]` in $`I_m` and every ideal class $`c`, $`\prod_a (\sigma_a c)^{n_a} = 1`.

## References

* R. Sharifi, _Iwasawa theory_ (lecture notes), Theorem 4.5.6.
* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., §6.2, Theorem 6.10.
-/

public section

open NumberField IsCyclotomicExtension.Rat MonoidAlgebra
open scoped TensorProduct Pointwise nonZeroDivisors

namespace TauCeti

variable {R : Type*} [Ring R] {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K]

/-- A positive smoothing $`s_{m,b}`, {lean}`b` prime to {lean}`m`, annihilates the class group: this
is {name}`Ideal.isPrincipal_prod_inv_smul_pow_mul_div`, reindexed from
$`\operatorname{Gal}(K/\mathbb{Q})` to {lean}`(ZMod m)ˣ` and read on ideal classes. -/
private theorem prod_cyclotomicClassGroupAction_zpow_coeff_smoothedStickelberger (hm : 2 ≤ m)
    {b : ℕ} (hb : b.Coprime m) (c : ClassGroup (𝓞 K)) :
    ∏ a : (ZMod m)ˣ,
      cyclotomicClassGroupAction m K a c ^ (smoothedStickelberger m b).coeff a = 1 := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have key (J : (Ideal (𝓞 K))⁰) (hJ : J.val.IsPrincipal) : ClassGroup.mk0 J = 1 :=
    (ClassGroup.mk0_eq_one_iff J.property).2 hJ
  simp only [coeff_smoothedStickelberger, zpow_natCast, cyclotomicClassGroupAction_mk0,
    ← map_pow, ← map_prod]
  refine key _ ?_
  simp only [Submonoid.coe_finsetProd, SubmonoidClass.coe_pow]
  convert Ideal.isPrincipal_prod_inv_smul_pow_mul_div hm hb I.val using 1
  -- Reindex `Gal(K/ℚ)` by `a ↦ σ_{a⁻¹}`: then `σ⁻¹ = σ_a`, and the class of `σ` is `a⁻¹`.
  refine Fintype.prod_equiv ((Equiv.inv _).trans (galEquivZMod m K).symm.toEquiv) _ _ fun a ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulEquiv.apply_symm_apply, map_inv, inv_inv, Ideal.pointwise_smul_def]
  -- The restriction of `σ_a` to `𝓞 K` is the action of `σ_a` on integers.
  have hσ : (RingOfIntegers.mapRingEquiv ((galEquivZMod m K).symm a).toRingEquiv : 𝓞 K →+* 𝓞 K) =
      MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) ((galEquivZMod m K).symm a) :=
    RingHom.ext fun y ↦ RingOfIntegers.ext <| by
      simp [RingOfIntegers.mapRingEquiv_apply, RingOfIntegers.coe_smul', AlgEquiv.smul_def]
  rw [hσ]

variable (R K) in
/-- *The integral Stickelberger ideal acts by zero on the scalar-extended class group.* Let
{lean}`K` be the {lean}`m`-th cyclotomic field, $`m \ge 2`. Every element of the integral
Stickelberger ideal $`I_m` acts by zero on {lean}`R ⊗[ℤ] Additive (ClassGroup (𝓞 K))` through the
cyclotomic class action. -/
theorem lift_cyclotomicClassAction_eq_zero (hm : 2 ≤ m) {x : MonoidAlgebra ℤ (ZMod m)ˣ}
    (hx : x ∈ stickelbergerIdeal m) :
    lift ℤ _ (ZMod m)ˣ (cyclotomicClassAction R m K) x = 0 := by
  -- The elements acting by zero form the kernel of the action, an ideal containing every
  -- generator `s_{m,b}` of `I_m`.
  rw [stickelbergerIdeal_eq_span] at hx
  refine (Ideal.span_le (I := RingHom.ker
    (lift ℤ _ (ZMod m)ˣ (cyclotomicClassAction R m K)).toRingHom)).2 ?_ hx
  rintro _ ⟨b, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine TensorProduct.AlgebraTensorModule.ext fun r c ↦ ?_
  rw [← ofMul_toMul c, lift_cyclotomicClassAction_tmul,
    prod_cyclotomicClassGroupAction_zpow_coeff_smoothedStickelberger hm b.property, ofMul_one,
    TensorProduct.tmul_zero, LinearMap.zero_apply]

/-- *Stickelberger's theorem.* Let {lean}`K` be the {lean}`m`-th cyclotomic field, $`m \ge 2`, with
{lean}`(ZMod m)ˣ` acting on its ideal class group by
$`\sigma_a [\mathfrak{a}] = [\sigma_a \mathfrak{a}]`. Every element $`x = \sum_a n_a [a]` of the
integral Stickelberger ideal $`I_m = \mathbb{Z}[G] \theta_m \cap \mathbb{Z}[G]` annihilates the
whole class group: $`\prod_a (\sigma_a c)^{n_a} = 1` for every ideal class {lean}`c`. -/
theorem stickelbergerIdeal_annihilates (hm : 2 ≤ m) {x : MonoidAlgebra ℤ (ZMod m)ˣ}
    (hx : x ∈ stickelbergerIdeal m) (c : ClassGroup (𝓞 K)) :
    ∏ a : (ZMod m)ˣ, cyclotomicClassGroupAction m K a c ^ x.coeff a = 1 := by
  have h := congrArg (TensorProduct.lid ℤ _)
    (LinearMap.congr_fun (lift_cyclotomicClassAction_eq_zero ℤ K hm hx)
      (1 ⊗ₜ Additive.ofMul c))
  rw [lift_cyclotomicClassAction_tmul, TensorProduct.lid_tmul, one_smul, LinearMap.zero_apply,
    map_zero, ofMul_eq_zero] at h
  exact h

end TauCeti
