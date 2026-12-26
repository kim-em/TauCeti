/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.InverseLimit
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Commutative
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal pro-$`p` quotient of the profinite integers is $`\mathbb{Z}_p`

The maximal pro-$`p` quotient of the profinite integers $`\hat{\mathbb{Z}}` is the additive group of
the $`p`-adic integers, a topological group isomorphism
$`\operatorname{maximalProPQuotient}(p, \hat{\mathbb{Z}}) \simeq_{\mathrm{t}*} \operatorname{Multiplicative}(\mathbb{Z}_p)`,
by an isomorphism carrying the class of the generator {name (full := TauCeti.zHat.gen)}`zHat.gen` to
$`1`. Since a Sylow pro-$`p` subgroup of a commutative profinite group maps isomorphically onto the
maximal pro-$`p` quotient, every $`p`-Sylow subgroup of $`\hat{\mathbb{Z}}` is topologically
isomorphic to $`\mathbb{Z}_p`.

Equivalently, the quotient is the inverse limit of the finite cyclic groups
{forward_lean}`Multiplicative (ZMod (p ^ n))`. The comparison is the composite with the
inverse-limit presentation of $`\mathbb{Z}_p`, and sends the class of
{name (full := TauCeti.zHat.gen)}`zHat.gen` to the compatible family of ones.

These are the rank-one instances of the pro-$`p` theory: a continuous homomorphism from
$`\hat{\mathbb{Z}}` to a pro-$`p` group factors through $`\mathbb{Z}_p`, and the $`p`-part of
$`\hat{\mathbb{Z}}` may be read off from either the quotient or a Sylow subgroup.

## Main definitions

* {forward}`TauCeti.zHat.maximalProPQuotientEquivPadicInt`: the maximal pro-$`p` quotient of
  $`\hat{\mathbb{Z}}` is the additive group of $`\mathbb{Z}_p`.
* {forward}`TauCeti.zHat.maximalProPQuotientEquivZModPowLimit`: the same quotient is the inverse
  limit of the groups {forward_lean}`Multiplicative (ZMod (p ^ n))`.
* {forward}`TauCeti.IsProPSylow.continuousMulEquivPadicInt`: every $`p`-Sylow subgroup of
  $`\hat{\mathbb{Z}}` is the additive group of $`\mathbb{Z}_p`.

## Main results

* {forward}`TauCeti.zHat.maximalProPQuotientEquivPadicInt_mk_gen`,
  {forward}`TauCeti.zHat.maximalProPQuotientEquivPadicInt_symm_apply`: the isomorphism sends the
  class of the generator to $`1`, and its inverse is the $`p`-adic power of that class.
* {forward}`TauCeti.zHat.profiniteOrder_eq_top`: the supernatural order of $`\hat{\mathbb{Z}}` is
  $`\prod_{\mathcal{l}} \mathcal{l}^{\infty}`, since $`\hat{\mathbb{Z}}` maps onto every
  $`\mathbb{Z}_{\mathcal{l}}`.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Sections 2.3 and 4.3.
-/

public section

namespace TauCeti

namespace zHat

section MaximalProPQuotient

variable (p : ℕ) [Fact p.Prime]

/-- *The maximal pro-{lean}`p` quotient of $`\hat{\mathbb{Z}}` is $`\mathbb{Z}_p`.* The isomorphism
{lean}`maximalProPQuotient p zHat ≃ₜ* Multiplicative ℤ_[p]` is induced by the inclusion
$`\mathbb{Z} \to \mathbb{Z}_p` and carries the class of the generator to $`1`; its inverse is the
{lean}`p`-adic power of that class. Both groups represent the same functor on pro-{lean}`p` groups,
a continuous homomorphism out of either being an element of the target, which is what forces the two
to agree. -/
noncomputable def maximalProPQuotientEquivPadicInt :
    maximalProPQuotient p zHat ≃ₜ* Multiplicative ℤ_[p] :=
  have hZ : IsProP p (maximalProPQuotient p zHat) := isProP_maximalProPQuotient
  have hP : IsProP p (Multiplicative ℤ_[p]) := isProP_multiplicative_padicInt p
  let φ : maximalProPQuotient p zHat →* Multiplicative ℤ_[p] :=
    maximalProPQuotient.lift hP (lift (Multiplicative.ofAdd 1)).toMonoidHom
      (lift (Multiplicative.ofAdd 1)).continuous
  have hφ : Continuous φ := maximalProPQuotient.continuous_lift _ _ _
  let ψ : Multiplicative ℤ_[p] → maximalProPQuotient p zHat := fun l ↦
    hZ.padicPow (maximalProPQuotient.mk p zHat gen) l.toAdd
  have hψ : Continuous ψ :=
    hZ.continuous_padicPow.comp (continuous_toAdd.prodMk continuous_const)
  { toFun := φ
    invFun := ψ
    map_mul' := map_mul φ
    left_inv := by
      -- `ψ ∘ φ` is continuous and agrees with the identity on the dense image of `ℤ`.
      have hdense :
          DenseRange fun z : Multiplicative ℤ ↦ maximalProPQuotient.mk p zHat (ofInt z) :=
        (maximalProPQuotient.mk_surjective p zHat).denseRange.comp denseRange_ofInt
          (maximalProPQuotient.continuous_mk p zHat)
      refine congrFun (hdense.equalizer (hψ.comp hφ) continuous_id
        (funext (Multiplicative.ofAdd.surjective.forall.mpr fun n ↦ ?_)))
      simp [φ, ψ, map_zpow, toAdd_zpow, hZ.padicPow_intCast]
    right_inv l := by
      -- `φ` preserves `p`-adic powers, and the `p`-adic power of `1 ∈ ℤ_[p]` is the identity.
      simp only [ψ]
      rw [hZ.map_padicPow hP φ hφ]
      simp [φ]
    continuous_toFun := hφ
    continuous_invFun := hψ }

/-- The isomorphism from the maximal pro-{lean}`p` quotient of $`\hat{\mathbb{Z}}` to
$`\mathbb{Z}_p` is the factorisation of the lift of $`1 \in \mathbb{Z}_p` through the quotient map.
-/
@[simp]
theorem maximalProPQuotientEquivPadicInt_mk (x : zHat) :
    maximalProPQuotientEquivPadicInt p (x : maximalProPQuotient p zHat) =
      lift (Multiplicative.ofAdd (1 : ℤ_[p])) x :=
  maximalProPQuotient.lift_mk _ _ _ x

/-- The isomorphism from the maximal pro-{lean}`p` quotient of $`\hat{\mathbb{Z}}` to
$`\mathbb{Z}_p` sends the class of the generator to $`1`. -/
theorem maximalProPQuotientEquivPadicInt_mk_gen :
    maximalProPQuotientEquivPadicInt p (gen : maximalProPQuotient p zHat) =
      Multiplicative.ofAdd 1 := by
  simp

/-- The inverse isomorphism from $`\mathbb{Z}_p` to the maximal pro-{lean}`p` quotient of
$`\hat{\mathbb{Z}}` is the {lean}`p`-adic power of the class of the generator. -/
@[simp]
theorem maximalProPQuotientEquivPadicInt_symm_apply (l : Multiplicative ℤ_[p]) :
    (maximalProPQuotientEquivPadicInt p).symm l =
      (isProP_maximalProPQuotient (p := p) (G := zHat)).padicPow
        (gen : maximalProPQuotient p zHat) l.toAdd :=
  -- The inverse is the `p`-adic power by definition; isolate that reduction in this opaque
  -- theorem so that the definition stays unexposed.
  (rfl)

/-- *The maximal pro-{lean}`p` quotient of $`\hat{\mathbb{Z}}` is the inverse limit of
$`\mathbb{Z}/p^n\mathbb{Z}`.* This is the canonical comparison obtained by taking all residues of
the {lean}`p`-adic integer associated to an element of the maximal pro-{lean}`p` quotient. -/
noncomputable def maximalProPQuotientEquivZModPowLimit :
    maximalProPQuotient p zHat ≃ₜ* Multiplicative (PadicInt.inverseLimit p) :=
  (maximalProPQuotientEquivPadicInt p).trans
    (PadicInt.inverseLimitContinuousMulEquiv p)

/-- The inverse-limit comparison takes a class from $`\hat{\mathbb{Z}}` to the compatible family of
residues of its image in $`\mathbb{Z}_p`. -/
@[simp]
theorem maximalProPQuotientEquivZModPowLimit_mk (x : zHat) :
    maximalProPQuotientEquivZModPowLimit p
        (x : maximalProPQuotient p zHat) =
      Multiplicative.ofAdd
        (PadicInt.toInverseLimit p (lift (Multiplicative.ofAdd (1 : ℤ_[p])) x).toAdd) := by
  rw [maximalProPQuotientEquivZModPowLimit, ContinuousMulEquiv.trans_apply,
    maximalProPQuotientEquivPadicInt_mk]
  rw [← ofAdd_toAdd (lift (Multiplicative.ofAdd (1 : ℤ_[p])) x),
    PadicInt.inverseLimitContinuousMulEquiv_apply]
  simp only [toAdd_ofAdd]

/-- The inverse-limit comparison sends the class of the generator of $`\hat{\mathbb{Z}}` to the
compatible family of residues of $`1`. -/
theorem maximalProPQuotientEquivZModPowLimit_mk_gen :
    maximalProPQuotientEquivZModPowLimit p
        (gen : maximalProPQuotient p zHat) =
      Multiplicative.ofAdd (PadicInt.toInverseLimit p 1) := by
  rw [maximalProPQuotientEquivZModPowLimit, ContinuousMulEquiv.trans_apply,
    maximalProPQuotientEquivPadicInt_mk_gen,
    PadicInt.inverseLimitContinuousMulEquiv_apply]

/-- The {lean}`n`th coordinate of the inverse-limit comparison is reduction modulo $`p^n` after
the canonical map from $`\hat{\mathbb{Z}}` to $`\mathbb{Z}_p`. -/
theorem maximalProPQuotientEquivZModPowLimit_mk_proj (x : zHat) (n : ℕ) :
    PadicInt.inverseLimit.proj p n
        (maximalProPQuotientEquivZModPowLimit p
          (x : maximalProPQuotient p zHat)).toAdd =
      PadicInt.toZModPow n (lift (Multiplicative.ofAdd (1 : ℤ_[p])) x).toAdd := by
  rw [maximalProPQuotientEquivZModPowLimit_mk, toAdd_ofAdd,
    PadicInt.inverseLimit.proj_apply, PadicInt.toInverseLimit_apply]

/-- Each coordinate of the image of the generator of $`\hat{\mathbb{Z}}` in the inverse limit is
$`1`. -/
theorem maximalProPQuotientEquivZModPowLimit_mk_gen_proj (n : ℕ) :
    PadicInt.inverseLimit.proj p n
        (maximalProPQuotientEquivZModPowLimit p
          (gen : maximalProPQuotient p zHat)).toAdd = 1 := by
  rw [maximalProPQuotientEquivZModPowLimit_mk_gen, toAdd_ofAdd,
    PadicInt.inverseLimit.proj_apply, PadicInt.toInverseLimit_apply, map_one]

end MaximalProPQuotient

/-- *The supernatural order of $`\hat{\mathbb{Z}}` is $`\prod_{\mathcal{l}} \mathcal{l}^{\infty}`*,
the greatest supernatural number. For every prime $`\mathcal{l}`, $`\hat{\mathbb{Z}}` maps
continuously onto its maximal pro-$`\mathcal{l}` quotient $`\mathbb{Z}_{\mathcal{l}}`, whose order
is $`\mathcal{l}^{\infty}`. -/
@[simp]
theorem profiniteOrder_eq_top : profiniteOrder zHat = ⊤ := by
  ext ℓ
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  let e := maximalProPQuotientEquivPadicInt (ℓ : ℕ)
  have h := Supernatural.le_iff.mp
    (profiniteOrder_le_of_surjective (e.toMonoidHom.comp (maximalProPQuotient.mk ℓ zHat))
      (e.continuous.comp (maximalProPQuotient.continuous_mk ℓ zHat))
      (e.surjective.comp (maximalProPQuotient.mk_surjective ℓ zHat))) ℓ
  rw [profiniteOrder_multiplicative_padicInt] at h
  rw [Supernatural.top_apply, ← top_le_iff]
  exact (Supernatural.primePower_apply_self ℓ ⊤).symm.trans_le h

end zHat

/-- *Every {lean}`p`-Sylow subgroup of $`\hat{\mathbb{Z}}` is $`\mathbb{Z}_p`*: the quotient map to
the maximal pro-{lean}`p` quotient restricts to a topological group isomorphism from the Sylow
subgroup, and that quotient is the additive group of $`\mathbb{Z}_p`. -/
noncomputable def IsProPSylow.continuousMulEquivPadicInt {p : ℕ} [Fact p.Prime]
    {P : Subgroup zHat} (hP : IsProPSylow p P) : P ≃ₜ* Multiplicative ℤ_[p] :=
  hP.continuousMulEquivMaximalProPQuotient.trans (zHat.maximalProPQuotientEquivPadicInt p)

/-- The isomorphism from a {lean}`p`-Sylow subgroup of $`\hat{\mathbb{Z}}` to $`\mathbb{Z}_p` is the
composite of the quotient map to the maximal pro-{lean}`p` quotient with its identification with
$`\mathbb{Z}_p`. -/
@[simp]
theorem IsProPSylow.continuousMulEquivPadicInt_apply {p : ℕ} [Fact p.Prime]
    {P : Subgroup zHat} (hP : IsProPSylow p P) (x : P) :
    hP.continuousMulEquivPadicInt x =
      zHat.maximalProPQuotientEquivPadicInt p (maximalProPQuotient.mk p zHat x) := by
  rw [continuousMulEquivPadicInt, ContinuousMulEquiv.trans_apply,
    continuousMulEquivMaximalProPQuotient_apply]

end TauCeti
