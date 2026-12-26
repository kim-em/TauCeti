/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RepresentationTheory.Induction.CharTwist
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
public import TauCeti.RepresentationTheory.Tensor.External
import scripts.DocRoles

set_option doc.verso true

/-!
# Induced Specht modules and their transpose comparison

For partitions $`\mu \vdash a` and $`\nu \vdash b`, the representation
{forward_lean (ns := TauCeti)}`inducedSpecht (R := ℚ) μ ν` of $`S_{a+b}` is induced along the block
embedding {name}`Equiv.Perm.finSumPermHom` $`S_a \times S_b \to S_{a+b}` from the external tensor
product $`S^{\mu} \boxtimes S^{\nu}` of $`S_a \times S_b`. For $`\xi \vdash a + b`, the space of
intertwining maps $`S^{\xi} \to \operatorname{inducedSpecht}(\mu, \nu)` over $`\mathbb{Q}` is the
multiplicity space $`C_{\mu,\nu}^{\xi}` of the Littlewood--Richardson rule. This file proves that,
over $`\mathbb{Q}`, transposing all three shapes preserves it:

$`C_{\mu,\nu}^{\xi} \simeq C_{\mu^t,\nu^t}^{\xi^t}`.

The route is the sign twist. Restricted along the block embedding, the sign of $`S_{a+b}` is the
product of the signs of the two blocks ({name}`TauCeti.signLinearCharacter_comp_finSumPermHom`), so
the twist of $`S^{\mu} \boxtimes S^{\nu}` by the restricted sign is
$`(S^{\mu} \otimes \operatorname{sgn}) \boxtimes (S^{\nu} \otimes \operatorname{sgn}) \cong S^{\mu^t} \boxtimes S^{\nu^t}`.
Inducing, and moving the sign out of the induced representation by the projection formula
({name}`TauCeti.indCharTwistEquiv`, that is
$`\operatorname{Ind}(W \otimes \operatorname{Res} \operatorname{sgn}) \cong \operatorname{Ind}(W) \otimes \operatorname{sgn}`),
gives
$`\operatorname{inducedSpecht}(\mu^t, \nu^t) \cong \operatorname{inducedSpecht}(\mu, \nu) \otimes \operatorname{sgn}`
({forward}`TauCeti.inducedSpechtConjugateEquiv`). Twisting both sides of an intertwining map by the
sign does not change it, and $`S^{\xi} \otimes \operatorname{sgn} \cong S^{\xi^t}`
({name}`TauCeti.spechtModuleCharTwistSignEquiv`) identifies the source. Like
$`S^{\mu} \otimes \operatorname{sgn} \cong S^{\mu^t}`, these comparisons are stated over
$`\mathbb{Q}`.

Twists are taken with {name}`Representation.charTwist` rather than by tensoring with the line of the
sign: the carrier stays the same, so twisting both sides of an intertwining map literally keeps the
map ({name}`Representation.IntertwiningMap.charTwistLinearEquiv`), with no unitor to cancel.

## Main definitions

* {forward}`TauCeti.inducedSpecht`:
  $`\operatorname{Ind}_{S_a \times S_b}^{S_{a+b}} (S^{\mu} \boxtimes S^{\nu})`.
* {forward}`TauCeti.inducedSpechtConjugateEquiv`:
  $`\operatorname{inducedSpecht}(\mu^t, \nu^t) \simeq \operatorname{inducedSpecht}(\mu, \nu) \otimes \operatorname{sgn}`
  over $`\mathbb{Q}`.
* {forward}`TauCeti.inducedSpechtTranspose`: *the transpose comparison of the induced multiplicity
  spaces*,
  $`\operatorname{Hom}(S^{\xi}, \operatorname{inducedSpecht}(\mu, \nu)) \simeq \operatorname{Hom}(S^{\xi^t}, \operatorname{inducedSpecht}(\mu^t, \nu^t))`.

## Main statements

* {forward}`TauCeti.inducedSpechtConjugateEquiv_mk`,
  {forward}`TauCeti.inducedSpechtConjugateEquiv_symm_mk`: the sign-transpose equivalence of induced
  Specht representations on generators.
* {forward}`TauCeti.inducedSpechtTranspose_apply`,
  {forward}`TauCeti.inducedSpechtTranspose_symm_apply`: the comparison and its inverse are
  conjugation by the two sign-transpose equivalences.
* {forward}`TauCeti.finrank_intertwiningMap_inducedSpecht_conjugate`: the two multiplicities agree.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Theorem 16.4
  and §8.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 4.
-/

public section

open CategoryTheory MonoidalCategory Representation

namespace TauCeti

variable {a b : ℕ}

/-- *The induced Specht representation*
$`\operatorname{Ind}_{S_a \times S_b}^{S_{a+b}} (S^{\mu} \boxtimes S^{\nu})`: the external tensor
product of the Specht modules of $`\mu \vdash a` and $`\nu \vdash b`, induced along the block
embedding {lean}`Equiv.Perm.finSumPermHom a b`. Over $`\mathbb{Q}`, its intertwining maps from
$`S^{\xi}`, for $`\xi \vdash a + b`, form the Littlewood--Richardson multiplicity space of $`\xi` in
the induction product of {lean}`μ` and {lean}`ν`. -/
noncomputable abbrev inducedSpecht {R : Type*} [CommRing R] (μ : a.Partition) (ν : b.Partition) :
    Representation R (Equiv.Perm (Fin (a + b)))
      (IndV (Equiv.Perm.finSumPermHom a b)
        (externalTensor (spechtModule (R := R) μ).ρ (spechtModule (R := R) ν).ρ)) :=
  ind (Equiv.Perm.finSumPermHom a b)
    (externalTensor (spechtModule (R := R) μ).ρ (spechtModule (R := R) ν).ρ)

section Transpose

/-- *Transposing both shapes twists the induced Specht representation by the sign*, over
$`\mathbb{Q}`:
$`\operatorname{Ind}(S^{\mu^t} \boxtimes S^{\nu^t}) \cong \operatorname{Ind}(S^{\mu} \boxtimes S^{\nu}) \otimes \operatorname{sgn}_{a+b}`.
The factors are the sign twists of $`S^{\mu}` and $`S^{\nu}`, the external product of the two signs
is the restricted sign ({name}`TauCeti.signLinearCharacter_comp_finSumPermHom`), and the projection
formula moves the sign out of the induced representation ({name}`TauCeti.indCharTwistEquiv`). -/
noncomputable def inducedSpechtConjugateEquiv (μ : a.Partition) (ν : b.Partition) :
    (inducedSpecht (R := ℚ) μ.conjugate ν.conjugate).Equiv
      (charTwist (signLinearCharacter ℚ (Fin (a + b))) (inducedSpecht (R := ℚ) μ ν)) :=
  ((((spechtModuleCharTwistSignEquiv μ).symm.externalTensor
      (spechtModuleCharTwistSignEquiv ν).symm).trans
    (.mk (LinearEquiv.refl ℚ _) fun g => by
      rw [externalTensor_charTwist, ← signLinearCharacter_comp_finSumPermHom,
        LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id])).ind _).trans
    (indCharTwistEquiv _ _ _)

/-- {name}`TauCeti.inducedSpechtConjugateEquiv` on generators:
$`[h \otimes (v \otimes w)] \mapsto \operatorname{sgn}(h^{-1}) [h \otimes (e_{\mu}^{-1}(v) \otimes e_{\nu}^{-1}(w))]`,
where $`e_{\mu}` and $`e_{\nu}` are the sign twist equivalences
{name}`TauCeti.spechtModuleCharTwistSignEquiv`. -/
theorem inducedSpechtConjugateEquiv_mk (μ : a.Partition) (ν : b.Partition)
    (h : Equiv.Perm (Fin (a + b))) (v : spechtModule (R := ℚ) μ.conjugate)
    (w : spechtModule (R := ℚ) ν.conjugate) :
    inducedSpechtConjugateEquiv μ ν (IndV.mk _ _ h (v ⊗ₜ[ℚ] w)) =
      ((signLinearCharacter ℚ (Fin (a + b)) h⁻¹ : ℚˣ) : ℚ) •
        IndV.mk _ _ h ((spechtModuleCharTwistSignEquiv μ).symm v ⊗ₜ[ℚ]
          (spechtModuleCharTwistSignEquiv ν).symm w) := by
  rw [inducedSpechtConjugateEquiv, Representation.Equiv.trans_apply, Representation.Equiv.ind_mk,
    Representation.Equiv.trans_apply, Representation.Equiv.externalTensor_tmul]
  exact indCharTwistEquiv_mk _ _ _ h _

/-- The inverse of {name}`TauCeti.inducedSpechtConjugateEquiv` on generators:
$`[h \otimes (v \otimes w)] \mapsto \operatorname{sgn}(h) [h \otimes (e_{\mu}(v) \otimes e_{\nu}(w))]`.
-/
theorem inducedSpechtConjugateEquiv_symm_mk (μ : a.Partition) (ν : b.Partition)
    (h : Equiv.Perm (Fin (a + b))) (v : spechtModule (R := ℚ) μ)
    (w : spechtModule (R := ℚ) ν) :
    (inducedSpechtConjugateEquiv μ ν).symm (IndV.mk _ _ h (v ⊗ₜ[ℚ] w)) =
      ((signLinearCharacter ℚ (Fin (a + b)) h : ℚˣ) : ℚ) •
        IndV.mk _ _ h (spechtModuleCharTwistSignEquiv μ v ⊗ₜ[ℚ]
          spechtModuleCharTwistSignEquiv ν w) := by
  rw [← (inducedSpechtConjugateEquiv μ ν).symm_apply_apply
      (((signLinearCharacter ℚ (Fin (a + b)) h : ℚˣ) : ℚ) • IndV.mk _ _ h
        (spechtModuleCharTwistSignEquiv μ v ⊗ₜ[ℚ] spechtModuleCharTwistSignEquiv ν w)),
    map_smul, inducedSpechtConjugateEquiv_mk, Representation.Equiv.symm_apply_apply,
    Representation.Equiv.symm_apply_apply, smul_smul, map_inv, Units.mul_inv, one_smul]

/-- *The transpose comparison of induced multiplicity spaces* over $`\mathbb{Q}`: for
$`\mu \vdash a`, $`\nu \vdash b` and $`\xi \vdash a + b`, the intertwining maps
$`S^{\xi} \to \operatorname{Ind}(S^{\mu} \boxtimes S^{\nu})` are identified with the intertwining
maps $`S^{\xi^t} \to \operatorname{Ind}(S^{\mu^t} \boxtimes S^{\nu^t})`. An intertwining map is
twisted by the sign on both sides, which keeps the map, and is then conjugated by
$`S^{\xi} \otimes \operatorname{sgn} \cong S^{\xi^t}` at the source and by
{name}`TauCeti.inducedSpechtConjugateEquiv` at the target. -/
noncomputable def inducedSpechtTranspose (μ : a.Partition) (ν : b.Partition)
    (ξ : (a + b).Partition) :
    IntertwiningMap (spechtModule (R := ℚ) ξ).ρ (inducedSpecht (R := ℚ) μ ν) ≃ₗ[ℚ]
      IntertwiningMap (spechtModule (R := ℚ) ξ.conjugate).ρ
        (inducedSpecht (R := ℚ) μ.conjugate ν.conjugate) :=
  (IntertwiningMap.charTwistLinearEquiv (signLinearCharacter ℚ (Fin (a + b)))).trans
    ((spechtModuleCharTwistSignEquiv ξ).intertwiningMapCongr (inducedSpechtConjugateEquiv μ ν).symm)

/-- {name}`TauCeti.inducedSpechtTranspose` conjugates an intertwining map by the two sign-transpose
equivalences. Not a {tactic}`simp` lemma: {tactic}`simp` unfolds the Specht modules in its left-hand
side. -/
theorem inducedSpechtTranspose_apply (μ : a.Partition) (ν : b.Partition) (ξ : (a + b).Partition)
    (f : IntertwiningMap (spechtModule (R := ℚ) ξ).ρ (inducedSpecht (R := ℚ) μ ν))
    (v : spechtModule (R := ℚ) ξ.conjugate) :
    inducedSpechtTranspose μ ν ξ f v =
      (inducedSpechtConjugateEquiv μ ν).symm (f ((spechtModuleCharTwistSignEquiv ξ).symm v)) := by
  rw [inducedSpechtTranspose, LinearEquiv.trans_apply, Equiv.intertwiningMapCongr_apply,
    IntertwiningMap.coe_charTwistLinearEquiv]

/-- The inverse of {name}`TauCeti.inducedSpechtTranspose` conjugates back by the two sign-transpose
equivalences. Not a {tactic}`simp` lemma, for the same reason. -/
theorem inducedSpechtTranspose_symm_apply (μ : a.Partition) (ν : b.Partition)
    (ξ : (a + b).Partition)
    (f : IntertwiningMap (spechtModule (R := ℚ) ξ.conjugate).ρ
      (inducedSpecht (R := ℚ) μ.conjugate ν.conjugate))
    (v : spechtModule (R := ℚ) ξ) :
    (inducedSpechtTranspose μ ν ξ).symm f v =
      inducedSpechtConjugateEquiv μ ν (f (spechtModuleCharTwistSignEquiv ξ v)) := by
  rw [inducedSpechtTranspose, LinearEquiv.symm_trans_apply,
    IntertwiningMap.coe_charTwistLinearEquiv_symm, Equiv.intertwiningMapCongr_symm_apply]
  -- `e.symm.symm` is `e` by definition of `Representation.Equiv.symm`, which has no
  -- `symm_symm` lemma in Mathlib
  rfl

/-- *Transposing all three shapes preserves the induced multiplicity* over $`\mathbb{Q}`: the
multiplicity of $`S^{\xi^t}` in $`\operatorname{Ind}(S^{\mu^t} \boxtimes S^{\nu^t})` is that of
$`S^{\xi}` in $`\operatorname{Ind}(S^{\mu} \boxtimes S^{\nu})`. -/
theorem finrank_intertwiningMap_inducedSpecht_conjugate (μ : a.Partition) (ν : b.Partition)
    (ξ : (a + b).Partition) :
    Module.finrank ℚ (IntertwiningMap (spechtModule (R := ℚ) ξ.conjugate).ρ
        (inducedSpecht (R := ℚ) μ.conjugate ν.conjugate)) =
      Module.finrank ℚ (IntertwiningMap (spechtModule (R := ℚ) ξ).ρ
        (inducedSpecht (R := ℚ) μ ν)) :=
  (inducedSpechtTranspose μ ν ξ).finrank_eq.symm

end Transpose

end TauCeti
