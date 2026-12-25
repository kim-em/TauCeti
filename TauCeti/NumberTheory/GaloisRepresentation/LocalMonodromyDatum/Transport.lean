/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of weight–monodromy purity along isomorphisms of local monodromy data

Let $`\alpha : H \simeq_{t*} H'`, a continuous multiplicative isomorphism from $`H` to $`H'`, be an
isomorphism of local monodromy data $`D \to D'` with constant $`c`: it carries inertia onto inertia
and the Frobenius coset onto the Frobenius coset, the two data have the same $`q`, and
$`t' \circ \alpha = c t` for the tame characters. For a representation $`\rho'` of $`H'` on a
finite-dimensional vector space over a field $`E` over $`\mathbb{Q}_{\mathcal{l}}`, the
representation $`\rho' \circ \alpha` of $`H` is weight–monodromy pure of weight $`w` relative to
$`D` exactly when $`\rho'` is relative to $`D'`.

This is how purity moves between profinite groups that are not Galois groups of the same field: in
Scholze's proof of the weight–monodromy conjecture for complete intersections in toric varieties,
the Galois group of the completed $`p`-power Kummer tower of a $`p`-adic field and that of its tilt
are identified as marked groups. The tilt is not itself a local field: it is the completed
perfection of a local field of characteristic $`p`, whose absolute Galois group it shares, because
passing to the perfection (a purely inseparable extension) and then completing (a henselian field)
does not change the absolute Galois group. Purity proved on the characteristic-$`p` side is carried
back along such an isomorphism.

If $`N'` is a monodromy operator of $`\rho'` for $`D'`, acting through
$`\sigma' \mapsto \exp(t'(\sigma') N')` on an open subgroup $`U'` of the inertia of $`D'`, then on
the open subgroup $`\alpha^{-1}(U')` of the inertia of $`D` the representation $`\rho' \circ \alpha`
acts through $`\sigma \mapsto \exp(t'(\alpha \sigma) N') = \exp(t(\sigma) (c N'))`. So $`c N'` is a
monodromy operator of $`\rho' \circ \alpha` for $`D`. It has the same monodromy filtration as $`N'`,
and $`\alpha` matches the Frobenius elements and the integers $`q` of the two data, so the graded
Frobenius spectra, and hence the weights, agree. The converse applies the same argument to the
inverse isomorphism, which has constant $`c^{-1}`.

## Main results

* {forward}`TauCeti.LocalMonodromyDatum.IsIso.isMonodromyOperator_comp_iff`: $`c N'` is a monodromy
  operator of $`\rho' \circ \alpha` for $`D` exactly when $`N'` is one of $`\rho'` for $`D'`.
* {forward}`TauCeti.LocalMonodromyDatum.IsIso.isWeightMonodromyPure_comp_iff`: $`\rho' \circ \alpha`
  is pure of weight $`w` relative to $`D` exactly when $`\rho'` is pure of weight $`w` relative to
  $`D'`.
* {forward}`TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_smul_iff`: purity relative to
  $`c \cdot D` is purity relative to $`D`, the special case of the identity $`D \to c \cdot D`.

## References

* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), §9, Definition/Proposition 9.2
  and the proof of Theorem 9.6.
-/

public section

open Module

namespace TauCeti

namespace LocalMonodromyDatum

universe u v

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]
  {H' : Type v} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H']
  [T2Space H'] [TotallyDisconnectedSpace H']
  {D : LocalMonodromyDatum ℓ H} {D' : LocalMonodromyDatum ℓ H'} {α : H ≃ₜ* H'} {c : ℚ_[ℓ]ˣ}
  {E V : Type*} [Field E] [Algebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V] [Module ℚ V]

namespace IsIso

/-- One direction of {forward}`IsIso.isMonodromyOperator_comp_iff`: a monodromy operator {lean}`N'`
of {lean}`ρ'` for {lean}`D'` gives the monodromy operator $`c N'` of $`\rho' \circ \alpha` for
{lean}`D`. -/
private theorem isMonodromyOperator_comp (hα : IsIso D D' α c) {ρ' : Representation E H' V}
    {N' : End E V} (h : D'.IsMonodromyOperator ρ' N') :
    D.IsMonodromyOperator (ρ'.comp (α : H →* H')) (algebraMap ℚ_[ℓ] E c • N') := by
  obtain ⟨hN, U', hU', hρ⟩ := h
  -- `α` restricts to a continuous homomorphism from the inertia of `D` to that of `D'`; the open
  -- subgroup is the preimage of `U'`.
  let f : D.inertia →* D'.inertia := ((α : H →* H').comp D.inertia.subtype).codRestrict
    D'.inertia fun σ ↦ (hα.map_mem_inertia_iff σ).2 σ.property
  have hf : Continuous f := (α.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨hN.smul _, U'.comap f, hU'.preimage hf, fun σ hσ ↦ ?_⟩
  have hσ' : (D'.tame (f σ)).toAdd = c * (D.tame σ).toAdd :=
    hα.toAdd_tame_map σ σ.property (f σ).property
  rw [MonoidHom.comp_apply, smul_smul, ← map_mul, mul_comm, ← hσ']
  exact hρ (f σ) hσ

/-- *Monodromy operators are transported along isomorphisms of local monodromy data*: for an
isomorphism $`\alpha : D \to D'` with constant {lean}`c`, $`c N'` is a monodromy operator of
$`\rho' \circ \alpha` for {lean}`D` exactly when {lean}`N'` is a monodromy operator of {lean}`ρ'`
for {lean}`D'`. -/
theorem isMonodromyOperator_comp_iff (hα : IsIso D D' α c) {ρ' : Representation E H' V}
    {N' : End E V} :
    D.IsMonodromyOperator (ρ'.comp (α : H →* H')) (algebraMap ℚ_[ℓ] E c • N') ↔
      D'.IsMonodromyOperator ρ' N' := by
  refine ⟨fun h ↦ ?_, hα.isMonodromyOperator_comp⟩
  have hc : algebraMap ℚ_[ℓ] E c ≠ 0 := (map_ne_zero _).2 c.ne_zero
  -- Transport back along the inverse isomorphism, which has constant `c⁻¹`.
  have h' := hα.symm.isMonodromyOperator_comp h
  rwa [MonoidHom.comp_assoc, ContinuousMulEquiv.toMonoidHom_comp_toMonoidHom_symm,
    MonoidHom.comp_id, Units.val_inv_eq_inv_val, map_inv₀, inv_smul_smul₀ hc] at h'

variable [CharZero E] [FiniteDimensional E V] {w : ℤ}

/-- One direction of {forward}`IsIso.isWeightMonodromyPure_comp_iff`. -/
private theorem isWeightMonodromyPure_comp (hα : IsIso D D' α c) {ρ' : Representation E H' V}
    (h : D'.IsWeightMonodromyPure ρ' w) :
    D.IsWeightMonodromyPure (ρ'.comp (α : H →* H')) w := by
  obtain ⟨N', hN', hp⟩ := isWeightMonodromyPure_iff.1 h
  have hc : algebraMap ℚ_[ℓ] E c ≠ 0 := (map_ne_zero _).2 c.ne_zero
  refine isWeightMonodromyPure_iff.2 ⟨_, hα.isMonodromyOperator_comp_iff.2 hN', fun Φ hΦ ↦ ?_⟩
  rw [Module.End.monodromyFiltration_smul N' hc, hα.q_eq, MonoidHom.comp_apply]
  exact hp (α Φ) ((hα.map_mem_frobenius_iff Φ).2 hΦ)

/-- *Purity is transported along isomorphisms of local monodromy data*: for an isomorphism
$`\alpha : D \to D'` of local monodromy data and a representation {lean}`ρ'` of {lean}`H'`, the
representation $`\rho' \circ \alpha` of {lean}`H` is weight–monodromy pure of weight {lean}`w`
relative to {lean}`D` exactly when {lean}`ρ'` is pure of weight {lean}`w` relative to {lean}`D'`. If
{lean}`α` has constant {lean}`c`, the monodromy operator $`N'` of {lean}`ρ'` becomes $`c N'`, which
has the same monodromy filtration. -/
theorem isWeightMonodromyPure_comp_iff (hα : IsIso D D' α c) {ρ' : Representation E H' V} :
    D.IsWeightMonodromyPure (ρ'.comp (α : H →* H')) w ↔ D'.IsWeightMonodromyPure ρ' w := by
  refine ⟨fun h ↦ ?_, hα.isWeightMonodromyPure_comp⟩
  -- Transport back along the inverse isomorphism.
  have h' := hα.symm.isWeightMonodromyPure_comp h
  rwa [MonoidHom.comp_assoc, ContinuousMulEquiv.toMonoidHom_comp_toMonoidHom_symm,
    MonoidHom.comp_id] at h'

end IsIso

/-- Rescaling the tame character by {lean}`c` turns a monodromy operator $`c N` for {lean}`D` into
the monodromy operator {lean}`N` for $`c \cdot D`. This is
{name}`IsIso.isMonodromyOperator_comp_iff` for the identity $`D \to c \cdot D`, which has constant
{lean}`c`. -/
theorem isMonodromyOperator_smul_iff {ρ : Representation E H V} {N : End E V} (c : ℚ_[ℓ]ˣ) :
    (c • D).IsMonodromyOperator ρ N ↔ D.IsMonodromyOperator ρ (algebraMap ℚ_[ℓ] E c • N) := by
  have h := (isIso_refl_smul c D).isMonodromyOperator_comp_iff (ρ' := ρ) (N' := N)
  rw [ContinuousMulEquiv.toMonoidHom_refl, MonoidHom.comp_id] at h
  exact h.symm

/-- *Purity does not depend on the normalization of the tame character*: purity relative to
$`c \cdot D` is purity relative to {lean}`D`, the monodromy operator $`N` being replaced by
$`c^{-1} N`, which has the same monodromy filtration. This is
{name}`IsIso.isWeightMonodromyPure_comp_iff` for the identity $`D \to c \cdot D`. -/
@[simp]
theorem isWeightMonodromyPure_smul_iff [CharZero E] [FiniteDimensional E V] {w : ℤ}
    {ρ : Representation E H V} (c : ℚ_[ℓ]ˣ) :
    (c • D).IsWeightMonodromyPure ρ w ↔ D.IsWeightMonodromyPure ρ w := by
  have h := (isIso_refl_smul c D).isWeightMonodromyPure_comp_iff (ρ' := ρ) (w := w)
  rw [ContinuousMulEquiv.toMonoidHom_refl, MonoidHom.comp_id] at h
  exact h.symm

end LocalMonodromyDatum

end TauCeti
