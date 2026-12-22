/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Induced
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Coset
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.Ring.Parity
import TauCeti.RepresentationTheory.Induction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Group-algebra specializations of the shuffle module

When $`q = q^{-1}` ($`q^2 = 1`), the quadratic defect $`q - q^{-1}` vanishes, so every inverse
generator $`\operatorname{unitT}(q, i)^{-1}` agrees with $`T(q, i)`, the inverse shuffle word of a
mask $`S` becomes the standard basis element
$`\operatorname{Tw}(q, \operatorname{permCoxeterSystem}(k + l), \operatorname{toPerm}(S))`, and the
PBW coset isomorphism {name}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv` collapses to the
mask-length sign gauge {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv`.

Via {name}`TauCeti.TypeAHeckeAlgebra.groupRepresentationEquiv`, any $`H_l`-module $`U` at
$`q = q^{-1}` is a representation of $`S_l` =
{forward_lean (ns := TauCeti.TypeAHeckeAlgebra)}`Equiv.Perm (Fin l)`, and both
$`\operatorname{shuffleRep}(k, \rho)` and $`\operatorname{unsignedShuffleRep}(k, \rho)` become
representations of $`S_{k+l}` =
{forward_lean (ns := TauCeti.TypeAHeckeAlgebra)}`Equiv.Perm (Fin (k + l))`. This file identifies
both with symmetric-group parabolic induction along the block embedding
{name}`Equiv.Perm.finSumPermHom`, a monoid homomorphism $`S_k \times S_l \to S_{k+l}`, from the
external tensor product $`\chi_q \boxtimes U`, where $`\chi_q` is the Coxeter length-power character
$`\sigma \mapsto q^{\mathcal{l}}(\sigma)` of $`S_k` ({name}`CoxeterSystem.lengthPowHom`):

* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraEquiv` sends {name}`Pi.single` at $`S` with
  value $`u` to $`(-1)^{\operatorname{length}(S)}` times {name}`Representation.IndV.mk` at
  $`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`.
* {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraEquiv` removes the mask-length
  signs via {forward_lean (ns := TauCeti.TypeAHeckeAlgebra)}`shuffleSignEquiv`, sending
  {name}`Pi.single` at $`S` with value $`u` directly to {name}`Representation.IndV.mk` at
  $`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`.
* Specializing to $`q = 1` ({forward}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraOneEquiv`,
  {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraOneEquiv`) yields parabolic
  induction of $`\operatorname{triv}_k \boxtimes U`; specializing to $`q = -1`
  ({forward}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraNegOneEquiv`,
  {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraNegOneEquiv`) yields parabolic
  induction of $`\operatorname{sgn}_k \boxtimes U`.

All equivalences hold over an arbitrary commutative ring $`R`, in independent universes for $`R` and
$`U`, and for all $`k l : \mathbb{N}` including $`k = 0` and $`l = 0`.

## Main definitions

* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleSignRepEquiv`:
  {forward_lean (ns := TauCeti.TypeAHeckeAlgebra)}`shuffleSignEquiv` as a
  {name}`Representation.Equiv` between {forward_lean (ns := TauCeti.TypeAHeckeAlgebra)}`shuffleRep`
  and {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleRep` at $`q = q^{-1}`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraEquiv` and
  {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraEquiv`: equivalences with parabolic
  induction of $`\chi_q \boxtimes U` at any $`q = q^{-1}`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraOneEquiv` and
  {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraOneEquiv`: specializations at
  $`q = 1` to $`\operatorname{Ind}_{S_k \times S_l}^{S_{k+l}} (\operatorname{triv}_k \boxtimes U)`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraNegOneEquiv` and
  {forward}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraNegOneEquiv`: specializations at
  $`q = -1` to $`\operatorname{Ind}_{S_k \times S_l}^{S_{k+l}} (\operatorname{sgn}_k \boxtimes U)`.

## Main results

* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleInvWord_eq_Tw_toPerm_of_eq_inv`: at $`q = q^{-1}`,
  $`\operatorname{shuffleInvWord}(q, S)` is
  $`\operatorname{Tw}(q, \operatorname{permCoxeterSystem}(k + l), \operatorname{toPerm}(S))`.
* {forward}`TauCeti.TypeAHeckeAlgebra.shuffleCosetEquiv_eq_shuffleSignEquiv_of_eq_inv`: at
  $`q = q^{-1}`,
  $`\operatorname{shuffleCosetEquiv}(k, \rho) = \operatorname{shuffleSignEquiv}(R, k, l, U)`.

## Implementation notes

To avoid forcing the ring $`R` and module $`U` into a common {name}`max` universe as
{name}`Rep.indResHomEquiv` does, the forward map is constructed directly from
{name}`TauCeti.TypeAHeckeAlgebra.shuffleLift` and the inverse map directly from
{name}`Representation.IndV.lift`. As in {module}`TauCeti.RepresentationTheory.Induction.Basic`,
generator lemmas with the reducible abbreviation {name}`Representation.IndV.mk` on the left-hand
side are not marked {attr}`@[simp]`.

## References

* R. Dipper and G. James, _Representations of Hecke algebras of general linear groups_,
  Proc. London Math. Soc. (3) 52 (1986), 20–52.
* M. Geck and G. Pfeiffer, _Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras_,
  OUP (2000), Section 4.4 and Section 9.1.
-/

public section

open Representation TensorProduct

namespace TauCeti.TypeAHeckeAlgebra

section EqInv

variable {R : Type*} [CommRing R] {q : Rˣ} {k l : ℕ}
variable {U : Type*} [AddCommGroup U] [Module R U]

/-- At $`q = q^{-1}`, the inverse shuffle word of a mask {lean}`S` equals the standard basis element
{lean}`Tw q (permCoxeterSystem (k + l)) S.toPerm`. -/
theorem shuffleInvWord_eq_Tw_toPerm_of_eq_inv (hq : q = q⁻¹) (S : ShuffleMask k l) :
    shuffleInvWord q S = Tw q (permCoxeterSystem (k + l)) S.toPerm := by
  obtain ⟨w, hw⟩ := ShuffleMask.exists_isShufflePath S
  rw [← hw.prod_map_inv_unitT, ← hw.prod_map_T_eq_Tw_toPerm]
  congr 1
  exact List.map_congr_left fun i _ ↦ val_inv_unitT_of_eq_inv hq i

/-- At $`q = q^{-1}`, $`T_{\operatorname{toPerm}(S)}` acts monomially on the initial mask of
{name}`shuffleRep`, sending
{lean}`(Pi.single ShuffleMask.initial u : ShuffleMask k l → U)` to
{lean}`(-1 : R) ^ S.length • (Pi.single S u : ShuffleMask k l → U)` with no lower-length terms. -/
theorem shuffleRep_Tw_toPerm_single_initial_of_eq_inv
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (hq : q = q⁻¹) (S : ShuffleMask k l)
    (u : U) :
    shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
        (Pi.single ShuffleMask.initial u) =
      (-1 : R) ^ S.length • Pi.single S u := by
  rw [← shuffleInvWord_eq_Tw_toPerm_of_eq_inv hq, shuffleRep_shuffleInvWord_single_initial]

/-- At $`q = q^{-1}`, $`T_{\operatorname{toPerm}(S)}` sends
{lean}`(Pi.single ShuffleMask.initial u : ShuffleMask k l → U)` directly to
{name}`Pi.single` at $`S` with value $`u` in {name}`unsignedShuffleRep`. -/
theorem unsignedShuffleRep_Tw_toPerm_single_initial_of_eq_inv
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (hq : q = q⁻¹) (S : ShuffleMask k l)
    (u : U) :
    unsignedShuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) S.toPerm)
        (Pi.single ShuffleMask.initial u) =
      Pi.single S u := by
  rw [← shuffleInvWord_eq_Tw_toPerm_of_eq_inv hq, unsignedShuffleRep_shuffleInvWord_single_initial]

/-- At $`q = q^{-1}`, the PBW coset isomorphism {name}`shuffleCosetEquiv` collapses to the
mask-length sign gauge {name}`shuffleSignEquiv`. -/
theorem shuffleCosetEquiv_eq_shuffleSignEquiv_of_eq_inv
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (hq : q = q⁻¹) :
    shuffleCosetEquiv k ρ = shuffleSignEquiv R k l U := by
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.pi_ext fun S u ↦ ?_
  simp [shuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ hq]

variable (k) in
/-- At $`q = q^{-1}`, the mask-length sign gauge {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignEquiv`
as an equivalence of $`S_{k+l}`-representations from {name}`shuffleRep` to
{name}`unsignedShuffleRep`. -/
noncomputable def shuffleSignRepEquiv
    (hq : q = q⁻¹) (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) hq (shuffleRep k ρ)).Equiv
      (groupRepresentationEquiv (permCoxeterSystem (k + l)) hq (unsignedShuffleRep k ρ)) :=
  .mk (shuffleSignEquiv R k l U)
    ((forall_comp_groupRepresentationEquiv_iff (permCoxeterSystem (k + l)) hq
      (shuffleRep k ρ) (unsignedShuffleRep k ρ) (shuffleSignEquiv R k l U).toLinearMap).mpr
      (shuffleSignEquiv_comp_shuffleRep ρ))

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignRepEquiv` acts by {name}`shuffleSignEquiv`. -/
@[simp]
theorem shuffleSignRepEquiv_apply (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (f : ShuffleMask k l → U) :
    shuffleSignRepEquiv k hq ρ f = shuffleSignEquiv R k l U f :=
  (rfl)

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignRepEquiv` also acts by
{name}`shuffleSignEquiv`. -/
@[simp]
theorem shuffleSignRepEquiv_symm_apply (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (f : ShuffleMask k l → U) :
    (shuffleSignRepEquiv k hq ρ).symm f = shuffleSignEquiv R k l U f := by
  rw [shuffleSignRepEquiv, Representation.Equiv.mk_symm, Representation.Equiv.mk_apply,
    shuffleSignEquiv_symm]

/-! ### Equivalence with symmetric-group parabolic induction at $`q = q^{-1}` -/

private noncomputable abbrev blockFactorRep (k : ℕ) (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    Representation R (Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) (R ⊗[R] U) :=
  (Representation.ofLinearCharacter
    ((permCoxeterSystem k).lengthPowHom q (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hq)))
    |>.externalTensor (groupRepresentationEquiv (permCoxeterSystem l) hq ρ)

private noncomputable def shuffleToInd (k : ℕ) (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    (ShuffleMask k l → U) →ₗ[R]
      IndV (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ) :=
  shuffleLift
    ((groupRepresentationEquiv (permCoxeterSystem (k + l)) hq).symm
      (Representation.ind (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ)))
    (IndV.mk (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ) 1 ∘ₗ
      TensorProduct.mk R R U 1)

private theorem shuffleToInd_single (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    shuffleToInd k hq ρ (Pi.single S u) =
      (-1 : R) ^ S.length •
        IndV.mk (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ) S.toPerm⁻¹ (1 ⊗ₜ[R] u) := by
  rw [shuffleToInd, shuffleLift_single, shuffleInvWord_eq_Tw_toPerm_of_eq_inv hq,
    groupRepresentationEquiv_symm_apply_Tw, LinearMap.comp_apply, TensorProduct.mk_apply,
    Representation.ind_mk, one_mul]

private theorem shuffleToInd_intertwining (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) :
    shuffleToInd k hq ρ ∘ₗ groupRepresentationEquiv (permCoxeterSystem (k + l)) hq
        (shuffleRep k ρ) π =
      Representation.ind (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ) π ∘ₗ
        shuffleToInd k hq ρ := by
  let σ_H := (groupRepresentationEquiv (permCoxeterSystem (k + l)) hq).symm
    (Representation.ind (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ))
  have hcomp : ∀ x : TypeAHeckeAlgebra R q (k + l),
      shuffleToInd k hq ρ ∘ₗ shuffleRep k ρ x = σ_H x ∘ₗ shuffleToInd k hq ρ := by
    refine shuffleLift_comp_shuffleRep ρ ?_ ?_
    · intro i hi
      refine LinearMap.ext fun u ↦ ?_
      let i₀ : Fin (k - 1) := ⟨i, by omega⟩
      have hi₀ : (permCoxeterSystem (k + l)).simple i =
          Equiv.Perm.finSumPermHom k l (BraidGroup.transposition i₀, 1) := by
        rw [permCoxeterSystem_simple, Equiv.Perm.finSumPermHom_apply,
          Equiv.Perm.finSumPerm_transposition_one]
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply]
      rw [groupRepresentationEquiv_symm_apply_T, hi₀, Representation.ind_apply_map_mk_one,
        ← map_smul]
      congr 1
      simp [blockFactorRep, ← permCoxeterSystem_simple, smul_tmul']
    · intro j
      refine LinearMap.ext fun u ↦ ?_
      have hj : (permCoxeterSystem (k + l)).simple ⟨k + j, by omega⟩ =
          Equiv.Perm.finSumPermHom k l (1, BraidGroup.transposition j) := by
        rw [permCoxeterSystem_simple, Equiv.Perm.finSumPermHom_apply,
          Equiv.Perm.finSumPerm_one_transposition]
      conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
      conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
      rw [groupRepresentationEquiv_symm_apply_T, hj, Representation.ind_apply_map_mk_one]
      congr 1
      simp [blockFactorRep, ← permCoxeterSystem_simple]
  have hG := (forall_comp_groupRepresentationEquiv_iff (permCoxeterSystem (k + l)) hq
    (shuffleRep k ρ) σ_H (shuffleToInd k hq ρ)).mpr hcomp π
  rwa [Equiv.apply_symm_apply] at hG

private theorem shuffleRep_Tw_finSumPerm_one (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (σ : Equiv.Perm (Fin k)) (u : U) :
    shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) (Equiv.Perm.finSumPerm σ 1))
        (Pi.single ShuffleMask.initial u) =
      (((permCoxeterSystem k).lengthPowHom q
          (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hq) σ : Rˣ) : R) •
        Pi.single ShuffleMask.initial u := by
  obtain ⟨w, rfl⟩ := (permCoxeterSystem k).wordProd_surjective σ
  induction w with
  | nil => simp
  | cons i w ih =>
    have hmul : Equiv.Perm.finSumPerm ((permCoxeterSystem k).simple i *
          (permCoxeterSystem k).wordProd w) (1 : Equiv.Perm (Fin l)) =
        BraidGroup.transposition ⟨i, by omega⟩ *
          Equiv.Perm.finSumPerm ((permCoxeterSystem k).wordProd w) 1 := by
      rw [← Equiv.Perm.finSumPerm_transposition_one i, ← permCoxeterSystem_simple,
        Equiv.Perm.finSumPerm_mul, one_mul]
    have hχ : (((permCoxeterSystem k).lengthPowHom q
          (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hq)
          ((permCoxeterSystem k).simple i * (permCoxeterSystem k).wordProd w) : Rˣ) : R) =
        (q : R) * ((permCoxeterSystem k).lengthPowHom q
          (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hq)
          ((permCoxeterSystem k).wordProd w) : Rˣ) := by
      rw [map_mul, Units.val_mul, CoxeterSystem.lengthPowHom_apply,
        (permCoxeterSystem k).length_simple, pow_one]
    rw [CoxeterSystem.wordProd_cons, hmul, ← permCoxeterSystem_simple,
      ← Tw_mul_Tw_of_eq_inv (permCoxeterSystem (k + l)) hq, map_mul, mul_apply_eq_comp,
      Tw_simple, ih, map_smul, shuffleRep_T_single_initial_of_lt ρ (by simp; omega),
      hχ, mul_smul, smul_comm (q : R)]

private theorem shuffleRep_Tw_one_finSumPerm (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (τ : Equiv.Perm (Fin l)) (u : U) :
    shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) (Equiv.Perm.finSumPerm 1 τ))
        (Pi.single ShuffleMask.initial u) =
      Pi.single ShuffleMask.initial (ρ (Tw q (permCoxeterSystem l) τ) u) := by
  obtain ⟨w, rfl⟩ := (permCoxeterSystem l).wordProd_surjective τ
  induction w with
  | nil => simp
  | cons j w ih =>
    have hmul : Equiv.Perm.finSumPerm (1 : Equiv.Perm (Fin k))
          ((permCoxeterSystem l).simple j * (permCoxeterSystem l).wordProd w) =
        BraidGroup.transposition ⟨k + j, by omega⟩ *
          Equiv.Perm.finSumPerm 1 ((permCoxeterSystem l).wordProd w) := by
      rw [← Equiv.Perm.finSumPerm_one_transposition j, ← permCoxeterSystem_simple,
        Equiv.Perm.finSumPerm_mul, one_mul]
    rw [CoxeterSystem.wordProd_cons, hmul, ← permCoxeterSystem_simple,
      ← Tw_mul_Tw_of_eq_inv (permCoxeterSystem (k + l)) hq,
      ← Tw_mul_Tw_of_eq_inv (permCoxeterSystem l) hq, map_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, Tw_simple, Tw_simple, ih, shuffleRep_T_add_single_initial]

private theorem blockFactorRep_intertwining (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (g : Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) :
    (LinearMap.single R (fun _ : ShuffleMask k l ↦ U) ShuffleMask.initial ∘ₗ
        (TensorProduct.lid R U).toLinearMap) ∘ₗ blockFactorRep k hq ρ g =
      groupRepresentationEquiv (permCoxeterSystem (k + l)) hq (shuffleRep k ρ)
          (Equiv.Perm.finSumPermHom k l g) ∘ₗ
        (LinearMap.single R (fun _ : ShuffleMask k l ↦ U) ShuffleMask.initial ∘ₗ
          (TensorProduct.lid R U).toLinearMap) := by
  rcases g with ⟨σ, τ⟩
  refine TensorProduct.ext' fun c u ↦ ?_
  have hστ : Equiv.Perm.finSumPermHom k l (σ, τ) =
      Equiv.Perm.finSumPerm σ 1 * Equiv.Perm.finSumPerm 1 τ := by
    rw [Equiv.Perm.finSumPermHom_apply, Equiv.Perm.finSumPerm_mul, mul_one, one_mul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    externalTensor_apply_tmul, ofLinearCharacter_apply, TensorProduct.lid_tmul,
    LinearMap.single_apply, groupRepresentationEquiv_apply]
  rw [hστ, ← Tw_mul_Tw_of_eq_inv (permCoxeterSystem (k + l)) hq, map_mul, mul_apply_eq_comp,
    Pi.single_smul', Pi.single_smul', map_smul, map_smul, shuffleRep_Tw_one_finSumPerm hq ρ τ u,
    shuffleRep_Tw_finSumPerm_one hq ρ σ, mul_smul, smul_comm (_ : R) c]

private noncomputable def indToShuffle (k : ℕ) (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    IndV (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ) →ₗ[R]
      (ShuffleMask k l → U) :=
  IndV.lift (Equiv.Perm.finSumPermHom k l)
    (LinearMap.single R (fun _ : ShuffleMask k l ↦ U) ShuffleMask.initial ∘ₗ
      (TensorProduct.lid R U).toLinearMap)
    (blockFactorRep_intertwining hq ρ)

private theorem indToShuffle_mk (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) (c : R) (u : U) :
    indToShuffle k hq ρ
        (IndV.mk (Equiv.Perm.finSumPermHom k l) (blockFactorRep k hq ρ) π (c ⊗ₜ[R] u)) =
      c • shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) := by
  rw [indToShuffle, IndV.lift_mk]
  simp [Pi.single_smul']

variable (k) in
/-- *The shuffle module at $`q = q^{-1}` is symmetric-group parabolic induction.* Over any
commutative ring {lean}`R`, at any unit parameter $`q : R^x` with $`q = q^{-1}`,
{lean}`shuffleRep k ρ` viewed as a representation of $`S_{k+l}` is canonically isomorphic to the
representation induced along the monoid homomorphism {lean}`Equiv.Perm.finSumPermHom k l` from
$`S_k \times S_l` to $`S_{k+l}`, from
$`\chi_q \boxtimes U`, where $`\chi_q(\sigma) = q^{\mathcal{l}}(\sigma)` is
{name}`CoxeterSystem.lengthPowHom`. -/
noncomputable def shuffleGroupAlgebraEquiv
    (hq : q = q⁻¹) (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) hq (shuffleRep k ρ)).Equiv
      (Representation.ind (Equiv.Perm.finSumPermHom k l)
        ((Representation.ofLinearCharacter
            ((permCoxeterSystem k).lengthPowHom q
              (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hq))).externalTensor
          (groupRepresentationEquiv (permCoxeterSystem l) hq ρ))) :=
  .mk
    (LinearEquiv.ofLinearMap (shuffleToInd k hq ρ) (indToShuffle k hq ρ)
      (IndV.hom_ext _ _ fun π ↦ TensorProduct.ext' fun c u ↦ by
        have hF := LinearMap.congr_fun (shuffleToInd_intertwining hq ρ π⁻¹)
          (Pi.single ShuffleMask.initial u)
        simp only [LinearMap.comp_apply, groupRepresentationEquiv_apply] at hF
        rw [LinearMap.comp_apply, LinearMap.comp_apply, indToShuffle_mk, map_smul, hF,
          shuffleToInd_single]
        simp only [ShuffleMask.length_initial, pow_zero, one_smul, ShuffleMask.toPerm_initial,
          inv_one]
        rw [Representation.ind_mk, ← map_smul]
        simp [smul_tmul'])
      (LinearMap.pi_ext fun S u ↦ by
        rw [LinearMap.comp_apply, shuffleToInd_single, map_smul, indToShuffle_mk]
        simp [shuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ hq]))
    (shuffleToInd_intertwining hq ρ)

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraEquiv` sends {name}`Pi.single` at $`S` with
value $`u` to $`(-1)^{\operatorname{length}(S)}` times {name}`Representation.IndV.mk` at
$`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`. -/
@[simp]
theorem shuffleGroupAlgebraEquiv_single (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    shuffleGroupAlgebraEquiv k hq ρ (Pi.single S u) =
      (-1 : R) ^ S.length •
        IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (1 ⊗ₜ[R] u) :=
  shuffleToInd_single hq ρ S u

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraEquiv` on induced generators:
$`[\pi\otimes(c\otimes u)]\mapsto c\cdot T_{\pi^{-1}}\cdot\mathrm{single}(\mathrm{initial},u)`. -/
theorem shuffleGroupAlgebraEquiv_symm_mk (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) (c : R) (u : U) :
    (shuffleGroupAlgebraEquiv k hq ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ π (c ⊗ₜ[R] u)) =
      c • shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) :=
  indToShuffle_mk hq ρ π c u

/-- On the coset generator at {lean}`S.toPerm⁻¹`, the inverse of {name}`shuffleGroupAlgebraEquiv`
evaluates to
{lean}`(-1 : R) ^ S.length • (Pi.single S (c • u) : ShuffleMask k l → U)`. -/
theorem shuffleGroupAlgebraEquiv_symm_mk_toPerm_inv (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (S : ShuffleMask k l) (c : R) (u : U) :
    (shuffleGroupAlgebraEquiv k hq ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (c ⊗ₜ[R] u)) =
      (-1 : R) ^ S.length • Pi.single S (c • u) := by
  rw [shuffleGroupAlgebraEquiv_symm_mk, inv_inv,
    shuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ hq, smul_comm, ← Pi.single_smul']

variable (k) in
/-- *The unsigned shuffle module at $`q = q^{-1}` is symmetric-group parabolic induction without
signs.* Composing {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraEquiv` with the mask-length
sign gauge {name}`TauCeti.TypeAHeckeAlgebra.shuffleSignRepEquiv` cancels the
$`(-1)^{\operatorname{length}(S)}` signs on masks. -/
noncomputable def unsignedShuffleGroupAlgebraEquiv
    (hq : q = q⁻¹) (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) hq (unsignedShuffleRep k ρ)).Equiv
      (Representation.ind (Equiv.Perm.finSumPermHom k l)
        ((Representation.ofLinearCharacter
            ((permCoxeterSystem k).lengthPowHom q
              (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hq))).externalTensor
          (groupRepresentationEquiv (permCoxeterSystem l) hq ρ))) :=
  (shuffleSignRepEquiv k hq ρ).symm.trans (shuffleGroupAlgebraEquiv k hq ρ)

/-- {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraEquiv` sends {name}`Pi.single` at
$`S` with value $`u` directly to {name}`Representation.IndV.mk` at
$`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`, with no {lean}`(-1) ^ S.length` sign. -/
@[simp]
theorem unsignedShuffleGroupAlgebraEquiv_single (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    unsignedShuffleGroupAlgebraEquiv k hq ρ (Pi.single S u) =
      IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (1 ⊗ₜ[R] u) := by
  simp [unsignedShuffleGroupAlgebraEquiv]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraEquiv` on induced
generators:
$`[\pi\otimes(c\otimes u)]\mapsto c\cdot T_{\pi^{-1}}\cdot\mathrm{single}(\mathrm{initial},u)` in
{name}`unsignedShuffleRep`. -/
theorem unsignedShuffleGroupAlgebraEquiv_symm_mk (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) (c : R) (u : U) :
    (unsignedShuffleGroupAlgebraEquiv k hq ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ π (c ⊗ₜ[R] u)) =
      c • unsignedShuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) := by
  refine EquivLike.injective (unsignedShuffleGroupAlgebraEquiv k hq ρ) ?_
  have hsign : shuffleSignEquiv R k l U
      (unsignedShuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u)) =
      shuffleRep k ρ (Tw q (permCoxeterSystem (k + l)) π⁻¹) (Pi.single ShuffleMask.initial u) := by
    simp [unsignedShuffleRep_apply]
  rw [Representation.Equiv.apply_symm_apply, unsignedShuffleGroupAlgebraEquiv,
    Representation.Equiv.trans_apply, map_smul, shuffleSignRepEquiv_symm_apply, hsign,
    ← shuffleGroupAlgebraEquiv_symm_mk hq ρ π c u, Representation.Equiv.apply_symm_apply]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraEquiv` on coset
generators:
$`[\operatorname{toPerm}(S)^{-1} \otimes (c \otimes u)] \mapsto \operatorname{single}(S, c \cdot u)`. -/
theorem unsignedShuffleGroupAlgebraEquiv_symm_mk_toPerm_inv (hq : q = q⁻¹)
    (ρ : TypeAHeckeAlgebra R q l →ₐ[R] Module.End R U)
    (S : ShuffleMask k l) (c : R) (u : U) :
    (unsignedShuffleGroupAlgebraEquiv k hq ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (c ⊗ₜ[R] u)) =
      Pi.single S (c • u) := by
  rw [unsignedShuffleGroupAlgebraEquiv_symm_mk, inv_inv,
    unsignedShuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ hq, Pi.single_smul']

end EqInv

/-! ### Specializations at $`q = 1` ($`\operatorname{triv}_k \boxtimes U`) and $`q = -1`
($`\operatorname{sgn}_k \boxtimes U`) -/

section Specializations

variable {R : Type*} [CommRing R] {k l : ℕ}
variable {U : Type*} [AddCommGroup U] [Module R U]

variable (k) in
/-- *At $`q = 1`, the shuffle module is parabolic induction of
$`\operatorname{triv}_k \boxtimes U`.* -/
noncomputable def shuffleGroupAlgebraOneEquiv
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm (shuffleRep k ρ)).Equiv
      (Representation.ind (Equiv.Perm.finSumPermHom k l)
        ((Representation.trivial R (Equiv.Perm (Fin k)) R).externalTensor
          (groupRepresentationEquiv (permCoxeterSystem l) inv_one.symm ρ))) :=
  (shuffleGroupAlgebraEquiv k inv_one.symm ρ).trans <|
    (Representation.Equiv.mk (LinearEquiv.refl R _) fun g ↦ by
      rw [CoxeterSystem.lengthPowHom_one, Representation.ofLinearCharacter_one,
        LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id]).ind
      (Equiv.Perm.finSumPermHom k l)

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraOneEquiv` sends {name}`Pi.single` at $`S`
with value $`u` to $`(-1)^{\operatorname{length}(S)}` times {name}`Representation.IndV.mk` at
$`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`. -/
@[simp]
theorem shuffleGroupAlgebraOneEquiv_single
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    shuffleGroupAlgebraOneEquiv k ρ (Pi.single S u) =
      (-1 : R) ^ S.length •
        IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (1 ⊗ₜ[R] u) := by
  rw [shuffleGroupAlgebraOneEquiv, Representation.Equiv.trans_apply,
    shuffleGroupAlgebraEquiv_single, map_smul, Representation.Equiv.ind_mk]
  rfl

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraOneEquiv` on induced
generators:
$`[\pi\otimes(c\otimes u)]\mapsto c\cdot T_{\pi^{-1}}\cdot\mathrm{single}(\mathrm{initial},u)`. -/
theorem shuffleGroupAlgebraOneEquiv_symm_mk
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) (c : R) (u : U) :
    (shuffleGroupAlgebraOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ π (c ⊗ₜ[R] u)) =
      c • shuffleRep k ρ (Tw 1 (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) := by
  refine EquivLike.injective (shuffleGroupAlgebraOneEquiv k ρ) ?_
  rw [Representation.Equiv.apply_symm_apply, shuffleGroupAlgebraOneEquiv,
    Representation.Equiv.trans_apply, ← shuffleGroupAlgebraEquiv_symm_mk inv_one.symm ρ π c u,
    Representation.Equiv.apply_symm_apply, Representation.Equiv.ind_mk]
  rfl

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraOneEquiv` on the coset
generator at {lean}`S.toPerm⁻¹` evaluates to
{lean}`(-1 : R) ^ S.length • (Pi.single S (c • u) : ShuffleMask k l → U)`. -/
theorem shuffleGroupAlgebraOneEquiv_symm_mk_toPerm_inv
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (c : R) (u : U) :
    (shuffleGroupAlgebraOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (c ⊗ₜ[R] u)) =
      (-1 : R) ^ S.length • Pi.single S (c • u) := by
  rw [shuffleGroupAlgebraOneEquiv_symm_mk, inv_inv,
    shuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ inv_one.symm, smul_comm, ← Pi.single_smul']

variable (k) in
/-- *At $`q = 1`, the unsigned shuffle module is parabolic induction of
$`\operatorname{triv}_k \boxtimes U` without signs.* -/
noncomputable def unsignedShuffleGroupAlgebraOneEquiv
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm
        (unsignedShuffleRep k ρ)).Equiv
      (Representation.ind (Equiv.Perm.finSumPermHom k l)
        ((Representation.trivial R (Equiv.Perm (Fin k)) R).externalTensor
          (groupRepresentationEquiv (permCoxeterSystem l) inv_one.symm ρ))) :=
  (shuffleSignRepEquiv k inv_one.symm ρ).symm.trans (shuffleGroupAlgebraOneEquiv k ρ)

/-- {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraOneEquiv` sends {name}`Pi.single` at
$`S` with value $`u` directly to {name}`Representation.IndV.mk` at
$`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`. -/
@[simp]
theorem unsignedShuffleGroupAlgebraOneEquiv_single
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    unsignedShuffleGroupAlgebraOneEquiv k ρ (Pi.single S u) =
      IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (1 ⊗ₜ[R] u) := by
  simp [unsignedShuffleGroupAlgebraOneEquiv]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraOneEquiv` on induced
generators:
$`[\pi\otimes(c\otimes u)]\mapsto c\cdot T_{\pi^{-1}}\cdot\mathrm{single}(\mathrm{initial},u)` in
{name}`unsignedShuffleRep`. -/
theorem unsignedShuffleGroupAlgebraOneEquiv_symm_mk
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) (c : R) (u : U) :
    (unsignedShuffleGroupAlgebraOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ π (c ⊗ₜ[R] u)) =
      c • unsignedShuffleRep k ρ (Tw 1 (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) := by
  refine EquivLike.injective (unsignedShuffleGroupAlgebraOneEquiv k ρ) ?_
  have hsign : shuffleSignEquiv R k l U
      (unsignedShuffleRep k ρ (Tw 1 (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u)) =
      shuffleRep k ρ (Tw 1 (permCoxeterSystem (k + l)) π⁻¹) (Pi.single ShuffleMask.initial u) := by
    simp [unsignedShuffleRep_apply]
  rw [Representation.Equiv.apply_symm_apply, unsignedShuffleGroupAlgebraOneEquiv,
    Representation.Equiv.trans_apply, map_smul, shuffleSignRepEquiv_symm_apply, hsign,
    ← shuffleGroupAlgebraOneEquiv_symm_mk ρ π c u, Representation.Equiv.apply_symm_apply]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraOneEquiv` on the
coset generator at {lean}`S.toPerm⁻¹` evaluates to
{lean}`(Pi.single S (c • u) : ShuffleMask k l → U)`. -/
theorem unsignedShuffleGroupAlgebraOneEquiv_symm_mk_toPerm_inv
    (ρ : TypeAHeckeAlgebra R 1 l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (c : R) (u : U) :
    (unsignedShuffleGroupAlgebraOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (c ⊗ₜ[R] u)) =
      Pi.single S (c • u) := by
  rw [unsignedShuffleGroupAlgebraOneEquiv_symm_mk, inv_inv,
    unsignedShuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ inv_one.symm, Pi.single_smul']

variable (k) in
/-- *At $`q = -1`, the shuffle module is parabolic induction of
$`\operatorname{sgn}_k \boxtimes U`.* -/
noncomputable def shuffleGroupAlgebraNegOneEquiv
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) (by ext; simp) (shuffleRep k ρ)).Equiv
      (Representation.ind (Equiv.Perm.finSumPermHom k l)
        ((Representation.ofLinearCharacter (signLinearCharacter R (Fin k))).externalTensor
          (groupRepresentationEquiv (permCoxeterSystem l) (by ext; simp) ρ))) :=
  (shuffleGroupAlgebraEquiv k (by ext; simp) ρ).trans <|
    (Representation.Equiv.mk (LinearEquiv.refl R _) fun g ↦ by
      rw [lengthPowHom_neg_one_permCoxeterSystem_eq_signLinearCharacter,
        LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id]).ind
      (Equiv.Perm.finSumPermHom k l)

/-- {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraNegOneEquiv` sends {name}`Pi.single` at $`S`
with value $`u` to $`(-1)^{\operatorname{length}(S)}` times {name}`Representation.IndV.mk` at
$`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`. -/
@[simp]
theorem shuffleGroupAlgebraNegOneEquiv_single
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    shuffleGroupAlgebraNegOneEquiv k ρ (Pi.single S u) =
      (-1 : R) ^ S.length •
        IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (1 ⊗ₜ[R] u) := by
  rw [shuffleGroupAlgebraNegOneEquiv, Representation.Equiv.trans_apply,
    shuffleGroupAlgebraEquiv_single, map_smul, Representation.Equiv.ind_mk]
  rfl

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraNegOneEquiv` on induced
generators:
$`[\pi\otimes(c\otimes u)]\mapsto c\cdot T_{\pi^{-1}}\cdot\mathrm{single}(\mathrm{initial},u)`. -/
theorem shuffleGroupAlgebraNegOneEquiv_symm_mk
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) (c : R) (u : U) :
    (shuffleGroupAlgebraNegOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ π (c ⊗ₜ[R] u)) =
      c • shuffleRep k ρ (Tw (-1) (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) := by
  refine EquivLike.injective (shuffleGroupAlgebraNegOneEquiv k ρ) ?_
  rw [Representation.Equiv.apply_symm_apply, shuffleGroupAlgebraNegOneEquiv,
    Representation.Equiv.trans_apply, ← shuffleGroupAlgebraEquiv_symm_mk (by ext; simp) ρ π c u,
    Representation.Equiv.apply_symm_apply, Representation.Equiv.ind_mk]
  rfl

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.shuffleGroupAlgebraNegOneEquiv` on the coset
generator at {lean}`S.toPerm⁻¹` evaluates to
{lean}`(-1 : R) ^ S.length • (Pi.single S (c • u) : ShuffleMask k l → U)`. -/
theorem shuffleGroupAlgebraNegOneEquiv_symm_mk_toPerm_inv
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (c : R) (u : U) :
    (shuffleGroupAlgebraNegOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (c ⊗ₜ[R] u)) =
      (-1 : R) ^ S.length • Pi.single S (c • u) := by
  rw [shuffleGroupAlgebraNegOneEquiv_symm_mk, inv_inv,
    shuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ (by ext; simp), smul_comm, ← Pi.single_smul']

variable (k) in
/-- *At $`q = -1`, the unsigned shuffle module is parabolic induction of
$`\operatorname{sgn}_k \boxtimes U` without signs.* -/
noncomputable def unsignedShuffleGroupAlgebraNegOneEquiv
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) (by ext; simp)
        (unsignedShuffleRep k ρ)).Equiv
      (Representation.ind (Equiv.Perm.finSumPermHom k l)
        ((Representation.ofLinearCharacter (signLinearCharacter R (Fin k))).externalTensor
          (groupRepresentationEquiv (permCoxeterSystem l) (by ext; simp) ρ))) :=
  (shuffleSignRepEquiv k (by ext; simp) ρ).symm.trans (shuffleGroupAlgebraNegOneEquiv k ρ)

/-- {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraNegOneEquiv` sends {name}`Pi.single`
at $`S` with value $`u` directly to {name}`Representation.IndV.mk` at
$`\operatorname{toPerm}(S)^{-1}` and $`1 \otimes u`. -/
@[simp]
theorem unsignedShuffleGroupAlgebraNegOneEquiv_single
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (u : U) :
    unsignedShuffleGroupAlgebraNegOneEquiv k ρ (Pi.single S u) =
      IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (1 ⊗ₜ[R] u) := by
  simp [unsignedShuffleGroupAlgebraNegOneEquiv]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraNegOneEquiv` on
induced generators:
$`[\pi\otimes(c\otimes u)]\mapsto c\cdot T_{\pi^{-1}}\cdot\mathrm{single}(\mathrm{initial},u)` in
{name}`unsignedShuffleRep`. -/
theorem unsignedShuffleGroupAlgebraNegOneEquiv_symm_mk
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U)
    (π : Equiv.Perm (Fin (k + l))) (c : R) (u : U) :
    (unsignedShuffleGroupAlgebraNegOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ π (c ⊗ₜ[R] u)) =
      c • unsignedShuffleRep k ρ (Tw (-1) (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) := by
  refine EquivLike.injective (unsignedShuffleGroupAlgebraNegOneEquiv k ρ) ?_
  have hsign : shuffleSignEquiv R k l U
      (unsignedShuffleRep k ρ (Tw (-1) (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u)) =
      shuffleRep k ρ (Tw (-1) (permCoxeterSystem (k + l)) π⁻¹)
        (Pi.single ShuffleMask.initial u) := by
    simp [unsignedShuffleRep_apply]
  rw [Representation.Equiv.apply_symm_apply, unsignedShuffleGroupAlgebraNegOneEquiv,
    Representation.Equiv.trans_apply, map_smul, shuffleSignRepEquiv_symm_apply, hsign,
    ← shuffleGroupAlgebraNegOneEquiv_symm_mk ρ π c u, Representation.Equiv.apply_symm_apply]

/-- The inverse of {name}`TauCeti.TypeAHeckeAlgebra.unsignedShuffleGroupAlgebraNegOneEquiv` on the
coset generator at {lean}`S.toPerm⁻¹` evaluates to
{lean}`(Pi.single S (c • u) : ShuffleMask k l → U)`. -/
theorem unsignedShuffleGroupAlgebraNegOneEquiv_symm_mk_toPerm_inv
    (ρ : TypeAHeckeAlgebra R (-1) l →ₐ[R] Module.End R U) (S : ShuffleMask k l) (c : R) (u : U) :
    (unsignedShuffleGroupAlgebraNegOneEquiv k ρ).symm
        (IndV.mk (Equiv.Perm.finSumPermHom k l) _ S.toPerm⁻¹ (c ⊗ₜ[R] u)) =
      Pi.single S (c • u) := by
  rw [unsignedShuffleGroupAlgebraNegOneEquiv_symm_mk, inv_inv,
    unsignedShuffleRep_Tw_toPerm_single_initial_of_eq_inv ρ (by ext; simp), Pi.single_smul']

end Specializations

end TauCeti.TypeAHeckeAlgebra
