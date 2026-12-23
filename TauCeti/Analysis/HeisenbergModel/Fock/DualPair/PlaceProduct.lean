/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.CompactAction
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary pair action over a finite family of places

For a finite type $`T` of places, a pair $`(h, g)` of families $`h_{\tau} \in U(\varepsilon)`,
$`g_{\tau} \in U(\varepsilon')` acts on the Fock space of the signs
$`(\tau, r, c) \mapsto \varepsilon(r) \varepsilon'(c)` by the determinant character
$`\prod_{\tau} \det(h_{\tau})^{\gamma_{\tau}} \det(g_{\tau})^{\gamma'_{\tau}}` times the Weil
operator of the block diagonal element $`(x_{\tau} \mapsto h_{\tau} x_{\tau} g_{\tau}^{-1})_{\tau}`.
On external products it is the external product of the actions {name}`TauCeti.Fock.pairWeil` at the
single places. If no $`h_{\tau}` and no $`g_{\tau}` mixes its signs, the action sends polynomial
vectors to multiples of polynomial vectors.

## Main definitions

* {forward}`TauCeti.Fock.piPairCharacter`: the determinant character
  $`\prod_{\tau} \det(h_{\tau})^{\gamma_{\tau}} \det(g_{\tau})^{\gamma'_{\tau}}`.
* {forward}`TauCeti.Fock.piPairHom`: the block diagonal element
  $`(x_{\tau} \mapsto h_{\tau} x_{\tau} g_{\tau}^{-1})_{\tau}`.
* {forward}`TauCeti.Fock.piPairWeil`: the determinant-twisted Weil action of the pair of families.

## Main results

* {forward}`TauCeti.Fock.continuous_piPairWeil`: the action is jointly continuous.
* {forward}`TauCeti.Fock.piPairWeil_piTensor`: it acts on external products factor by factor.
* {forward}`TauCeti.Fock.piPairWeil_polyVector_of_signBlocks`: if no $`h_{\tau}` and no $`g_{\tau}`
  mixes its signs, the action sends the polynomial vector $`v_P` to $`c \cdot v_{P'}`, for an
  explicit scalar $`c` and an explicit linear substitution $`P'` of $`P` that keeps the places
  apart.

## Attribution

Adapted from the source's pair homomorphism at the infinite places, the source's real pair Weil
action and the source's continuity lemma for that action in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), commit
72fead102f663d5c7a407964a13dc0cf9d977207, file
[grh/src/Lib/Weil/DualPair/WeilAction.lean][WeilAction]:
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
The source fixes $`T` to the infinite places of a number field; here $`T` is any finite type. The
sign and order conventions differ: the source acts by
$`(x, y) \mapsto \det y^{\gamma} \det x^{-\gamma'}` times $`z \mapsto y z x^{-1}`, which is
{forward (full := TauCeti.Fock.piPairWeil)}`piPairWeil` at $`(y, x)` with weights
$`(\gamma, -\gamma')`.

{forward}`TauCeti.Fock.piPairWeil_polyVector_of_signBlocks` is adapted from the source's lemma on
the real pair Weil action on polynomial vectors in
[src/Lib/Weil/DualPair/WeilAction.lean][WeilAction-2] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) above), stated here for any finite type $`T`
of places.

[WeilAction]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
[WeilAction-2]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public noncomputable section

open Matrix

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  (ε : R → ℤˣ) (ε' : C → ℤˣ) (T : Type*) [Fintype T] (γ γ' : T → ℤ)

/-- The determinant character
$`\prod_{\tau} \det(h_{\tau})^{\gamma_{\tau}} \det(g_{\tau})^{\gamma'_{\tau}}` of a pair of
families. -/
def piPairCharacter : (T → unitaryGroup ε) × (T → unitaryGroup ε') →* ℂˣ :=
  ∏ τ, (pairCharacter ε ε' (γ τ) (γ' τ)).comp
    ((Pi.evalMonoidHom _ τ).prodMap (Pi.evalMonoidHom _ τ))

/-- The determinant character of a pair of families is the product of the characters at the
places. -/
theorem piPairCharacter_apply (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairCharacter ε ε' T γ γ' p = ∏ τ, pairCharacter ε ε' (γ τ) (γ' τ) (p.1 τ, p.2 τ) := by
  simp [piPairCharacter, Prod.map]

/-- The determinant character of a pair of families is continuous. -/
theorem continuous_piPairCharacter :
    Continuous fun p ↦ (piPairCharacter ε ε' T γ γ' p : ℂ) := by
  simp only [piPairCharacter_apply, Units.coe_prod]
  exact continuous_finsetProd _ fun τ _ ↦ (continuous_pairCharacter ε ε' (γ τ) (γ' τ)).comp
    (by fun_prop)

variable [DecidableEq T]

/-- The block diagonal element $`(x_{\tau} \mapsto h_{\tau} x_{\tau} g_{\tau}^{-1})_{\tau}` of a
pair of families of unitary matrices. -/
def piPairHom :
    (T → unitaryGroup ε) × (T → unitaryGroup ε') →* unitaryGroup (blockSign T (pairSigns ε ε')) :=
  (blockDiagonalHom T).comp <| MonoidHom.pi fun τ ↦
    (pairHom ε ε').comp ((Pi.evalMonoidHom _ τ).prodMap (Pi.evalMonoidHom _ τ))

/-- The block diagonal element has the actions $`x \mapsto h_{\tau} x g_{\tau}^{-1}` as its blocks.
-/
theorem piPairHom_apply (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairHom ε ε' T p = blockDiagonalHom T fun τ ↦ pairHom ε ε' (p.1 τ, p.2 τ) := (rfl)

/-- The block diagonal element of a pair of families depends continuously on the pair. -/
@[fun_prop]
theorem continuous_piPairHom : Continuous (piPairHom ε ε' T) :=
  (continuous_blockDiagonalHom T).comp <| continuous_pi fun τ ↦
    (continuous_pairHom ε ε').comp (((continuous_apply τ).comp continuous_fst).prodMk
      ((continuous_apply τ).comp continuous_snd))

/-- The determinant-twisted Weil action of a pair of families of unitary matrices on the Fock
space of the signs $`(\tau, r, c) \mapsto \varepsilon(r) \varepsilon'(c)`. -/
def piPairWeil : (T → unitaryGroup ε) × (T → unitaryGroup ε') →*
    FockSpace (blockSign T (pairSigns ε ε')) →L[ℂ] FockSpace (blockSign T (pairSigns ε ε')) where
  toFun p := (piPairCharacter ε ε' T γ γ' p : ℂ) • weilRep _ (piPairHom ε ε' T p)
  map_one' := by simp
  map_mul' p q := by
    simp only [map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (piPairCharacter ε ε' T γ γ' q : ℂ)]

/-- Unfold the action of a pair of families into its character and its Weil operator. -/
theorem piPairWeil_def (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairWeil ε ε' T γ γ' p =
      (piPairCharacter ε ε' T γ γ' p : ℂ) • weilRep _ (piPairHom ε ε' T p) := (rfl)

/-- The action of a pair of families is jointly continuous. -/
@[fun_prop]
theorem continuous_piPairWeil :
    Continuous fun q : ((T → unitaryGroup ε) × (T → unitaryGroup ε')) ×
        FockSpace (blockSign T (pairSigns ε ε')) ↦ piPairWeil ε ε' T γ γ' q.1 q.2 :=
  ((continuous_piPairCharacter ε ε' T γ γ').comp continuous_fst).smul
    ((continuous_weilRep (ε := blockSign T (pairSigns ε ε'))).comp
      (((continuous_piPairHom ε ε' T).comp continuous_fst).prodMk continuous_snd))

/-- The action of a pair of families on an external product is the external product of the
actions {name}`TauCeti.Fock.pairWeil` at the single places. -/
theorem piPairWeil_piTensor (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (v : T → FockSpace (pairSigns ε ε')) :
    piPairWeil ε ε' T γ γ' p (piTensor _ T v) =
      piTensor _ T fun τ ↦ pairWeil ε ε' (γ τ) (γ' τ) (p.1 τ, p.2 τ) (v τ) := by
  simp only [piPairWeil_def, piPairHom_apply, FunLike.coe_smul, Pi.smul_apply,
    weilRep_piTensor, pairWeil_apply, ContinuousMultilinearMap.map_smul_univ,
    piPairCharacter_apply, Units.coe_prod]

/-! ### Polynomial vectors under families that do not mix the signs -/

section PolyVector

open MvPolynomial
open scoped MatrixGroups

variable {ε ε'}

/-- If no $`p_1(\tau) \in U(\varepsilon)` and no $`p_2(\tau) \in U(\varepsilon')` mixes its signs,
the block diagonal element $`(x_{\tau} \mapsto p_1(\tau) x_{\tau} p_2(\tau)^{-1})_{\tau}` does not
mix the signs $`(\tau, r, c) \mapsto \varepsilon(r) \varepsilon'(c)`. -/
theorem piPairHom_apply_eq_zero_of_signBlocks (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL C ℂ) : Matrix C C ℂ) i j = 0) (a i : T × R × C)
    (hai : blockSign T (pairSigns ε ε') a ≠ blockSign T (pairSigns ε ε') i) :
    ((piPairHom ε ε' T p : GL (T × R × C) ℂ) : Matrix (T × R × C) (T × R × C) ℂ) a i = 0 := by
  rw [piPairHom_apply, val_blockDiagonalHom, reindex_apply, submatrix_apply]
  by_cases h_eq : a.1 = i.1
  · simpa [blockDiagonal_apply, h_eq] using
      pairHom_apply_eq_zero_of_signBlocks _ _ (hg i.1) (hh i.1) _ _ hai
  · simp [blockDiagonal_apply, h_eq]

/-- If no $`p_1(\tau) \in U(\varepsilon)` and no $`p_2(\tau) \in U(\varepsilon')` mixes its signs,
the matrix of the linear substitution by which
$`(x_{\tau} \mapsto p_1(\tau) x_{\tau} p_2(\tau)^{-1})_{\tau}` acts on polynomial vectors is zero
between different places, and at the place $`\tau` it is the matrix of
{name}`TauCeti.Fock.complexLinearPart_pairHom_inv_of_signBlocks` for $`(p_1(\tau), p_2(\tau))`. -/
theorem complexLinearPart_piPairHom_inv_of_signBlocks
    (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL C ℂ) : Matrix C C ℂ) i j = 0) :
    complexLinearPart (blockSign T (pairSigns ε ε'))
        (((((piPairHom ε ε' T p)⁻¹ : unitaryGroup _) : GL (T × R × C) ℂ) :
          Matrix (T × R × C) (T × R × C) ℂ).map (starRingEnd ℂ)) =
      Matrix.of fun a i : T × R × C ↦ if a.1 = i.1 then
          if ε a.2.1 = ε' a.2.2 then ((p.1 a.1 : GL R ℂ) : Matrix R R ℂ) i.2.1 a.2.1 *
            (((p.2 a.1 : GL C ℂ)⁻¹ : GL C ℂ) : Matrix C C ℂ) a.2.2 i.2.2
          else (((p.1 a.1 : GL R ℂ)⁻¹ : GL R ℂ) : Matrix R R ℂ) a.2.1 i.2.1 *
            ((p.2 a.1 : GL C ℂ) : Matrix C C ℂ) i.2.2 a.2.2
        else 0 := by
  ext ⟨τ, a⟩ ⟨τ', i⟩
  rw [← map_inv, piPairHom_apply, val_blockDiagonalHom]
  by_cases h_eq : τ = τ'
  · subst h_eq
    -- Reduce to the single place `τ`.
    have h_place := congrFun (congrFun (complexLinearPart_pairHom_inv_of_signBlocks (p.1 τ)
      (p.2 τ) (hg τ) (hh τ)) a) i
    rw [← map_inv, Prod.inv_mk, of_apply] at h_place
    simp only [of_apply, ↓reduceIte]
    rw [← h_place]
    simp [complexLinearPart_apply, blockSign, blockDiagonal_apply_eq]
  · simp [complexLinearPart_apply, blockDiagonal_apply, h_eq]

/-- *The action of block diagonal families on polynomial vectors.* If no
$`p_1(\tau) \in U(\varepsilon)` and no $`p_2(\tau) \in U(\varepsilon')` mixes its signs, the action
of the pair of families {lean}`p` over the finite type {lean}`T` sends the Fock vector $`v_P` of a
polynomial {lean}`P` to $`c \cdot v_{P'}`: $`c` is the product over $`\tau` of the scalars of
{name}`TauCeti.Fock.pairWeil_polyVector_of_signBlocks`, and $`P'` substitutes the variables at each
$`\tau` as there, by combinations of the variables at the same $`\tau`. -/
theorem piPairWeil_polyVector_of_signBlocks (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (hg : ∀ τ i j, ε i ≠ ε j → ((p.1 τ : GL R ℂ) : Matrix R R ℂ) i j = 0)
    (hh : ∀ τ i j, ε' i ≠ ε' j → ((p.2 τ : GL C ℂ) : Matrix C C ℂ) i j = 0)
    (P : MvPolynomial (T × R × C) ℂ) :
    piPairWeil ε ε' T γ γ' p (polyVector (blockSign T (pairSigns ε ε')) P) =
      (∏ τ, ∏ σ : ℤˣ, (((p.1 τ : GL R ℂ) : Matrix R R ℂ).toSquareBlock ε σ).det ^
          (γ τ - Fintype.card {c // ε' c = -σ}) *
        (((p.2 τ : GL C ℂ) : Matrix C C ℂ).toSquareBlock ε' σ).det ^
          (γ' τ + Fintype.card {r // ε r = -σ})) •
      polyVector (blockSign T (pairSigns ε ε')) (linearSubst (Matrix.of fun a i : T × R × C ↦
        if a.1 = i.1 then
          if ε a.2.1 = ε' a.2.2 then ((p.1 a.1 : GL R ℂ) : Matrix R R ℂ) i.2.1 a.2.1 *
            (((p.2 a.1 : GL C ℂ)⁻¹ : GL C ℂ) : Matrix C C ℂ) a.2.2 i.2.2
          else (((p.1 a.1 : GL R ℂ)⁻¹ : GL R ℂ) : Matrix R R ℂ) a.2.1 i.2.1 *
            ((p.2 a.1 : GL C ℂ) : Matrix C C ℂ) i.2.2 a.2.2
        else 0) P) := by
  rw [piPairWeil_def, FunLike.coe_smul, Pi.smul_apply, weilRep_polyVector_of_signBlocks _ ?_,
    complexLinearPart_piPairHom_inv_of_signBlocks T p hg hh, map_smul, smul_smul, piPairHom_apply,
    multiplier_blockDiagonalHom, piPairCharacter_apply, Units.coe_prod, ← Finset.prod_mul_distrib]
  · simp only [pairCharacter_mul_multiplier_pairHom_of_signBlocks _ _ _ _ (hg _) (hh _)]
  · exact piPairHom_apply_eq_zero_of_signBlocks T p hg hh

end PolyVector

end TauCeti.Fock
