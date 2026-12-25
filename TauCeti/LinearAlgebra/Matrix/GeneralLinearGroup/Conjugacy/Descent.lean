/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.AEvalBaseChange
import TauCeti.RingTheory.KrullSchmidt.DirectSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Similarity and conjugacy descent over finite field extensions (Noether–Deuring theorem)

Two square matrices over a field $`k_0` that become similar over a finite field extension
$`k_0 \subseteq k'` are already similar over $`k_0` (the matrix case of the *Noether–Deuring
theorem*); in particular, two elements of $`\operatorname{GL}_n(k_0)` that are conjugate in
$`\operatorname{GL}_n(k')` are already conjugate in $`\operatorname{GL}_n(k_0)`.

The proof restricts scalars of the associated $`k'[X]`-module {name}`Module.AEval'` to $`k_0[X]`,
identifies it with $`[k' : k_0]` copies of the base evaluation module
({name}`Matrix.nonempty_aeval_map_linearEquiv_fun`), and cancels the direct-power factor by
Krull–Schmidt ({name}`LinearEquiv.nonempty_linearEquiv_of_fun_linearEquiv`).

## Main results

* {forward}`Matrix.exists_gl_mul_eq_mul_of_map`: similarity descent for square matrices over a
  finite field extension $`k_0 \subseteq k'` (Noether–Deuring).
* {forward}`Matrix.GeneralLinearGroup.isConj_of_isConj_map`: conjugacy in $`\operatorname{GL}_n(k')`
  implies conjugacy in $`\operatorname{GL}_n(k_0)` for a finite field extension $`k_0 \subseteq k'`.
* {forward}`Matrix.GeneralLinearGroup.isConj_map_iff`: two elements of $`\operatorname{GL}_n(k_0)`
  are conjugate in $`\operatorname{GL}_n(k')` if and only if they are conjugate in
  $`\operatorname{GL}_n(k_0)`.

## References

* C. W. Curtis, I. Reiner, _Representation Theory of Finite Groups and Associative Algebras_,
  Theorem 29.7 (Noether–Deuring).
-/

public section

open Matrix Module Polynomial TauCeti

namespace Matrix

variable {k₀ k' n : Type*} [Field k₀] [Field k'] [Algebra k₀ k'] [Module.Finite k₀ k']
  [Fintype n] [DecidableEq n]

/-- *Noether–Deuring similarity descent for square matrices.* If {lean}`(A : Matrix n n k₀)`,
{lean}`(B : Matrix n n k₀)` are intertwined by an invertible matrix over a finite field extension
$`k_0 \subseteq k'`, then they are already intertwined by an invertible matrix over {lean}`k₀`. -/
theorem exists_gl_mul_eq_mul_of_map {A B : Matrix n n k₀}
    (h : ∃ P : GL n k', (P : Matrix n n k') * A.map (algebraMap k₀ k') =
      B.map (algebraMap k₀ k') * (P : Matrix n n k')) :
    ∃ Q : GL n k₀, (Q : Matrix n n k₀) * A = B * (Q : Matrix n n k₀) := by
  classical
  obtain ⟨P, hPmul⟩ := h
  let eP : (n → k') ≃ₗ[k₀] (n → k') :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k' (n → k')
      (Matrix.GeneralLinearGroup.toLin P)).restrictScalars k₀
  have heP (w : n → k') : eP w = (P : Matrix n n k') *ᵥ w := by
    simp [eP]
  obtain ⟨eG⟩ := AEval'.nonempty_linearEquiv_iff
    (f := (A.map (algebraMap k₀ k')).mulVecLin.restrictScalars k₀)
    (g := (B.map (algebraMap k₀ k')).mulVecLin.restrictScalars k₀)
    |>.mpr ⟨eP, fun v ↦ by
      simp only [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, heP,
        Matrix.mulVec_mulVec]
      exact congrArg (· *ᵥ v) hPmul⟩
  obtain ⟨e₁⟩ := nonempty_aeval_map_linearEquiv_fun (k' := k') A
  obtain ⟨e₂⟩ := nonempty_aeval_map_linearEquiv_fun (k' := k') B
  have : FiniteDimensional k₀ (AEval' A.mulVecLin) := (AEval'.of A.mulVecLin).finiteDimensional
  have : IsNoetherian k₀[X] (AEval' A.mulVecLin) :=
    isNoetherian_of_tower k₀ (inferInstance : IsNoetherian k₀ (AEval' A.mulVecLin))
  have : IsArtinian k₀[X] (AEval' A.mulVecLin) :=
    isArtinian_of_tower k₀ (inferInstance : IsArtinian k₀ (AEval' A.mulVecLin))
  have : Nonempty (Fin (Module.finrank k₀ k')) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨e₀, he₀⟩ := AEval'.nonempty_linearEquiv_iff.mp
    (e₁.symm.trans (eG.trans e₂)).nonempty_linearEquiv_of_fun_linearEquiv
  let Q : GL n k₀ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e₀)
  have hQ : (Q : Matrix n n k₀).mulVecLin = e₀.toLinearMap := by
    rw [← Matrix.GeneralLinearGroup.coe_toLin,
      Matrix.GeneralLinearGroup.toLin.apply_symm_apply]
    exact LinearMap.ext fun v ↦ by simp [LinearMap.GeneralLinearGroup.coe_ofLinearEquiv]
  refine ⟨Q, Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)⟩
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, hQ]
  exact he₀ v

namespace GeneralLinearGroup

/-- Two elements of $`\operatorname{GL}_n(k_0)` that are conjugate in $`\operatorname{GL}_n(k')` for
a finite field extension $`k_0 \subseteq k'` are already conjugate in $`\operatorname{GL}_n(k_0)`.
-/
theorem isConj_of_isConj_map {γ₁ γ₂ : GL n k₀}
    (h : IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k'))) : IsConj γ₁ γ₂ := by
  obtain ⟨P, hP⟩ := isConj_iff.mp h
  have hPmul : (P : Matrix n n k') * (γ₁ : Matrix n n k₀).map (algebraMap k₀ k') =
      (γ₂ : Matrix n n k₀).map (algebraMap k₀ k') * (P : Matrix n n k') := by
    have h' := congrArg (fun u : GL n k' ↦ (u : Matrix n n k')) (eq_mul_inv_iff_mul_eq.mp hP.symm)
    simpa [mul_assoc] using h'.symm
  obtain ⟨Q, hQ⟩ := exists_gl_mul_eq_mul_of_map ⟨P, hPmul⟩
  exact isConj_iff.mpr ⟨Q, mul_inv_eq_iff_eq_mul.mpr (Units.ext hQ)⟩

/-- Two elements of $`\operatorname{GL}_n(k_0)` are conjugate in $`\operatorname{GL}_n(k')` for a
finite field extension $`k_0 \subseteq k'` if and only if they are already conjugate in
$`\operatorname{GL}_n(k_0)`. -/
theorem isConj_map_iff {γ₁ γ₂ : GL n k₀} :
    IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k')) ↔ IsConj γ₁ γ₂ :=
  ⟨isConj_of_isConj_map, fun h ↦ (GeneralLinearGroup.map (algebraMap k₀ k')).map_isConj h⟩

end GeneralLinearGroup

end Matrix
