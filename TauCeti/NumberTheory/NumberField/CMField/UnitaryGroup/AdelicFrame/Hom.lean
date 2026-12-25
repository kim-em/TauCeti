/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Kronecker
import scripts.DocRoles

set_option doc.verso true

/-!
# The space of maps between two hermitian spaces with an adelic frame

Let $`E` be a CM field, $`S = (J_S, x_S)` a hermitian space with an adelic frame of signs $`s` on a
finite index set $`n` and $`T = (J_T, x_T)` one of signs $`s'` on $`n'`
({name}`TauCeti.FramedHermitianSpace`). The maps from $`S` to $`T` are the $`n' \times n` matrices,
read as vectors indexed by the pairs $`(i, j)` (row, column). They form a hermitian space
$`\operatorname{Hom}(S, T)` with an adelic frame on $`n' \times n`: its Gram matrix is
$`J_T \otimes (J_S^{-1})^T`, its frame is $`x_T \otimes (x_S^{-1})^T`, componentwise at the infinite
and at the finite places, and its signs are $`(i, j) \mapsto s'_i s_j`
({forward_lean}`TauCeti.pairSigns s' s`), the row index $`i \in n'` being a coordinate of the target
and the column index $`j \in n` a coordinate of the source. The frame equations of
$`\operatorname{Hom}(S, T)` are the Kronecker products of those of $`T` with the inverse transposes
of those of $`S`.

The pair $`G(s) \times G(s')` of adelic unitary groups acts on $`\operatorname{Hom}(S, T)` by
$`x \mapsto h x g^{-1}`, which in the coordinates of $`n' \times n` is the Kronecker product
$`h \otimes (g^{-1})^T`; it preserves the form of signs $`(i, j) \mapsto s'_i s_j`, giving a
homomorphism $`G(s) \times G(s') \to G((i, j) \mapsto s'_i s_j)`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.hom` $`S` $`T`: the space $`\operatorname{Hom}(S, T)`.
* {forward}`TauCeti.FramedHermitianSpace.homScaling`: the point $`t = (x_T^*)^{-1} \otimes 1` of
  $`\operatorname{GL}_{n' \times p}(\mathbb{A})`, by archimedean and finite components, acting on
  adelic $`n' \times p` matrices.
* {forward}`TauCeti.adelicUnitaryGroup.onHom`: the homomorphism from $`G(s) \times G(s')` to
  $`G(\operatorname{pairSigns}(s', s))`, $`(g, h) \mapsto h \otimes (g^{-1})^T`, that is
  $`x \mapsto h x g^{-1}`.

## Main results

* {forward}`TauCeti.adelicUnitaryGroup.coe_onHom_fst`,
  {forward}`TauCeti.adelicUnitaryGroup.coe_onHom_snd`: the components of
  {forward}`TauCeti.adelicUnitaryGroup.onHom` $`(g, h)` are
  $`h_{\infty} \otimes (g_{\infty}^{-1})^T` and $`h_f \otimes (g_f^{-1})^T`.
* {forward}`TauCeti.FramedHermitianSpace.coe_inv_frame_fst_hom`,
  {forward}`TauCeti.FramedHermitianSpace.coe_inv_frame_snd_hom`: the inverse frame of
  $`\operatorname{Hom}(S, T)` is $`x_T^{-1} \otimes x_S^T`.
* {forward}`TauCeti.FramedHermitianSpace.mulVec_inv_frame_hom_mul_kronecker`,
  {forward}`TauCeti.FramedHermitianSpace.mulVec_inv_frame_hom_mul_map_kronecker`: read through this
  inverse frame, $`P \otimes Q^T` acts on adelic $`n' \times n` matrices as
  $`X \mapsto x_T^{-1} P X Q x_S`.
* {forward}`TauCeti.FramedHermitianSpace.smul_onHom_hom`: moving $`\operatorname{Hom}(S, T)` by
  $`x \mapsto h x g^{-1}` gives $`\operatorname{Hom}(S \cdot g, T \cdot h)`.
* {forward}`TauCeti.adelicUnitaryGroup.continuous_onHom`: the action is continuous.
* {forward}`TauCeti.adelicUnitaryGroup.coe_finitePart_onHom_ofFinite`: for finite points $`(1, k)`,
  $`(1, k')`, the finite part of $`x \mapsto k' x k^{-1}` is $`k' \otimes (k^{-1})^T`.
* {forward}`TauCeti.adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup`:
  for $`k, k' \in K_0`, $`x \mapsto k' x k^{-1}` lies in $`K_0`.
* {forward}`TauCeti.FramedHermitianSpace.rationalEmbedding_hom`,
  {forward}`TauCeti.FramedHermitianSpace.onHom_mem_rationalPoints_hom`: for rational points
  $`g \in \Gamma_S` and $`h \in \Gamma_T`, the action $`x \mapsto h x g^{-1}` is a rational point of
  $`\operatorname{Hom}(S, T)`.
* {forward}`TauCeti.adelicUnitaryGroup.det_onHom`: the determinant of $`x \mapsto h x g^{-1}` is
  $`(\det h)^{|n|} (\det g)^{-|n'|}`.
* {forward}`TauCeti.adelicUnitaryGroup.mul_mul_inv_apply_eq_sum_onHom_fst`,
  {forward}`TauCeti.adelicUnitaryGroup.mul_mul_inv_apply_eq_sum_onHom_snd`: on matrices read as
  vectors indexed by $`n' \times n`, these components act as $`X \mapsto h X g^{-1}`.
* {forward}`TauCeti.adelicUnitaryGroup.onHom_smul_adelicUncurry`: on the adelic vector of an adelic
  $`n' \times n` matrix $`X`, the action of $`(g, h)` is $`X \mapsto h X g^{-1}`, componentwise.

## Attribution

Adapted from the source's New.homSigns, the source's [New.stdForm\_homSigns][Defs-93], the source's
New.G.onHom and the source's New.Space.hom in [grh/src/Lib/Weil/DualPair/Defs.lean][Defs] of
grh-lean (https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over TauCeti's
{name}`TauCeti.FramedHermitianSpace`, {name}`TauCeti.adelicUnitaryGroup` and
{name}`Matrix.kroneckerHom_mem_unitaryGroupOf`.

{forward}`TauCeti.adelicUnitaryGroup.continuous_onHom` and
{forward}`TauCeti.adelicUnitaryGroup.det_onHom` are ported from the source's New.G.continuous_onHom
and the source's New.G.det_onHom in [src/Lib/Weil/DualPair/WeilAction.lean][WeilAction] of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis,
commit [bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). {forward}`TauCeti.FramedHermitianSpace.smul_onHom_hom` is the
frame form of the source's [New.coordMatrix\_rankOneMaps][KernelDecay-145] in
[src/Lib/Weil/DualPair/KernelDecay.lean][KernelDecay] of the same repository and commit.
{forward}`TauCeti.FramedHermitianSpace.homScaling` is the scaling of the source's
New.Exchange.adaptedHomBasis in [src/Lib/Weil/MixedModel/AdaptedSplitting.lean][AdaptedSplitting] of
the same repository and commit.

[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean
[Defs-93]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean#L93
[WeilAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[KernelDecay]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/KernelDecay.lean
[KernelDecay-145]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/KernelDecay.lean#L145
[AdaptedSplitting]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/AdaptedSplitting.lean
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

/-! # The space of maps -/

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- Over any ring receiving {lean}`E`, the image of the Gram matrix of a space times the image of
its inverse is $`1`. -/
private theorem map_gram_mul_map_inv {R : Type*} [CommRing R] (f : E →+* R)
    (S : FramedHermitianSpace E s) : S.gram.map f * S.gram⁻¹.map f = 1 :=
  GeneralLinearGroup.coe_map_mul_map_inv f S.isUnit_gram.unit

/-- Over any ring receiving {lean}`E`, a matrix times the image of the inverse of the Gram matrix of
a space times the image of the Gram matrix is the matrix: $`M J^{-1} J = M`. -/
theorem mul_inv_gram_map_mul_gram_map {R : Type*} [CommRing R] (φ : E →+* R)
    (S : FramedHermitianSpace E s) {a : Type*} (M : Matrix a n R) :
    M * S.gram⁻¹.map φ * S.gram.map φ = M := by
  rw [Matrix.mul_assoc, ← Matrix.map_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp S.isUnit_gram),
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.mul_one]

/-- The *space of maps* $`\operatorname{Hom}(S, T)` from a space {lean}`S` of signs {lean}`s` on
{lean}`n` to a space {lean}`T` of signs $`s'` on $`n'`: the $`n' \times n` matrices, indexed by the
pairs $`(i, j)`, with Gram matrix $`J_T \otimes (J_S^{-1})^T`, frame $`x_T \otimes (x_S^{-1})^T` at
the infinite and at the finite places, and signs $`(i, j) \mapsto s'_i s_j`. -/
def hom (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') :
    FramedHermitianSpace E (pairSigns s' s) where
  gram := T.gram ⊗ₖ S.gram⁻¹ᵀ
  frame := (GeneralLinearGroup.kroneckerHom
      (T.frame.1, GeneralLinearGroup.inverseTranspose S.frame.1),
    GeneralLinearGroup.kroneckerHom (T.frame.2, GeneralLinearGroup.inverseTranspose S.frame.2))
  star_mul_gram_mul_fst := by
    simp only [GeneralLinearGroup.coe_kroneckerHom]
    rw [map_kronecker, transpose_map,
      star_kronecker_mul_kronecker_mul_kronecker, T.star_mul_gram_mul_fst,
      GeneralLinearGroup.star_inverseTranspose_mul_transpose_mul_eq _ (map_gram_mul_map_inv _ S)
        (diagonal_intCast_units_mul_self s) S.star_mul_gram_mul_fst, diagonal_transpose,
      diagonal_pairSigns]
  star_mul_gram_mul_snd := by
    simp only [GeneralLinearGroup.coe_kroneckerHom]
    rw [map_kronecker, transpose_map,
      star_kronecker_mul_kronecker_mul_kronecker, T.star_mul_gram_mul_snd,
      GeneralLinearGroup.star_inverseTranspose_mul_transpose_mul_eq _ (map_gram_mul_map_inv _ S)
        (Matrix.mul_one 1) S.star_mul_gram_mul_snd, transpose_one, one_kronecker_one]

variable (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- The Gram matrix of $`\operatorname{Hom}(S, T)` is $`J_T \otimes (J_S^{-1})^T`. -/
@[simp]
theorem gram_hom : (S.hom T).gram = T.gram ⊗ₖ S.gram⁻¹ᵀ :=
  (rfl)

-- Not `@[simp]`: it would rewrite the frame before `coe_frame_fst_hom` and `coe_frame_snd_hom`
-- can fire.
/-- The frame of $`\operatorname{Hom}(S, T)` is $`x_T \otimes (x_S^{-1})^T` at the infinite and at
the finite places. -/
theorem frame_hom : (S.hom T).frame =
    (GeneralLinearGroup.kroneckerHom (T.frame.1, GeneralLinearGroup.inverseTranspose S.frame.1),
      GeneralLinearGroup.kroneckerHom (T.frame.2, GeneralLinearGroup.inverseTranspose S.frame.2)) :=
  (rfl)

/-- The infinite component of the frame of $`\operatorname{Hom}(S, T)` is
$`x_{T,\infty} \otimes (x_{S,\infty}^{-1})^T`. -/
@[simp]
theorem coe_frame_fst_hom :
    ((S.hom T).frame.1 : Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) =
      (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ
        ((S.frame.1⁻¹ : GL n (InfiniteAdeleRing E)) : Matrix n n (InfiniteAdeleRing E))ᵀ := by
  rw [hom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

/-- The finite component of the frame of $`\operatorname{Hom}(S, T)` is
$`x_{T,f} \otimes (x_{S,f}^{-1})^T`. -/
@[simp]
theorem coe_frame_snd_hom :
    ((S.hom T).frame.2 : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ ((S.frame.2⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])ᵀ := by
  rw [hom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

-- Not `@[simp]`: `simp` first rewrites the left side by `Matrix.coe_units_inv` and
-- `coe_frame_fst_hom`, so the lemma would never fire.
/-- The inverse of the infinite component of the frame of $`\operatorname{Hom}(S, T)` is
$`x_{T,\infty}^{-1} \otimes x_{S,\infty}^T`. -/
theorem coe_inv_frame_fst_hom :
    (((S.hom T).frame.1⁻¹ : GL (n' × n) (InfiniteAdeleRing E)) :
        Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) =
      ((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ
        (S.frame.1 : Matrix n n (InfiniteAdeleRing E))ᵀ := by
  rw [hom, ← map_inv, Prod.inv_mk, ← map_inv, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv]

-- Not `@[simp]`: `simp` first rewrites the left side by `Matrix.coe_units_inv` and
-- `coe_frame_snd_hom`, so the lemma would never fire.
/-- The inverse of the finite component of the frame of $`\operatorname{Hom}(S, T)` is
$`x_{T,f}^{-1} \otimes x_{S,f}^T`. -/
theorem coe_inv_frame_snd_hom :
    (((S.hom T).frame.2⁻¹ : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      ((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ (S.frame.2 : Matrix n n 𝔸ᶠ[E])ᵀ := by
  rw [hom, ← map_inv, Prod.inv_mk, ← map_inv, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose, inv_inv]

/-- *The Kronecker product in the frame of $`\operatorname{Hom}(S, T)`*: read through the inverse
frame $`x_T^{-1} \otimes x_S^T` of $`\operatorname{Hom}(S, T)`, the matrix $`P \otimes Q^T` acts on
adelic matrices as $`X \mapsto x_T^{-1} P X Q x_S`. -/
theorem mulVec_inv_frame_hom_mul_kronecker {a b : Type*} [Fintype a] [Fintype b]
    (P₁ : Matrix n' a (InfiniteAdeleRing E)) (Q₁ : Matrix b n (InfiniteAdeleRing E))
    (P₂ : Matrix n' a 𝔸ᶠ[E]) (Q₂ : Matrix b n 𝔸ᶠ[E])
    (X : Matrix a b (InfiniteAdeleRing E) × Matrix a b 𝔸ᶠ[E]) :
    (((((S.hom T).frame.1⁻¹ : GL (n' × n) _) : Matrix (n' × n) (n' × n) _) * (P₁ ⊗ₖ Q₁ᵀ)) *ᵥ
        (adelicUncurry E a b X).1,
      ((((S.hom T).frame.2⁻¹ : GL (n' × n) _) : Matrix (n' × n) (n' × n) _) * (P₂ ⊗ₖ Q₂ᵀ)) *ᵥ
        (adelicUncurry E a b X).2) =
      adelicUncurry E n' n
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * P₁ * X.1 * (Q₁ * (S.frame.1 : Matrix n n _)),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * P₂ * X.2 *
            (Q₂ * (S.frame.2 : Matrix n n _))) := by
  have h := adelicMulVec_kronecker_adelicUncurry
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * P₁) (Q₁ * (S.frame.1 : Matrix n n _))ᵀ
    (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * P₂) (Q₂ * (S.frame.2 : Matrix n n _))ᵀ X
  simp only [Prod.adelicMulVec_apply, transpose_transpose] at h
  -- `(x_T⁻¹ ⊗ x_Sᵀ) (P ⊗ Qᵀ) = (x_T⁻¹ P) ⊗ (Q x_S)ᵀ`.
  rw [coe_inv_frame_fst_hom, coe_inv_frame_snd_hom, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← transpose_mul, ← transpose_mul, h]

/-- The rational matrix $`P \otimes Q^T`, read through the inverse frame $`x_T^{-1} \otimes x_S^T`
of $`\operatorname{Hom}(S, T)`, acts on adelic matrices as $`X \mapsto x_T^{-1} P X Q x_S`. -/
theorem mulVec_inv_frame_hom_mul_map_kronecker {a b : Type*} [Fintype a] [Fintype b]
    (P : Matrix n' a E) (Q : Matrix b n E)
    (X : Matrix a b (InfiniteAdeleRing E) × Matrix a b 𝔸ᶠ[E]) :
    ((((S.hom T).frame.1 : Matrix (n' × n) (n' × n) _)⁻¹ * (P ⊗ₖ Qᵀ).map (algebraMap E _)) *ᵥ
        (adelicUncurry E a b X).1,
      (((S.hom T).frame.2 : Matrix (n' × n) (n' × n) _)⁻¹ * (P ⊗ₖ Qᵀ).map (algebraMap E _)) *ᵥ
        (adelicUncurry E a b X).2) =
      adelicUncurry E n' n
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * P.map (algebraMap E _) * X.1 *
            (Q.map (algebraMap E _) * (S.frame.1 : Matrix n n _)),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * P.map (algebraMap E _) * X.2 *
            (Q.map (algebraMap E _) * (S.frame.2 : Matrix n n _))) := by
  rw [← coe_units_inv (S.hom T).frame.1, ← coe_units_inv (S.hom T).frame.2, map_kronecker,
    map_kronecker, transpose_map, transpose_map, mulVec_inv_frame_hom_mul_kronecker]

/-! # The scaling of a space of maps -/

section HomScaling

variable {p : Type*} [Fintype p] [DecidableEq p]

variable (p) in
/-- The *scaling of the space of maps* $`t = (x_T^*)^{-1} \otimes 1` in
$`\operatorname{GL}_{n' \times p}(\mathbb{A})`, by archimedean and finite components. -/
def homScaling : GL (n' × p) (InfiniteAdeleRing E) × GL (n' × p) 𝔸ᶠ[E] :=
  (GeneralLinearGroup.kroneckerHom ((star T.frame.1)⁻¹, 1),
    GeneralLinearGroup.kroneckerHom ((star T.frame.2)⁻¹, 1))

/-- The scaling $`t = (x_T^*)^{-1} \otimes 1` is the pair of Kronecker products of $`(x_T^*)^{-1}`
with $`1`. -/
theorem homScaling_def : T.homScaling p =
    (GeneralLinearGroup.kroneckerHom ((star T.frame.1)⁻¹, 1),
      GeneralLinearGroup.kroneckerHom ((star T.frame.2)⁻¹, 1)) :=
  (rfl)

/-- The archimedean component of the inverse of the scaling $`t = (x_T^*)^{-1} \otimes 1` is
$`x_{T,\infty}^* \otimes 1`. -/
theorem coe_inv_homScaling_fst :
    (((T.homScaling p).1⁻¹ : GL (n' × p) (InfiniteAdeleRing E)) :
        Matrix (n' × p) (n' × p) (InfiniteAdeleRing E)) =
      star (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, ← map_inv, Prod.inv_mk, inv_inv, inv_one, GeneralLinearGroup.coe_kroneckerHom,
    Units.coe_star, Units.val_one]

/-- The finite component of the inverse of the scaling $`t = (x_T^*)^{-1} \otimes 1` is
$`x_{T,f}^* \otimes 1`. -/
theorem coe_inv_homScaling_snd :
    (((T.homScaling p).2⁻¹ : GL (n' × p) 𝔸ᶠ[E]) : Matrix (n' × p) (n' × p) 𝔸ᶠ[E]) =
      star (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, ← map_inv, Prod.inv_mk, inv_inv, inv_one, GeneralLinearGroup.coe_kroneckerHom,
    Units.coe_star, Units.val_one]

/-- The archimedean component of the scaling $`t = (x_T^*)^{-1} \otimes 1`. -/
@[simp]
theorem coe_homScaling_fst :
    (((T.homScaling p).1 : GL (n' × p) (InfiniteAdeleRing E)) :
        Matrix (n' × p) (n' × p) (InfiniteAdeleRing E)) =
      (star (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)))⁻¹ ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, GeneralLinearGroup.coe_kroneckerHom, coe_units_inv, Units.coe_star,
    Units.val_one]

/-- The finite component of the scaling $`t = (x_T^*)^{-1} \otimes 1`. -/
@[simp]
theorem coe_homScaling_snd :
    (((T.homScaling p).2 : GL (n' × p) 𝔸ᶠ[E]) : Matrix (n' × p) (n' × p) 𝔸ᶠ[E]) =
      (star (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]))⁻¹ ⊗ₖ (1 : Matrix p p _) := by
  rw [homScaling_def, GeneralLinearGroup.coe_kroneckerHom, coe_units_inv, Units.coe_star,
    Units.val_one]

end HomScaling

end FramedHermitianSpace

/-! # The action of a pair of adelic unitary groups on the space of maps -/

namespace adelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ)

/-- The pair
$`((g_{\infty}, g_f), (h_{\infty}, h_f)) \mapsto (h_{\infty} \otimes (g_{\infty}^{-1})^T, h_f \otimes (g_f^{-1})^T)`
of Kronecker products, on pairs of adelic matrices. -/
private def onHomGL :
    (GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) × (GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) →*
      GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E] where
  toFun p := (GeneralLinearGroup.kroneckerHom (p.2.1, GeneralLinearGroup.inverseTranspose p.1.1),
    GeneralLinearGroup.kroneckerHom (p.2.2, GeneralLinearGroup.inverseTranspose p.1.2))
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one, Prod.mk_one_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, ← Prod.mk_mul_mk]

/-- The *action of $`G(s) \times G(s')` on the space of maps*: the homomorphism from
$`G(s) \times G(s')` to $`G(\operatorname{pairSigns}(s', s))` sending $`(g, h)` to
$`h \otimes (g^{-1})^T`, componentwise at the infinite and at the finite places, which in the
coordinates of $`n' \times n` matrices is $`x \mapsto h x g^{-1}`. -/
def onHom : adelicUnitaryGroup E s × adelicUnitaryGroup E s' →*
    adelicUnitaryGroup E (pairSigns s' s) :=
  ((onHomGL E).comp ((adelicUnitaryGroup E s).subtype.prodMap
    (adelicUnitaryGroup E s').subtype)).codRestrict _ fun p ↦ by
    refine ⟨?_, ?_⟩
    · have h := kroneckerHom_mem_unitaryGroupOf p.2.property.1
        (inverseTranspose_mem_unitaryGroupOf
          (diagonal_intCast_units_mul_self (R := InfiniteAdeleRing E) s) p.1.property.1)
      rwa [diagonal_transpose, ← diagonal_pairSigns] at h
    · have h := kroneckerHom_mem_unitaryGroupOf (unitaryGroupOf_one.ge p.2.property.2)
        (inverseTranspose_mem_unitaryGroupOf (Matrix.mul_one 1)
          (unitaryGroupOf_one.ge p.1.property.2))
      rw [transpose_one, one_kronecker_one, unitaryGroupOf_one] at h
      exact h

variable {E s s'}

/-- The value of {name}`onHom` at $`(g, h)` is
$`(h_{\infty} \otimes (g_{\infty}^{-1})^T, h_f \otimes (g_f^{-1})^T)`, as Kronecker products of
invertible matrices. -/
theorem coe_onHom (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]) =
      (GeneralLinearGroup.kroneckerHom ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1,
          GeneralLinearGroup.inverseTranspose (p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1),
        GeneralLinearGroup.kroneckerHom ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2,
          GeneralLinearGroup.inverseTranspose (p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2)) :=
  (rfl)

/-- The infinite component of {forward}`TauCeti.adelicUnitaryGroup.onHom` $`(g, h)` is the matrix
$`h_{\infty} \otimes (g_{\infty}^{-1})^T`. -/
@[simp]
theorem coe_onHom_fst (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).1 :
        GL (n' × n) (InfiniteAdeleRing E)) : Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) =
      ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) ⊗ₖ
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _)ᵀ := by
  rw [coe_onHom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

/-- The finite component of {forward}`TauCeti.adelicUnitaryGroup.onHom` $`(g, h)` is the matrix
$`h_f \otimes (g_f^{-1})^T`. -/
@[simp]
theorem coe_onHom_snd (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).2 :
        GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) ⊗ₖ
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)ᵀ := by
  rw [coe_onHom, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]

/-- $`x \mapsto h x g^{-1}` for finite points $`g = (1, k)`, $`h = (1, k')` has archimedean part
$`1`. -/
@[simp]
theorem infinitePart_onHom_ofFinite (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    infinitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) = 1 :=
  Subtype.ext <| Units.ext <| by simp

/-- $`x \mapsto h x g^{-1}` for finite points $`g = (1, k)`, $`h = (1, k')` is the finite point
$`(1, k_0)`, where $`k_0` is its finite part. -/
@[simp]
theorem ofFinite_finitePart_onHom_ofFinite (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    ofFinite E (pairSigns s' s)
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k'))) =
      onHom E s s' (ofFinite E s k, ofFinite E s' k') := by
  conv_rhs => rw [← ofFinite_finitePart_mul_ofInfinite_infinitePart (onHom E s s' _)]
  rw [infinitePart_onHom_ofFinite, map_one, mul_one]

/-- The finite part of $`x \mapsto h x g^{-1}` for finite points $`g = (1, k)`, $`h = (1, k')` is
the matrix $`k' \otimes (k^{-1})^T`. -/
theorem coe_finitePart_onHom_ofFinite (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') :
    ((finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) :
        GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      ((k' : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ
        (((k⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])ᵀ := by
  rw [coe_finitePart, coe_onHom_snd, coe_ofFinite, coe_ofFinite, InvMemClass.coe_inv]

/-- $`x \mapsto h x g^{-1}` for integral finite points $`g = (1, k)`, $`h = (1, k')`,
$`k, k' \in K_0`, is integral: its finite part $`k' \otimes (k^{-1})^T` lies in $`K_0`. -/
theorem finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup
    {k : finiteAdelicUnitaryGroup E n} (hk : k ∈ integralAdelicUnitaryGroup E n)
    {k' : finiteAdelicUnitaryGroup E n'} (hk' : k' ∈ integralAdelicUnitaryGroup E n') :
    finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) ∈
      integralAdelicUnitaryGroup E (n' × n) := by
  refine mem_integralAdelicUnitaryGroup_iff.2 fun i j ↦ ?_
  rw [coe_finitePart_onHom_ofFinite, kronecker_apply, transpose_apply]
  exact mul_mem (mem_integralAdelicUnitaryGroup_iff.1 hk' _ _)
    (mem_integralAdelicUnitaryGroup_iff.1 (inv_mem hk) _ _)

/-- $`x \mapsto h x g^{-1}` for real points $`g = (x, 1)`, $`h = (y, 1)` has finite part $`1`. -/
@[simp]
theorem finitePart_onHom_ofInfinite (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s') :
    finitePart E (pairSigns s' s) (onHom E s s' (ofInfinite E s x, ofInfinite E s' y)) = 1 :=
  Subtype.ext <| Units.ext <| by simp

/-- The homomorphism $`(g, h) \mapsto (x \mapsto h x g^{-1})` from $`G(s) \times G(s')` to
$`G(\operatorname{pairSigns}(s', s))` is continuous. -/
@[fun_prop]
theorem continuous_onHom : Continuous (onHom E s s') := by
  -- Both components of `onHom (g, h)` are `h ⊗ (g⁻¹)ᵀ`, at the infinite and the finite places.
  have h₁ : Continuous fun p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' ↦
      (p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) := continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous fun p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' ↦
      (p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) := continuous_subtypeVal.comp continuous_snd
  exact Continuous.subtype_mk
    ((GeneralLinearGroup.continuous_kroneckerHom.comp
        (h₂.fst.prodMk (GeneralLinearGroup.continuous_inverseTranspose.comp h₁.fst))).prodMk
      (GeneralLinearGroup.continuous_kroneckerHom.comp
        (h₂.snd.prodMk (GeneralLinearGroup.continuous_inverseTranspose.comp h₁.snd)))) _

/-- The determinant of $`x \mapsto h x g^{-1}` on $`n' \times n` matrices is
$`(\det h)^{|n|} (\det g)^{-|n'|}`. -/
theorem det_onHom (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    det E (pairSigns s' s) (onHom E s s' p) =
      det E s' p.2 ^ Fintype.card n * (det E s p.1)⁻¹ ^ Fintype.card n' := by
  -- Compare the infinite and the finite components, where `det (A ⊗ B) = det A ^ |n| det B ^ |n′|`.
  rw [← map_inv]
  have h₁ : Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
      (det E (pairSigns s' s) (onHom E s s' p) : IdeleGroup (𝓞 E) E) =
        Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
          ((det E s' p.2 ^ Fintype.card n * det E s p.1⁻¹ ^ Fintype.card n' :
            normOneIdeles (maximalRealSubfield E) E) : IdeleGroup (𝓞 E) E) := by
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow, map_mul, map_pow, units_map_fst_det]
    ext1
    simp [coe_onHom_fst, det_kronecker, det_transpose]
  have h₂ : IdeleGroup.toFiniteIdele (𝓞 E) E
      (det E (pairSigns s' s) (onHom E s s' p) : IdeleGroup (𝓞 E) E) =
        IdeleGroup.toFiniteIdele (𝓞 E) E
          ((det E s' p.2 ^ Fintype.card n * det E s p.1⁻¹ ^ Fintype.card n' :
            normOneIdeles (maximalRealSubfield E) E) : IdeleGroup (𝓞 E) E) := by
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow, map_mul, map_pow, toFiniteIdele_det]
    ext1
    simp [coe_onHom_snd, det_kronecker, det_transpose]
  refine Subtype.ext (Units.ext (Prod.ext (congrArg Units.val h₁) ?_))
  rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, h₂]

/-- At the infinite places, {forward}`TauCeti.adelicUnitaryGroup.onHom` $`(g, h)` acts on an
$`n' \times n` matrix {lean}`X`, read as the vector $`(i, j) \mapsto X i j`, as
$`X \mapsto h_{\infty} X g_{\infty}^{-1}`. -/
theorem mul_mul_inv_apply_eq_sum_onHom_fst (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n (InfiniteAdeleRing E)) (i : n') (j : n) :
    ((((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * X *
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _) :
          Matrix n' n (InfiniteAdeleRing E))) i j =
      ∑ k : n' × n,
        ((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).1 :
          Matrix (n' × n) (n' × n) _) (i, j) k * X k.1 k.2 := by
  rw [coe_onHom_fst, mul_mul_apply_eq_sum_kronecker_transpose]

/-- At the finite places, {forward}`TauCeti.adelicUnitaryGroup.onHom` $`(g, h)` acts on an
$`n' \times n` matrix {lean}`X`, read as the vector $`(i, j) \mapsto X i j`, as
$`X \mapsto h_f X g_f^{-1}`. -/
theorem mul_mul_inv_apply_eq_sum_onHom_snd (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n 𝔸ᶠ[E]) (i : n') (j : n) :
    ((((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * X *
        (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _) :
          Matrix n' n 𝔸ᶠ[E])) i j =
      ∑ k : n' × n,
        ((onHom E s s' p : GL (n' × n) (InfiniteAdeleRing E) × GL (n' × n) 𝔸ᶠ[E]).2 :
          Matrix (n' × n) (n' × n) _) (i, j) k * X k.1 k.2 := by
  rw [coe_onHom_snd, mul_mul_apply_eq_sum_kronecker_transpose]

/-- On the adelic vector of an adelic $`n' \times n` matrix {lean}`X`, the action
$`x \mapsto h x g^{-1}` of $`(g, h)` is $`X \mapsto h X g^{-1}`, componentwise. -/
theorem onHom_smul_adelicUncurry (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
    onHom E s s' p • adelicUncurry E n' n X = adelicUncurry E n' n
      (((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * X.1 *
          (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _),
        ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * X.2 *
          (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)) := by
  have h := adelicMulVec_kronecker_adelicUncurry
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _)ᵀ
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)ᵀ X
  rw [Prod.adelicMulVec_apply, transpose_transpose, transpose_transpose] at h
  rw [smul_eq_mulVec, coe_onHom_fst, coe_onHom_snd, h]

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- *Moving the space of maps.* Moving $`\operatorname{Hom}(S, T)` by $`x \mapsto h x g^{-1}` gives
the space of maps between the moved spaces:
$`\operatorname{Hom}(S, T) \cdot (h \otimes (g^{-1})^T) = \operatorname{Hom}(S \cdot g, T \cdot h)`.
-/
theorem smul_onHom_hom (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    MulOpposite.op (adelicUnitaryGroup.onHom E s s' p) • S.hom T =
      (MulOpposite.op p.1 • S).hom (MulOpposite.op p.2 • T) := by
  -- Both frames are values of the homomorphism `(a, b) ↦ a ⊗ (b⁻¹)ᵀ`, at `(x_T h, x_S g)`.
  refine FramedHermitianSpace.ext (by simp only [hom, gram_smul]) ?_
  rw [frame_smul, MulOpposite.unop_op, adelicUnitaryGroup.coe_onHom]
  simp only [hom, frame_smul, MulOpposite.unop_op, Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul,
    ← map_mul]

/-- *Rational points of the space of maps.* If $`k \in U(J_T \otimes (J_S^{-1})^T)` is the Kronecker
product $`\gamma' \otimes (\gamma^{-1})^T` of $`\gamma \in U(J_S)` and $`\gamma' \in U(J_T)`, its
rational embedding is the action $`x \mapsto h x g^{-1}` of the rational embeddings $`g` of
{lean}`γ` and $`h` of $`\gamma'`. -/
theorem rationalEmbedding_hom {k : unitaryGroupOf (S.hom T).gram} {γ : unitaryGroupOf S.gram}
    {γ' : unitaryGroupOf T.gram}
    (hk : (k : GL (n' × n) E) =
      GeneralLinearGroup.kroneckerHom ((γ' : GL n' E), GeneralLinearGroup.inverseTranspose γ)) :
    (S.hom T).rationalEmbedding k =
      adelicUnitaryGroup.onHom E s s' (S.rationalEmbedding γ, T.rationalEmbedding γ') := by
  -- `GeneralLinearGroup.map_eq_unitsMap` puts the entrywise maps in the `Units.map` form of
  -- `GeneralLinearGroup.map_inverseTranspose` and `RingHom.map_kroneckerHom`.
  -- Both sides are values of the homomorphism `(a, b) ↦ a ⊗ (b⁻¹)ᵀ`.
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
  simp only [coe_rationalEmbedding, frame_hom, hk, adelicUnitaryGroup.coe_onHom,
    GeneralLinearGroup.map_eq_unitsMap, RingHom.map_kroneckerHom,
    GeneralLinearGroup.map_inverseTranspose, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

/-- The action $`x \mapsto h x g^{-1}` of rational points $`g \in \Gamma_S` and $`h \in \Gamma_T` is
a rational point of $`\operatorname{Hom}(S, T)`. -/
theorem onHom_mem_rationalPoints_hom {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    (hg : g ∈ S.rationalPoints) (hh : h ∈ T.rationalPoints) :
    adelicUnitaryGroup.onHom E s s' (g, h) ∈ (S.hom T).rationalPoints := by
  rw [rationalPoints_def] at hg hh ⊢
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hg
  obtain ⟨γ', rfl⟩ := MonoidHom.mem_range.1 hh
  have hSK := S.gram.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit_gram)
  exact ⟨unitaryGroupOf.dualPairHom hSK (γ, γ'),
    rationalEmbedding_hom S T (unitaryGroupOf.coe_dualPairHom hSK (γ, γ'))⟩

end FramedHermitianSpace

end TauCeti
