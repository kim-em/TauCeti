/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix.OrthoIntegral
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The induced splitting of a space of maps

Let $`D = (k, l, \iota)` be an isotropic splitting of a framed hermitian space $`V = (J, x)` of
signs $`s` on $`n` over $`V_0 = (J_0, x_0)` of signs $`s_0` on $`n_0`, along $`p`, and let
$`T = (J_T, x_T)` be a framed hermitian space of signs $`s'` on $`n'`. The splitting induces a
splitting of the space of maps $`\operatorname{Hom}(V, T)` over $`\operatorname{Hom}(V_0, T)`
({name}`TauCeti.IsotropicSplitting.kroneckerSource`).

Adelic vectors of $`\operatorname{Hom}(V, T)` are adelic $`n' \times n` matrices, by their
archimedean and finite components, in the frame coordinates of $`\operatorname{Hom}(V, T)`
({name}`TauCeti.adelicUncurry`).

## Main definitions

* {forward}`TauCeti.IsotropicSplitting.homSource`: the induced splitting of
  $`\operatorname{Hom}(V, T)` over $`\operatorname{Hom}(V_0, T)`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.homSource_lVec`,
  {forward}`TauCeti.IsotropicSplitting.homSource_kVec`,
  {forward}`TauCeti.IsotropicSplitting.homSource_coreVec`: the adelic vectors of the induced
  splitting are the maps $`X \operatorname{kCoord} x`, $`Z \operatorname{lCoord} x` and
  $`W x_0^{-1} \iota\mathrm{Coord}\, x`.
* {forward}`TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicUncurry_frame_mul`: read
  through the frame of $`T`, the Heisenberg datum of the standard signs on
  $`\mathbb{A}^{n' \times p}` is the datum of the signs $`(i, c) \mapsto s'_i`.
* {forward}`TauCeti.IsotropicSplitting.adelicFramesAt_homSource_one_homScaling`: the adelic frames
  of the induced splitting at the point $`1` scaled by $`t = (x_T^*)^{-1} \otimes 1`
  ({name}`TauCeti.FramedHermitianSpace.homScaling`, a point of
  $`\operatorname{GL}_{n' \times p}(\mathbb{A})`) are the Kronecker products of the identity with
  the transposed coordinates of the adelic frames of $`D`, except for the archimedean $`k` block
  (the $`\operatorname{lCoord}^T` block), which is
  $`\operatorname{diag}(s') \otimes \operatorname{lCoord}_\infty^T`.
* {forward}`TauCeti.IsotropicSplitting.adelicFramesAt_homSource_one_homScaling_snd_map_mulVec`: read
  through a ring map $`\pi` to a commutative ring, these finite frames take $`(z, w, y)` to the
  matrix $`z \operatorname{kCoord} + y\, \iota\mathrm{Coord} + w \operatorname{lCoord}` of the
  coordinates of the finite frames of $`D`.
* {forward}`TauCeti.IsotropicSplitting.isAdapted_homSource`: if $`D` is base-adapted, the induced
  splitting is adapted at the point $`1` to $`t`.
* {forward}`TauCeti.IsotropicSplitting.onHom_smul_homSource_kVec`,
  {forward}`TauCeti.IsotropicSplitting.exists_onHom_smul_homSource_coreVec`: if $`g` acts on the
  $`k`-vectors of $`D` by $`m` and on the core vectors by $`g_0` modulo $`k`-vectors, then $`(g, h)`
  acts on the $`k`-vectors $`x^{-1} k (J_T x_T Z) = Z \operatorname{lCoord} x` of
  $`\operatorname{Hom}(V, T)` by $`Z \mapsto h Z m^*` and on its core vectors by $`(g_0, h)` modulo
  $`k`-vectors.
* {forward}`TauCeti.IsotropicSplitting.exists_onHom_smul_homSource_kVec`: $`(g, h)` then maps the
  frame $`k` of the induced splitting to $`k M` with
  $`\det M = (\det h)^{|p|} \operatorname{conj}(\det m)^{|n'|}`.

## References

Ported from the source's definition homSource, the source's lemma on the adelic k-vectors of
homSource, the source's lemma on the adelic l-vectors of homSource, the source's lemma on the adelic
core vectors of homSource and the action computations in the proof of
[New.Space.Splitting.homSource_zeroTerm_pairWeil][MixedModel-309] in
[src/Lib/Weil/DualPair/MixedModel.lean][MixedModel], and from the source's definition
adaptedHomBasis, the source's lemma on the frames of homSource and the source's lemma that homSource
is adapted in [src/Lib/Weil/MixedModel/AdaptedSplitting.lean][AdaptedSplitting], of the community
Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean).

[MixedModel]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/MixedModel.lean
[MixedModel-309]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/MixedModel.lean#L309
[AdaptedSplitting]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/AdaptedSplitting.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n' p : Type*} [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')

/-- *The Heisenberg datum on the vectors $`x_T Z`*: the datum $`\beta_1` of the standard signs on
$`\mathbb{A}^{n' \times p}` at $`x_T Z` and $`J_T x_T Z'` is the datum of the signs
$`(i, c) \mapsto s'_i` at {lean}`Z` and $`Z'`, for any skew-adjoint $`t \in E`. -/
theorem adelicHeisenbergDatum_adelicUncurry_frame_mul (t : E) (ht : t ∈ skewAdjoint E)
    (Z Z' : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × p) t ht 1
        (adelicUncurry E n' p
          ((T.frame.1 : Matrix n' n' _) * Z.1, (T.frame.2 : Matrix n' n' _) * Z.2))
        (adelicUncurry E n' p (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z'.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z'.2)) =
      adelicHeisenbergDatum (n' × p) t ht (pairSigns s' 1)
        (adelicUncurry E n' p Z) (adelicUncurry E n' p Z') := by
  rw [adelicUncurry_mul, adelicUncurry_mul]
  refine adelicHeisenbergDatum_adelicMulVec _ _ ?_ ?_ _ _
  · rw [diagonal_pairSigns]
    simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one,
      conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, conjTranspose_mul,
      ← conjTranspose_map _ (fun r ↦ algebraMap_star_comm r), T.isHermitian_gram.eq]
    rw [← star_eq_conjTranspose, T.star_mul_gram_mul_fst]
  · simp only [conjTranspose_kronecker, ← mul_kronecker_mul,
      conjTranspose_one, Matrix.one_mul, conjTranspose_mul,
      ← conjTranspose_map _ (fun r ↦ algebraMap_star_comm r), T.isHermitian_gram.eq]
    rw [← star_eq_conjTranspose, T.star_mul_gram_mul_snd, one_kronecker_one]

end FramedHermitianSpace

namespace IsotropicSplitting

open FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

/-! ### The induced splittings -/

/-- The splitting of the space of maps $`\operatorname{Hom}(V, T)` over
$`\operatorname{Hom}(V_0, T)` along $`n' \times p` induced by a splitting {lean}`D` of {lean}`V`
over {lean}`V₀`: the frame {name}`k` consists of the maps
$`Z \mapsto J_T^{-1} Z \operatorname{lCoord}`, the frame {name}`l` of the maps
$`Z \mapsto Z \operatorname{kCoord}`, and the core embedding is $`W \mapsto W \iota\mathrm{Coord}`.
-/
def homSource : IsotropicSplitting (V.hom T).gram (V₀.hom T).gram (n' × p) :=
  (D.kroneckerSource T.isHermitian_gram T.isUnit_gram).copy (gram_hom V T) (gram_hom V₀ T)

/-- The frame {name}`k` of the induced splitting of $`\operatorname{Hom}(V, T)` is
$`J_T^{-1} \otimes \operatorname{lCoord}^T`. -/
@[simp] theorem homSource_k : (D.homSource T).k = T.gram⁻¹ ⊗ₖ D.lCoordᵀ := by
  rw [homSource, copy_k, kroneckerSource_k]

/-- The frame {name}`l` of the induced splitting of $`\operatorname{Hom}(V, T)` is
$`1 \otimes \operatorname{kCoord}^T`. -/
@[simp] theorem homSource_l : (D.homSource T).l = 1 ⊗ₖ D.kCoordᵀ := by
  rw [homSource, copy_l, kroneckerSource_l]

/-- The core embedding of the induced splitting of $`\operatorname{Hom}(V, T)` is
$`1 \otimes \iota\mathrm{Coord}^T`. -/
@[simp] theorem homSource_ι : (D.homSource T).ι = 1 ⊗ₖ D.ιCoordᵀ := by
  rw [homSource, copy_ι, kroneckerSource_ι]

/-- The coordinate {name}`kCoord` of the induced splitting of $`\operatorname{Hom}(V, T)` is
$`J_T \otimes l^T`. -/
@[simp] theorem homSource_kCoord : (D.homSource T).kCoord = T.gram ⊗ₖ D.lᵀ := by
  rw [kCoord_def, homSource_l, gram_hom, ← kroneckerSource_l D T.isHermitian_gram T.isUnit_gram,
    ← kCoord_def, kroneckerSource_kCoord]

/-- The coordinate {name}`lCoord` of the induced splitting of $`\operatorname{Hom}(V, T)` is
$`1 \otimes k^T`. -/
@[simp] theorem homSource_lCoord : (D.homSource T).lCoord = 1 ⊗ₖ D.kᵀ := by
  rw [lCoord_def, homSource_k, gram_hom, ← kroneckerSource_k D T.isHermitian_gram T.isUnit_gram,
    ← lCoord_def, kroneckerSource_lCoord]

/-- The coordinate {name}`ιCoord` of the induced splitting of $`\operatorname{Hom}(V, T)` is
$`1 \otimes \iota^T`. -/
@[simp] theorem homSource_ιCoord : (D.homSource T).ιCoord = 1 ⊗ₖ D.ιᵀ := by
  rw [ιCoord_def, homSource_ι, gram_hom, gram_hom,
    ← kroneckerSource_ι D T.isHermitian_gram T.isUnit_gram, ← ιCoord_def, kroneckerSource_ιCoord]

/-! ### The adelic vectors of the induced splitting of $`\operatorname{Hom}(V, T)` -/

/-- The vector $`x^{-1} l \xi` of the induced splitting of $`\operatorname{Hom}(V, T)` at
$`\xi = x_T X` is the map $`X \operatorname{kCoord} x`. -/
theorem homSource_lVec (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    (D.homSource T).lVec (adelicUncurry E n' p
        ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2)) =
      adelicUncurry E n' n (X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))) := by
  rw [lVec_apply, infiniteSplitting_l, finiteSplitting_l, homSource_l,
    mulVec_inv_frame_hom_mul_map_kronecker]
  -- `x_T⁻¹ (x_T X) = X`.
  simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- The vector $`x^{-1} k b` of the induced splitting of $`\operatorname{Hom}(V, T)` at
$`b = J_T x_T Z` is the map $`Z \operatorname{lCoord} x`. -/
theorem homSource_kVec (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2)) =
      adelicUncurry E n' n (Z.1 * (D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        Z.2 * (D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))) := by
  rw [kVec_apply, infiniteSplitting_k, finiteSplitting_k, homSource_k,
    mulVec_inv_frame_hom_mul_map_kronecker]
  -- `x_T⁻¹ J_T⁻¹ (J_T x_T Z) = Z`.
  simp only [← Matrix.mul_assoc, mul_inv_gram_map_mul_gram_map, Units.inv_mul, Matrix.one_mul]

/-- The vector $`x^{-1} \iota x_0 W` of the core of the induced splitting of
$`\operatorname{Hom}(V, T)` is the map $`W x_0^{-1} \iota\mathrm{Coord}\, x`. -/
theorem homSource_coreVec (Y : Matrix n' n₀ (InfiniteAdeleRing E) × Matrix n' n₀ 𝔸ᶠ[E]) :
    (D.homSource T).coreVec (adelicUncurry E n' n₀ Y) =
      adelicUncurry E n' n (Y.1 * ((V₀.frame.1 : Matrix n₀ n₀ _)⁻¹ *
          D.ιCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        Y.2 * ((V₀.frame.2 : Matrix n₀ n₀ _)⁻¹ * D.ιCoord.map (algebraMap E _) *
          (V.frame.2 : Matrix n n _))) := by
  rw [coreVec_apply, infiniteSplitting_ι, finiteSplitting_ι, homSource_ι,
    ← coe_units_inv (V.hom T).frame.1, ← coe_units_inv (V.hom T).frame.2,
    coe_frame_fst_hom V₀ T, coe_frame_snd_hom V₀ T, map_kronecker, map_kronecker, transpose_map,
    transpose_map,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
  -- `(1 ⊗ ιCoordᵀ) (x_T ⊗ (x₀⁻¹)ᵀ) = x_T ⊗ (x₀⁻¹ ιCoord)ᵀ`.
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← transpose_mul, ← transpose_mul, Matrix.one_mul,
    Matrix.one_mul]
  rw [mulVec_inv_frame_hom_mul_kronecker]
  simp only [← coe_units_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-! ### The induced splitting of a base-adapted splitting -/

/-- *The frames of the induced splitting seen from $`1` and scaled by $`t = (x_T^*)^{-1} \otimes 1`*
are the transposed coordinates of the adelic frames of {lean}`D`:
$`1 \otimes \operatorname{kCoord}_\infty^T`,
$`\operatorname{diag}(s') \otimes \operatorname{lCoord}_\infty^T` and
$`1 \otimes \iota\mathrm{Coord}_\infty^T` at the infinite places, and
$`1 \otimes \operatorname{kCoord}_f^T`, $`1 \otimes \operatorname{lCoord}_f^T` and
$`1 \otimes \iota\mathrm{Coord}_f^T` at the finite places. -/
theorem adelicFramesAt_homSource_one_homScaling :
    (D.homSource T).adelicFramesAt 1 (T.homScaling p) =
      (fromCols (fromCols ((1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ D.infiniteSplitting.kCoordᵀ)
          ((diagonal fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) ⊗ₖ
            D.infiniteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ D.infiniteSplitting.ιCoordᵀ),
        fromCols (fromCols ((1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ D.finiteSplitting.kCoordᵀ)
          ((1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ D.finiteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ D.finiteSplitting.ιCoordᵀ)) := by
  -- `x_T⁻¹ J_T⁻¹ (x_T*)⁻¹` is `diag(s′)` at the infinite places and `1` at the finite places, in
  -- the form `simp` reaches.
  have hC_inf := T.inv_frame_fst_mul_inv_gram_map_mul_inv_star
  have hC_fin := T.inv_frame_snd_mul_inv_gram_map_mul_inv_star
  rw [Matrix.mul_assoc, star_eq_conjTranspose] at hC_inf hC_fin
  refine Prod.ext ?_ ?_
  on_goal 1 =>
    rw [adelicFramesAt_fst, adelicFrames_fst, frameScaling_def, coe_inv_homScaling_fst,
      coe_homScaling_fst, coe_inv_frame_fst_hom, coe_frame_fst_hom, homSource_l, homSource_k,
      homSource_ι, infiniteSplitting_kCoord, infiniteSplitting_lCoord, infiniteSplitting_ιCoord]
  on_goal 2 =>
    rw [adelicFramesAt_snd, adelicFrames_snd, frameScaling_def, coe_inv_homScaling_snd,
      coe_homScaling_snd, coe_inv_frame_snd_hom, coe_frame_snd_hom, homSource_l, homSource_k,
      homSource_ι, finiteSplitting_kCoord, finiteSplitting_lCoord, finiteSplitting_ιCoord]
  -- The same block calculation at both places.
  all_goals simp only [inv_one, OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, Units.val_one,
    Matrix.one_mul, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
    map_kronecker, transpose_map, Matrix.map_one _ (map_zero _) (map_one _),
    conjTranspose_kronecker, star_eq_conjTranspose, conjTranspose_conjTranspose,
    conjTranspose_one, ← mul_kronecker_mul, ← transpose_mul, coe_units_inv, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnits_det_units _), hC_inf, hC_fin]

/-- The finite frames of the induced splitting of $`\operatorname{Hom}(V, T)`, seen from $`1`,
scaled by $`(x_T^*)^{-1} \otimes 1` and read through a ring map {lean}`π` to a commutative ring,
take $`(z, w, y)` to the $`n' \times n` matrix
$`z \operatorname{kCoord} + y\, \iota\mathrm{Coord} + w \operatorname{lCoord}` of the coordinates of
the finite frames of {lean}`D`. -/
theorem adelicFramesAt_homSource_one_homScaling_snd_map_mulVec {R : Type*} [CommRing R]
    {π : 𝔸ᶠ[E] →+* R} (z w : n' × p → R) (y : n' × n₀ → R) :
    ((D.homSource T).adelicFramesAt 1 (T.homScaling p)).2.map π *ᵥ Sum.elim (Sum.elim z w) y =
      fun q ↦ (of (fun i c ↦ z (i, c)) * D.finiteSplitting.kCoord.map π +
        of (fun i d ↦ y (i, d)) * D.finiteSplitting.ιCoord.map π +
          of (fun i c ↦ w (i, c)) * D.finiteSplitting.lCoord.map π) q.1 q.2 := by
  rw [adelicFramesAt_homSource_one_homScaling]
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, map_apply, Fintype.sum_sum_type, fromCols_apply_inl,
    Sum.elim_inl, kroneckerMap_apply, Matrix.one_apply, transpose_apply, ite_mul, one_mul,
    zero_mul, apply_ite π, map_zero, Fintype.sum_prod_type, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, fromCols_apply_inr,
    Sum.elim_inr, Matrix.add_apply, Matrix.mul_apply, of_apply]
  -- Both sides are now the same three sums, with the factors in the opposite order.
  simp only [mul_comm (π _)]
  abel

/-- *The induced splitting of a base-adapted splitting is adapted*: if {lean}`D` is base-adapted,
the point $`1` is adapted to the scaling $`t = (x_T^*)^{-1} \otimes 1` for the induced splitting of
$`\operatorname{Hom}(V, T)` over $`\operatorname{Hom}(V_0, T)`. -/
theorem isAdapted_homSource (hD : IsBaseAdapted V V₀ D) :
    (D.homSource T).IsAdapted 1 (T.homScaling p) := by
  rw [isBaseAdapted_iff, ← Prod.mk.eta (p := adelicFrames V V₀ D),
    adelicFrames_fst_eq_fromCols_infiniteSplitting,
    adelicFrames_snd_eq_fromCols_finiteSplitting] at hD
  -- The transposed coordinates `(kCoordᵀ, lCoordᵀ, ιCoordᵀ)` of the adelic frames are their
  -- entrywise conjugates `(l, k, ι)` read through `diag(s)`, times `diag(1, diag(s₀))`, at the
  -- infinite places, and the conjugates themselves at the finite places.
  have h_coords : IsOrthoIntegral
      (fromCols (fromCols D.infiniteSplitting.kCoordᵀ D.infiniteSplitting.lCoordᵀ)
          D.infiniteSplitting.ιCoordᵀ,
        fromCols (fromCols D.finiteSplitting.kCoordᵀ D.finiteSplitting.lCoordᵀ)
          D.finiteSplitting.ιCoordᵀ) := by
    have h := ((isOrthoIntegral_diagonal_intCast (E := E) s).mul hD.map_star).mul
      ((IsOrthoIntegral.one (E := E) (n := p ⊕ p)).fromBlocks
        (isOrthoIntegral_diagonal_intCast (E := E) s₀))
    dsimp only at h
    convert h using 2
    · simp only [kCoord_def, lCoord_def, ιCoord_def, transpose_mul, conjTranspose_transpose,
        diagonal_transpose,
        inv_eq_left_inv (diagonal_intCast_units_mul_self (R := InfiniteAdeleRing E) s₀),
        fromCols_map, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero,
        add_zero, zero_add, Matrix.mul_assoc]
    · simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_transpose, inv_one,
        fromCols_map, fromCols_mul_fromBlocks, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]
  -- So are the Kronecker products `1 ⊗ kCoordᵀ`, `1 ⊗ lCoordᵀ` and `1 ⊗ ιCoordᵀ` side by side:
  -- reorder the columns `n′ × ((p ⊕ p) ⊕ n₀)` of `1 ⊗ (kCoordᵀ, lCoordᵀ, ιCoordᵀ)`.
  let e : ((n' × p) ⊕ (n' × p)) ⊕ (n' × n₀) ≃ n' × ((p ⊕ p) ⊕ n₀) :=
    ((Equiv.prodSumDistrib n' p p).symm.sumCongr (Equiv.refl _)).trans
      (Equiv.prodSumDistrib n' (p ⊕ p) n₀).symm
  have h_kron : IsOrthoIntegral
      (fromCols (fromCols ((1 : Matrix n' n' _) ⊗ₖ D.infiniteSplitting.kCoordᵀ)
          ((1 : Matrix n' n' _) ⊗ₖ D.infiniteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' _) ⊗ₖ D.infiniteSplitting.ιCoordᵀ),
        fromCols (fromCols ((1 : Matrix n' n' _) ⊗ₖ D.finiteSplitting.kCoordᵀ)
          ((1 : Matrix n' n' _) ⊗ₖ D.finiteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' _) ⊗ₖ D.finiteSplitting.ιCoordᵀ)) := by
    convert ((IsOrthoIntegral.one (E := E) (n := n')).kronecker h_coords).submatrix
      (Equiv.refl _) e.injective using 2 <;>
      ext ⟨i, j⟩ ((⟨k, x⟩ | ⟨k, x⟩) | ⟨k, x⟩) <;> simp [e]
  -- The frames are these products times `diag(1, diag(s′) ⊗ 1, 1)`.
  have h_signs := ((IsOrthoIntegral.one (E := E) (n := n' × p)).fromBlocks
    ((isOrthoIntegral_diagonal_intCast s').kronecker (IsOrthoIntegral.one (n := p)))).fromBlocks
      (IsOrthoIntegral.one (n := n' × n₀))
  have h := h_kron.mul h_signs
  dsimp only at h
  rw [isAdapted_iff, adelicFramesAt_homSource_one_homScaling]
  convert h using 2 <;>
    simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
      ← mul_kronecker_mul, Matrix.one_mul, one_kronecker_one]

/-! ### The action of the pair on the induced splitting of $`\operatorname{Hom}(V, T)` -/

/-- If $`g \in G(s)` maps the adelic frame {name}`k` to $`k a`, that is
$`g(x^{-1} k v) = x^{-1} k (a v)` for all $`v`, then $`x \mapsto h x g^{-1}` maps the vector
$`x^{-1} k (J_T x_T Z)` of the induced splitting of $`\operatorname{Hom}(V, T)` to
$`x^{-1} k (J_T x_T h Z a^*)`. -/
theorem onHom_smul_homSource_kVec {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
        (a.2 : Matrix p p 𝔸ᶠ[E])) v))
    (h : adelicUnitaryGroup E s') (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.onHom E s s' (g, h) • (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2)) =
      (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * Z.1 *
              (a.1 : Matrix p p _)ᴴ),
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * Z.2 *
              (a.2 : Matrix p p _)ᴴ))) := by
  obtain ⟨hk₁, hk₂⟩ := D.mul_k_of_smul_kVec hk
  have h₁ := D.infiniteSplitting.lCoord_mul_inv_of_mul_k _ _ hk₁
  have h₂ := D.finiteSplitting.lCoord_mul_inv_of_mul_k _ _ hk₂
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart, infiniteSplitting_lCoord, finiteSplitting_lCoord,
    Matrix.mul_assoc] at h₁ h₂
  rw [homSource_kVec, homSource_kVec D T (_ * Z.1 * _, _ * Z.2 * _),
    adelicUnitaryGroup.onHom_smul_adelicUncurry]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Matrix.mul_assoc, h₁, h₂]

/-- If $`g \in G(s)` maps the adelic frame {name}`k` to $`k m`, then $`x \mapsto h x g^{-1}` maps
the frame {name}`k` of the induced splitting of $`\operatorname{Hom}(V, T)` to $`k M` for some
$`M \in \operatorname{GL}_{n' \times p}(\mathbb{A})` with
$`\det M = (\det h)^{|p|} \operatorname{conj}(\det m)^{|n'|}` in each component: namely
$`M = (J_T x_T) h (J_T x_T)^{-1} \otimes \operatorname{conj}(m)`. -/
theorem exists_onHom_smul_homSource_kVec {g : adelicUnitaryGroup E s}
    {m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((m.1 : Matrix p p (InfiniteAdeleRing E)),
        (m.2 : Matrix p p 𝔸ᶠ[E])) v))
    (h : adelicUnitaryGroup E s') :
    ∃ M : GL (n' × p) (InfiniteAdeleRing E) × GL (n' × p) 𝔸ᶠ[E],
      (∀ u, adelicUnitaryGroup.onHom E s s' (g, h) • (D.homSource T).kVec u =
        (D.homSource T).kVec (Prod.adelicMulVec ((M.1 : Matrix (n' × p) (n' × p) _),
          (M.2 : Matrix (n' × p) (n' × p) 𝔸ᶠ[E])) u)) ∧
      GeneralLinearGroup.det M.1 =
        GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 ^
          Fintype.card p * star (GeneralLinearGroup.det m.1) ^ Fintype.card n' ∧
      GeneralLinearGroup.det M.2 =
        GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 ^
          Fintype.card p * star (GeneralLinearGroup.det m.2) ^ Fintype.card n' := by
  -- The frames `J_T x_T` of `T`, as invertible matrices.
  obtain ⟨c₁, hc₁⟩ := T.isUnit_gram_map_mul_frame_fst
  obtain ⟨c₂, hc₂⟩ := T.isUnit_gram_map_mul_frame_snd
  refine ⟨(GeneralLinearGroup.kroneckerHom (c₁ * (h : GL n' _ × GL n' 𝔸ᶠ[E]).1 * c₁⁻¹,
        GeneralLinearGroup.inverseTranspose (star m.1)⁻¹),
      GeneralLinearGroup.kroneckerHom (c₂ * (h : GL n' (InfiniteAdeleRing E) × GL n' _).2 * c₂⁻¹,
        GeneralLinearGroup.inverseTranspose (star m.2)⁻¹)), fun u ↦ ?_, ?_, ?_⟩
  · obtain ⟨Z, rfl⟩ : ∃ Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E],
        u = adelicUncurry E n' p (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2) :=
      ⟨(((c₁⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm u).1,
        ((c₂⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm u).2), by
        rw [← hc₁, ← hc₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Units.mul_inv,
          Matrix.one_mul, Matrix.one_mul]
        exact ((adelicUncurry E n' p).apply_symm_apply u).symm⟩
    rw [D.onHom_smul_homSource_kVec T hk h Z, GeneralLinearGroup.coe_kroneckerHom,
      GeneralLinearGroup.coe_kroneckerHom, adelicMulVec_kronecker_adelicUncurry, ← hc₁, ← hc₂]
    congr 1
    simp only [Units.val_mul, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
      transpose_transpose, Units.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [coe_units_inv, coe_units_inv, nonsing_inv_mul_cancel_left _ _ (isUnits_det_units _),
      nonsing_inv_mul_cancel_left _ _ (isUnits_det_units _)]
  all_goals
    ext1
    simp only [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_kroneckerHom,
      det_kronecker, Units.val_mul, det_units_conj, GeneralLinearGroup.coe_inverseTranspose,
      inv_inv, det_transpose, Units.coe_star, star_eq_conjTranspose, det_conjTranspose,
      Units.val_pow_eq_pow_val]

/-- If $`g \in G(s)` acts on the core modulo the adelic frame {name}`k` by {lean}`g₀`, that is
$`g(x^{-1} \iota x_0 w) = x^{-1} \iota x_0 (g_0 w)` plus a vector of {name}`k`, then
$`x \mapsto h x g^{-1}` acts on the core of the induced splitting of $`\operatorname{Hom}(V, T)`
modulo its frame {name}`k` by $`x \mapsto h x g_0^{-1}`. -/
theorem exists_onHom_smul_homSource_coreVec {g : adelicUnitaryGroup E s}
    {g₀ : adelicUnitaryGroup E s₀}
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b)
    (h : adelicUnitaryGroup E s') (w : (n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) :
    ∃ b, adelicUnitaryGroup.onHom E s s' (g, h) • (D.homSource T).coreVec w =
      (D.homSource T).coreVec (adelicUnitaryGroup.onHom E s₀ s' (g₀, h) • w) +
        (D.homSource T).kVec b := by
  obtain ⟨⟨B₁, hB₁⟩, B₂, hB₂⟩ := D.exists_mul_ι_of_smul_coreVec hcore
  have h₁ := D.infiniteSplitting.ιCoord_mul_inv_of_mul_ι _ _ _ hB₁
  have h₂ := D.finiteSplitting.ιCoord_mul_inv_of_mul_ι _ _ _ hB₂
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart, infiniteSplitting_lCoord, finiteSplitting_lCoord,
    infiniteSplitting_ιCoord, finiteSplitting_ιCoord, Matrix.mul_assoc] at h₁ h₂
  obtain ⟨Y, rfl⟩ := (adelicUncurry E n' n₀).surjective w
  refine ⟨adelicUncurry E n' p
    (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * Y.1 *
        ((diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))⁻¹ * B₁ᴴ)),
    T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * Y.2 *
        ((1 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * B₂ᴴ))), ?_⟩
  rw [homSource_kVec D T (_ * Y.1 * _, _ * Y.2 * _), homSource_coreVec,
    adelicUnitaryGroup.onHom_smul_adelicUncurry, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    homSource_coreVec, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_ <;>
    simp only [Matrix.mul_assoc, Matrix.mul_add, Prod.fst_add, Prod.snd_add, h₁, h₂]

end IsotropicSplitting

end TauCeti
