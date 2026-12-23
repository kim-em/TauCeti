/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Adjoint
public import TauCeti.Analysis.Matrix.Cartan.Realify.Basic
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import TauCeti.Geometry.Lie.Subgroup.Symplectic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ad}(\exp X) = \exp(\operatorname{ad}(X))` and the symmetric coordinate of the
adjoint model of $`Sp(2n, \mathbb{R})`

The real symplectic group $`G = Sp(2n, \mathbb{R})` acts on its Lie algebra $`sp l \mathbb{R}` by
$`\operatorname{Ad}(A) X = A X A^{-1}`, and $`sp l \mathbb{R}` acts on itself by
$`\operatorname{ad}(X)(Y) = [X, Y]`. In the Cartan-orthonormal basis of $`sp l \mathbb{R}` these are
the matrices {name}`TauCeti.GLSymplectic.adjointMatrix` and {name}`TauCeti.GLSymplectic.adMatrix`,
evaluated at $`A` and at $`X`. This file proves the exponential formula

$`\operatorname{Ad}(\exp X) = \exp(\operatorname{ad}(X))`

({forward}`TauCeti.GLSymplectic.coe_adjointMatrix_eq_exp_adMatrix`). Each entry of the left side
pairs $`\exp X \cdot Y \cdot \exp (-X)` with a basis vector, and the adjoint series
$`\exp X \cdot Y \cdot \exp(-X) = \sum_n (n!)^{-1} \cdot (\operatorname{ad}(X))^n (Y)` of the
ambient matrix algebra ({name}`TauCeti.Lie.hasSum_iterate_continuousCommutator`) sums the
exponential series of $`\operatorname{ad}(X)` entrywise.

The formula identifies the symmetric coordinate of the adjoint model
{name}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, a finite central cover of the closed
matrix group $`\operatorname{Ad}(G)`, with the symmetric coordinate of the direct Cartan
decomposition {name}`TauCeti.GLSymplectic.cartanHomeomorph` of $`G`:

* for a symmetric $`X \in sp(2n, \mathbb{R})`, the matrix of $`\operatorname{ad}(X)` is symmetric
  and its exponential line $`\exp(t \operatorname{ad}(X)) = \operatorname{Ad}(\exp(t X))` lies in
  $`\operatorname{Ad}(G)`, so it lies in the Hermitian part $`\mathfrak{p}_H` of the Lie algebra of
  $`\operatorname{Ad}(G)` ({forward}`TauCeti.GLSymplectic.adMatrix_mem_hermitianLieSubmodule`);
* if $`A = k \cdot \exp X` with $`k \in Sp(2n, \mathbb{R}) \cap O(2n)` and
  $`X \in sp(2n, \mathbb{R})` symmetric, then
  $`\operatorname{Ad}(A) = \operatorname{Ad}(k) \cdot \exp(\operatorname{ad}(X))` is the Cartan
  factorization of $`\operatorname{Ad}(A)` in $`\operatorname{Ad}(G)`, so the
  $`\mathfrak{p}_H`-coordinate of $`A` in the adjoint model is $`\operatorname{ad}(X)`
  ({forward (full := TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp)}`symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp`,
  in the namespace {name}`TauCeti.FiniteCartanMatrixModel`); in particular, the
  $`\mathfrak{p}_H`-coordinate of every $`A` is $`\operatorname{ad}` of its direct symmetric
  coordinate $`\log \sqrt{A^T A}`
  ({forward}`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`);
* the lifted exponential $`\widetilde{\exp}` of the model sends $`\operatorname{ad}(X)` to $`\exp X`
  ({forward}`TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_adMatrix`): of the two
  lifts $`\pm \exp X` of $`\exp(\operatorname{ad}(X))` along {name}`TauCeti.Lie.Ad`, whose kernel is
  $`\{\pm 1\}`, it is the positive definite one;
* $`\mathfrak{p}_H` consists exactly of the matrices of $`\operatorname{ad}(X)` for symmetric
  $`X \in sp(2n, \mathbb{R})`
  ({forward}`TauCeti.FiniteCartanMatrixModel.mem_hermitianLieSubmodule_range_adjointMatrix_iff`).

With the comparison of the compact coordinates
({name}`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`), the
Cartan decomposition $`K \times \mathfrak{p}_H \simeq_{t} G` of the adjoint model is the direct
Cartan decomposition $`U(n) \times \mathfrak{p} \simeq_{t} G`, read through
$`U(n) \cong Sp(2n, \mathbb{R}) \cap O(2n)` and $`X \mapsto ad X`.

## Main results

* {forward}`TauCeti.GLSymplectic.coe_adjointMatrix_eq_exp_adMatrix`:
  $`\operatorname{Ad}(\exp X) = \exp(\operatorname{ad}(X))`.
* {forward}`TauCeti.GLSymplectic.adMatrix_mem_hermitianLieSubmodule`: $`ad X \in \mathfrak{p}_H` for
  symmetric $`X`.
* {forward}`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`:
  the $`\mathfrak{p}_H`-coordinate of $`A` in the adjoint model is $`\operatorname{ad}` of its
  direct symmetric coordinate.
* {forward}`TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_adMatrix`:
  $`\widetilde{\exp}(\operatorname{ad}(X)) = \exp X`.
* {forward}`TauCeti.FiniteCartanMatrixModel.mem_hermitianLieSubmodule_range_adjointMatrix_iff`:
  $`\mathfrak{p}_H = ad(\mathfrak{p})`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (the Cartan decomposition through the adjoint
  representation, Proposition 6.28 and Theorem 6.31).
* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Proposition 3.35
  ($`\operatorname{Ad}(e^X) = e^{\operatorname{ad}(X)}`).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module
open scoped Nat

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace TauCeti.GLSymplectic

open LieAlgebra.Symplectic (sp cartanBasis toMatrix₂_cartanBasis
  twistedKillingForm_cartanInvolution_apply)

/-- The entries of the matrix of an endomorphism {lean}`T` of {lean}`sp l ℝ` in the
Cartan-orthonormal basis are the Cartan-metric pairings
$`\langle T(b(j)), b(i) \rangle = (2 n + 2) \operatorname{trace}(T(b(j)) \, b(i)^T)`. -/
private theorem toMatrix_cartanBasis_apply (T : sp l ℝ →ₗ[ℝ] sp l ℝ)
    (i j : Fin (finrank ℝ (sp l ℝ))) :
    LinearMap.toMatrix (cartanBasis l) (cartanBasis l) T i j =
      (2 * Fintype.card l + 2) * ((T (cartanBasis l j) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        (cartanBasis l i : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ).trace := by
  rw [LinearMap.toMatrix_apply,
    LinearMap.BilinForm.repr_apply_eq_apply_basis toMatrix₂_cartanBasis,
    twistedKillingForm_cartanInvolution_apply]

/-- *$`\operatorname{Ad}(\exp X) = \exp(\operatorname{ad}(X))`*: if a symplectic matrix {lean}`A` is
the exponential $`\exp X` of $`X \in sp(2n, \mathbb{R})`, then the matrix of $`\operatorname{Ad}(A)`
is the exponential of the matrix of $`\operatorname{ad}(X)`, in the Cartan-orthonormal basis of
{lean}`sp l ℝ`. -/
theorem coe_adjointMatrix_eq_exp_adMatrix {A : GLSymplectic l ℝ} {X : sp l ℝ}
    (hA : ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      NormedSpace.exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      NormedSpace.exp (adMatrix l X) := by
  have hinv : (((A : GL (l ⊕ l) ℝ)⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      NormedSpace.exp (-(X : Matrix (l ⊕ l) (l ⊕ l) ℝ)) := by
    rw [coe_units_inv, hA, Matrix.exp_neg]
  -- the exponential series of `ad X` sums to the matrix of `Ad(A)`, entry by entry: pair the
  -- adjoint series `∑ₙ (n!)⁻¹ • (ad X)ⁿ Y = exp X * Y * exp (-X)` with the basis vectors
  have hsum : HasSum (fun n ↦ (n !⁻¹ : ℝ) • adMatrix l X ^ n)
      (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
    refine Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦ ?_
    let g : Matrix (l ⊕ l) (l ⊕ l) ℝ →ₗ[ℝ] ℝ := (2 * Fintype.card l + 2 : ℝ) •
      (Matrix.traceLinearMap (l ⊕ l) ℝ ℝ ∘ₗ
        LinearMap.mulRight ℝ (cartanBasis l i : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ)
    have h := open scoped Matrix.Norms.Operator in
      (Lie.hasSum_iterate_continuousCommutator (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)
        (cartanBasis l j : Matrix (l ⊕ l) (l ⊕ l) ℝ)).map g
        (LinearMap.continuous_of_finiteDimensional g)
    convert h using 1
    · funext n
      rw [Function.comp_apply, map_smul, Matrix.smul_apply, adMatrix_apply,
        LinearMap.toMatrix_pow, toMatrix_cartanBasis_apply, LieSubalgebra.coe_ad_pow]
      simp only [g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        traceLinearMap_apply, smul_eq_mul]
      open scoped Matrix.Norms.Operator in
      rw [← Lie.continuousCommutator_toLinearMap, FunLike.coe_pow_eq_iterate,
        ContinuousLinearMap.coe_coe]
    · rw [coe_adjointMatrix, toMatrix_cartanBasis_apply, LinearEquiv.coe_toLinearMap,
        coe_adjointAction_apply, hA, hinv]
      simp only [g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
        traceLinearMap_apply, smul_eq_mul]
      -- the exponentials in `h` are taken for the topology of the operator norm, which is the
      -- product topology of the matrices by definition
      rfl
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact hsum.tsum_eq.symm

/-- *$`\operatorname{ad}` maps the symmetric part of $`sp(2n, \mathbb{R})` into $`\mathfrak{p}_H`*:
for a symmetric $`X \in sp(2n, \mathbb{R})`, the matrix of $`\operatorname{ad}(X)` is symmetric and
its exponential line $`\exp(t \operatorname{ad}(X)) = \operatorname{Ad}(\exp(t X))` lies in
$`\operatorname{Ad}(Sp(2n, \mathbb{R}))`. -/
theorem adMatrix_mem_hermitianLieSubmodule {X : sp l ℝ}
    (hX : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X) :
    adMatrix l X ∈ (adjointMatrix l).range.hermitianLieSubmodule := by
  rw [Subgroup.mem_hermitianLieSubmodule_iff isClosed_range_adjointMatrix]
  refine ⟨?_, fun t ↦ ⟨adjointMatrix l (expOfMemSp _ (t • X).property), ⟨_, rfl⟩, ?_⟩⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_adMatrix_of_transpose_eq hX]
  · rw [coe_adjointMatrix_eq_exp_adMatrix (coe_expOfMemSp _ (t • X).property), map_smul]

end TauCeti.GLSymplectic

namespace TauCeti.FiniteCartanMatrixModel

open GLSymplectic
open LieAlgebra.Symplectic (sp)

/-- *The symmetric coordinate of the adjoint model is $`\operatorname{ad}` of the symmetric
coordinate*: if $`A = k \cdot \exp X` with $`k \in Sp(2n, \mathbb{R}) \cap O(2n)` and
$`X \in sp(2n, \mathbb{R})` symmetric, then the $`\mathfrak{p}_H`-coordinate of {lean}`A` in the
Cartan decomposition of {name}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint` is the matrix of
$`\operatorname{ad}(X)`. Indeed
$`\operatorname{Ad}(A) = \operatorname{Ad}(k) \cdot \exp(\operatorname{ad}(X))` with
$`\operatorname{Ad}(k)` orthogonal, which is the Cartan factorization of $`\operatorname{Ad}(A)` in
$`\operatorname{Ad}(Sp(2n, \mathbb{R}))`. -/
theorem symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp
    {A k : GLSymplectic l ℝ} (hk : (k : GL (l ⊕ l) ℝ) ∈ GLOrthogonal (l ⊕ l) ℝ) {X : sp l ℝ}
    (hX : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X)
    (hA : ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      ((k : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        NormedSpace.exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
    ((symplecticAdjoint l).cartanHomeomorph.symm A).2 =
      ⟨adMatrix l X, adMatrix_mem_hermitianLieSubmodule hX⟩ := by
  have hAk : A = k * expOfMemSp _ X.property :=
    Subtype.ext (Units.ext (by rw [hA, Subgroup.coe_mul, Units.val_mul, coe_expOfMemSp]))
  have hkH : adjointMatrix l k ∈ unitarySubgroup (GL (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
    rw [← GLOrthogonal.eq_unitarySubgroup]
    exact (adjointMatrix_mem_GLOrthogonal_iff k).2 hk
  rw [cartanHomeomorph_symm_apply_snd]
  -- the Cartan factorization `Ad(A) = Ad(k) * exp (ad X)` in `Ad(Sp(2n, ℝ))`
  have h : ((symplecticAdjoint l).H.subgroupOfCartanHomeomorphOfIsClosed
      (symplecticAdjoint l).isClosed (symplecticAdjoint l).star_mem
      (symplecticAdjoint l).finite_connectedComponents).symm ((symplecticAdjoint l).π A) =
      (⟨⟨adjointMatrix l k, k, rfl⟩, hkH⟩,
        ⟨adMatrix l X, adMatrix_mem_hermitianLieSubmodule hX⟩) := by
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext (Units.ext ?_)
    rw [Subgroup.val_subgroupOfCartanHomeomorphOfIsClosed_apply]
    -- the size of the model is `finrank ℝ (sp l ℝ)` and its covering homomorphism is `Ad`, by
    -- definition (`coe_π_symplecticAdjoint_apply`), but the matrix type depends on the size, so
    -- that lemma cannot be rewritten here
    change (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      (adjointMatrix l k : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) *
        NormedSpace.exp (adMatrix l X)
    rw [hAk, map_mul, Units.val_mul,
      coe_adjointMatrix_eq_exp_adMatrix (coe_expOfMemSp _ X.property)]
  rw [h]

open scoped MatrixOrder in
/-- *The lifted exponential of $`\operatorname{ad}(X)` is $`\exp X`*: for a symmetric
$`X \in sp(2n, \mathbb{R})`, the lift $`\widetilde{\exp}` of the exponential of $`\mathfrak{p}_H`
along {name}`TauCeti.Lie.Ad` sends the matrix of $`\operatorname{ad}(X)` to $`\exp X`, the positive
lift of $`\exp(\operatorname{ad}(X)) = \operatorname{Ad}(\exp X)`, rather than $`-\exp X`. -/
theorem coe_coverExp_symplecticAdjoint_adMatrix {X : sp l ℝ}
    (hX : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X) :
    ((((symplecticAdjoint l).coverExp ⟨adMatrix l X, adMatrix_mem_hermitianLieSubmodule hX⟩ :
      GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      NormedSpace.exp (X : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  have hXh : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hX]
  -- `exp X = 1 * exp X`, so the `𝔭_H`-coordinate of `exp X` is `ad X`, and `exp~` of it is the
  -- positive polar factor `√((exp X)ᵀ exp X) = exp X`
  have h := symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp
    (A := expOfMemSp _ X.property) (k := 1) (one_mem _) hX
    (by rw [coe_expOfMemSp, OneMemClass.coe_one, Units.val_one, Matrix.one_mul])
  rw [← h, coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd, coe_expOfMemSp,
    star_eq_conjTranspose, hXh.exp.eq, CFC.sqrt_mul_self _ hXh.posDef_exp.posSemidef.nonneg]

/-- *The symmetric coordinates of the two Cartan decompositions of $`Sp(2n, \mathbb{R})` correspond
under $`\operatorname{ad}`*: the $`\mathfrak{p}_H`-coordinate of {lean}`A` in the Cartan
decomposition of the adjoint model {name}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint` is the
matrix of $`\operatorname{ad}(X)`, for $`X` the symmetric coordinate of {lean}`A` in the direct
Cartan decomposition {name}`TauCeti.GLSymplectic.cartanHomeomorph`, the logarithm of
$`\sqrt{A^T A}`. The compact coordinates agree by
{name}`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`. -/
theorem coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd (A : GLSymplectic l ℝ) :
    (((symplecticAdjoint l).cartanHomeomorph.symm A).2 :
      Matrix (Fin (symplecticAdjoint l).N) (Fin (symplecticAdjoint l).N) ℝ) =
      adMatrix l ⟨_, ((GLSymplectic.cartanHomeomorph l).symm A).2.property⟩ := by
  set p := (GLSymplectic.cartanHomeomorph l).symm A with hp
  have hk : ((Subgroup.inclusion inf_le_left (polarUnitary A) : GLSymplectic l ℝ) :
      GL (l ⊕ l) ℝ) ∈ GLOrthogonal (l ⊕ l) ℝ := by
    rw [GLOrthogonal.eq_unitarySubgroup]
    exact (polarUnitary A).property.2
  have hX : (((p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)) : Matrix (l ⊕ l) (l ⊕ l) ℝ))ᵀ =
      (p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)) := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact (p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)).property
  -- `A = realify U * exp X`, and `realify U` is the orthogonal polar factor of `A`
  have hA : ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      (((Subgroup.inclusion inf_le_left (polarUnitary A) : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
        Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        NormedSpace.exp ((p.2 : selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
          Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    conv_lhs => rw [← (GLSymplectic.cartanHomeomorph l).apply_symm_apply A]
    rw [GLSymplectic.val_cartanHomeomorph_apply, ← hp,
      GLSymplectic.realify_cartanHomeomorph_symm_apply_fst, Subgroup.coe_inclusion,
      coe_polarUnitary]
  exact congrArg Subtype.val
    (symplecticAdjoint_cartanHomeomorph_symm_apply_snd_of_coe_eq_mul_exp (X := ⟨_, p.2.property⟩)
      hk hX hA)

/-- *$`\mathfrak{p}_H` is the image of the symmetric part of $`sp(2n, \mathbb{R})` under
$`\operatorname{ad}`*: a matrix lies in the Hermitian part $`\mathfrak{p}_H` of the Lie algebra of
$`\operatorname{Ad}(Sp(2n, \mathbb{R}))` exactly when it is the matrix of $`\operatorname{ad}(X)`
for a symmetric $`X \in sp(2n, \mathbb{R})`. -/
theorem mem_hermitianLieSubmodule_range_adjointMatrix_iff
    {Y : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ} :
    Y ∈ (adjointMatrix l).range.hermitianLieSubmodule ↔
      ∃ X : sp l ℝ, (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = X ∧ adMatrix l X = Y := by
  refine ⟨fun hY ↦ ?_, fun ⟨X, hX, hXY⟩ ↦ hXY ▸ adMatrix_mem_hermitianLieSubmodule hX⟩
  -- `Y` is the `𝔭_H`-coordinate of `exp~ Y`, which is `ad` of its direct symmetric coordinate
  set A := (symplecticAdjoint l).coverExp ⟨Y, hY⟩
  have h := coe_symplecticAdjoint_cartanHomeomorph_symm_apply_snd A
  rw [cartanHomeomorph_symm_coverExp] at h
  refine ⟨_, ?_, h.symm⟩
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact (((GLSymplectic.cartanHomeomorph l).symm A).2 :
    selfAdjoint (Matrix (l ⊕ l) (l ⊕ l) ℝ)).property

end TauCeti.FiniteCartanMatrixModel
