/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Data.Matrix.Block
public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
public import TauCeti.LinearAlgebra.Matrix.Block.FractionalLinear
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Positive
public import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# The Siegel upper half space and the action of the positive symplectic similitudes

The *Siegel upper half space* of genus $`g` is the set
$`H_g = \{\Omega \in M_g(\mathbb{C}) \mid \Omega^T = \Omega,\ \operatorname{Im} \Omega \text{ positive definite}\}`
({forward_lean}`TauCeti.SiegelUpperHalfSpace g`). A real block matrix $`M = [[A, B], [C, D]]` acts
on complex $`g \times g` matrices by the fractional linear formula
$`M \cdot \Omega = (A \Omega + B) (C \Omega + D)^{-1}` ({forward}`TauCeti.siegelAction`), defined
for all real block matrices and all complex matrices through Mathlib's matrix inverse;
$`A \Omega + B` is {forward_lean}`TauCeti.siegelNumerator M Ω` and $`C \Omega + D` is the automorphy
factor {forward_lean}`TauCeti.siegelFactor M Ω`. These are the generic block fractional linear map,
numerator and automorphy factor ({name}`Matrix.blockFractionalLinear`, {name}`Matrix.blockNum`,
{name}`Matrix.blockDenom`) of the complex matrix obtained from $`M` by casting each entry to
$`\mathbb{C}`, from which the cocycle relation and the compatibility with products are inherited.
Integral and rational matrices act through their images in the real matrices.

Let $`M` be a symplectic similitude with multiplier $`\mu`, that is $`M^T J M = \mu J`, and let
$`\Omega \in H_g`; write $`P = A \Omega + B` and $`Q = C \Omega + D`. The block relations
$`A^T C = C^T A`, $`B^T D = D^T B`, $`A^T D - C^T B = \mu` give $`P^T Q = Q^T P` and
$`Q^H P - P^H Q = \mu (\Omega - \Omega^H) = 2 i \mu \operatorname{Im} \Omega`. For $`\mu \ne 0` the
second identity shows that $`Q` is injective, hence invertible, and that
$`\operatorname{Im}(P Q^{-1}) = \mu Q^{-H} (\operatorname{Im} \Omega) Q^{-1}`; the first shows that
$`P Q^{-1}` is symmetric. So a similitude with positive multiplier preserves $`H_g`
({forward}`TauCeti.siegelAction_mem`), while one with negative multiplier exchanges it with the
lower half space. The action is compatible with products ({forward}`TauCeti.siegelAction_mul`), with
the cocycle relation for the automorphy factor ({forward}`TauCeti.siegelFactor_mul`). Packaged on
the group $`\operatorname{GSp}^+_{2g}(\mathbb{R})` ({forward_lean}`TauCeti.GSpPos (Fin g) ℝ`) of
similitudes with positive multiplier, this is a {name}`MulAction` on $`H_g`; the symplectic group
$`\operatorname{Sp}_{2g}(\mathbb{R})` and its arithmetic subgroups act through it. In particular
$`H_g` is a {name}`MulAction` of $`\operatorname{Sp}_{2g}(\mathbb{Z})`
({forward_lean}`Matrix.symplecticGroup (Fin g) ℤ`), acting through the real images of its matrices.

The three families of generators act by the familiar formulas: the translation $`[[1, B], [0, 1]]`
by $`\Omega \mapsto \Omega + B`, the involution $`J = [[0, -1], [1, 0]]` by
$`\Omega \mapsto -\Omega^{-1}`, and the block-diagonal matrix $`[[A, 0], [0, D]]` by
$`\Omega \mapsto A \Omega D^{-1}`, in particular the Levi element $`\operatorname{diag}(U, U^{-T})`
by $`\Omega \mapsto U \Omega U^T`; nonzero scalar matrices act trivially. The same laws are stated
for the action of $`\operatorname{GSp}^+_{2g}(\mathbb{R})`.

This is the period domain and its symplectic action, in the column convention for the lattice
$`\mathbb{Z}^g + \Omega \mathbb{Z}^g`. Mathlib's {name}`Matrix.J` is $`[[0, -1], [1, 0]]`; its
symplectic group is the usual one.

## Main definitions

* {forward_lean}`TauCeti.SiegelUpperHalfSpace g`: the Siegel upper half space of genus $`g`.
* {forward_lean}`TauCeti.siegelNumerator M Ω`: the numerator $`A \Omega + B`.
* {forward_lean}`TauCeti.siegelFactor M Ω`: the automorphy factor $`C \Omega + D`.
* {forward_lean}`TauCeti.siegelAction M Ω`: the fractional linear action
  $`(A \Omega + B) (C \Omega + D)^{-1}`.
* {forward}`TauCeti.siegelUpperHalfSpaceOneEquiv`: the genus-one Siegel space is the upper half
  plane.
* {forward}`TauCeti.SiegelUpperHalfSpace.basePoint`: the base point $`i\cdot1` of $`H_g`.
* {forward_lean}`TauCeti.SiegelUpperHalfSpace.autFactor γ Ω`: the automorphy factor $`C \Omega + D`
  of $`\gamma \in \operatorname{GSp}^+_{2g}(\mathbb{R})` at $`\Omega \in H_g`, as a
  {name}`TauCeti.AutomorphicBundles.AutomorphyFactor` with values in
  $`\operatorname{GL}_g(\mathbb{C})`.
* The instance
  {forward_lean}`MulAction (TauCeti.GSpPos (Fin g) ℝ) (TauCeti.SiegelUpperHalfSpace g)`, with
  {forward}`TauCeti.SiegelUpperHalfSpace.coe_smul`.
* The instance
  {forward_lean}`MulAction (TauCeti.GLSymplectic (Fin g) ℝ) (TauCeti.SiegelUpperHalfSpace g)`,
  through $`\operatorname{GSp}^+_{2g}(\mathbb{R})`, with
  {forward}`TauCeti.SiegelUpperHalfSpace.coe_GLSymplectic_smul`.
* The {forward_lean}`MulAction (Matrix.symplecticGroup (Fin g) ℤ) (TauCeti.SiegelUpperHalfSpace g)`
  instance, with {forward}`TauCeti.SiegelUpperHalfSpace.val_smul`, and the same action of
  {forward_lean}`TauCeti.GLSymplectic (Fin g) ℤ`, with
  {forward}`TauCeti.SiegelUpperHalfSpace.mulEquivSymplecticGroup_smul` and
  {forward}`TauCeti.SiegelUpperHalfSpace.coe_GLSymplectic_int_smul`.

## Main results

* {forward}`TauCeti.mem_siegelUpperHalfSpace_one_iff`: in genus one, $`\Omega \in H_1` exactly when
  $`0 < \operatorname{Im} \Omega_{00}`.
* {forward}`TauCeti.siegelUpperHalfSpace_zero`: in genus zero, $`H_0` is the single empty matrix.
* {forward}`TauCeti.SiegelUpperHalfSpace.det_im_ne_zero`: a period matrix with singular imaginary
  part is not in $`H_g`.
* {forward}`TauCeti.siegelAction_one`, {forward}`TauCeti.siegelAction_translation`,
  {forward}`TauCeti.siegelAction_J`, {forward}`TauCeti.siegelAction_fromBlocks_zero₁₂_zero₂₁`,
  {forward}`TauCeti.siegelAction_leviHom` and {forward}`TauCeti.siegelAction_smul_one`: the action
  of the identity, the translations, $`J`, the block-diagonal matrices, the Levi elements and the
  scalars; the scalar $`c \cdot 1` has automorphy factor $`c \cdot 1`
  ({forward}`TauCeti.siegelFactor_smul_one`).
* {forward}`TauCeti.siegelAction_I_smul_one_eq_iff`: a real block matrix with invertible automorphy
  factor at $`i\cdot1` fixes $`i\cdot1` exactly when $`D = A` and $`C = -B`.
* {forward}`TauCeti.SiegelUpperHalfSpace.coe_smul_of_coe_eq_translation`,
  {forward}`TauCeti.SiegelUpperHalfSpace.coe_symJ_smul`,
  {forward}`TauCeti.SiegelUpperHalfSpace.coe_leviHom_smul` and
  {forward}`TauCeti.SiegelUpperHalfSpace.smul_eq_self_of_coe_eq_smul_one`: the same generator laws
  for the action of $`\operatorname{GSp}^+_{2g}(\mathbb{R})`.
* {forward}`TauCeti.transpose_siegelNumerator_mul_siegelFactor` and
  {forward}`TauCeti.conjTranspose_siegelFactor_mul_siegelNumerator_sub`: for $`M` with
  $`M^T J M = \mu J` and symmetric $`\Omega`, $`P^T Q = Q^T P` and
  $`Q^H P - P^H Q = \mu (\Omega - \Omega^H)`.
* {forward}`TauCeti.isUnit_det_siegelFactor`: for such $`M` with $`\mu \ne 0` and $`\Omega \in H_g`,
  $`C \Omega + D` is invertible.
* {forward}`TauCeti.transpose_siegelAction` and {forward}`TauCeti.siegelAction_map_im_map_ofReal`:
  for such $`M` with $`\mu \ne 0` and $`\Omega \in H_g`, $`M \cdot \Omega` is symmetric with
  $`\operatorname{Im}(M \cdot \Omega) = \mu Q^{-H} (\operatorname{Im} \Omega) Q^{-1}`,
  $`Q = C \Omega + D`.
* {forward}`TauCeti.siegelAction_mem`: for such $`M` with $`\mu > 0` and $`\Omega \in H_g`,
  $`M \cdot \Omega \in H_g`.
* {forward}`TauCeti.siegelAction_mul_of_isUnit`: $`(M N) \cdot \Omega = M \cdot (N \cdot \Omega)`
  whenever $`j(N, \Omega)` is invertible.
* {forward}`TauCeti.siegelAction_mul` and {forward}`TauCeti.siegelFactor_mul`:
  $`(M N) \cdot \Omega = M \cdot (N \cdot \Omega)` and
  $`j(M N, \Omega) = j(M, N \cdot \Omega) j(N, \Omega)` for $`N` with $`N^T J N = \nu J`,
  $`\nu \ne 0`, and $`\Omega \in H_g`.
* {forward}`TauCeti.SiegelUpperHalfSpace.siegelFactor_mul_smul`: the cocycle relation on
  $`\operatorname{GSp}^+_{2g}(\mathbb{R})`.
* {forward}`TauCeti.transpose_map_intCast_mul_J_mul` and
  {forward}`TauCeti.isUnit_det_siegelFactor_map_intCast`: the real image of an integral symplectic
  matrix satisfies $`M^T J M = J`, so its automorphy factor is invertible on $`H_g`.
* {forward}`Matrix.SymplecticGroup.map_intCast_smul`,
  {forward}`TauCeti.GLSymplectic.map_intCast_smul`: $`\operatorname{Sp}_{2g}(\mathbb{Z})` acts
  through its image in $`\operatorname{Sp}_{2g}(\mathbb{R})`.
* {forward}`TauCeti.SiegelUpperHalfSpace.smul_eq_self_of_coe_eq_neg_one`:
  $`-1 \in \operatorname{Sp}_{2g}(\mathbb{Z})` acts trivially.

## References

* Faltings–Chai, I.6, pp. 29–30, for the Siegel space and the action of
  $`\operatorname{Sp}_{2g}(\mathbb{Z})`.
* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of modular forms*,
  Springer (2008), §1, for the action of $`\operatorname{GSp}^+_{2g}(\mathbb{R})` and the formula
  for $`\operatorname{Im} (M \cdot \Omega)`.
-/

public section

open Matrix Complex

open scoped ComplexOrder

namespace TauCeti

variable {g : ℕ}

/-! ### The Siegel upper half space -/

/-- The *Siegel upper half space* of genus {lean}`g`: the complex symmetric $`g \times g` matrices
$`\Omega` whose imaginary part $`\operatorname{Im} \Omega` is positive definite. -/
def SiegelUpperHalfSpace (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {Ω | Ωᵀ = Ω ∧ (Ω.map Complex.im).PosDef}

theorem mem_siegelUpperHalfSpace_iff {Ω : Matrix (Fin g) (Fin g) ℂ} :
    Ω ∈ SiegelUpperHalfSpace g ↔ Ωᵀ = Ω ∧ (Ω.map Complex.im).PosDef :=
  Iff.rfl

namespace SiegelUpperHalfSpace

variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem transpose_eq (hΩ : Ω ∈ SiegelUpperHalfSpace g) : Ωᵀ = Ω :=
  hΩ.1

theorem posDef_im (hΩ : Ω ∈ SiegelUpperHalfSpace g) : (Ω.map Complex.im).PosDef :=
  hΩ.2

/-- *A period matrix with singular imaginary part is not in the Siegel space.* -/
theorem det_im_ne_zero (hΩ : Ω ∈ SiegelUpperHalfSpace g) : (Ω.map Complex.im).det ≠ 0 :=
  hΩ.2.det_pos.ne'

theorem notMem_of_det_im_eq_zero (h : (Ω.map Complex.im).det = 0) :
    Ω ∉ SiegelUpperHalfSpace g :=
  fun hΩ ↦ det_im_ne_zero hΩ h

/-- The matrix $`i\cdot1` lies in the Siegel upper half space: it is symmetric with imaginary part
$`1`. -/
theorem I_smul_one_mem : I • (1 : Matrix (Fin g) (Fin g) ℂ) ∈ SiegelUpperHalfSpace g := by
  have him : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  exact mem_siegelUpperHalfSpace_iff.2 ⟨by simp, him ▸ PosDef.one⟩

/-- The *base point* $`i\cdot1` of the Siegel upper half space. -/
def basePoint : SiegelUpperHalfSpace g :=
  ⟨I • 1, I_smul_one_mem⟩

/-- The Siegel upper half space contains the base point $`i\cdot1`. -/
instance : Nonempty (SiegelUpperHalfSpace g) :=
  ⟨basePoint⟩

@[simp]
theorem coe_basePoint :
    ((basePoint : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) = I • 1 :=
  (rfl)

end SiegelUpperHalfSpace

/-- *Genus one.* A $`1 \times 1` period matrix lies in the Siegel space exactly when its entry lies
in the upper half plane. -/
theorem mem_siegelUpperHalfSpace_one_iff {Ω : Matrix (Fin 1) (Fin 1) ℂ} :
    Ω ∈ SiegelUpperHalfSpace 1 ↔ 0 < (Ω 0 0).im := by
  have hΩ : Ω.map Complex.im = diagonal fun _ ↦ (Ω 0 0).im := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [mem_siegelUpperHalfSpace_iff, hΩ, posDef_diagonal_iff]
  refine ⟨fun h ↦ h.2 0, fun h ↦ ⟨?_, fun _ ↦ h⟩⟩
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, transpose_apply]

/-- *The genus-one Siegel space is the upper half plane*, through $`\tau \mapsto (\tau)`. -/
noncomputable def siegelUpperHalfSpaceOneEquiv : UpperHalfPlane ≃ SiegelUpperHalfSpace 1 where
  toFun τ := ⟨of fun _ _ ↦ (τ : ℂ), mem_siegelUpperHalfSpace_one_iff.2 τ.im_pos⟩
  invFun Ω := ⟨Ω.val 0 0, mem_siegelUpperHalfSpace_one_iff.1 Ω.property⟩
  left_inv τ := rfl
  right_inv Ω := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl

@[simp]
theorem coe_siegelUpperHalfSpaceOneEquiv_apply (τ : UpperHalfPlane) (i j : Fin 1) :
    (siegelUpperHalfSpaceOneEquiv τ : Matrix (Fin 1) (Fin 1) ℂ) i j = τ :=
  (rfl)

@[simp]
theorem coe_siegelUpperHalfSpaceOneEquiv_symm_apply (Ω : SiegelUpperHalfSpace 1) :
    (siegelUpperHalfSpaceOneEquiv.symm Ω : ℂ) = (Ω : Matrix (Fin 1) (Fin 1) ℂ) 0 0 :=
  (rfl)

/-- *Genus zero.* The Siegel space of genus zero is the single (empty) matrix. -/
theorem siegelUpperHalfSpace_zero : SiegelUpperHalfSpace 0 = {0} := by
  ext Ω
  rw [Set.mem_singleton_iff, Subsingleton.elim Ω 0, eq_self_iff_true, iff_true]
  refine ⟨Subsingleton.elim _ _, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
  · exact Subsingleton.elim _ _
  · exact (hx (Subsingleton.elim x 0)).elim

/-! ### The action of real block matrices -/

/-- The *numerator* $`A \Omega + B` of the fractional linear action of a real block matrix
$`M = [[A, B], [C, D]]` at a complex $`g \times g` matrix {lean}`Ω`. -/
def siegelNumerator (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  blockNum (M.map ((↑) : ℝ → ℂ)) Ω

/-- The *automorphy factor* $`C \Omega + D` of a real block matrix $`M = [[A, B], [C, D]]` at a
complex $`g \times g` matrix {lean}`Ω`. -/
def siegelFactor (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  blockDenom (M.map ((↑) : ℝ → ℂ)) Ω

/-- The *action of a real block matrix* $`M = [[A, B], [C, D]]` on complex $`g \times g` matrices:
$`M \cdot \Omega = (A \Omega + B) (C \Omega + D)^{-1}`, with Mathlib's matrix inverse (which is $`0`
when $`C \Omega + D` is singular). For a similitude {lean}`M` with positive multiplier it preserves
the Siegel space ({forward}`TauCeti.siegelAction_mem`). -/
noncomputable def siegelAction (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  blockFractionalLinear (M.map ((↑) : ℝ → ℂ)) Ω

theorem siegelNumerator_def (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelNumerator M Ω = (M.map ((↑) : ℝ → ℂ)).toBlocks₁₁ * Ω + (M.map ((↑) : ℝ → ℂ)).toBlocks₁₂ :=
  blockNum_def _ _

theorem siegelFactor_def (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelFactor M Ω = (M.map ((↑) : ℝ → ℂ)).toBlocks₂₁ * Ω + (M.map ((↑) : ℝ → ℂ)).toBlocks₂₂ :=
  blockDenom_def _ _

theorem siegelAction_def (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction M Ω = siegelNumerator M Ω * (siegelFactor M Ω)⁻¹ :=
  blockFractionalLinear_def _ _

/-- The automorphy factor of a real block matrix is the generic automorphy factor
{name}`Matrix.blockDenom` of its complex image. -/
theorem siegelFactor_eq_blockDenom (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) : siegelFactor M Ω = blockDenom (M.map ((↑) : ℝ → ℂ)) Ω :=
  (rfl)

/-- The action of a real block matrix is the generic fractional linear map
{name}`Matrix.blockFractionalLinear` of its complex image. -/
theorem siegelAction_eq_blockFractionalLinear (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction M Ω = blockFractionalLinear (M.map ((↑) : ℝ → ℂ)) Ω :=
  (rfl)

@[simp]
theorem siegelNumerator_one (Ω : Matrix (Fin g) (Fin g) ℂ) : siegelNumerator 1 Ω = Ω := by
  rw [siegelNumerator, map_ofReal_one, blockNum_one]

@[simp]
theorem siegelFactor_one (Ω : Matrix (Fin g) (Fin g) ℂ) : siegelFactor 1 Ω = 1 := by
  rw [siegelFactor, map_ofReal_one, blockDenom_one]

/-- The identity fixes every period matrix. -/
@[simp]
theorem siegelAction_one (Ω : Matrix (Fin g) (Fin g) ℂ) : siegelAction 1 Ω = Ω := by
  rw [siegelAction, map_ofReal_one, blockFractionalLinear_one]

/-! ### The generators: translations, {name}`J` and block-diagonal matrices -/

@[simp]
theorem siegelNumerator_translation (B : Matrix (Fin g) (Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelNumerator (fromBlocks 1 B 0 1) Ω = Ω + B.map ((↑) : ℝ → ℂ) := by
  simp [siegelNumerator_def, fromBlocks_map]

@[simp]
theorem siegelFactor_translation (B : Matrix (Fin g) (Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelFactor (fromBlocks 1 B 0 1) Ω = 1 := by
  simp [siegelFactor_def, fromBlocks_map]

/-- *Translations.* The matrix $`[[1, B], [0, 1]]` sends {lean}`Ω` to $`\Omega + B`. -/
@[simp]
theorem siegelAction_translation (B : Matrix (Fin g) (Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction (fromBlocks 1 B 0 1) Ω = Ω + B.map ((↑) : ℝ → ℂ) := by
  rw [siegelAction_def, siegelNumerator_translation, siegelFactor_translation, inv_one,
    Matrix.mul_one]

@[simp]
theorem siegelNumerator_J (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelNumerator (J (Fin g) ℝ) Ω = -1 := by
  simp [siegelNumerator_def, J, fromBlocks_map, Matrix.map_neg]

@[simp]
theorem siegelFactor_J (Ω : Matrix (Fin g) (Fin g) ℂ) : siegelFactor (J (Fin g) ℝ) Ω = Ω := by
  simp [siegelFactor_def, J, fromBlocks_map]

/-- *The involution {name}`J`.* The matrix $`J = [[0, -1], [1, 0]]` sends {lean}`Ω` to
$`-\Omega^{-1}`. -/
@[simp]
theorem siegelAction_J (Ω : Matrix (Fin g) (Fin g) ℂ) : siegelAction (J (Fin g) ℝ) Ω = -Ω⁻¹ := by
  rw [siegelAction_def, siegelNumerator_J, siegelFactor_J, Matrix.neg_mul, Matrix.one_mul]

@[simp]
theorem siegelNumerator_fromBlocks_zero₁₂_zero₂₁ (A D : Matrix (Fin g) (Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelNumerator (fromBlocks A 0 0 D) Ω = A.map ((↑) : ℝ → ℂ) * Ω := by
  simp [siegelNumerator_def, fromBlocks_map]

@[simp]
theorem siegelFactor_fromBlocks_zero₁₂_zero₂₁ (A D : Matrix (Fin g) (Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelFactor (fromBlocks A 0 0 D) Ω = D.map ((↑) : ℝ → ℂ) := by
  simp [siegelFactor_def, fromBlocks_map]

/-- *Block-diagonal matrices.* The matrix $`[[A, 0], [0, D]]` sends {lean}`Ω` to $`A \Omega D^{-1}`;
for the Levi element $`[[U, 0], [0, U^{-T}]]` this is $`U \Omega U^T`. -/
@[simp]
theorem siegelAction_fromBlocks_zero₁₂_zero₂₁ (A D : Matrix (Fin g) (Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction (fromBlocks A 0 0 D) Ω =
      A.map ((↑) : ℝ → ℂ) * Ω * (D.map ((↑) : ℝ → ℂ))⁻¹ := by
  rw [siegelAction_def, siegelNumerator_fromBlocks_zero₁₂_zero₂₁,
    siegelFactor_fromBlocks_zero₁₂_zero₂₁]

/-- *Levi elements.* The Levi element $`\operatorname{diag}(U, U^{-T})`
({name}`TauCeti.GLSymplectic.leviHom`) sends {lean}`Ω` to $`U \Omega U^T`. -/
theorem siegelAction_leviHom (U : GL (Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction (GLSymplectic.leviHom U : GL (Fin g ⊕ Fin g) ℝ) Ω =
      (U : Matrix (Fin g) (Fin g) ℝ).map ((↑) : ℝ → ℂ) * Ω *
        ((U : Matrix (Fin g) (Fin g) ℝ).map ((↑) : ℝ → ℂ))ᵀ := by
  rw [GLSymplectic.coe_leviHom, siegelAction_fromBlocks_zero₁₂_zero₂₁]
  congr 1
  refine Matrix.inv_eq_left_inv ?_
  simp [transpose_map, ← transpose_mul, ← map_ofReal_mul]

/-- The automorphy factor of the scalar matrix $`c \cdot 1` is $`c \cdot 1`. -/
@[simp]
theorem siegelFactor_smul_one (c : ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelFactor (c • 1) Ω = (c : ℂ) • 1 := by
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero, siegelFactor_fromBlocks_zero₁₂_zero₂₁]
  ext i j
  by_cases h : i = j <;> simp [h]

/-- *Nonzero scalars act trivially*: $`c \cdot 1` sends {lean}`Ω` to {lean}`Ω` for $`c \ne 0`. -/
theorem siegelAction_smul_one {c : ℝ} (hc : c ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction (c • 1) Ω = Ω := by
  have hcR : (c • 1 : Matrix (Fin g) (Fin g) ℝ).map ((↑) : ℝ → ℂ) = c • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hinv : (c • (1 : Matrix (Fin g) (Fin g) ℂ))⁻¹ = c⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, hc])
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero, siegelAction_fromBlocks_zero₁₂_zero₂₁, hcR,
    hinv]
  simp [smul_smul, hc]

/-! ### The action at the base point $`i\cdot1` -/

/-- The numerator of the action at $`i\cdot1` is $`A i + B`. -/
@[simp]
theorem siegelNumerator_I_smul_one (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    siegelNumerator M (I • 1) =
      I • M.toBlocks₁₁.map ((↑) : ℝ → ℂ) + M.toBlocks₁₂.map ((↑) : ℝ → ℂ) := by
  rw [siegelNumerator_def, Matrix.mul_smul, Matrix.mul_one, toBlocks₁₁_map, toBlocks₁₂_map]

/-- The automorphy factor at $`i\cdot1` is $`j(M, i\cdot1) = C i + D`. -/
@[simp]
theorem siegelFactor_I_smul_one (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    siegelFactor M (I • 1) =
      I • M.toBlocks₂₁.map ((↑) : ℝ → ℂ) + M.toBlocks₂₂.map ((↑) : ℝ → ℂ) := by
  rw [siegelFactor_def, Matrix.mul_smul, Matrix.mul_one, toBlocks₂₁_map, toBlocks₂₂_map]

/-- *The fixed-point condition at $`i\cdot1`.* A real block matrix $`M = [[A, B], [C, D]]` whose
automorphy factor $`C i + D` is invertible fixes $`i\cdot1` exactly when $`D = A` and $`C = -B`. -/
theorem siegelAction_I_smul_one_eq_iff {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM : IsUnit (siegelFactor M (I • 1)).det) :
    siegelAction M (I • 1) = I • 1 ↔
      M.toBlocks₂₂ = M.toBlocks₁₁ ∧ M.toBlocks₂₁ = -M.toBlocks₁₂ := by
  -- `P Q⁻¹ = i·1` means `P = i Q`, that is `A i + B = -C + D i`; compare real and imaginary parts.
  let := (siegelFactor M (I • 1)).invertibleOfIsUnitDet hM
  rw [siegelAction_def, Matrix.mul_inv_eq_iff_eq_mul_of_invertible, Matrix.smul_mul,
    Matrix.one_mul, siegelNumerator_I_smul_one, siegelFactor_I_smul_one]
  simp only [← Matrix.ext_iff, ← forall_and]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  simp only [Complex.ext_iff, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, Matrix.neg_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

section Similitude

variable {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {μ : ℝ}

/-- The block relations on the complex blocks of a real matrix scaling {name}`J` by {lean}`μ`. -/
private theorem similitude_relations (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) :
    let X := M.map ((↑) : ℝ → ℂ)
    X.toBlocks₁₁ᵀ * X.toBlocks₂₁ = X.toBlocks₂₁ᵀ * X.toBlocks₁₁ ∧
      X.toBlocks₁₂ᵀ * X.toBlocks₂₂ = X.toBlocks₂₂ᵀ * X.toBlocks₁₂ ∧
      X.toBlocks₁₁ᵀ * X.toBlocks₂₂ - X.toBlocks₂₁ᵀ * X.toBlocks₁₂ = (μ : ℂ) • 1 := by
  intro X
  refine transpose_mul_J_mul_eq_smul_iff_toBlocks.1 ?_
  have h := map_mul_J_mul_transpose_map_eq_smul Complex.ofRealHom (M := Mᵀ)
    (by rwa [transpose_transpose])
  rwa [transpose_map, transpose_transpose] at h

variable {Ω : Matrix (Fin g) (Fin g) ℂ}

/-- The identities $`P^T Q = Q^T P` and $`Q^H P - P^H Q = \mu (\Omega - \Omega^H)` for
$`P = A \Omega + B` and $`Q = C \Omega + D`, for real blocks satisfying the similitude relations
with multiplier {lean}`μ` and a symmetric {lean}`Ω`. -/
private theorem key_identities_aux {A B C D Ω : Matrix (Fin g) (Fin g) ℂ} {μ : ℂ}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = μ • 1) (hA : Aᴴ = Aᵀ)
    (hB : Bᴴ = Bᵀ) (hC : Cᴴ = Cᵀ) (hD : Dᴴ = Dᵀ) (hΩ : Ωᵀ = Ω) :
    (A * Ω + B)ᵀ * (C * Ω + D) = (C * Ω + D)ᵀ * (A * Ω + B) ∧
      (C * Ω + D)ᴴ * (A * Ω + B) - (A * Ω + B)ᴴ * (C * Ω + D) = μ • (Ω - Ωᴴ) := by
  have h₄ : Dᵀ * A - Bᵀ * C = μ • 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  constructor
  · rw [← sub_eq_zero]
    calc _ = Ωᵀ * (Aᵀ * C - Cᵀ * A) * Ω + Ωᵀ * (Aᵀ * D - Cᵀ * B) +
          (Bᵀ * C - Dᵀ * A) * Ω + (Bᵀ * D - Dᵀ * B) := by
          simp only [transpose_add, transpose_mul]
          noncomm_ring
      _ = 0 := by
          rw [h₁, h₂, h₃, ← neg_sub (Dᵀ * A) (Bᵀ * C), h₄, hΩ]
          simp
  · calc _ = Ωᴴ * (Cᵀ * A - Aᵀ * C) * Ω + Ωᴴ * (Cᵀ * B - Aᵀ * D) +
          (Dᵀ * A - Bᵀ * C) * Ω + (Dᵀ * B - Bᵀ * D) := by
          simp only [conjTranspose_add, conjTranspose_mul, hA, hB, hC, hD]
          noncomm_ring
      _ = μ • (Ω - Ωᴴ) := by
          rw [h₁, h₂, ← neg_sub (Aᵀ * D) (Cᵀ * B), h₃, h₄]
          simp [smul_sub, neg_add_eq_sub]

/-- For $`M = [[A, B], [C, D]]` scaling {name}`J` by {lean}`μ` and symmetric {lean}`Ω`, the
numerator $`P = A \Omega + B` and the automorphy factor $`Q = C \Omega + D` satisfy
$`P^T Q = Q^T P`. -/
theorem transpose_siegelNumerator_mul_siegelFactor (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ)
    (hΩ : Ωᵀ = Ω) :
    (siegelNumerator M Ω)ᵀ * siegelFactor M Ω = (siegelFactor M Ω)ᵀ * siegelNumerator M Ω := by
  obtain ⟨h₁, h₂, h₃⟩ := similitude_relations hM
  rw [siegelNumerator_def, siegelFactor_def]
  exact (key_identities_aux h₁ h₂ h₃ (conjTranspose_map_ofReal _) (conjTranspose_map_ofReal _)
    (conjTranspose_map_ofReal _) (conjTranspose_map_ofReal _) hΩ).1

/-- For $`M = [[A, B], [C, D]]` scaling {name}`J` by {lean}`μ` and symmetric {lean}`Ω`, the
numerator $`P = A \Omega + B` and the automorphy factor $`Q = C \Omega + D` satisfy
$`Q^H P - P^H Q = \mu (\Omega - \Omega^H)`. -/
theorem conjTranspose_siegelFactor_mul_siegelNumerator_sub
    (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hΩ : Ωᵀ = Ω) :
    (siegelFactor M Ω)ᴴ * siegelNumerator M Ω - (siegelNumerator M Ω)ᴴ * siegelFactor M Ω =
      (μ : ℂ) • (Ω - Ωᴴ) := by
  obtain ⟨h₁, h₂, h₃⟩ := similitude_relations hM
  rw [siegelNumerator_def, siegelFactor_def]
  exact (key_identities_aux h₁ h₂ h₃ (conjTranspose_map_ofReal _) (conjTranspose_map_ofReal _)
    (conjTranspose_map_ofReal _) (conjTranspose_map_ofReal _) hΩ).2

/-- *The automorphy factor is invertible.* For {lean}`M` scaling {name}`J` by a nonzero {lean}`μ`
and {lean}`Ω` in the Siegel space, $`C \Omega + D` is invertible. -/
theorem isUnit_det_siegelFactor (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hμ : μ ≠ 0)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) : IsUnit (siegelFactor M Ω).det := by
  -- If `Q v = 0` for `Q = C Ω + D`, then `v* (Im Ω) v = 0` by `Qᴴ P - Pᴴ Q = 2 i μ Im Ω`, so
  -- `v = 0`.
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have h := conjTranspose_siegelFactor_mul_siegelNumerator_sub hM
    (SiegelUpperHalfSpace.transpose_eq hΩ)
  set P := siegelNumerator M Ω
  set Q := siegelFactor M Ω
  have hΩ' : Ω - Ωᴴ = (μ : ℂ)⁻¹ • (Qᴴ * P - Pᴴ * Q) := by
    rw [h, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hμ), one_smul]
  have key : star v ⬝ᵥ ((Qᴴ * P - Pᴴ * Q) *ᵥ v) = 0 := by
    simp [sub_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec, ← star_mulVec]
  have hY := ((SiegelUpperHalfSpace.posDef_im hΩ).map_ofReal).dotProduct_mulVec_pos hv0
  rw [map_im_map_ofReal_of_transpose_eq (SiegelUpperHalfSpace.transpose_eq hΩ), hΩ'] at hY
  simp only [smul_mulVec, dotProduct_smul, key, smul_zero] at hY
  exact lt_irrefl _ hY

/-- *The action is symmetric.* For {lean}`M` scaling {name}`J` by a nonzero {lean}`μ` and {lean}`Ω`
in the Siegel space, $`M \cdot \Omega` is a symmetric matrix. -/
theorem transpose_siegelAction (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hμ : μ ≠ 0)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) : (siegelAction M Ω)ᵀ = siegelAction M Ω := by
  have h₁ := transpose_siegelNumerator_mul_siegelFactor hM (SiegelUpperHalfSpace.transpose_eq hΩ)
  have hQ := isUnit_det_siegelFactor hM hμ hΩ
  set P := siegelNumerator M Ω
  set Q := siegelFactor M Ω
  rw [siegelAction_def, transpose_mul, transpose_nonsing_inv]
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  calc (Qᵀ)⁻¹ * Pᵀ = (Qᵀ)⁻¹ * (Pᵀ * Q) * Q⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hQ]
    _ = P * Q⁻¹ := by rw [h₁, nonsing_inv_mul_cancel_left _ _ hQt]

/-- *The imaginary part of the action.* For {lean}`M` scaling {name}`J` by a nonzero {lean}`μ` and
{lean}`Ω` in the Siegel space,
$`\operatorname{Im}(M \cdot \Omega) = \mu Q^{-H} (\operatorname{Im} \Omega) Q^{-1}` as complex
matrices, where $`Q = C \Omega + D`. -/
theorem siegelAction_map_im_map_ofReal (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ)
    (hμ : μ ≠ 0) (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    ((siegelAction M Ω).map Complex.im).map ((↑) : ℝ → ℂ) =
      (μ : ℂ) • ((siegelFactor M Ω)⁻¹ᴴ * (Ω.map Complex.im).map ((↑) : ℝ → ℂ) *
        (siegelFactor M Ω)⁻¹) := by
  have h₂ := conjTranspose_siegelFactor_mul_siegelNumerator_sub hM
    (SiegelUpperHalfSpace.transpose_eq hΩ)
  have hQ := isUnit_det_siegelFactor hM hμ hΩ
  set P := siegelNumerator M Ω
  set Q := siegelFactor M Ω
  -- `P Q⁻¹ - (P Q⁻¹)ᴴ = Q⁻ᴴ (Qᴴ P - Pᴴ Q) Q⁻¹ = μ Q⁻ᴴ (Ω - Ωᴴ) Q⁻¹`
  have hX : siegelAction M Ω - (siegelAction M Ω)ᴴ = Q⁻¹ᴴ * (Qᴴ * P - Pᴴ * Q) * Q⁻¹ := by
    rw [siegelAction_def, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · have hQh : IsUnit Qᴴ.det := by rwa [det_conjTranspose, isUnit_star]
      rw [conjTranspose_nonsing_inv, nonsing_inv_mul_cancel_left _ _ hQh]
    · rw [conjTranspose_mul, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hQ]
  rw [map_im_map_ofReal_of_transpose_eq (transpose_siegelAction hM hμ hΩ),
    map_im_map_ofReal_of_transpose_eq (SiegelUpperHalfSpace.transpose_eq hΩ), hX, h₂]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

/-- *Positive similitudes preserve the Siegel space.* For {lean}`M` scaling {name}`J` by a positive
{lean}`μ` and {lean}`Ω` in the Siegel space, $`M \cdot \Omega` lies in the Siegel space: it is
symmetric ({name}`TauCeti.transpose_siegelAction`) with imaginary part
$`\mu Q^{-H} (\operatorname{Im} \Omega) Q^{-1}` ({name}`TauCeti.siegelAction_map_im_map_ofReal`). -/
theorem siegelAction_mem (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hμ : 0 < μ)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) : siegelAction M Ω ∈ SiegelUpperHalfSpace g := by
  refine ⟨transpose_siegelAction hM hμ.ne' hΩ, ?_⟩
  have hQ := isUnit_det_siegelFactor hM hμ.ne' hΩ
  have hinj : Function.Injective (siegelFactor M Ω)⁻¹.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hQ))
  have hpos := (((SiegelUpperHalfSpace.posDef_im hΩ).map_ofReal).conjTranspose_mul_mul_same
    hinj).map_re.smul hμ
  convert hpos using 1
  ext i j
  simpa using congrArg Complex.re
    (congrFun (congrFun (siegelAction_map_im_map_ofReal hM hμ.ne' hΩ) i) j)

end Similitude

section Mul

variable {M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {Ω : Matrix (Fin g) (Fin g) ℂ}

/-- *The cocycle relation for the numerator*,
$`A_{MN} \Omega + B_{MN} = (A_M (N \cdot \Omega) + B_M) j(N, \Omega)`, whenever $`j(N, \Omega)` is
invertible. -/
theorem siegelNumerator_mul_of_isUnit (hN : IsUnit (siegelFactor N Ω).det) :
    siegelNumerator (M * N) Ω = siegelNumerator M (siegelAction N Ω) * siegelFactor N Ω := by
  rw [siegelNumerator, map_ofReal_mul]
  exact blockNum_mul_of_isUnit hN

/-- *The cocycle relation* $`j(M N, \Omega) = j(M, N \cdot \Omega) j(N, \Omega)` for the automorphy
factor, whenever $`j(N, \Omega)` is invertible. -/
theorem siegelFactor_mul_of_isUnit (hN : IsUnit (siegelFactor N Ω).det) :
    siegelFactor (M * N) Ω = siegelFactor M (siegelAction N Ω) * siegelFactor N Ω := by
  rw [siegelFactor, map_ofReal_mul]
  exact blockDenom_mul_of_isUnit hN

/-- *Compatibility with products*, whenever $`j(N, \Omega)` is invertible. -/
theorem siegelAction_mul_of_isUnit (hN : IsUnit (siegelFactor N Ω).det) :
    siegelAction (M * N) Ω = siegelAction M (siegelAction N Ω) := by
  rw [siegelAction, map_ofReal_mul]
  exact blockFractionalLinear_mul_of_isUnit hN

variable {ν : ℝ}

/-- *The cocycle relation for the numerator* for {lean}`N` scaling {name}`J` by a nonzero {lean}`ν`
and {lean}`Ω` in the Siegel space. -/
theorem siegelNumerator_mul (hN : Nᵀ * J (Fin g) ℝ * N = ν • J (Fin g) ℝ) (hν : ν ≠ 0)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelNumerator (M * N) Ω = siegelNumerator M (siegelAction N Ω) * siegelFactor N Ω :=
  siegelNumerator_mul_of_isUnit (isUnit_det_siegelFactor hN hν hΩ)

/-- *The cocycle relation* for {lean}`N` scaling {name}`J` by a nonzero {lean}`ν` and {lean}`Ω` in
the Siegel space. -/
theorem siegelFactor_mul (hN : Nᵀ * J (Fin g) ℝ * N = ν • J (Fin g) ℝ) (hν : ν ≠ 0)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelFactor (M * N) Ω = siegelFactor M (siegelAction N Ω) * siegelFactor N Ω :=
  siegelFactor_mul_of_isUnit (isUnit_det_siegelFactor hN hν hΩ)

/-- *The action is compatible with products:* $`(M N) \cdot \Omega = M \cdot (N \cdot \Omega)` for
{lean}`N` scaling {name}`J` by a nonzero {lean}`ν` and {lean}`Ω` in the Siegel space. -/
theorem siegelAction_mul (hN : Nᵀ * J (Fin g) ℝ * N = ν • J (Fin g) ℝ) (hν : ν ≠ 0)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelAction (M * N) Ω = siegelAction M (siegelAction N Ω) :=
  siegelAction_mul_of_isUnit (isUnit_det_siegelFactor hN hν hΩ)

end Mul

/-! ### The action of the positive similitude group -/

namespace SiegelUpperHalfSpace

/-- A positive similitude $`\gamma \in \operatorname{GSp}^+_{2g}(\mathbb{R})` maps the Siegel space
to itself. -/
theorem siegelAction_mem_of_mem_GSpPos {γ : GL (Fin g ⊕ Fin g) ℝ} (hγ : γ ∈ GSpPos (Fin g) ℝ)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelAction γ Ω ∈ SiegelUpperHalfSpace g := by
  obtain ⟨c, hc, hγc⟩ := GSpPos.mem_iff'.1 hγ
  exact siegelAction_mem hγc hc hΩ

/-- For $`\gamma \in \operatorname{GSp}^+_{2g}(\mathbb{R})` and {lean}`Ω` in the Siegel space, the
automorphy factor $`C \Omega + D` is invertible. -/
protected theorem isUnit_det_siegelFactor (γ : GSpPos (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    IsUnit (siegelFactor (γ : GL (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ)).det := by
  obtain ⟨c, hc, hγc⟩ := GSpPos.mem_iff'.1 γ.property
  exact isUnit_det_siegelFactor hγc hc.ne' Ω.property

/-- The fractional linear action $`\gamma \cdot \Omega = (A \Omega + B) (C \Omega + D)^{-1}` of
$`\gamma \in \operatorname{GSp}^+_{2g}(\mathbb{R})` on the Siegel upper half space. -/
noncomputable instance : SMul (GSpPos (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  ⟨fun γ Ω ↦ ⟨siegelAction (γ : GL (Fin g ⊕ Fin g) ℝ) Ω,
    siegelAction_mem_of_mem_GSpPos γ.property Ω.property⟩⟩

/-- The underlying matrix of $`\gamma \cdot \Omega` is $`(A \Omega + B) (C \Omega + D)^{-1}`. -/
@[simp]
theorem coe_smul (γ : GSpPos (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    ((γ • Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      siegelAction (γ : GL (Fin g ⊕ Fin g) ℝ) Ω :=
  (rfl)

/-- *Translations* act on the Siegel space by $`\Omega \mapsto \Omega + B`: if
$`\gamma \in \operatorname{GSp}^+_{2g}(\mathbb{R})` has underlying matrix $`[[1, B], [0, 1]]`, then
$`\gamma \cdot \Omega = \Omega + B`. -/
theorem coe_smul_of_coe_eq_translation {γ : GSpPos (Fin g) ℝ} {B : Matrix (Fin g) (Fin g) ℝ}
    (hγ : (((γ : GL (Fin g ⊕ Fin g) ℝ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) =
      fromBlocks 1 B 0 1) (Ω : SiegelUpperHalfSpace g) :
    ((γ • Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      Ω + B.map ((↑) : ℝ → ℂ) := by
  rw [coe_smul, hγ, siegelAction_translation]

/-- *The involution {name}`J`* acts on the Siegel space by $`\Omega \mapsto -\Omega^{-1}`. -/
theorem coe_symJ_smul (Ω : SiegelUpperHalfSpace g) :
    ((Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) (GLSymplectic.symJ (Fin g) ℝ) •
        Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      -(Ω : Matrix (Fin g) (Fin g) ℂ)⁻¹ := by
  rw [coe_smul, Subgroup.coe_inclusion, GLSymplectic.coe_symJ, siegelAction_J]

/-- *Levi elements* act on the Siegel space by $`\Omega \mapsto U \Omega U^T`. -/
theorem coe_leviHom_smul (U : GL (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    ((Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) (GLSymplectic.leviHom U) •
        Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      (U : Matrix (Fin g) (Fin g) ℝ).map ((↑) : ℝ → ℂ) * Ω *
        ((U : Matrix (Fin g) (Fin g) ℝ).map ((↑) : ℝ → ℂ))ᵀ := by
  rw [coe_smul, Subgroup.coe_inclusion, siegelAction_leviHom]

/-- *Scalars act trivially*: if $`\gamma \in \operatorname{GSp}^+_{2g}(\mathbb{R})` has underlying
matrix $`c \cdot 1` with $`c \ne 0`, then $`\gamma \cdot \Omega = \Omega`. -/
theorem smul_eq_self_of_coe_eq_smul_one {γ : GSpPos (Fin g) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hγ : (((γ : GL (Fin g ⊕ Fin g) ℝ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = c • 1)
    (Ω : SiegelUpperHalfSpace g) : γ • Ω = Ω :=
  Subtype.ext <| by rw [coe_smul, hγ, siegelAction_smul_one hc]

/-- *The action of $`\operatorname{GSp}^+_{2g}(\mathbb{R})` on the Siegel upper half space* is a
group action. -/
noncomputable instance : MulAction (GSpPos (Fin g) ℝ) (SiegelUpperHalfSpace g) where
  one_smul Ω := Subtype.ext <| by
    rw [coe_smul, OneMemClass.coe_one, Units.val_one, siegelAction_one]
  mul_smul γ δ Ω := Subtype.ext <| by
    rw [coe_smul, coe_smul, coe_smul, Subgroup.coe_mul, Units.val_mul]
    exact siegelAction_mul_of_isUnit (SiegelUpperHalfSpace.isUnit_det_siegelFactor δ Ω)

/-- The real symplectic group $`\operatorname{Sp}_{2g}(\mathbb{R})` acts on the Siegel upper half
space through its inclusion in $`\operatorname{GSp}^+_{2g}(\mathbb{R})`, by
$`\gamma \cdot \Omega = (A \Omega + B) (C \Omega + D)^{-1}`. -/
noncomputable instance : MulAction (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  MulAction.compHom _ (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ))

/-- An element of $`\operatorname{Sp}_{2g}(\mathbb{R})` acts as its image in
$`\operatorname{GSp}^+_{2g}(\mathbb{R})`. -/
@[simp]
theorem inclusion_smul (γ : GLSymplectic (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ • Ω = γ • Ω :=
  (rfl)

/-- The underlying matrix of $`\gamma \cdot \Omega`, for
$`\gamma \in \operatorname{Sp}_{2g}(\mathbb{R})`, is $`(A \Omega + B) (C \Omega + D)^{-1}`. -/
@[simp]
theorem coe_GLSymplectic_smul (γ : GLSymplectic (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    ((γ • Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      siegelAction (γ : GL (Fin g ⊕ Fin g) ℝ) Ω :=
  (rfl)

/-- *The cocycle relation*
$`j(\gamma \delta, \Omega) = j(\gamma, \delta \cdot \Omega) j(\delta, \Omega)` on
$`\operatorname{GSp}^+_{2g}(\mathbb{R})`. -/
theorem siegelFactor_mul_smul (γ δ : GSpPos (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    siegelFactor ((γ * δ : GSpPos (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ)
        (Ω : Matrix (Fin g) (Fin g) ℂ) =
      siegelFactor (γ : GL (Fin g ⊕ Fin g) ℝ)
          ((δ • Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) *
        siegelFactor (δ : GL (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ) := by
  rw [coe_smul, Subgroup.coe_mul, Units.val_mul]
  exact siegelFactor_mul_of_isUnit (SiegelUpperHalfSpace.isUnit_det_siegelFactor δ Ω)

/-- The *automorphy factor* $`j(\gamma, \Omega) = C \Omega + D` of
$`\gamma \in \operatorname{GSp}^+_{2g}(\mathbb{R})` at $`\Omega \in H_g`, as an element of
$`\operatorname{GL}_g(\mathbb{C})`: the matrix {forward_lean}`TauCeti.siegelFactor γ Ω`, which is
invertible on the Siegel space ({name}`TauCeti.SiegelUpperHalfSpace.isUnit_det_siegelFactor`). The
cocycle relation $`j(\gamma \delta, \Omega) = j(\gamma, \delta \cdot \Omega) j(\delta, \Omega)`
({name}`TauCeti.SiegelUpperHalfSpace.siegelFactor_mul_smul`) makes it an automorphy factor in the
sense of {name}`TauCeti.AutomorphicBundles.AutomorphyFactor`. -/
noncomputable def autFactor :
    AutomorphicBundles.AutomorphyFactor (GSpPos (Fin g) ℝ) (SiegelUpperHalfSpace g)
      (GL (Fin g) ℂ) where
  toFun γ Ω :=
    ((Matrix.isUnit_iff_isUnit_det _).2 (SiegelUpperHalfSpace.isUnit_det_siegelFactor γ Ω)).unit
  map_one' _ := Units.ext <| by simp
  map_mul' γ δ Ω := Units.ext <| siegelFactor_mul_smul γ δ Ω

/-- The underlying matrix of $`j(\gamma, \Omega)` is $`C \Omega + D`. -/
@[simp]
theorem coe_autFactor (γ : GSpPos (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    (autFactor γ Ω : Matrix (Fin g) (Fin g) ℂ) =
      siegelFactor (γ : GL (Fin g ⊕ Fin g) ℝ) (Ω : Matrix (Fin g) (Fin g) ℂ) :=
  (rfl)

/-- The automorphy factor of a scalar similitude $`c \cdot 1` is the scalar $`c \cdot 1` of
$`\operatorname{GL}_g(\mathbb{C})`. -/
theorem coe_autFactor_of_coe_eq_smul_one {γ : GSpPos (Fin g) ℝ} {c : ℝ}
    (hγ : (((γ : GL (Fin g ⊕ Fin g) ℝ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = c • 1)
    (Ω : SiegelUpperHalfSpace g) :
    (autFactor γ Ω : Matrix (Fin g) (Fin g) ℂ) = (c : ℂ) • 1 := by
  rw [coe_autFactor, hγ, siegelFactor_smul_one]

end SiegelUpperHalfSpace

/-! ### The action of the integral symplectic group on the Siegel space -/

/-- An integral symplectic matrix, viewed over $`\mathbb{R}`, scales {name}`J` by $`1`. -/
theorem transpose_map_intCast_mul_J_mul {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) :
    (M.map ((↑) : ℤ → ℝ))ᵀ * J (Fin g) ℝ * M.map ((↑) : ℤ → ℝ) = (1 : ℝ) • J (Fin g) ℝ := by
  rw [one_smul]
  exact SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem hM (Int.castRingHom ℝ))

/-- For an integral symplectic {lean}`M` and {lean}`Ω` in the Siegel space, the automorphy factor of
the real image of {lean}`M` is invertible. -/
theorem isUnit_det_siegelFactor_map_intCast
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    IsUnit (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω).det :=
  isUnit_det_siegelFactor (transpose_map_intCast_mul_J_mul hM) one_ne_zero hΩ

/-- *The integral symplectic group acts on the Siegel space* by
$`M \cdot \Omega = (A \Omega + B) (C \Omega + D)^{-1}` ({name}`TauCeti.siegelAction` of the real
image of $`M`), which stays in the Siegel space by {name}`TauCeti.siegelAction_mem`. This is the
genus-{lean}`g` analogue of Mathlib's
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction")}`UpperHalfPlane.SLAction`,
the action of $`\operatorname{SL}(2, \mathbb{Z})` on the upper half plane (with
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction")}`UpperHalfPlane.coe_specialLinearGroup_apply`).
-/
@[no_expose]
noncomputable instance : MulAction (symplecticGroup (Fin g) ℤ) (SiegelUpperHalfSpace g) where
  smul M Ω := ⟨siegelAction (M.val.map ((↑) : ℤ → ℝ)) Ω.val,
    siegelAction_mem (transpose_map_intCast_mul_J_mul M.property) one_pos Ω.property⟩
  one_smul Ω := Subtype.ext <| by
    change siegelAction ((1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.castRingHom ℝ))
      Ω.val = Ω.val
    rw [Matrix.map_one _ (map_zero _) (map_one _), siegelAction_one]
  mul_smul M N Ω := Subtype.ext <| by
    change siegelAction ((M.val * N.val).map (Int.castRingHom ℝ)) Ω.val = _
    rw [Matrix.map_mul]
    exact siegelAction_mul_of_isUnit (isUnit_det_siegelFactor_map_intCast N.property Ω.property)

/-- Coercing $`M \cdot \Omega` back to a complex matrix gives the fractional linear formula
{name}`TauCeti.siegelAction` of the real image of {lean}`M`. -/
@[simp]
theorem SiegelUpperHalfSpace.val_smul (M : symplecticGroup (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) :
    ((M • Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      siegelAction ((M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map ((↑) : ℤ → ℝ)) Ω :=
  (rfl)

/-- *$`\operatorname{Sp}_{2g}(\mathbb{Z})` acts on $`H_g` through
$`\operatorname{Sp}_{2g}(\mathbb{R})`*: $`M \cdot \Omega` is the action of the real image of
{lean}`M`, read as an element of {name}`TauCeti.GLSymplectic`. -/
theorem _root_.Matrix.SymplecticGroup.map_intCast_smul (M : symplecticGroup (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) :
    GLSymplectic.map (Fin g) (Int.castRingHom ℝ)
        ((GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).symm M) • Ω = M • Ω :=
  Subtype.ext <| by
    rw [SiegelUpperHalfSpace.coe_GLSymplectic_smul, SiegelUpperHalfSpace.val_smul,
      GLSymplectic.coe_map_mulEquivSymplecticGroup_symm, Int.coe_castRingHom]

/-- *$`-1` acts trivially on $`H_g`*: an element of $`\operatorname{Sp}_{2g}(\mathbb{Z})` with
underlying matrix $`-1` fixes every point. -/
theorem SiegelUpperHalfSpace.smul_eq_self_of_coe_eq_neg_one {M : symplecticGroup (Fin g) ℤ}
    (hM : (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = -1) (Ω : SiegelUpperHalfSpace g) :
    M • Ω = Ω :=
  Subtype.ext <| by
    rw [val_smul, hM, Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one,
      ← neg_one_smul ℝ, siegelAction_smul_one (neg_ne_zero.2 one_ne_zero)]

/-- The symplectic subgroup $`\operatorname{Sp}_{2g}(\mathbb{Z})` of
$`\operatorname{GL}_{2g}(\mathbb{Z})` acts on the Siegel space through its identification
{name}`TauCeti.GLSymplectic.mulEquivSymplecticGroup` with Mathlib's symplectic group. Its subgroups,
such as the principal congruence subgroups
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.CongruenceLevel")}`TauCeti.GLSymplectic.Gamma`,
inherit the action. -/
noncomputable instance : MulAction (GLSymplectic (Fin g) ℤ) (SiegelUpperHalfSpace g) :=
  MulAction.compHom _ (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).toMonoidHom

/-- An element of {lean}`GLSymplectic (Fin g) ℤ` acts as its image in Mathlib's symplectic group. -/
@[simp]
theorem SiegelUpperHalfSpace.mulEquivSymplecticGroup_smul (M : GLSymplectic (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) :
    GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ M • Ω = M • Ω :=
  (rfl)

/-- The underlying matrix of $`M \cdot \Omega` for {forward_lean}`M ∈ GLSymplectic (Fin g) ℤ` is the
generalized Möbius transform by the real image of {lean}`M`. -/
@[simp]
theorem SiegelUpperHalfSpace.coe_GLSymplectic_int_smul (M : GLSymplectic (Fin g) ℤ)
    (Ω : SiegelUpperHalfSpace g) :
    ((M • Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      siegelAction (((M : GL (Fin g ⊕ Fin g) ℤ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map ((↑) : ℤ → ℝ)) Ω := by
  rw [← SiegelUpperHalfSpace.mulEquivSymplecticGroup_smul, SiegelUpperHalfSpace.val_smul,
    GLSymplectic.coe_mulEquivSymplecticGroup]

/-- *{lean}`GLSymplectic (Fin g) ℤ` acts on $`H_g` through {lean}`GLSymplectic (Fin g) ℝ`*:
$`M \cdot \Omega` is the action of the real image of {lean}`M`. -/
theorem GLSymplectic.map_intCast_smul (M : GLSymplectic (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) :
    GLSymplectic.map (Fin g) (Int.castRingHom ℝ) M • Ω = M • Ω := by
  simpa using SymplecticGroup.map_intCast_smul (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ M) Ω

end TauCeti
