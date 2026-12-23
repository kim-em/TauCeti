/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
public import TauCeti.LinearAlgebra.Matrix.Realify
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The Siegel upper half space as a homogeneous space of $`\operatorname{Sp}_{2g}(\mathbb{R})`

The real symplectic group $`\operatorname{Sp}_{2g}(\mathbb{R})` =
{forward_lean}`TauCeti.GLSymplectic (Fin g) ℝ` acts on the Siegel upper half space $`H_g`
({forward_lean}`TauCeti.SiegelUpperHalfSpace g`) through its inclusion in
$`\operatorname{GSp}^+_{2g}(\mathbb{R})`. This file shows that the action is transitive and computes
the stabilizer of the base point $`i\cdot1` ({name}`TauCeti.SiegelUpperHalfSpace.basePoint`), so
that $`H_g \cong \operatorname{Sp}_{2g}(\mathbb{R}) / U(g)`.

_Transitivity._ Write $`\Omega \in H_g` as $`\Omega = X + i Y` with $`X`, $`Y` real symmetric and
$`Y` positive definite, and factor $`Y = C C^T` with $`C` invertible. The Levi element
$`m(C) = \operatorname{diag}(C, C^{-T})` sends $`i\cdot1` to $`C (i\cdot1) C^T = i Y`, and the
translation $`[[1, X], [0, 1]]` then sends $`i Y` to $`X + i Y = \Omega`
({forward}`TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq`). Hence both
$`\operatorname{Sp}_{2g}(\mathbb{R})` and $`\operatorname{GSp}^+_{2g}(\mathbb{R})` act
pretransitively.

_The stabilizer._ A real block matrix $`M = [[A, B], [C, D]]` with $`C i + D` invertible fixes
$`i\cdot1` exactly when $`A i + B = i (C i + D)`, that is when $`D = A` and $`C = -B`
({name}`TauCeti.siegelAction_I_smul_one_eq_iff`). The automorphy factor at the base point is
$`j(M, i\cdot1) = C i + D`, whose realification $`x + i y \mapsto (x, y)` ({name}`Matrix.realify`)
is $`[[D, -C], [C, D]]` ({forward}`TauCeti.realify_siegelFactor_I_smul_one`). So an element $`k` of
the stabilizer is the realification of $`j(k, i\cdot1) = A - i B`, and the symplectic condition on
$`k` is the unitarity of $`j(k, i\cdot1)` ({name}`Matrix.realify_mem_symplecticGroup_iff`). This
gives the group isomorphism $`k \mapsto j(k, i\cdot1)` from the stabilizer of $`i\cdot1` in
$`\operatorname{Sp}_{2g}(\mathbb{R})` onto the unitary group $`U(g)`, with inverse the realification
({forward}`TauCeti.SiegelUpperHalfSpace.stabilizerBasePointEquiv`). Inside
$`\operatorname{GL}_{2g}(\mathbb{R})` the stabilizer is therefore the group
$`\operatorname{Sp}_{2g}(\mathbb{R}) \cap O(2g)` of orthogonal symplectic matrices
({forward}`TauCeti.SiegelUpperHalfSpace.map_subtype_stabilizer_basePoint`), a maximal compact
subgroup of $`\operatorname{Sp}_{2g}(\mathbb{R})`
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.MaximalCompact")}`TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`).

The base point, the action of $`\operatorname{Sp}_{2g}(\mathbb{R})` and the fixed-point condition at
$`i\cdot1` are in {module}`TauCeti.Analysis.Complex.SiegelUpperHalfSpace`.

## Main definitions

* {forward}`TauCeti.SiegelUpperHalfSpace.stabilizerBasePointEquiv`: the stabilizer of $`i\cdot1` in
  $`\operatorname{Sp}_{2g}(\mathbb{R})` is isomorphic to $`U(g)` through $`k \mapsto j(k, i\cdot1)`.

## Main results

* {forward}`TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq`: every point of $`H_g` is
  $`\gamma \cdot (i\cdot1)` for some $`\gamma \in \operatorname{Sp}_{2g}(\mathbb{R})`; the
  {name}`MulAction.IsPretransitive` instances for $`\operatorname{Sp}_{2g}(\mathbb{R})` and
  $`\operatorname{GSp}^+_{2g}(\mathbb{R})` follow.
* {forward}`TauCeti.SiegelUpperHalfSpace.mem_stabilizer_basePoint_iff`: the stabilizer of $`i\cdot1`
  in $`\operatorname{Sp}_{2g}(\mathbb{R})` consists of the matrices $`[[A, B], [-B, A]]`.
* {forward}`TauCeti.SiegelUpperHalfSpace.siegelFactor_basePoint_mem_unitaryGroup`: on the
  stabilizer, the automorphy factor $`j(k, i\cdot1)` is unitary.
* {forward}`TauCeti.SiegelUpperHalfSpace.map_subtype_stabilizer_basePoint`: in
  $`\operatorname{GL}_{2g}(\mathbb{R})`, the stabilizer of $`i\cdot1` is
  $`\operatorname{Sp}_{2g}(\mathbb{R}) \cap O(2g)`.

## References

* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of modular forms*,
  Springer (2008), §2: the transitivity of $`\operatorname{Sp}_{2g}(\mathbb{R})` on $`H_g` and the
  stabilizer $`U(g)` of $`i\cdot1`.
* C. L. Siegel, _Symplectic geometry_, Amer. J. Math. 65 (1943), 1–86.
-/

public section

open Matrix Complex

namespace TauCeti

variable {g : ℕ}

/-! ### The realified automorphy factor at $`i\cdot1` -/

section BasePoint

/-- *The realification of the automorphy factor at $`i\cdot1`.* The real and imaginary parts of
$`j(M, i\cdot1) = C i + D` are $`D` and $`C`, so its realification is $`[[D, -C], [C, D]]`. -/
theorem realify_siegelFactor_I_smul_one (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    (siegelFactor M (I • 1)).realify =
      fromBlocks M.toBlocks₂₂ (-M.toBlocks₂₁) M.toBlocks₂₁ M.toBlocks₂₂ := by
  ext (i | i) (j | j) <;> simp [siegelFactor_I_smul_one]

end BasePoint

namespace SiegelUpperHalfSpace

/-! ### Transitivity -/

/-- *$`\operatorname{Sp}_{2g}(\mathbb{R})` acts transitively on the Siegel upper half space.* Every
$`\Omega = X + i Y` in $`H_g` is $`\gamma \cdot (i\cdot1)` with
$`\gamma = [[1, X], [0, 1]] \cdot \operatorname{diag}(C, C^{-T})` for any invertible $`C` with
$`C C^T = Y`. -/
theorem exists_smul_basePoint_eq (Ω : SiegelUpperHalfSpace g) :
    ∃ γ : GLSymplectic (Fin g) ℝ, γ • basePoint = Ω := by
  set X := (Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.re
  obtain ⟨C, hC⟩ := (posDef_im Ω.property).exists_generalLinearGroup_mul_transpose_eq
  have hX : X.IsSymm := by
    rw [IsSymm, ← transpose_map, transpose_eq Ω.property]
  -- `m(C)` sends `i·1` to `C (i·1) Cᵀ = i Y`.
  have hm : ((GLSymplectic.leviHom C • basePoint : SiegelUpperHalfSpace g) :
      Matrix (Fin g) (Fin g) ℂ) = I • (Ω.val.map Complex.im).map ((↑) : ℝ → ℂ) := by
    rw [← inclusion_smul, coe_leviHom_smul, coe_basePoint, ← hC]
    simp [transpose_map]
  -- Then the translation `[[1, X], [0, 1]]` of `Sp_{2g}(ℝ)` adds `X`.
  refine ⟨GLSymplectic.upperUnipotent X hX * GLSymplectic.leviHom C, Subtype.ext ?_⟩
  rw [mul_smul, coe_GLSymplectic_smul, hm, GLSymplectic.coe_upperUnipotent,
    siegelAction_translation]
  ext i j
  apply Complex.ext <;> simp [X]

instance : MulAction.IsPretransitive (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  (MulAction.isPretransitive_iff_base basePoint).2 exists_smul_basePoint_eq

instance : MulAction.IsPretransitive (GSpPos (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  MulAction.IsPretransitive.of_compHom
    (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ))

/-! ### The stabilizer of the base point -/

/-- *The stabilizer of the base point.* An element $`k = [[A, B], [C, D]]` of
$`\operatorname{Sp}_{2g}(\mathbb{R})` fixes $`i\cdot1` exactly when $`D = A` and $`C = -B`. -/
theorem mem_stabilizer_basePoint_iff {k : GLSymplectic (Fin g) ℝ} :
    k ∈ MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g) ↔
      ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₂ =
          ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₁₁ ∧
        ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₁ =
          -((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₁₂ := by
  have hk := SiegelUpperHalfSpace.isUnit_det_siegelFactor
    (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) k) basePoint
  rw [coe_basePoint] at hk
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_GLSymplectic_smul, coe_basePoint]
  exact siegelAction_I_smul_one_eq_iff hk

variable {k : GLSymplectic (Fin g) ℝ}

/-- An element {lean}`k` of the stabilizer of $`i\cdot1` is the realification of its automorphy
factor $`j(k, i\cdot1) = A - i B`. -/
theorem realify_siegelFactor_basePoint
    (hk : k ∈ MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
    (siegelFactor (k : GL (Fin g ⊕ Fin g) ℝ) (I • 1)).realify =
      ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) := by
  obtain ⟨hD, hC⟩ := mem_stabilizer_basePoint_iff.1 hk
  conv_rhs => rw [← fromBlocks_toBlocks ((k : GL (Fin g ⊕ Fin g) ℝ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)]
  rw [realify_siegelFactor_I_smul_one, hD, hC, neg_neg]

/-- *The automorphy factor is unitary on the stabilizer*: for {lean}`k` in the stabilizer of
$`i\cdot1` in $`\operatorname{Sp}_{2g}(\mathbb{R})`, $`j(k, i\cdot1)` lies in $`U(g)`. -/
theorem siegelFactor_basePoint_mem_unitaryGroup
    (hk : k ∈ MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
    siegelFactor (k : GL (Fin g ⊕ Fin g) ℝ) (I • 1) ∈ unitaryGroup (Fin g) ℂ := by
  rw [← realify_mem_symplecticGroup_iff, realify_siegelFactor_basePoint hk,
    ← GLSymplectic.mem_iff_mem_symplecticGroup]
  exact k.property

/-- The automorphy factor at $`i\cdot1` of the realification of a matrix is that matrix. -/
theorem siegelFactor_realify_I_smul_one (u : Matrix (Fin g) (Fin g) ℂ) :
    siegelFactor u.realify (I • 1) = u := by
  ext i j
  apply Complex.ext <;> simp [siegelFactor_I_smul_one]

/-- *The stabilizer of $`i\cdot1` in $`\operatorname{Sp}_{2g}(\mathbb{R})` is the unitary group
$`U(g)`.* The isomorphism sends $`k = [[A, B], [-B, A]]` to its automorphy factor
$`j(k, i\cdot1) = A - i B`; its inverse is the realification {name}`Matrix.realify`. -/
noncomputable def stabilizerBasePointEquiv :
    MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g) ≃*
      unitaryGroup (Fin g) ℂ where
  toFun k := ⟨siegelFactor ((k : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) (I • 1),
    siegelFactor_basePoint_mem_unitaryGroup k.property⟩
  invFun u := ⟨⟨GeneralLinearGroup.realify (Fin g) ℂ (Unitary.toUnits u),
    (GeneralLinearGroup.range_realify_comp_toUnits.le ⟨u, rfl⟩).1⟩, by
    rw [mem_stabilizer_basePoint_iff]
    exact ⟨by simp, by simp⟩⟩
  left_inv k := by
    refine Subtype.ext <| Subtype.ext <| Units.ext ?_
    simp only [GeneralLinearGroup.coe_realify, Unitary.val_toUnits_apply]
    exact realify_siegelFactor_basePoint k.property
  right_inv u := Subtype.ext <| by
    simp only [GeneralLinearGroup.coe_realify, Unitary.val_toUnits_apply]
    exact siegelFactor_realify_I_smul_one _
  map_mul' k l := by
    -- Both sides realify to `k l`, and realification is injective and multiplicative.
    refine Subtype.ext <| Matrix.realify_injective ?_
    simp only [Submonoid.coe_mul, realify_mul]
    rw [realify_siegelFactor_basePoint (k * l).property, realify_siegelFactor_basePoint k.property,
      realify_siegelFactor_basePoint l.property, Subgroup.coe_mul, Subgroup.coe_mul,
      Units.val_mul]

@[simp]
theorem coe_stabilizerBasePointEquiv_apply
    (k : MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
    (stabilizerBasePointEquiv k : Matrix (Fin g) (Fin g) ℂ) =
      siegelFactor ((k : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) (I • 1) :=
  (rfl)

/-- The element of the stabilizer of $`i\cdot1` corresponding to $`u \in U(g)` is the realification
$`[[\operatorname{Re} u, -\operatorname{Im} u], [\operatorname{Im} u, \operatorname{Re} u]]` of
{lean}`u`. -/
@[simp]
theorem coe_stabilizerBasePointEquiv_symm_apply (u : unitaryGroup (Fin g) ℂ) :
    ((((stabilizerBasePointEquiv.symm u :
        MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
          GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = (u : Matrix (Fin g) (Fin g) ℂ).realify :=
  (GeneralLinearGroup.coe_realify _).trans (congrArg Matrix.realify (Unitary.val_toUnits_apply u))

/-- *The stabilizer of $`i\cdot1` is $`\operatorname{Sp}_{2g}(\mathbb{R}) \cap O(2g)`*: inside
$`\operatorname{GL}_{2g}(\mathbb{R})`, the elements of $`\operatorname{Sp}_{2g}(\mathbb{R})` fixing
the base point are exactly the orthogonal symplectic matrices. -/
theorem map_subtype_stabilizer_basePoint :
    (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)).map
        (GLSymplectic (Fin g) ℝ).subtype =
      GLSymplectic (Fin g) ℝ ⊓ unitarySubgroup (GL (Fin g ⊕ Fin g) ℝ) := by
  -- Both sides are the realifications of `U(g)`, by `stabilizerBasePointEquiv`.
  rw [← GeneralLinearGroup.range_realify_comp_toUnits]
  ext M
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨stabilizerBasePointEquiv ⟨k, hk⟩, Units.ext <| by
      simpa using realify_siegelFactor_basePoint hk⟩
  · rintro ⟨u, rfl⟩
    exact ⟨stabilizerBasePointEquiv.symm u, (stabilizerBasePointEquiv.symm u).property,
      Units.ext <| by simp⟩

end SiegelUpperHalfSpace

end TauCeti
