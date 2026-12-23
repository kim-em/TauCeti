/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Manifold
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Topology
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Topology.Algebra.SymplecticGroup
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The proper action of $`\operatorname{Sp}_{2g}(\mathbb{R})` on the Siegel upper half space

The real symplectic group $`\operatorname{Sp}_{2g}(\mathbb{R})` acts properly on the Siegel upper
half space $`H_g`, and hence every discrete subgroup of $`\operatorname{Sp}_{2g}(\mathbb{R})` acts
properly discontinuously on $`H_g`. This is the genus-$`g` analogue of Mathlib's
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction")}`UpperHalfPlane.instProperSMul`
and
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction")}`UpperHalfPlane.instProperlyDiscontinuousSL2RSubgroup`.

The proof follows Mathlib's genus-one argument. Since the action is transitive, it suffices that the
orbit map $`\gamma \mapsto \gamma \cdot i\cdot1` is proper
({name}`MulAction.properSMul_of_proper_orbitMap`). For $`\gamma = [[A, B], [C, D]]` the imaginary
part of $`\gamma \cdot i\cdot1` is $`((C i + D)(C i + D)^{\mathsf{H}})^{-1}`, and the symplectic
relation $`C D^T = D C^T` makes this

```
Im(γ · i·1)⁻¹ = C Cᵀ + D Dᵀ
```

({forward}`TauCeti.SiegelUpperHalfSpace.inv_map_im_smul_basePoint`). The diagonal of the right-hand
side bounds every entry of $`C` and $`D`, and on a compact set of $`H_g` the trace of
$`\operatorname{Im}(\Omega)^{-1}` is bounded; so the $`\gamma` with $`\gamma \cdot i\cdot1` in a
compact set have bounded $`C` and $`D`. Applying this to $`J \gamma = [[-C, -D], [A, B]]`, which
carries $`i\cdot1` into the image of the compact set under $`\Omega \mapsto -\Omega^{-1}`, bounds
$`A` and $`B`. Since $`\operatorname{Sp}_{2g}(\mathbb{R})` is closed in the matrices, a closed set
of symplectic matrices with bounded entries is compact.

## Main results

* {forward}`TauCeti.SiegelUpperHalfSpace.inv_map_im_smul_basePoint`:
  $`\operatorname{Im}(\gamma \cdot i\cdot1)^{-1} = C C^T + D D^T`.
* {forward}`TauCeti.SiegelUpperHalfSpace.isProperMap_smul_basePoint`: the orbit map
  $`\gamma \mapsto \gamma \cdot i\cdot1` of $`\operatorname{Sp}_{2g}(\mathbb{R})` is proper.
* The instance
  {forward_lean}`ProperSMul (TauCeti.GLSymplectic (Fin g) ℝ) (TauCeti.SiegelUpperHalfSpace g)`.
* The instance
  {forward_lean}`∀ (Γ : Subgroup (TauCeti.GLSymplectic (Fin g) ℝ)) [DiscreteTopology Γ], ProperlyDiscontinuousSMul Γ (TauCeti.SiegelUpperHalfSpace g)`
  for every discrete subgroup $`\Gamma` of $`\operatorname{Sp}_{2g}(\mathbb{R})`. Conversely a
  subgroup acting properly discontinuously is discrete
  ({name}`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`).

For $`g > 0` the action of $`\operatorname{GSp}^{+}_{2g}(\mathbb{R})` is not proper: the positive
scalars act trivially ({name}`TauCeti.SiegelUpperHalfSpace.smul_eq_self_of_coe_eq_smul_one`), so
every stabilizer is noncompact.

## References

* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of Modular
  Forms* (2008), §2.
* H. Klingen, _Introductory lectures on Siegel modular forms_ (1990), Chapter I, §2.
* The genus-one argument is Mathlib's
  {name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction")}`UpperHalfPlane.isProperMap_smul_I`,
  in {module -checked}`Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction` (David Loeffler).
-/

public section

open Matrix Complex

namespace TauCeti

namespace SiegelUpperHalfSpace

variable {g : ℕ}

/-! ### The imaginary part of $`\gamma \cdot i\cdot1` -/

/-- *The imaginary part of $`\gamma \cdot i\cdot1`.* For $`\gamma = [[A, B], [C, D]]` in
$`\operatorname{Sp}_{2g}(\mathbb{R})`,
$`\operatorname{Im}(\gamma \cdot i\cdot1)^{-1} = C C^T + D D^T`. -/
theorem inv_map_im_smul_basePoint (γ : GLSymplectic (Fin g) ℝ) :
    (((γ • basePoint : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ).map Complex.im)⁻¹ =
      ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₁ *
          ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₁ᵀ +
        ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₂ *
          ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₂ᵀ := by
  set M := ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  have hM : Mᵀ * J (Fin g) ℝ * M = (1 : ℝ) • J (Fin g) ℝ := by
    rw [one_smul]
    exact GLSymplectic.mem_iff'.1 γ.property
  -- `C Dᵀ = D Cᵀ`, the second block relation of `M J Mᵀ = J`.
  have hCD : C * Dᵀ = D * Cᵀ := by
    have h : (Mᵀ)ᵀ * J (Fin g) ℝ * Mᵀ = (1 : ℝ) • J (Fin g) ℝ := by
      rw [one_smul, transpose_transpose]
      exact GLSymplectic.mem_iff.1 γ.property
    exact (transpose_mul_J_mul_eq_smul_iff_toBlocks.1 h).2.1
  set Q := siegelFactor M (I • 1) with hQdef
  have hQ : IsUnit Q.det := isUnit_det_siegelFactor hM one_ne_zero I_smul_one_mem
  -- `Im(γ · i·1) = Q⁻ᴴ Q⁻¹` as complex matrices.
  have hY : (((γ • basePoint : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ).map
      Complex.im).map ((↑) : ℝ → ℂ) = Q⁻¹ᴴ * Q⁻¹ := by
    have him : ((I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im).map ((↑) : ℝ → ℂ) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [coe_GLSymplectic_smul, coe_basePoint,
      siegelAction_map_im_map_ofReal hM one_ne_zero I_smul_one_mem, him, Complex.ofReal_one,
      one_smul, Matrix.mul_one]
  -- `Q Qᴴ = C Cᵀ + D Dᵀ`, by `Q = C i + D` and `C Dᵀ = D Cᵀ`.
  have hQQ : Q * Qᴴ = (C * Cᵀ + D * Dᵀ).map ((↑) : ℝ → ℂ) := by
    -- The image of `C Dᵀ = D Cᵀ` in complex matrices.
    have hCD' : C.map ((↑) : ℝ → ℂ) * (D.map ((↑) : ℝ → ℂ))ᵀ =
        D.map ((↑) : ℝ → ℂ) * (C.map ((↑) : ℝ → ℂ))ᵀ := by
      rw [← transpose_map, ← transpose_map, ← map_ofReal_mul, ← map_ofReal_mul, hCD]
    rw [hQdef, siegelFactor_I_smul_one, conjTranspose_add, conjTranspose_smul,
      conjTranspose_map_ofReal, conjTranspose_map_ofReal, Complex.star_def, Complex.conj_I,
      I_smul_add_mul_neg_I_smul_add hCD', Matrix.map_add _ Complex.ofReal_add, map_ofReal_mul,
      map_ofReal_mul, transpose_map, transpose_map]
  refine Matrix.inv_eq_right_inv (Matrix.map_injective Complex.ofReal_injective ?_)
  beta_reduce
  rw [map_ofReal_mul, hY, ← hQQ, map_ofReal_one,
    Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hQ, ← conjTranspose_mul,
    mul_nonsing_inv _ hQ, conjTranspose_one]

/-! ### The orbit map of $`i\cdot1` is proper -/

/-- On a compact set of $`H_g`, the trace of $`\operatorname{Im}(\Omega)^{-1}` is bounded above. -/
private theorem exists_trace_inv_map_im_le {K : Set (SiegelUpperHalfSpace g)} (hK : IsCompact K) :
    ∃ c, ∀ Ω ∈ K, ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im)⁻¹.trace ≤ c := by
  have hcont : Continuous fun Ω : SiegelUpperHalfSpace g ↦
      ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im)⁻¹.trace :=
    ((continuous_subtypeVal.matrix_map Complex.continuous_im).matrix_inv
      fun Ω ↦ det_im_ne_zero Ω.property).matrix_trace
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨c, fun Ω hΩ ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc Ω hΩ)⟩

/-- The elements $`\gamma = [[A, B], [C, D]]` of $`\operatorname{Sp}_{2g}(\mathbb{R})` carrying
$`i\cdot1` into a compact set have bounded $`C` and $`D`: their squared entries are bounded by
$`\operatorname{tr}(\operatorname{Im}(\gamma \cdot i\cdot1)^{-1}) = \|C\|^2 + \|D\|^2`.
-/
private theorem exists_abs_apply_inr_le {K : Set (SiegelUpperHalfSpace g)} (hK : IsCompact K) :
    ∃ c, ∀ γ : GLSymplectic (Fin g) ℝ, γ • basePoint ∈ K → ∀ i j,
      |((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (.inr i) j| ≤ c := by
  obtain ⟨c, hc⟩ := exists_trace_inv_map_im_le hK
  refine ⟨√c, fun γ hγ i j ↦ Real.abs_le_sqrt ?_⟩
  have h := hc _ hγ
  set M := ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
  rw [inv_map_im_smul_basePoint, trace_add, trace_mul_comm M.toBlocks₂₁,
    trace_mul_comm M.toBlocks₂₂] at h
  have hC := trace_transpose_mul_self_nonneg M.toBlocks₂₁
  have hD := trace_transpose_mul_self_nonneg M.toBlocks₂₂
  rw [sq]
  -- The entries of `M` in the rows `inr i` are by definition those of the blocks
  -- `C = M.toBlocks₂₁` and `D = M.toBlocks₂₂`.
  rcases j with j | j
  · exact (mul_self_le_trace_transpose_mul_self M.toBlocks₂₁ i j).trans (by linarith)
  · exact (mul_self_le_trace_transpose_mul_self M.toBlocks₂₂ i j).trans (by linarith)

/-- The elements of $`\operatorname{Sp}_{2g}(\mathbb{R})` carrying $`i\cdot1` into a compact set
have bounded entries. The bottom rows are bounded by {name}`exists_abs_apply_inr_le`; the top rows
of $`\gamma` are the bottom rows of $`J \gamma`, which carries $`i\cdot1` into the compact image of
the set under {name}`J`. -/
private theorem exists_abs_apply_le {K : Set (SiegelUpperHalfSpace g)} (hK : IsCompact K) :
    ∃ c, ∀ γ : GLSymplectic (Fin g) ℝ, γ • basePoint ∈ K → ∀ i j,
      |((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) i j| ≤ c := by
  obtain ⟨c₁, hc₁⟩ := exists_abs_apply_inr_le hK
  obtain ⟨c₂, hc₂⟩ := exists_abs_apply_inr_le (hK.smul (GLSymplectic.symJ (Fin g) ℝ))
  refine ⟨max c₁ c₂, fun γ hγ i j ↦ ?_⟩
  rcases i with i | i
  · have h := hc₂ (GLSymplectic.symJ (Fin g) ℝ * γ)
      (by rw [mul_smul]; exact Set.smul_mem_smul_set hγ) i j
    refine le_max_of_le_right (le_of_eq_of_le ?_ h)
    simp [GLSymplectic.coe_symJ, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · exact le_max_of_le_left (hc₁ γ hγ i j)

/-- *The orbit map of $`i\cdot1` is proper.* The map $`\operatorname{Sp}_{2g}(\mathbb{R}) \to H_g`,
$`\gamma \mapsto \gamma \cdot i\cdot1`, is proper: the $`\gamma` carrying $`i\cdot1` into a compact
set form a closed set of symplectic matrices with bounded entries. This is the genus-{lean}`g`
analogue of Mathlib's
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction")}`UpperHalfPlane.isProperMap_smul_I`.
-/
theorem isProperMap_smul_basePoint :
    IsProperMap fun γ : GLSymplectic (Fin g) ℝ ↦ γ • (basePoint : SiegelUpperHalfSpace g) := by
  have hcont : Continuous fun γ : GLSymplectic (Fin g) ℝ ↦
      γ • (basePoint : SiegelUpperHalfSpace g) :=
    continuous_id.smul continuous_const
  refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_abs_apply_le hK
  -- The matrices with entries in `[-c, c]` form a compact box.
  have hbox : IsCompact {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ | ∀ i j, |M i j| ≤ c} := by
    simpa only [Set.matrix, Set.mem_Icc, ← abs_le] using
      (isCompact_Icc.matrix : IsCompact ((Set.Icc (-c) c).matrix :
        Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)))
  exact ((GLSymplectic.isClosedEmbedding_coe (Fin g) ℝ).isCompact_preimage hbox).of_isClosed_subset
    (hK.isClosed.preimage hcont) fun γ hγ ↦ hc γ hγ

/-- *$`\operatorname{Sp}_{2g}(\mathbb{R})` acts properly on the Siegel upper half space.* -/
instance : ProperSMul (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_smul_basePoint

/-! ### Discrete subgroups act properly discontinuously -/

/-- *Discrete subgroups of $`\operatorname{Sp}_{2g}(\mathbb{R})` act properly discontinuously* on
the Siegel upper half space. Conversely, by
{name}`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`, a subgroup acting properly
discontinuously is discrete. This is the genus-{lean}`g` analogue of Mathlib's
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction")}`UpperHalfPlane.instProperlyDiscontinuousSL2RSubgroup`.
-/
instance (Γ : Subgroup (GLSymplectic (Fin g) ℝ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (SiegelUpperHalfSpace g) :=
  Γ.properlyDiscontinuousSMul_iff_discreteTopology.2 ‹_›

end SiegelUpperHalfSpace

end TauCeti
