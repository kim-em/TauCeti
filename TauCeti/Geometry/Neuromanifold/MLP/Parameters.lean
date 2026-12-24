/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Neuromanifold.Dense
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Parameter coordinates of MLPs

For an MLP specification $`A`, the affine parameters are indexed by the finite type
{forward}`TauCeti.Neuromanifold.MLPSpec.ParameterIndex` of $`A` (written A.ParameterIndex): for each
layer {forward_lean}`(i : Fin L)`, one index for each entry of the weight matrix $`W_{i+1}` and one
for each coordinate of the bias $`b_{i+1}`. The bias-free parameters are indexed by
{forward}`TauCeti.Neuromanifold.MLPSpec.WeightIndex` of $`A` (written A.WeightIndex), the matrix
entries alone. The equivalences
{forward (full := TauCeti.Neuromanifold.MLPSpec.parameterEquiv)}`MLPSpec.parameterEquiv` and
{forward (full := TauCeti.Neuromanifold.MLPSpec.weightEquiv)}`MLPSpec.weightEquiv` reassemble the
parameter tuples from these coordinates, layer by layer through
{forward_lean (ns := TauCeti.Neuromanifold.MLPSpec)}`denseParameterEquiv` and
{forward_lean (ns := TauCeti.Neuromanifold.MLPSpec)}`linearParameterEquiv`. The index types are
finite, with $`\sum_i (d_{i+1} d_i + d_{i+1})` and $`\sum_i d_{i+1} d_i` elements, so
{name}`Fintype.equivFin` numbers them as {forward_lean}`Fin p` for that count $`p`.
-/

public section

namespace TauCeti.Neuromanifold

namespace MLPSpec

variable {K : Type*} {L : ℕ}

/-- The coordinates of the affine parameters of {lean}`A`: for the layer at $`i`, a matrix position
$`(o, j)` of $`W_{i+1}` or an output coordinate $`o` of $`b_{i+1}`. -/
abbrev ParameterIndex (A : MLPSpec K L) : Type :=
  Σ i : Fin L, Fin (A.width i.succ) × Fin (A.width i.castSucc) ⊕ Fin (A.width i.succ)

/-- The coordinates of the bias-free parameters of {lean}`A`: for the layer at $`i`, a matrix
position $`(o, j)` of $`W_{i+1}`. -/
abbrev WeightIndex (A : MLPSpec K L) : Type :=
  Σ i : Fin L, Fin (A.width i.succ) × Fin (A.width i.castSucc)

/-- The number of affine parameters of {lean}`A`: the sizes of all weight matrices and biases. -/
theorem card_parameterIndex (A : MLPSpec K L) :
    Fintype.card A.ParameterIndex =
      ∑ i : Fin L, (A.width i.succ * A.width i.castSucc + A.width i.succ) := by
  simp

/-- The number of bias-free parameters of {lean}`A`: the sizes of all weight matrices. -/
theorem card_weightIndex (A : MLPSpec K L) :
    Fintype.card A.WeightIndex = ∑ i : Fin L, A.width i.succ * A.width i.castSucc := by
  simp

/-- The affine parameters of {lean}`A`, read off from their coordinates layer by layer. -/
def parameterEquiv (A : MLPSpec K L) : (A.ParameterIndex → K) ≃ A.Parameters :=
  (Equiv.piCurry fun _ _ => K).trans (Equiv.piCongrRight fun _ => denseParameterEquiv K _ _)

/-- The bias-free parameters of {lean}`A`, read off from their coordinates layer by layer. -/
def weightEquiv (A : MLPSpec K L) : (A.WeightIndex → K) ≃ A.Weights :=
  (Equiv.piCurry fun _ _ => K).trans (Equiv.piCongrRight fun _ => linearParameterEquiv K _ _)

/-- The weight matrices read off from affine parameter coordinates. -/
@[simp] theorem parameterEquiv_apply_fst (A : MLPSpec K L) (v : A.ParameterIndex → K)
    (i : Fin L) (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    (A.parameterEquiv v i).1 o j = v ⟨i, .inl (o, j)⟩ := by
  simp [parameterEquiv, Sigma.curry]

/-- The biases read off from affine parameter coordinates. -/
@[simp] theorem parameterEquiv_apply_snd (A : MLPSpec K L) (v : A.ParameterIndex → K)
    (i : Fin L) (o : Fin (A.width i.succ)) :
    (A.parameterEquiv v i).2 o = v ⟨i, .inr o⟩ := by
  simp [parameterEquiv, Sigma.curry]

/-- The affine parameter coordinate at a matrix position is the corresponding weight. -/
@[simp] theorem parameterEquiv_symm_apply_inl (A : MLPSpec K L) (θ : A.Parameters) (i : Fin L)
    (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    A.parameterEquiv.symm θ ⟨i, .inl (o, j)⟩ = (θ i).1 o j := by
  simp [parameterEquiv, Sigma.uncurry]

/-- The affine parameter coordinate at a bias position is the corresponding bias. -/
@[simp] theorem parameterEquiv_symm_apply_inr (A : MLPSpec K L) (θ : A.Parameters) (i : Fin L)
    (o : Fin (A.width i.succ)) :
    A.parameterEquiv.symm θ ⟨i, .inr o⟩ = (θ i).2 o := by
  simp [parameterEquiv, Sigma.uncurry]

/-- The weight matrices read off from bias-free parameter coordinates. -/
@[simp] theorem weightEquiv_apply (A : MLPSpec K L) (v : A.WeightIndex → K) (i : Fin L)
    (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    A.weightEquiv v i o j = v ⟨i, (o, j)⟩ := by
  simp [weightEquiv, Sigma.curry]

/-- The bias-free parameter coordinate at a matrix position is the corresponding weight. -/
@[simp] theorem weightEquiv_symm_apply (A : MLPSpec K L) (w : A.Weights) (i : Fin L)
    (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    A.weightEquiv.symm w ⟨i, (o, j)⟩ = w i o j := by
  simp [weightEquiv, Sigma.uncurry]

end MLPSpec

end TauCeti.Neuromanifold
