/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
import TauCeti.CategoryTheory.Action.TensorPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces of actions in a symmetric rigid category

Let $`V` be a symmetric rigid monoidal category and $`H` a group. Then {name}`Action` $`V` $`H` is
again symmetric and rigid, so both $`V` and {name}`Action` $`V` $`H` carry their canonical spherical
structures, whose pivotal isomorphisms are the Drinfeld isomorphisms. Since the duals, the
evaluations, the coevaluations and the braiding of {name}`Action` $`V` $`H` are those of $`V` on
underlying objects, so are the pivotal isomorphisms ({name}`Action.drinfeldIso_hom_hom`), the traces
and the dimensions: the categorical trace of an equivariant endomorphism is the trace of the
underlying endomorphism in $`V`.

Furthermore, for any action $`X` of type {name}`Action` $`V` $`H`, element $`g : H`, and
$`n : \mathbb{N}`, the categorical trace in $`V` of $`\rho_{X^{\otimes (n+1)}}(g)` followed by the
cyclic shift the underlying morphism of the forward map of {forward}`Action.tensorPowShiftIso` for
$`X` and $`n` equals {tactic}`trace (X.ρ (g ^ (n + 1))).asHom`
({forward}`Action.trace_ρ_comp_tensorPowShiftIso_hom`). For $`V = \operatorname{FGModuleCat}(k)`
this computes the higher Frobenius–Schur indicators of $`\operatorname{FDRep}(k, G)`.

## Main results

* {forward}`Action.rightTrace_hom`, {forward}`Action.leftTrace_hom`, {forward}`Action.trace_hom`:
  the traces of an endomorphism of an action are those of the underlying endomorphism;
* {forward}`Action.quantumDim_hom`: the quantum dimension of an action is that of its underlying
  object;
* {forward}`Action.trace_ρ_comp_tensorPowShiftIso_hom`: the trace of $`g` acting on
  $`\operatorname{tensorPow}(X, n + 1)` composed with the cyclic shift equals the trace of
  $`g^{n + 1}` acting on $`X`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

namespace Action

variable {V : Type*} [Category* V] [MonoidalCategory V] [SymmetricCategory V] [RigidCategory V]
  {H : Type*} [Group H]

/-- The right trace of an endomorphism of an action is the right trace of the underlying
endomorphism. -/
@[simp]
theorem rightTrace_hom {X : Action V H} (f : X ⟶ X) : (rightTrace f).hom = rightTrace f.hom := by
  simp [rightTrace_eq_braiding]

/-- The left trace of an endomorphism of an action is the left trace of the underlying
endomorphism. -/
@[simp]
theorem leftTrace_hom {X : Action V H} (f : X ⟶ X) : (leftTrace f).hom = leftTrace f.hom := by
  rw [leftTrace_eq_rightTrace_of_symmetric, leftTrace_eq_rightTrace_of_symmetric, rightTrace_hom]

/-- The trace of an endomorphism of an action is the trace of the underlying endomorphism. -/
@[simp]
theorem trace_hom {X : Action V H} (f : X ⟶ X) : (trace f).hom = trace f.hom := by
  rw [trace_eq_rightTrace, trace_eq_rightTrace, rightTrace_hom]

/-- The quantum dimension of an action is the quantum dimension of its underlying object. -/
@[simp]
theorem quantumDim_hom (X : Action V H) : (quantumDim X).hom = quantumDim X.V := by
  rw [← trace_id, ← trace_id, trace_hom, id_hom]

/-- The categorical trace in {name}`V` of {lean}`g` acting on {lean}`tensorPow X (n + 1)` followed
by the cyclic shift {lean}`(tensorPowShiftIso X n).hom.hom` equals the categorical trace of
$`g^{n + 1}` acting on {lean}`X.V`. -/
theorem trace_ρ_comp_tensorPowShiftIso_hom (X : Action V H) (g : H) (n : ℕ) :
    trace (((tensorPow X (n + 1)).ρ g).asHom ≫ (tensorPowShiftIso X n).hom.hom) =
      trace (X.ρ (g ^ (n + 1))).asHom := by
  have hconj : ((tensorPow X (n + 1)).ρ g).asHom ≫ (tensorPowShiftIso X n).hom.hom =
      (tensorPowVIso X (n + 1)).hom ≫
        (tensorPowMap (X.ρ g).asHom (n + 1) ≫ (tensorPowShiftIso X.V n).hom) ≫
        (tensorPowVIso X (n + 1)).inv := by
    rw [← cancel_mono (tensorPowVIso X (n + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [tensorPowShiftIso_hom_comp_tensorPowVIso_hom, ρ_comp_tensorPowVIso_hom_assoc]
  have hpow : End.of (X.ρ g).asHom ^ (n + 1) = X.ρ (g ^ (n + 1)) :=
    (map_pow X.ρ g (n + 1)).symm
  have htr : trace (((tensorPow X (n + 1)).ρ g).asHom ≫ (tensorPowShiftIso X n).hom.hom) =
      trace (tensorPowMap (X.ρ g).asHom (n + 1) ≫ (tensorPowShiftIso X.V n).hom) := by
    rw [hconj]
    simpa using trace_conj (tensorPowVIso X (n + 1)).symm
      (tensorPowMap (X.ρ g).asHom (n + 1) ≫ (tensorPowShiftIso X.V n).hom)
  rw [htr, trace_tensorPowMap_comp_tensorPowShiftIso_hom, hpow]

end Action
