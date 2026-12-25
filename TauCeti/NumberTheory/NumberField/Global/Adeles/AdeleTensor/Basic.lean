/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.Topology.Algebra.Module.ModuleTopology

import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.NumberTheory.NumberField.Countable
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of adelic vector spaces

Let $`K` be a number field with adele ring $`\mathbb{A}` and let $`V` be a finite-dimensional
$`K`-vector space. This file collects topological facts about
$`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` with its module topology over $`\mathbb{A}`, all
obtained coordinatewise from the case $`V = K` through a basis of $`V`:

* $`V_{\mathbb{A}}` is a topological additive group, locally compact, σ-compact and second countable
  ({forward}`TauCeti.GlobalNumberFields.isTopologicalAddGroup_adeleTensor`,
  {forward}`TauCeti.GlobalNumberFields.locallyCompactSpace_adeleTensor`,
  {forward}`TauCeti.GlobalNumberFields.sigmaCompactSpace_adeleTensor`,
  {forward}`TauCeti.GlobalNumberFields.secondCountableTopology_adeleTensor`);
* the base change of a bilinear form on $`V` is jointly continuous on $`V_{\mathbb{A}}`
  ({forward}`TauCeti.GlobalNumberFields.continuous_baseChange_adele`);
* $`V`, embedded as $`v \mapsto 1 \otimes v`, is discrete and cocompact in $`V_{\mathbb{A}}`: a
  compact set meets it in finitely many points and a compact set of representatives exists
  ({forward}`TauCeti.GlobalNumberFields.finite_preimage_one_tmul_of_isCompact`,
  {forward}`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_one_tmul_mem`), from the
  corresponding facts for $`K \subseteq \mathbb{A}`
  ({name}`TauCeti.GlobalNumberFields.finite_setOf_comp_mem_of_isCompact`,
  {name}`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem`).

The topology on $`V_{\mathbb{A}}` is any topology with an instance of {name}`IsModuleTopology` for
$`\mathbb{A}` on $`\mathbb{A} \otimes_K V`, as in
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange")}`TauCeti.GlobalNumberFields.adeleBaseChangeEquiv`.
-/

public section

noncomputable section

open Function Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

omit [FiniteDimensional K V] in
/-- $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` is a topological additive group for its module
topology. -/
instance isTopologicalAddGroup_adeleTensor : IsTopologicalAddGroup (𝔸[K] ⊗[K] V) :=
  IsModuleTopology.isTopologicalAddGroup 𝔸[K] _

/-- $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` is locally compact for its module topology. -/
instance locallyCompactSpace_adeleTensor : LocallyCompactSpace (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.locallyCompactSpace ((Module.finBasis K V).baseChange 𝔸[K])

/-- $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` is σ-compact for its module topology. -/
instance sigmaCompactSpace_adeleTensor : SigmaCompactSpace (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.sigmaCompactSpace ((Module.finBasis K V).baseChange 𝔸[K])

/-- $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` is second countable for its module topology. -/
instance secondCountableTopology_adeleTensor : SecondCountableTopology (𝔸[K] ⊗[K] V) :=
  TauCeti.ModuleTopology.secondCountableTopology ((Module.finBasis K V).baseChange 𝔸[K])

/-- The base change of a bilinear form to $`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` is jointly
continuous for the module topology. -/
theorem continuous_baseChange_adele (B : LinearMap.BilinForm K V) :
    Continuous fun p : (𝔸[K] ⊗[K] V) × (𝔸[K] ⊗[K] V) ↦ B.baseChange 𝔸[K] p.1 p.2 :=
  IsModuleTopology.continuous_bilinear_of_finite_left (B.baseChange 𝔸[K])

/-- *{lean}`V` is discrete in $`V_{\mathbb{A}}`*: a compact subset of
$`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` contains $`1 \otimes w` for only finitely many
$`w \in V`. -/
theorem finite_preimage_one_tmul_of_isCompact {s : Set (𝔸[K] ⊗[K] V)} (hs : IsCompact s) :
    {w : V | (1 : 𝔸[K]) ⊗ₜ[K] w ∈ s}.Finite := by
  let b := Module.finBasis K V
  let e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  refine ((finite_setOf_comp_mem_of_isCompact (hs.image e.continuous)).preimage
    b.equivFun.injective.injOn).subset fun w hw ↦ ⟨_, hw, funext fun i ↦ ?_⟩
  simp [e]

/-- *{lean}`V` is cocompact in $`V_{\mathbb{A}}`*: there is a compact subset $`D` of
$`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` such that every element of $`V_{\mathbb{A}}` is
translated into $`D` by some $`1 \otimes w` with $`w \in V`. -/
theorem exists_isCompact_forall_exists_sub_one_tmul_mem :
    ∃ D : Set (𝔸[K] ⊗[K] V), IsCompact D ∧ ∀ y, ∃ w : V, y - (1 : 𝔸[K]) ⊗ₜ[K] w ∈ D := by
  obtain ⟨D, hD, hDK⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  let b := Module.finBasis K V
  let e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  refine ⟨e ⁻¹' Set.univ.pi fun _ ↦ D,
    e.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ hD), fun y ↦ ?_⟩
  choose ξ hξ using fun i ↦ hDK ((b.baseChange 𝔸[K]).equivFun y i)
  refine ⟨b.equivFun.symm ξ, fun i _ ↦ ?_⟩
  simpa [e, Basis.baseChange_repr_one_tmul, Finsupp.single_apply] using hξ i

end TauCeti.GlobalNumberFields
