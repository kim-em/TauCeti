/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Involution
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
public import TauCeti.LinearAlgebra.Eigenspace.Smul
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.LinearAlgebra.LinearPMap.Basic

import TauCeti.Topology.Algebra.Module.Equiv.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# The even-to-odd part of an odd partial linear map

Let $`D` from $`E` to $`E` over $`\Bbbk` be a partial linear map and $`\Gamma` a continuous linear
involution of $`E` which $`D` anticommutes with, in the sense that $`(\Gamma x, -\Gamma y)` lies on
the graph of $`D` whenever $`(x, y)` does. Write $`E^+` and $`E^-` for the $`1`- and
$`-1`-eigenspaces of $`\Gamma`. Then $`\Gamma` preserves the domain of $`D` and
$`D \Gamma = -\Gamma D` there, so $`D` maps $`\operatorname{dom}(D) \cap E^+` into $`E^-`. This
restriction, the _even-to-odd part_ $`D^+`, is the operator whose index is computed in index theory
when $`D` is a graded Dirac-type operator, such as the operator $`[[0, P^*], [P, 0]]` of an elliptic
operator $`P` graded by $`1 \oplus -1`, or a graded tensor product of two such operators.

On the graph space of $`D` ({name}`LinearPMap.graphSpace`), $`(x, y) \mapsto (\Gamma x, -\Gamma y)`
is a continuous linear involution ({forward}`LinearPMap.graphSpaceGrading`), and the bounded
realization {name}`LinearPMap.graphSnd` of $`D` anticommutes with it and with $`\Gamma`. The
even-to-odd part is the restriction of {name}`LinearPMap.graphSnd` of $`D` from the
$`1`-eigenspace of the graph-space grading, which is $`\operatorname{dom}(D) \cap E^+` with the
graph norm, to $`E^-`
({forward}`LinearPMap.evenToOddPart`). Since splitting by the two involutions conjugates
{name}`LinearPMap.graphSnd` of $`D` to the product of its even-to-odd and odd-to-even parts, $`D^+`
is Fredholm whenever {name}`LinearPMap.graphSnd` of $`D` is
({forward}`LinearPMap.isFredholm_evenToOddPart`), and its kernel is identified, through the first
projection, with the even part $`\ker D \cap E^+` of the kernel of $`D`
({forward}`LinearPMap.kerEvenToOddPartEquiv`).

For self-adjoint $`D` with closed range on a Hilbert space the cokernel of $`D^+` is the odd part of
the kernel, which gives the index formula
$`\operatorname{index}(D^+) = \dim(\ker D \cap E^+) - \dim(\ker D \cap E^-)`; this is in
{module -checked}`TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd`.

## Main declarations

* {forward}`LinearPMap.graphSpaceGrading`: the grading $`(x, y) \mapsto (\Gamma x, -\Gamma y)` of
  the graph space, with {forward}`LinearPMap.graphSpaceGrading_involutive` and
  {forward}`LinearPMap.graphSnd_comp_graphSpaceGrading`: {name}`LinearPMap.graphSnd` of $`D`
  anticommutes with the gradings.
* {forward}`LinearPMap.evenToOddPart`: the even-to-odd part
  $`D^+ : \operatorname{dom}(D) \cap E^+ \to E^-`.
* {forward}`LinearPMap.isFredholm_evenToOddPart`: $`D^+` is Fredholm when
  {name}`LinearPMap.graphSnd` of $`D` is.
* {forward}`LinearPMap.map_ker_evenToOddPart` and {forward}`LinearPMap.kerEvenToOddPartEquiv`: the
  kernel of $`D^+` is $`\ker D \cap E^+`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §9 (the even-to-odd part of the graded product operator).
-/

public section

open Module Module.End

namespace LinearPMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}

/-! ### The grading of the graph space -/

section Grading

variable (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph)

/-- The map $`(x, y) \mapsto (\Gamma x, -\Gamma y)` of the graph space of {lean}`D`, for an operator
{lean}`Γ` which {lean}`D` anticommutes with, in the sense that $`(\Gamma x, -\Gamma y)` lies on the
graph of {lean}`D` whenever $`(x, y)` does. It is an involution when {lean}`Γ` is
({forward}`LinearPMap.graphSpaceGrading_involutive`). -/
def graphSpaceGrading : D.graphSpace →L[𝕜] D.graphSpace :=
  (((WithLp.prodContinuousLinearEquiv 2 𝕜 E E).symm : E × E →L[𝕜] WithLp 2 (E × E)) ∘L
      (Γ ∘L D.graphFst).prod ((-Γ) ∘L D.graphSnd)).codRestrict D.graphSpace fun z ↦ by
    simpa [graphFst_apply, graphSnd_apply] using hΓ _ _ ((D.mem_graphSpace_iff).1 z.property)

/-- The graph-space grading is computed coordinatewise. -/
@[simp]
theorem coe_graphSpaceGrading (z : D.graphSpace) :
    (graphSpaceGrading hΓ z : WithLp 2 (E × E)) =
      WithLp.toLp 2 (Γ (z : WithLp 2 (E × E)).fst, -Γ (z : WithLp 2 (E × E)).snd) := by
  simp [graphSpaceGrading, graphFst_apply, graphSnd_apply]

theorem graphFst_graphSpaceGrading (z : D.graphSpace) :
    D.graphFst (graphSpaceGrading hΓ z) = Γ (D.graphFst z) := by
  simp [graphFst_apply, coe_graphSpaceGrading]

theorem graphSnd_graphSpaceGrading (z : D.graphSpace) :
    D.graphSnd (graphSpaceGrading hΓ z) = -Γ (D.graphSnd z) := by
  simp [graphSnd_apply, coe_graphSpaceGrading]

/-- The graph-space grading sends {lean}`(x, D x)` to $`(\Gamma x, D(\Gamma x))`. -/
@[simp]
theorem graphSpaceGrading_toGraphSpace (x : D.domain) :
    graphSpaceGrading hΓ (D.toGraphSpace x) =
      D.toGraphSpace ⟨Γ x, apply_mem_domain_of_anticommute hΓ x.property⟩ :=
  D.graphFst_injective <| by rw [graphFst_graphSpaceGrading, graphFst_toGraphSpace,
    graphFst_toGraphSpace]

/-- The graph-space grading of an involution is an involution. -/
theorem graphSpaceGrading_involutive (hΓinv : Function.Involutive Γ) :
    Function.Involutive (graphSpaceGrading hΓ) := fun z ↦
  D.graphFst_injective <| by rw [graphFst_graphSpaceGrading, graphFst_graphSpaceGrading, hΓinv]

/-- The bounded realization {lean}`D.graphSnd` anticommutes with the gradings:
$`\operatorname{graphSnd}(D) \circ \Gamma_G = -\Gamma \circ \operatorname{graphSnd}(D)`. -/
theorem graphSnd_comp_graphSpaceGrading :
    D.graphSnd.comp (graphSpaceGrading hΓ) = (-Γ).comp D.graphSnd :=
  ContinuousLinearMap.ext fun z ↦ by
    simp only [ContinuousLinearMap.comp_apply, graphSnd_graphSpaceGrading,
      _root_.neg_apply]

/-! ### The even-to-odd part -/

/-- The $`1`-eigenspace of $`-\Gamma` is the $`-1`-eigenspace of {lean}`Γ`. -/
private theorem eigenspace_neg_one_eq :
    eigenspace ((-Γ : E →L[𝕜] E) : End 𝕜 E) 1 = eigenspace (Γ : End 𝕜 E) (-1) := by
  rw [ContinuousLinearMap.toLinearMap_neg, eigenspace_neg]

/-- *The even-to-odd part* $`D^+` of an operator {lean}`D` anticommuting with {lean}`Γ`: the
restriction of {lean}`D`, as the bounded operator {lean}`D.graphSnd` on its graph space, to the
$`1`-eigenspace of the graph space grading, which is $`\operatorname{dom}(D) \cap E^+` with the
graph norm, with values in the $`-1`-eigenspace $`E^-` of {lean}`Γ`. -/
def evenToOddPart :
    eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1 →L[𝕜] eigenspace (Γ : End 𝕜 E) (-1) :=
  (ContinuousLinearEquiv.ofEq _ _ (eigenspace_neg_one_eq (Γ := Γ)) : _ →L[𝕜] _) ∘L
    D.graphSnd.restrictEigenspace (graphSnd_comp_graphSpaceGrading hΓ) 1

@[simp]
theorem coe_evenToOddPart_apply (z : eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :
    (evenToOddPart hΓ z : E) = D.graphSnd z := by
  rw [evenToOddPart, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_ofEq_apply, ContinuousLinearMap.coe_restrictEigenspace_apply]

/-- A point $`(x, D(x))` of the graph space lies in the $`1`-eigenspace of the graph-space grading
exactly when $`x` lies in the $`1`-eigenspace $`E^+` of {lean}`Γ`. -/
theorem mem_eigenspace_one_graphSpaceGrading_iff (z : D.graphSpace) :
    z ∈ eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1 ↔
      D.graphFst z ∈ eigenspace (Γ : End 𝕜 E) 1 := by
  rw [mem_eigenspace_iff, mem_eigenspace_iff, one_smul, one_smul, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, ← graphFst_graphSpaceGrading hΓ, D.graphFst_injective.eq_iff]

/-- A vector {lean}`x` of $`\operatorname{dom}(D) \cap E^+` gives a vector {lean}`(x, D x)` of the
$`1`-eigenspace of the graph-space grading. -/
theorem toGraphSpace_mem_eigenspace_one (x : D.domain) (hx : (x : E) ∈ eigenspace (Γ : End 𝕜 E) 1) :
    D.toGraphSpace x ∈ eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1 := by
  rwa [mem_eigenspace_one_graphSpaceGrading_iff, graphFst_toGraphSpace]

/-- The first projection maps the kernel of the even-to-odd part onto the even part
$`\ker D \cap E^+` of the kernel of {lean}`D`. -/
theorem map_ker_evenToOddPart :
    (evenToOddPart hΓ).ker.map
        ((D.graphFst : D.graphSpace →ₗ[𝕜] E) ∘ₗ
          (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1).subtype) =
      D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1 := by
  ext x
  refine ⟨?_, fun ⟨hker, hx⟩ ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hz : D.graphSnd z = 0 := by
      simpa using congrArg (fun y : eigenspace (Γ : End 𝕜 E) (-1) ↦ (y : E)) hz
    exact ⟨(D.graphSnd_apply_eq_zero_iff z).1 hz,
      (mem_eigenspace_one_graphSpaceGrading_iff hΓ z).1 z.property⟩
  · obtain ⟨y, rfl, hy⟩ := mem_ker_iff.1 hker
    refine ⟨⟨D.toGraphSpace y, toGraphSpace_mem_eigenspace_one hΓ y hx⟩, ?_, by simp⟩
    exact Subtype.ext (by simpa using hy)

/-- *The kernel of the even-to-odd part* is the even part $`\ker D \cap E^+` of the kernel of
{lean}`D`, through the first projection $`(x, D x) \mapsto x`. -/
noncomputable def kerEvenToOddPartEquiv :
    (evenToOddPart hΓ).ker ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1) :=
  (Submodule.equivMapOfInjective
      ((D.graphFst : D.graphSpace →ₗ[𝕜] E) ∘ₗ
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1).subtype)
      (D.graphFst_injective.comp Subtype.val_injective) (evenToOddPart hΓ).ker).trans
    (LinearEquiv.ofEq _ _ (map_ker_evenToOddPart hΓ))

@[simp]
theorem coe_kerEvenToOddPartEquiv_apply (z : (evenToOddPart hΓ).ker) :
    (kerEvenToOddPartEquiv hΓ z : E) = D.graphFst (z : D.graphSpace) := by
  simp [kerEvenToOddPartEquiv]

/-- *The even-to-odd part is Fredholm* when the bounded realization {lean}`D.graphSnd` of {lean}`D`
on its graph space is. -/
theorem isFredholm_evenToOddPart [NeZero (2 : 𝕜)] (hΓinv : Function.Involutive Γ)
    (hF : D.graphSnd.IsFredholm) : (evenToOddPart hΓ).IsFredholm :=
  (hF.restrictEigenspace_one (graphSpaceGrading_involutive hΓ hΓinv)
    (fun x ↦ by simp [hΓinv x]) (graphSnd_comp_graphSpaceGrading hΓ)).equiv_comp
    (ContinuousLinearEquiv.ofEq _ _ eigenspace_neg_one_eq)

end Grading

end LinearPMap
