/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.EvenToOdd
public import TauCeti.RepresentationTheory.Continuous.Eigenspace
public import TauCeti.RepresentationTheory.Continuous.GraphSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The even-to-odd part of an equivariant odd operator

Let a monoid $`G` act on a normed space $`E` by a continuous representation $`\pi`, let $`\Gamma` be
a grading of $`E` commuting with every $`\pi g`, and let $`D` be an operator on $`E` which commutes
with $`\pi` ({name}`LinearPMap.IsEquivariant`) and anticommutes with $`\Gamma`. Then $`\pi`
preserves the eigenspaces of $`\Gamma`, so it restricts to the odd part $`E^-`, the $`-1`-eigenspace
of $`\Gamma` ({name}`ContRepresentation.eigenspaceRepresentation`). It also preserves the even part
$`\operatorname{dom}(D) \cap E^+` of the graph space of $`D`, the $`1`-eigenspace of the graph-space
grading $`(x, y) \mapsto (\Gamma x, -\Gamma y)`
({forward}`LinearPMap.evenGraphSpaceRepresentation`). The even-to-odd part
$`D^+ : \operatorname{dom}(D) \cap E^+ \to E^-` ({name}`LinearPMap.evenToOddPart`) intertwines these
two representations ({forward}`LinearPMap.evenToOddIntertwiningMap`).

This is the form in which the even-to-odd part of a graded Dirac-type operator, such as the operator
$`[[0, P^*], [P, 0]]` of an equivariant elliptic operator $`P`, or the graded product
$`D_P \otimes 1 + \Gamma \otimes D_Q` of two of them, has an equivariant index
({name (scope := "TauCeti.RepresentationTheory.Continuous.EquivariantIndex")}`ContIntertwiningMap.equivariantIndex`):
when $`\pi` is strongly continuous, so are the two restricted representations
({name}`ContRepresentation.continuous_eigenspaceRepresentation_apply`,
{forward}`LinearPMap.continuous_evenGraphSpaceRepresentation_apply`), and $`D^+` is Fredholm
whenever the bounded realization of $`D` on its graph space is
({name}`LinearPMap.isFredholm_evenToOddPart`). When $`\pi` is unitary, so are its restriction to
$`E^-` ({name}`ContRepresentation.IsUnitary.eigenspaceRepresentation`) and the representation on the
even part of the graph space ({forward}`LinearPMap.isUnitary_evenGraphSpaceRepresentation`).

## Main declarations

* {forward}`LinearPMap.evenGraphSpaceRepresentation`: the representation on the even part of the
  graph space of an equivariant odd operator.
* {forward}`LinearPMap.evenToOddIntertwiningMap`: the even-to-odd part $`D^+` as an intertwining
  map.
* {forward}`LinearPMap.kerInfEigenspaceRepresentation`: the restriction of $`\pi` to the even and
  odd parts $`\ker D \cap E^+` and $`\ker D \cap E^-` of the kernel of $`D`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6 (equivariant elliptic operators) and §9 (the even-to-odd part of the graded product).
-/

public section

open Module Module.End

namespace LinearPMap

open ContRepresentation

variable {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E} {π : ContRepresentation 𝕜 G E}
  (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
  (hΓπ : ∀ g, Commute Γ (π g))

include hΓπ in
/-- On the graph space of an equivariant operator {lean}`D` anticommuting with a grading {lean}`Γ`
that commutes with {lean}`π`, the graph-space grading $`(x, y) \mapsto (\Gamma x, -\Gamma y)`
commutes with the graph-space representation $`\pi \oplus \pi`. -/
theorem commute_graphSpaceGrading_graphSpaceRepresentation (g : G) :
    Commute (graphSpaceGrading hΓ) (D.graphSpaceRepresentation π π hD g) :=
  ContinuousLinearMap.ext fun z ↦ D.graphFst_injective <| by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      graphFst_graphSpaceGrading, graphFst_graphSpaceRepresentation_apply]
    exact congr($((hΓπ g).eq) _)

/-- The representation $`\pi \oplus \pi` on the even part $`\operatorname{dom}(D) \cap E^+` of the
graph space of an equivariant operator {lean}`D` anticommuting with a grading {lean}`Γ` that
commutes with {lean}`π`: the restriction of {name}`LinearPMap.graphSpaceRepresentation` to the
$`1`-eigenspace of the graph-space grading. It is the source representation of the even-to-odd part
$`D^+`. -/
noncomputable def evenGraphSpaceRepresentation :
    ContRepresentation 𝕜 G (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :=
  (D.graphSpaceRepresentation π π hD).eigenspaceRepresentation
    (commute_graphSpaceGrading_graphSpaceRepresentation hΓ hD hΓπ) 1

@[simp]
theorem coe_evenGraphSpaceRepresentation_apply (g : G)
    (z : eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :
    (evenGraphSpaceRepresentation hΓ hD hΓπ g z : D.graphSpace) =
      D.graphSpaceRepresentation π π hD g z :=
  coe_eigenspaceRepresentation_apply _ _ g z

/-- The representation on the even part of the graph space acts on the first coordinate as
{lean}`π`. -/
theorem graphFst_evenGraphSpaceRepresentation_apply (g : G)
    (z : eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :
    D.graphFst (evenGraphSpaceRepresentation hΓ hD hΓπ g z : D.graphSpace) =
      π g (D.graphFst (z : D.graphSpace)) := by
  rw [coe_evenGraphSpaceRepresentation_apply, graphFst_graphSpaceRepresentation_apply]

/-- The representation on the even part of the graph space acts on the second coordinate as
{lean}`π`. -/
theorem graphSnd_evenGraphSpaceRepresentation_apply (g : G)
    (z : eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :
    D.graphSnd (evenGraphSpaceRepresentation hΓ hD hΓπ g z : D.graphSpace) =
      π g (D.graphSnd (z : D.graphSpace)) := by
  rw [coe_evenGraphSpaceRepresentation_apply, graphSnd_graphSpaceRepresentation_apply]

/-- The representation on the even part of the graph space is strongly continuous when {lean}`π` is.
-/
theorem continuous_evenGraphSpaceRepresentation_apply [TopologicalSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (z : eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :
    Continuous fun g ↦ evenGraphSpaceRepresentation hΓ hD hΓπ g z :=
  continuous_eigenspaceRepresentation_apply _ _
    (continuous_graphSpaceRepresentation_apply hD hπ hπ) z

/-- The representation on the even part of the graph space is unitary when {lean}`π` is, for the
graph inner product $`\langle x, y\rangle + \langle D(x), D(y)\rangle`. -/
theorem isUnitary_evenGraphSpaceRepresentation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E} {π : ContRepresentation 𝕜 G E}
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hπ : π.IsUnitary) :
    -- The carrier is given first, so that its inner product instances are synthesized before
    -- they are unified with the instances in the type of `evenGraphSpaceRepresentation`.
    @IsUnitary 𝕜 G (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) _ _ _ _
      (evenGraphSpaceRepresentation hΓ hD hΓπ) :=
  (isUnitary_graphSpaceRepresentation hD hπ hπ).eigenspaceRepresentation _ 1

/-- *The even-to-odd part of an equivariant odd operator is an intertwining map.* If {lean}`D`
commutes with {lean}`π` and anticommutes with a grading {lean}`Γ` that commutes with {lean}`π`, the
even-to-odd part $`D^+ : \operatorname{dom}(D) \cap E^+ \to E^-` ({name}`LinearPMap.evenToOddPart`)
intertwines the representation on the even part of the graph space with the restriction of {lean}`π`
to the odd part $`E^-`. -/
noncomputable def evenToOddIntertwiningMap :
    evenGraphSpaceRepresentation hΓ hD hΓπ →ⁱL π.eigenspaceRepresentation hΓπ (-1) where
  toContinuousLinearMap := evenToOddPart hΓ
  isIntertwining' g := by
    ext z
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, coe_evenToOddPart_apply,
      graphSnd_evenGraphSpaceRepresentation_apply, coe_eigenspaceRepresentation_apply]

@[simp]
theorem toContinuousLinearMap_evenToOddIntertwiningMap :
    (evenToOddIntertwiningMap hΓ hD hΓπ).toContinuousLinearMap = evenToOddPart hΓ :=
  (rfl)

@[simp]
theorem coe_evenToOddIntertwiningMap_apply
    (z : eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :
    (evenToOddIntertwiningMap hΓ hD hΓπ z : E) = D.graphSnd (z : D.graphSpace) :=
  coe_evenToOddPart_apply hΓ z

/-- The restriction of {lean}`π` to the part $`\ker D \cap E_c` of the kernel of an operator
{lean}`D` commuting with {lean}`π`, in the {lean}`c`-eigenspace $`E_c` of an operator {lean}`Γ`
commuting with {lean}`π`. For a grading {lean}`Γ`, the cases $`c = 1` and $`c = -1` are the even and
odd parts of the kernel, which are the kernel and, for self-adjoint {lean}`D` with closed range, the
cokernel of the even-to-odd part $`D^+`. -/
def kerInfEigenspaceRepresentation (c : 𝕜) :
    ContRepresentation 𝕜 G ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) c) :=
  π.subrepresentation _ fun g _ hx ↦ ⟨hD.apply_mem_ker g hx.1, π.apply_mem_eigenspace hΓπ g hx.2⟩

@[simp]
theorem coe_kerInfEigenspaceRepresentation_apply (c : 𝕜) (g : G)
    (x : ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) c)) :
    (kerInfEigenspaceRepresentation hD hΓπ c g x : E) = π g x :=
  coe_subrepresentation_apply g x

/-- The restriction of a strongly continuous representation to a finite-dimensional part of the
kernel is continuous for the operator norm. This is
{name}`ContRepresentation.continuous_subrepresentation_of_finiteDimensional`, stated for
{name}`LinearPMap.kerInfEigenspaceRepresentation`, whose body is not exposed to other modules. -/
theorem continuous_kerInfEigenspaceRepresentation [CompleteSpace 𝕜] [TopologicalSpace G]
    (c : 𝕜) (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) c)] :
    Continuous (kerInfEigenspaceRepresentation hD hΓπ c) :=
  continuous_subrepresentation_of_finiteDimensional hπ

end LinearPMap
