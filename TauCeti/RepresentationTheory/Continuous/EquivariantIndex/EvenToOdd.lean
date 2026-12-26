/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.EvenToOdd
import scripts.DocRoles

set_option doc.verso true

/-!
# The equivariant index of the even-to-odd part of an equivariant odd operator

Let a monoid $`G` act on a Hilbert space $`E` by a strongly continuous representation $`\pi`, let
$`\Gamma` be a grading of $`E` commuting with $`\pi`, and let $`D` be a self-adjoint operator with
closed range, commuting with $`\pi` and anticommuting with $`\Gamma`. The even-to-odd part
$`D^+ : \operatorname{dom}(D) \cap E^+ \to E^-` of $`D`
({name}`LinearPMap.evenToOddIntertwiningMap`) is an intertwining map, and when it is Fredholm its
equivariant index ({name}`ContIntertwiningMap.equivariantIndex`) is

$`\operatorname{ind}_G D^+ = [\ker D \cap E^+] - [\ker D \cap E^-]`

({forward}`LinearPMap.equivariantIndex_evenToOddIntertwiningMap`), where $`G` acts on the two parts
of the kernel of $`D` by restriction of $`\pi` ({name}`LinearPMap.kerInfEigenspaceRepresentation`).
This refines the index formula {name}`LinearPMap.index_evenToOddPart`: its two identifications, of
$`\ker D^+` with $`\ker D \cap E^+` through the first projection and of $`\operatorname{coker}(D^+)`
with $`\ker D \cap E^-` ({name}`LinearPMap.kerEvenToOddPartEquiv`,
{name}`LinearPMap.cokerEvenToOddPartEquiv`), commute with the actions. When the two parts of the
kernel are themselves identified with other representations, the formula is read through these
identifications
({forward}`LinearPMap.equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv`); for the
graded tensor sum $`D_A \otimes 1 + \Gamma \otimes D_B` of two Hermitian dilations they are tensor
products of kernels, and this gives the product formula for the equivariant index
({name (scope := "TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GradedTensorSum")}`HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`).

The even part $`\operatorname{dom}(D) \cap E^+` of the graph space is a subspace of a subspace of
$`E \times E`, and its normed space structure is not found by instance search from that of $`E` in
the presence of an inner product. The statements therefore give the carriers of $`D^+` explicitly,
so that their instances are unified with those in the type of
{name}`LinearPMap.evenToOddIntertwiningMap`, as in
{name}`LinearPMap.isUnitary_evenGraphSpaceRepresentation`. For concrete Hilbert spaces, such as
spaces of $`L^2` sections, even these statements are too slow to elaborate, so the equivariant index
of $`D^+` for an operator $`D` that is Fredholm on its graph space is also given a name,
{forward}`LinearPMap.evenToOddEquivariantIndex`, whose arguments involve only $`E`.

## Main statements

* {forward}`LinearPMap.isFredholm_evenToOddIntertwiningMap`: $`D^+` is Fredholm when $`D` is
  Fredholm on its graph space.
* {forward}`LinearPMap.evenToOddEquivariantIndex`: the equivariant index of $`D^+` for such $`D`,
  with {forward}`LinearPMap.evenToOddEquivariantIndex_eq_sub`: it is
  $`[\ker D \cap E^+] - [\ker D \cap E^-]`.
* {forward}`LinearPMap.equivariantIndex_evenToOddIntertwiningMap`:
  $`\operatorname{ind}_G D^+ = [\ker D \cap E^+] - [\ker D \cap E^-]`.
* {forward}`LinearPMap.equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv`: the same,
  read through equivariant identifications of $`\ker D \cap E^+` and $`\ker D \cap E^-`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index) and §9 (the even-to-odd part of the graded product).
-/

public section

open CategoryTheory ContRepresentation Module Module.End TauCeti

namespace LinearPMap

/-! ### The equivariant index of the even-to-odd part, as a function of $`D` -/

section Normed

variable {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NeZero (2 : 𝕜)] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}
  {π : ContRepresentation 𝕜 G E}

omit [CompleteSpace 𝕜] [TopologicalSpace G] in
/-- *The even-to-odd part is Fredholm.* If {lean}`D` is Fredholm on its graph space and anticommutes
with an involution {lean}`Γ`, its even-to-odd part $`D^+ : \operatorname{dom}(D) \cap E^+ \to E^-`,
as an intertwining map, is Fredholm. This is {name}`LinearPMap.isFredholm_evenToOddPart`, stated
with the instances in the type of {name}`LinearPMap.evenToOddIntertwiningMap`. -/
theorem isFredholm_evenToOddIntertwiningMap
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hF : D.graphSnd.IsFredholm) :
    (evenToOddIntertwiningMap hΓ hD hΓπ).toContinuousLinearMap.IsFredholm := by
  rw [toContinuousLinearMap_evenToOddIntertwiningMap]
  exact isFredholm_evenToOddPart hΓ hΓinv hF

/-- *The equivariant index of the even-to-odd part.* Let {lean}`D` commute with a strongly
continuous representation {lean}`π` and anticommute with an involution {lean}`Γ` that commutes with
{lean}`π`, and let {lean}`D` be Fredholm on its graph space. Then its even-to-odd part
$`D^+ : \operatorname{dom}(D) \cap E^+ \to E^-` ({name}`LinearPMap.evenToOddIntertwiningMap`) is
Fredholm ({name}`LinearPMap.isFredholm_evenToOddIntertwiningMap`), and this is its equivariant index
$`\operatorname{ind}_G D^+ = [\ker D^+] - [\operatorname{coker} D^+]`
({forward}`LinearPMap.evenToOddEquivariantIndex_def`), the virtual representation computed by
{forward}`LinearPMap.evenToOddEquivariantIndex_eq_sub`.

Its instances on the even part of the graph space are those in the type of $`D^+`, and its arguments
involve only {lean}`E`, so that it can be stated for concrete spaces {lean}`E`, for which instance
search on that subspace of a subspace of $`E \times E` is too slow. -/
noncomputable def evenToOddEquivariantIndex
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hF : D.graphSnd.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : contRepRing 𝕜 G :=
  @ContIntertwiningMap.equivariantIndex 𝕜 G
    (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
    _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ)
    (isFredholm_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hF)
    (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
    (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ)

/-- {name}`LinearPMap.evenToOddEquivariantIndex` is the equivariant index of the intertwining map
$`D^+` ({name}`LinearPMap.evenToOddIntertwiningMap`). -/
theorem evenToOddEquivariantIndex_def
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hF : D.graphSnd.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) :
    evenToOddEquivariantIndex hΓ hD hΓπ hΓinv hF hπ =
      (@ContIntertwiningMap.equivariantIndex 𝕜 G
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
        _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ)
        (isFredholm_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hF)
        (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
        (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ) : contRepRing 𝕜 G) :=
  (rfl)

end Normed

/-! ### The even-to-odd part -/

section EvenToOdd

variable {𝕜 G E : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E] {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}
  {π : ContRepresentation 𝕜 G E}

/-- *The equivariant index of the even-to-odd part.* Let {lean}`D` be a self-adjoint operator with
closed range on a Hilbert space {lean}`E`, commuting with a strongly continuous representation
{lean}`π` and anticommuting with an involution {lean}`Γ` that commutes with {lean}`π`. If the
even-to-odd part $`D^+ : \operatorname{dom}(D) \cap E^+ \to E^-` is Fredholm, its equivariant index
is

$`\operatorname{ind}_G D^+ = [\ker D \cap E^+] - [\ker D \cap E^-]`,

where {lean}`G` acts on both parts of the kernel of {lean}`D` by restriction of {lean}`π`. This
refines {name}`LinearPMap.index_evenToOddPart`. The instance arguments, which hold whenever $`D^+`
is Fredholm, are the ones needed to state the formula. -/
theorem equivariantIndex_evenToOddIntertwiningMap
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hDs : IsSelfAdjoint D)
    (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E))
    (hF : (evenToOddIntertwiningMap hΓ hD hΓπ).toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1)]
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1))] :
    -- The instances of the even part of the graph space are unified with those in the type of
    -- `LinearPMap.evenToOddIntertwiningMap`, rather than synthesized, as in
    -- `LinearPMap.isUnitary_evenGraphSpaceRepresentation`.
    (@ContIntertwiningMap.equivariantIndex 𝕜 G
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
        _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ) hF
        (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
        (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ) : contRepRing 𝕜 G) =
      SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ 1)
          (continuous_kerInfEigenspaceRepresentation hD hΓπ 1 hπ)) -
        SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ (-1))
          (continuous_kerInfEigenspaceRepresentation hD hΓπ (-1) hπ)) := by
  have hT := toContinuousLinearMap_evenToOddIntertwiningMap hΓ hD hΓπ
  set e := cokerEvenToOddPartEquiv hΓ hΓinv hDs hR
  -- Rewriting, rather than applying, unifies the instances of the even part of the graph space with
  -- those of the goal.
  rw [ContIntertwiningMap.equivariantIndex_eq_sub_of_linearEquiv
    (σ := kerInfEigenspaceRepresentation hD hΓπ 1)
    (σ' := kerInfEigenspaceRepresentation hD hΓπ (-1))
    (hσ := continuous_kerInfEigenspaceRepresentation hD hΓπ 1 hπ)
    (hσ' := continuous_kerInfEigenspaceRepresentation hD hΓπ (-1) hπ)]
  case e => exact (LinearEquiv.ofEq _ _ (by rw [hT])).trans (kerEvenToOddPartEquiv hΓ)
  case he =>
    -- The kernel of `D⁺` is `ker D ∩ E⁺` through the first projection, which commutes with `π`.
    intro g z
    ext
    simp
  case e' => exact (Submodule.quotEquivOfEq _ _ (by rw [hT])).trans e
  case he' =>
    -- The cokernel of `D⁺` is `ker D ∩ E⁻`, whose vectors are sent to their classes; the classes of
    -- `y` and of its representative `k` in `ker D ∩ E⁻` differ by `D⁺ w`, and those of their
    -- images under `g` by `D⁺ (g w)`.
    intro g z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    set k := e (Submodule.Quotient.mk y)
    have hk : (Submodule.Quotient.mk y : _ ⧸ LinearMap.range (evenToOddPart hΓ).toLinearMap) =
        Submodule.Quotient.mk (Submodule.inclusion inf_le_right k) := by
      rw [← cokerEvenToOddPartEquiv_symm_apply hΓ hΓinv hDs hR, LinearEquiv.symm_apply_apply]
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 hk
    apply e.symm.injective
    simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      ContIntertwiningMap.cokerRepresentation_apply_mk, LinearEquiv.symm_apply_apply,
      cokerEvenToOddPartEquiv_symm_apply, e]
    refine (Submodule.Quotient.eq _).2 ⟨evenGraphSpaceRepresentation hΓ hD hΓπ g w, Subtype.ext ?_⟩
    -- `D⁺ (g w) = π g (D⁺ w) = π g y - π g k`, since `D⁺` commutes with the action of `G`.
    simpa [map_sub] using congr(π g $(congrArg Subtype.val hw))

/-- *The equivariant index of the even-to-odd part is the graded kernel.* Let {lean}`D` be a
self-adjoint operator, Fredholm on its graph space, commuting with a strongly continuous
representation {lean}`π` and anticommuting with an involution {lean}`Γ` that commutes with
{lean}`π`. Then

$`\operatorname{ind}_G D^+ = [\ker D \cap E^+] - [\ker D \cap E^-]`,

where {lean}`G` acts on both parts of the kernel of {lean}`D` by restriction of {lean}`π`. The
instance arguments, which hold since {lean}`D` is Fredholm, are the ones needed to state the
formula. -/
theorem evenToOddEquivariantIndex_eq_sub
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hDs : IsSelfAdjoint D)
    (hF : D.graphSnd.IsFredholm) (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1)]
    [FiniteDimensional 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1))] :
    evenToOddEquivariantIndex hΓ hD hΓπ hΓinv hF hπ =
      SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ 1)
          (continuous_kerInfEigenspaceRepresentation hD hΓπ 1 hπ)) -
        SplitK0.of (ContFDRep.ofContRepresentation (kerInfEigenspaceRepresentation hD hΓπ (-1))
          (continuous_kerInfEigenspaceRepresentation hD hΓπ (-1) hπ)) :=
  equivariantIndex_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hDs
    (by simpa only [range_graphSnd] using hF.isClosed_range) _ hπ

/-- *The equivariant index of the even-to-odd part, from models of the parts of the kernel.* Under
the hypotheses of {name}`LinearPMap.equivariantIndex_evenToOddIntertwiningMap`, if the even and odd
parts $`\ker D \cap E^+` and $`\ker D \cap E^-` of the kernel of {lean}`D` are equivariantly
identified with finite-dimensional representations {lean}`σ` and {lean}`σ'`, then
$`\operatorname{ind}_G D^+ = [\sigma] - [\sigma']`. -/
theorem equivariantIndex_evenToOddIntertwiningMap_eq_sub_of_linearEquiv {W W' : Type*}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] [NormedAddCommGroup W']
    [NormedSpace 𝕜 W'] [FiniteDimensional 𝕜 W']
    (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph) (hD : D.IsEquivariant π π)
    (hΓπ : ∀ g, Commute Γ (π g)) (hΓinv : Function.Involutive Γ) (hDs : IsSelfAdjoint D)
    (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E))
    (hF : (evenToOddIntertwiningMap hΓ hD hΓπ).toContinuousLinearMap.IsFredholm)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (σ : ContRepresentation 𝕜 G W)
    (σ' : ContRepresentation 𝕜 G W') (hσ : Continuous σ) (hσ' : Continuous σ')
    (e : W ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1))
    (he : ∀ g v, e (σ g v) = kerInfEigenspaceRepresentation hD hΓπ 1 g (e v))
    (e' : W' ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)))
    (he' : ∀ g v, e' (σ' g v) = kerInfEigenspaceRepresentation hD hΓπ (-1) g (e' v)) :
    (@ContIntertwiningMap.equivariantIndex 𝕜 G
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) (eigenspace (Γ : End 𝕜 E) (-1))
        _ _ _ _ _ _ _ _ _ _ (evenToOddIntertwiningMap hΓ hD hΓπ) hF
        (continuous_evenGraphSpaceRepresentation_apply hΓ hD hΓπ hπ)
        (continuous_eigenspaceRepresentation_apply hΓπ (-1) hπ) : contRepRing 𝕜 G) =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) -
        SplitK0.of (ContFDRep.ofContRepresentation σ' hσ') := by
  have := e.finiteDimensional
  have := e'.finiteDimensional
  rw [equivariantIndex_evenToOddIntertwiningMap hΓ hD hΓπ hΓinv hDs hR hF hπ,
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso e he hσ _),
    SplitK0.of_congr (ContFDRep.ofContRepresentationIso e' he' hσ' _)]

end EvenToOdd

end LinearPMap
