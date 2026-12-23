/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.HodgeStar
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The bundle of two-vectors of a $`\operatorname{Spin}^c` structure as two-forms

Let $`s` be a $`\operatorname{Spin}^c` structure of rank four on a real vector bundle $`E \to X`
with fibre inner products, with bundle of two-vectors
$`\Lambda^2_s = P \times_{\operatorname{Spin}^c(4)} \bigwedge^2 V`
({name}`TauCeti.SpinCStructure.twoFormBundle`). The Seiberg–Witten curvature equation
$`F_A^+ = q(\psi) + \eta` equates the self-dual part of the curvature, a two-form of the base, with
the quadratic two-form $`q(\psi)`, which is built in $`\Lambda^2_s` and in the two-vectors
$`\bigwedge^2 (E(x))`. This file identifies the fibres of $`\Lambda^2_s` with the alternating
two-forms on $`E(x)`, and the Hodge stars, the self-dual parts and the inner products on the two
sides.

*The identification.* The fibre $`\Lambda^2_s x` is identified with $`\bigwedge^2 (E(x))`
({name}`TauCeti.SpinCStructure.twoFormEquiv`), and the metric identifies $`\bigwedge^2 (E(x))` with
the continuous alternating two-forms on $`E(x)` ({name}`TauCeti.alternatingFormEquiv`), the form of
$`\alpha` being $`v \mapsto \langle \alpha, v_0 \wedge v_1 \rangle`. Their composite
{forward}`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm`, an equivalence
$`\Lambda^2_s x \simeq (E(x) [\textstyle\bigwedge^{\operatorname{Fin} 2}] \to_L[\mathbb{R}] \mathbb{R})`,
sends the class $`[p, \alpha]` of a frame $`p` and a model two-vector $`\alpha` to the form
$`v \mapsto \langle \alpha, \kappa_p v_0 \wedge \kappa_p v_1 \rangle`, where
$`\kappa_p : E x \simeq V` is the isometry of the frame
({forward}`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_mk_apply`). It is an isometry
for the inner product of forms
({forward}`TauCeti.SpinCStructure.alternatingFormInner_twoFormBundleEquivAlternatingForm`).

*Hodge stars and self-dual forms.* For the orientation of $`E(x)` induced by $`s`, the Hodge star of
forms corresponds to the Hodge star of $`\Lambda^2_s`
({forward}`TauCeti.SpinCStructure.formHodgeStar_twoFormBundleEquivAlternatingForm`), so the
self-dual forms are the self-dual vectors of $`\Lambda^2_s`.

*On a Riemannian four-manifold.* When $`E` is the tangent bundle of an oriented Riemannian
four-manifold $`M` and $`s` induces the orientation of $`M`, the fibres of $`\Lambda^2_s` are the
two-forms of $`M` at each point. Then the Hodge star of $`\Lambda^2_s` is the Hodge star of
two-forms of $`M`
({forward}`TauCeti.SpinCStructure.formHodgeStarCLM_twoFormBundleEquivAlternatingForm`), its
self-dual part is the self-dual part $`(1 + \star) / 2` of two-forms
({forward}`TauCeti.SpinCStructure.selfDualProjCLM_twoFormBundleEquivAlternatingForm`), and a family
of two-vectors has the self-dual part of the corresponding rough two-form
({forward}`TauCeti.SpinCStructure.selfDualPart_twoFormBundleEquivAlternatingForm`). The quadratic
two-form $`q_x(\psi)`, read as a two-form of $`M`, lies in the self-dual forms $`\Lambda^+_x` of
$`M` ({forward}`TauCeti.SpinCStructure.alternatingFormEquiv_quadraticTwoForm_mem_selfDualSubspace`),
so the curvature equation $`F_A^+ = q(\psi) + \eta` is an equation between self-dual two-forms of
$`M`. These are pointwise statements: they involve neither the smoothness of the frames of $`s` nor
the charts of $`\Lambda^2_s`.

## Main definitions

* {forward}`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm`: the identification of the
  fibre of $`\Lambda^2_s` with the alternating two-forms on $`E(x)`.

## Main results

* {forward}`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_mk_apply`: the form of
  $`[p, \alpha]`.
* {forward}`TauCeti.SpinCStructure.alternatingFormInner_twoFormBundleEquivAlternatingForm`: the
  identification is an isometry.
* {forward}`TauCeti.SpinCStructure.formHodgeStar_twoFormBundleEquivAlternatingForm`: it intertwines
  the Hodge stars.
* {forward}`TauCeti.SpinCStructure.formHodgeStarCLM_twoFormBundleEquivAlternatingForm`,
  {forward}`TauCeti.SpinCStructure.selfDualProjCLM_twoFormBundleEquivAlternatingForm`,
  {forward}`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_mem_selfDualSubspace_iff`: on
  the tangent bundle of an oriented Riemannian four-manifold, the Hodge star, the self-dual part and
  the self-dual vectors of $`\Lambda^2_s` are those of the two-forms of the manifold.
* {forward}`TauCeti.SpinCStructure.hodgeStar_twoFormBundleEquivAlternatingForm`,
  {forward}`TauCeti.SpinCStructure.selfDualPart_twoFormBundleEquivAlternatingForm`: the same for
  families of two-vectors and rough two-forms.
* {forward}`TauCeti.SpinCStructure.alternatingFormEquiv_quadraticTwoForm_mem_selfDualSubspace`: the
  quadratic two-form is a self-dual two-form of the manifold.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §1.1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Module TauCeti CliffordAlgebra
open scoped InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

namespace TauCeti.SpinCStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension {name}`Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_differentialFormModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The identification of the fibres with two-forms -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (hQ b) in
/-- *The two-vectors of a $`\operatorname{Spin}^c` structure as two-forms*: the identification of
the fibre $`\Lambda^2_s x` with the continuous alternating two-forms on {lean}`E x`, through
$`\Lambda^2_s x \simeq \bigwedge^2 (E(x))` and the metric identification of two-vectors with
two-forms, $`\alpha \mapsto (v \mapsto \langle \alpha, v_0 \wedge v_1 \rangle)`. -/
def twoFormBundleEquivAlternatingForm (s : SpinCStructure F E 4) (x : X)
    [FiniteDimensional ℝ (E x)] :
    s.twoFormBundle hQ b x ≃ₗ[ℝ] E x [⋀^Fin 2]→L[ℝ] ℝ :=
  (s.twoFormEquiv hQ b x).symm.trans (alternatingFormEquiv (E x) 2)

/-- The class of a two-vector {lean}`α` of {lean}`E x` is sent to the form of {lean}`α`. -/
@[simp]
theorem twoFormBundleEquivAlternatingForm_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α : ⋀[ℝ]^2 (E x)) :
    s.twoFormBundleEquivAlternatingForm hQ b x (s.twoFormEquiv hQ b x α) =
      alternatingFormEquiv (E x) 2 α := by
  simp [twoFormBundleEquivAlternatingForm]

/-- The inverse sends the form of a two-vector $`\alpha` of {lean}`E x` to the class of $`\alpha`.
-/
@[simp]
theorem twoFormBundleEquivAlternatingForm_symm_apply (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (ω : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    (s.twoFormBundleEquivAlternatingForm hQ b x).symm ω =
      s.twoFormEquiv hQ b x ((alternatingFormEquiv (E x) 2).symm ω) :=
  (rfl)

/-- *The form of a class in a frame*: the class $`[p, \alpha]` of a model two-vector {lean}`α` is
the form $`v \mapsto \langle \alpha, \kappa_p v_0 \wedge \kappa_p v_1 \rangle`, for the isometry
$`\kappa_p : E x \simeq V` of the frame {lean}`p`. -/
theorem twoFormBundleEquivAlternatingForm_mk_apply (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (p : s.P x) (α : TwoFormModel hQ b) (v : Fin 2 → E x) :
    s.twoFormBundleEquivAlternatingForm hQ b x (AssociatedBundle.mk SpinC p α) v =
      ⟪TwoFormModel.toExteriorPower α, exteriorPower.ιMulti ℝ 2 (s.vectorFrame b p ∘ v)⟫_ℝ := by
  set κ := s.vectorFrame b p
  -- `κ` has the same underlying linear map as a linear isometry and as a linear equivalence.
  have hκ : κ.toLinearIsometry.toLinearMap = κ.toLinearEquiv.toLinearMap := (rfl)
  rw [twoFormBundleEquivAlternatingForm, LinearEquiv.trans_apply, twoFormEquiv_symm_mk,
    alternatingFormEquiv_apply, LinearIsometryEquiv.toLinearEquiv_symm,
    ← exteriorPower.inner_map_map κ.toLinearIsometry, hκ, exteriorPower.map_map_symm,
    exteriorPower.map_apply_ιMulti]
  simp

/-- *The identification is an isometry*: the inner product of the forms of two vectors of
$`\Lambda^2_s x` is their inner product. -/
@[simp]
theorem alternatingFormInner_twoFormBundleEquivAlternatingForm (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α β : s.twoFormBundle hQ b x) :
    alternatingFormInner (E x) 2 (s.twoFormBundleEquivAlternatingForm hQ b x α)
        (s.twoFormBundleEquivAlternatingForm hQ b x β) = ⟪α, β⟫_ℝ := by
  obtain ⟨α, rfl⟩ := (s.twoFormEquiv hQ b x).surjective α
  obtain ⟨β, rfl⟩ := (s.twoFormEquiv hQ b x).surjective β
  simp

/-! ### The Hodge stars -/

variable [∀ x, Fact (finrank ℝ (E x) = 4)]

/-- The dimension {name}`Fact` makes the fibres finite-dimensional. -/
local instance (priority := 100) finiteDimensional_differentialFormFiber (x : X) :
    FiniteDimensional ℝ (E x) := .of_fact_finrank_eq_succ 3

/-- The dimension of the fibre `E x`, in the form taken by the Hodge star of two-forms. -/
local notation "hklE" x =>
  (Eq.symm (Fact.out : finrank ℝ (E x) = 4) : 2 + 2 = finrank ℝ (E x))

/-- The orientation of the fibre `E x` induced by `s` from the model orientation `o`. -/
local notation "o[" s ", " x "]" =>
  OrthonormalFrameLift.fiberOrientation (s : SpinCStructure F E 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- *The identification intertwines the Hodge stars*: for the orientation of {lean}`E x` induced by
{lean}`s`, the Hodge star of the form of $`\alpha \in \Lambda^2_s x` is the form of $`\star\alpha`.
-/
@[simp]
theorem formHodgeStar_twoFormBundleEquivAlternatingForm (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    (o[s, x]).formHodgeStar (hklE x) (s.twoFormBundleEquivAlternatingForm hQ b x α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) := by
  obtain ⟨α, rfl⟩ := (s.twoFormEquiv hQ b x).surjective α
  rw [hodgeStarTwoFormBundle_twoFormEquiv, twoFormBundleEquivAlternatingForm_twoFormEquiv,
    twoFormBundleEquivAlternatingForm_twoFormEquiv, Orientation.formHodgeStar_alternatingFormEquiv]

end Fibre

/-! ### On the tangent bundle of an oriented Riemannian four-manifold -/

section Manifold

variable {EM H M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EM H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ EM] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {om : Manifold.Orientation I M (Fin (2 + 2))}
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}

/-- The orientation of `T_x M` induced by `s` from the model orientation `o`. -/
local notation "o[" s ", " x "]" =>
  OrthonormalFrameLift.fiberOrientation (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- *The Hodge star of $`\Lambda^2_s` is the Hodge star of two-forms*: when {lean}`s` induces the
orientation of {lean}`M` at {lean}`x`, the Hodge star of two-forms of {lean}`M` sends the form of
$`\alpha \in \Lambda^2_s x` to the form of $`\star\alpha`. -/
theorem formHodgeStarCLM_twoFormBundleEquivAlternatingForm {x : M}
    (hs : o[s, x] = om.orientationAt x) (α : s.twoFormBundle hQ b x) :
    formHodgeStarCLM om rfl x (s.twoFormBundleEquivAlternatingForm hQ b x α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) := by
  let : ∀ y : M, Fact (finrank ℝ (TangentSpace I y) = 4) := om.fact_finrank_tangentSpace
  rw [formHodgeStarCLM_apply, ← hs]
  exact formHodgeStar_twoFormBundleEquivAlternatingForm s α

/-- *The self-dual part of $`\Lambda^2_s` is the self-dual part of two-forms*: when {lean}`s`
induces the orientation of {lean}`M` at {lean}`x`, the form of
$`P^+ \alpha = (\alpha + \star\alpha) / 2` is the self-dual part of the form of {lean}`α`. -/
theorem selfDualProjCLM_twoFormBundleEquivAlternatingForm {x : M}
    (hs : o[s, x] = om.orientationAt x) (α : s.twoFormBundle hQ b x) :
    selfDualProjCLM om x (s.twoFormBundleEquivAlternatingForm hQ b x α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.selfDualPartTwoFormBundle o hQ b x α) := by
  rw [selfDualProjCLM_apply, formHodgeStarCLM_twoFormBundleEquivAlternatingForm hs,
    selfDualPartTwoFormBundle_apply, map_smul, map_add]

/-- *The self-dual vectors of $`\Lambda^2_s` are the self-dual two-forms*: when {lean}`s` induces
the orientation of {lean}`M` at {lean}`x`, the form of $`\alpha \in \Lambda^2_s x` lies in
$`\Lambda^+_x` exactly when $`\star\alpha = \alpha`. -/
theorem twoFormBundleEquivAlternatingForm_mem_selfDualSubspace_iff {x : M}
    (hs : o[s, x] = om.orientationAt x) {α : s.twoFormBundle hQ b x} :
    s.twoFormBundleEquivAlternatingForm hQ b x α ∈ selfDualSubspace om x ↔
      s.hodgeStarTwoFormBundle o hQ b x α = α := by
  rw [mem_selfDualSubspace_iff, formHodgeStarCLM_twoFormBundleEquivAlternatingForm hs,
    (s.twoFormBundleEquivAlternatingForm hQ b x).injective.eq_iff]

/-- *The quadratic two-form is a self-dual two-form of the manifold*: when {lean}`s` induces the
orientation of {lean}`M` at {lean}`x`, the two-form of {lean}`M` at {lean}`x` of $`q_x(\psi)` lies
in $`\Lambda^+_x`. So the curvature equation $`F_A^+ = q(\psi) + \eta` equates self-dual two-forms
of {lean}`M`. -/
theorem alternatingFormEquiv_quadraticTwoForm_mem_selfDualSubspace
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {x : M}
    (hs : o[s, x] = om.orientationAt x) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    alternatingFormEquiv (TangentSpace I x) 2 (s.quadraticTwoForm o hQ b ρ hρ x ψ) ∈
      selfDualSubspace om x := by
  let : ∀ y : M, Fact (finrank ℝ (TangentSpace I y) = 4) := om.fact_finrank_tangentSpace
  rw [mem_selfDualSubspace_iff, formHodgeStarCLM_apply, ← hs,
    Orientation.formHodgeStar_alternatingFormEquiv]
  exact congrArg _ ((mem_selfDualForms_iff s).1 (quadraticTwoForm_mem_selfDualForms s ψ))

/-- *The Hodge star of a family of two-vectors*: when {lean}`s` induces the orientation of
{lean}`M`, the Hodge star of the rough two-form of a family {lean}`α` of two-vectors of
$`\Lambda^2_s` is the form of $`\star\alpha`. -/
theorem hodgeStar_twoFormBundleEquivAlternatingForm
    (hs : ∀ x, o[s, x] = om.orientationAt x) (α : ∀ x, s.twoFormBundle hQ b x) :
    RoughForm.hodgeStar om rfl (fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x (α x)) =
      fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x
        (s.hodgeStarTwoFormBundle o hQ b x (α x)) := by
  funext x
  rw [RoughForm.hodgeStar_apply, ← formHodgeStarCLM_apply]
  exact formHodgeStarCLM_twoFormBundleEquivAlternatingForm (hs x) (α x)

/-- *The self-dual part of a family of two-vectors*: when {lean}`s` induces the orientation of
{lean}`M`, the self-dual part $`(1 + \star) / 2` of the rough two-form of a family {lean}`α` of
two-vectors of $`\Lambda^2_s` is the form of its self-dual part $`P^+ \alpha`. -/
theorem selfDualPart_twoFormBundleEquivAlternatingForm
    (hs : ∀ x, o[s, x] = om.orientationAt x) (α : ∀ x, s.twoFormBundle hQ b x) :
    RoughForm.selfDualPart om (fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x (α x)) =
      fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualPartTwoFormBundle o hQ b x (α x)) := by
  rw [RoughForm.selfDualPart_apply, hodgeStar_twoFormBundleEquivAlternatingForm hs]
  funext x
  simp [selfDualPartTwoFormBundle_apply]

end Manifold

end TauCeti.SpinCStructure
