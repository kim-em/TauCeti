/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordIsomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hodge star of the bundle of two-vectors of a $`\operatorname{Spin}^c` structure

Let $`s` be a $`\operatorname{Spin}^c` structure of rank four on a real vector bundle $`E \to X`
with fibre inner products, with bundle of two-vectors
$`\Lambda^2_s = P \times_{\operatorname{Spin}^c(4)} \bigwedge^2 V`
({name}`TauCeti.SpinCStructure.twoFormBundle`), whose fibres are identified with $`\bigwedge^2 E(x)`
({name}`TauCeti.SpinCStructure.twoFormEquiv`). The Seiberg–Witten curvature equation
$`F_A^+ = q(\psi) + \eta` compares self-dual two-forms, and the quadratic two-form $`q_x` takes
values in $`\bigwedge^2 E(x) \simeq \Lambda^2_s x`. This file constructs the Hodge star of
$`\Lambda^2_s` as a smooth bundle map, with the self-dual part $`(\alpha + \star\alpha) / 2`.

*The model.* $`\operatorname{Spin}^c(4)` acts on $`V` by rotations $`\pi(g)`, which preserve the
orientation $`o`, so the Hodge star of $`o` on $`\bigwedge^2 V` commutes with $`\bigwedge^2 \pi(g)`
({forward}`TauCeti.SpinCStructure.TwoFormModel.hodgeStar_smul`), by the naturality of the Hodge star
under oriented isometries ({name}`Orientation.hodgeStar_map`).

*The bundle map.* An equivariant linear map of model fibres descends to the associated bundle
({name}`TauCeti.AssociatedBundle.continuousLinearMap`). The descended Hodge star
$`\star : \Lambda^2_s x \to \Lambda^2_s x`
({forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle`) is the model Hodge star in every frame,
$`\star [p, \alpha] = [p, \star\alpha]`, and through {name}`TauCeti.SpinCStructure.twoFormEquiv` it
is the Hodge star of $`\bigwedge^2 E(x)` for the orientation of $`E(x)` induced by $`s` from $`o`
({forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv`). It is an involution, and
its fixed vectors correspond to the self-dual forms $`\Lambda^+_x` of the fibre
({forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff`). The model fixed
vectors form
{forward (full := TauCeti.SpinCStructure.TwoFormModel.selfDual)}`SpinCStructure.TwoFormModel.selfDual`;
its associated bundle
{forward (full := TauCeti.SpinCStructure.selfDualTwoFormBundle)}`SpinCStructure.selfDualTwoFormBundle`
includes fibrewise into the full two-form bundle. The self-dual part
$`P^+ \alpha = (\alpha + \star\alpha) / 2`
({forward}`TauCeti.SpinCStructure.selfDualPartTwoFormBundle`) is
$`P^+ [p, \alpha] = [p, (\alpha + \star\alpha) / 2]` in every frame, and through
{name}`TauCeti.SpinCStructure.twoFormEquiv` it is the self-dual part of $`\bigwedge^2 E(x)`
({forward}`TauCeti.SpinCStructure.selfDualPartTwoFormBundle_twoFormEquiv`), with values in
$`\Lambda^+_x`. It is self-dual, and it fixes exactly the self-dual vectors. Since the quadratic
two-form is self-dual ({name}`TauCeti.SpinCStructure.quadraticTwoForm_mem_selfDualForms`), the Hodge
star of $`\Lambda^2_s` fixes its values read through {name}`TauCeti.SpinCStructure.twoFormEquiv`.

*Smoothness.* In every associated chart both maps are the constant model maps, so they are $`C^n`
sections of the Hom bundle of $`\Lambda^2_s` for every $`n`
({forward}`TauCeti.SpinCStructure.contMDiff_hodgeStarTwoFormBundle`,
{forward}`TauCeti.SpinCStructure.contMDiff_selfDualPartTwoFormBundle`), and they send $`C^n`
sections of $`\Lambda^2_s` to $`C^n` sections ({forward}`ContMDiff.hodgeStarTwoFormBundle`,
{forward}`ContMDiff.selfDualPartTwoFormBundle`). As for the Clifford map
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap")}`TauCeti.SpinCStructure.contMDiff_cliffordRestrictionTwoFormBundle`),
smoothness is measured in the charts of the associated bundles, which are those of the principal
bundle $`P`.

## Main definitions

* {forward}`TauCeti.SpinCStructure.TwoFormModel.hodgeStar`: the Hodge star of $`o` on the model
  two-vectors.
* {forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle`: the Hodge star
  $`\Lambda^2_s x \to \Lambda^2_s x`.
* {forward}`TauCeti.SpinCStructure.selfDualPartTwoFormBundle`: the self-dual part
  $`\Lambda^2_s x \to \Lambda^2_s x`.

## Main results

* {forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv`: the bundle map is the Hodge
  star of the fibre.
* {forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff`: its fixed
  vectors are the self-dual forms of the fibre.
* {forward}`TauCeti.SpinCStructure.selfDualPartTwoFormBundle_twoFormEquiv`,
  {forward}`TauCeti.SpinCStructure.twoFormEquiv_symm_selfDualPartTwoFormBundle_mem_selfDualForms`:
  the self-dual part is that of the fibre, with values in the self-dual forms.
* {forward}`TauCeti.SpinCStructure.contMDiff_hodgeStarTwoFormBundle`,
  {forward}`ContMDiff.hodgeStarTwoFormBundle`: the Hodge star is a smooth bundle map.
* {forward}`TauCeti.SpinCStructure.contMDiff_selfDualPartTwoFormBundle`,
  {forward}`ContMDiff.selfDualPartTwoFormBundle`: so is the self-dual part.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §1.1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace Manifold ContDiff

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension {name}`Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_hodgeStarModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

/-! ### The model Hodge star -/

namespace TauCeti.SpinCStructure.TwoFormModel

variable (o hQ b) in
/-- *The model Hodge star*: the Hodge star of the orientation {lean}`o` on the model two-vectors,
read through {name}`toExteriorPower`. -/
def hodgeStar : TwoFormModel hQ b ≃ₗᵢ[ℝ] TwoFormModel hQ b :=
  (toExteriorPower.trans (o.hodgeStarIsometry hkl)).trans toExteriorPower.symm

/-- The model Hodge star is the Hodge star of {lean}`o`, read through {name}`toExteriorPower`. -/
@[simp]
theorem toExteriorPower_hodgeStar (α : TwoFormModel hQ b) :
    toExteriorPower (hodgeStar o hQ b α) = o.hodgeStar hkl (toExteriorPower α) := by
  simp [hodgeStar, Orientation.hodgeStarIsometry_apply]

/-- *The model Hodge star is an involution*: on two-vectors in dimension four,
$`\star\star\alpha = \alpha`. -/
@[simp]
theorem hodgeStar_hodgeStar (α : TwoFormModel hQ b) :
    hodgeStar o hQ b (hodgeStar o hQ b α) = α :=
  toExteriorPower.injective (by
    rw [toExteriorPower_hodgeStar, toExteriorPower_hodgeStar,
      o.hodgeStar_hodgeStar_of_even even_two])

/-- *$`\operatorname{Spin}^c` equivariance of the model Hodge star*:
$`\star (\bigwedge^2 \pi(g) \alpha) = \bigwedge^2 \pi(g) (\star\alpha)` for
$`g \in \operatorname{Spin}^c(4)`, since the rotation $`\pi(g)` preserves the orientation {lean}`o`.
-/
theorem hodgeStar_smul (g : SpinC) (α : TwoFormModel hQ b) :
    hodgeStar o hQ b (g • α) = g • hodgeStar o hQ b α := by
  set φ := SpinCStructure.vectorRepresentationIsometryEquiv hQ b g
  have hφ : (φ.toLinearEquiv : V →ₗ[ℝ] V) = vectorRepresentation hQ b g :=
    vectorRepresentationIsometryEquiv_toLinearMap hQ b g
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  have h := o.hodgeStar_map (k := 2) (l := 2) φ hkl hkl (toExteriorPower α)
  -- The rotation `π(g)` preserves `o`.
  rw [orientation_map_vectorRepresentationIsometryEquiv, hφ] at h
  simpa [toExteriorPower_smul] using h

variable (o hQ b) in
/-- The $`+1` eigenspace of the model Hodge star for {lean}`o`. -/
def selfDual : Submodule ℝ (TwoFormModel hQ b) :=
  Module.End.eigenspace (hodgeStar o hQ b).toLinearEquiv.toLinearMap 1

/-- Membership in the self-dual model is the fixed-point equation for the model Hodge star. -/
@[simp]
theorem mem_selfDual_iff {a : TwoFormModel hQ b} :
    a ∈ selfDual o hQ b ↔ hodgeStar o hQ b a = a := by
  rw [selfDual, Module.End.mem_eigenspace_iff]
  simp only [one_smul, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]

/-- The model Hodge star fixes each element of the self-dual model. -/
@[simp]
theorem hodgeStar_coe_selfDual (a : selfDual o hQ b) :
    hodgeStar o hQ b (a : TwoFormModel hQ b) = a :=
  mem_selfDual_iff.mp a.property

/-- The {lean}`SpinC` action preserves the self-dual submodule and its additive structure. -/
instance : DistribMulAction SpinC (selfDual o hQ b) where
  smul g a := ⟨g • a.val, by
    rw [mem_selfDual_iff, hodgeStar_smul, hodgeStar_coe_selfDual]⟩
  one_smul a := Subtype.ext (one_smul SpinC a.val)
  mul_smul g k a := Subtype.ext (mul_smul g k a.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a d := Subtype.ext (smul_add g a.val d.val)

/-- The restricted {lean}`SpinC` action on {name}`selfDual` agrees with the ambient action on
two-forms. -/
@[simp]
theorem coe_smul_selfDual (g : SpinC) (a : selfDual o hQ b) :
    ((g • a : selfDual o hQ b) : TwoFormModel hQ b) = g • (a : TwoFormModel hQ b) :=
  rfl

/-- The restricted {lean}`SpinC` action commutes with real scalar multiplication. -/
instance : SMulCommClass SpinC ℝ (selfDual o hQ b) where
  smul_comm g r a := Subtype.ext (smul_comm g r a.val)

/-- The restricted {lean}`SpinC` action is continuous in the subspace topology. -/
instance : ContinuousSMul SpinC (selfDual o hQ b) where
  continuous_smul := by
    exact (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
end TauCeti.SpinCStructure.TwoFormModel

/-! ### The Hodge star on the bundle of two-vectors -/

namespace TauCeti.SpinCStructure

open TwoFormModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b) in
/-- The self-dual two-form bundle associated to the action of $`\operatorname{Spin}^c(4)` on its
self-dual model. -/
abbrev selfDualTwoFormBundle (s : SpinCStructure F E 4) : X → Type _ :=
  AssociatedBundle SpinC s.P (selfDual o hQ b)

variable (o hQ b) in
/-- The continuous linear inclusion of the self-dual fibre into the full two-form fibre. -/
def selfDualTwoFormBundleInclusion (s : SpinCStructure F E 4) {x : X} :
    s.selfDualTwoFormBundle o hQ b x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.continuousLinearMap (selfDual o hQ b).subtypeL
    (fun _ _ ↦ rfl) x

-- Use this bridge explicitly; the principal-frame computation is the simp rule.
/-- Fibrewise inclusion is the associated-bundle descent of the model subtype map. -/
theorem selfDualTwoFormBundleInclusion_eq_continuousLinearMap
    (s : SpinCStructure F E 4) {x : X} :
    s.selfDualTwoFormBundleInclusion o hQ b (x := x) =
      AssociatedBundle.continuousLinearMap (selfDual o hQ b).subtypeL
        (fun g a ↦ (coe_smul_selfDual g a).symm) x := by
  rw [selfDualTwoFormBundleInclusion]

/-- In a principal frame, inclusion forgets the self-duality constraint on the model value. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_mk (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) (a : selfDual o hQ b) :
    s.selfDualTwoFormBundleInclusion o hQ b (AssociatedBundle.mk SpinC p a) =
      AssociatedBundle.mk SpinC p (a : TwoFormModel hQ b) :=
  AssociatedBundle.continuousLinearMap_mk _ (fun _ _ ↦ rfl) p a

/-- The inclusion of the self-dual two-form fibre is injective. -/
theorem selfDualTwoFormBundleInclusion_injective (s : SpinCStructure F E 4) (x : X) :
    Function.Injective (s.selfDualTwoFormBundleInclusion o hQ b (x := x)) := by
  rw [selfDualTwoFormBundleInclusion_eq_continuousLinearMap,
    AssociatedBundle.coe_continuousLinearMap (G := SpinC) (P := s.P)
      (selfDual o hQ b).subtypeL (fun _ _ ↦ rfl) x]
  exact AssociatedBundle.map_injective _ Subtype.val_injective x

variable (o hQ b) in
/-- *The Hodge star on the bundle of two-vectors* $`\Lambda^2_s x \to \Lambda^2_s x` of a
$`\operatorname{Spin}^c` structure of rank four: the model Hodge star of {lean}`o` descended to the
associated bundle, so that $`\star [p, \alpha] = [p, \star\alpha]` in every frame $`p`
({forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_mk`). Through {name}`twoFormEquiv` it is
the Hodge star of the fibre {lean}`E x` for the orientation induced by {lean}`s`
({forward}`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv`). -/
def hodgeStarTwoFormBundle (s : SpinCStructure F E 4) (x : X) :
    s.twoFormBundle hQ b x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.continuousLinearMap
    (hodgeStar o hQ b).toContinuousLinearEquiv.toContinuousLinearMap hodgeStar_smul x

/-- *The Hodge star in a frame*: $`\star [p, \alpha] = [p, \star\alpha]`. -/
@[simp]
theorem hodgeStarTwoFormBundle_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : TwoFormModel hQ b) :
    s.hodgeStarTwoFormBundle o hQ b x (AssociatedBundle.mk SpinC p α) =
      AssociatedBundle.mk SpinC p (hodgeStar o hQ b α) :=
  AssociatedBundle.continuousLinearMap_mk _ hodgeStar_smul p α

/-- The bundle Hodge star fixes every two-form in the image of the self-dual fibre. -/
@[simp]
theorem hodgeStarTwoFormBundle_selfDualTwoFormBundleInclusion (s : SpinCStructure F E 4)
    {x : X} (a : s.selfDualTwoFormBundle o hQ b x) :
    s.hodgeStarTwoFormBundle o hQ b x (s.selfDualTwoFormBundleInclusion o hQ b a) =
      s.selfDualTwoFormBundleInclusion o hQ b a := by
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk a
  simp only [selfDualTwoFormBundleInclusion_mk, hodgeStarTwoFormBundle_mk,
    hodgeStar_coe_selfDual]

-- Keep this out of the simp set: `Set.mem_range` rewrites the left-hand side to an existential.
/-- A bundle two-form comes from the self-dual fibre exactly when the Hodge star fixes it. -/
theorem mem_range_selfDualTwoFormBundleInclusion_iff (s : SpinCStructure F E 4)
    {x : X} {α : s.twoFormBundle hQ b x} :
    α ∈ Set.range (s.selfDualTwoFormBundleInclusion o hQ b) ↔
      s.hodgeStarTwoFormBundle o hQ b x α = α := by
  constructor
  · rintro ⟨a, rfl⟩
    exact hodgeStarTwoFormBundle_selfDualTwoFormBundleInclusion s a
  · obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk α
    rw [hodgeStarTwoFormBundle_mk]
    intro h
    have hv : v ∈ selfDual o hQ b :=
      mem_selfDual_iff.mpr ((AssociatedBundle.mk_bijective p).injective h)
    exact ⟨AssociatedBundle.mk SpinC p ⟨v, hv⟩,
      selfDualTwoFormBundleInclusion_mk s p ⟨v, hv⟩⟩

/-- *The Hodge star of $`\Lambda^2_s` is an involution.* -/
@[simp]
theorem hodgeStarTwoFormBundle_hodgeStarTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.hodgeStarTwoFormBundle o hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) = α := by
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  simp

variable (o hQ b) in
/-- *The self-dual part on the bundle of two-vectors*, $`P^+ \alpha = (\alpha + \star\alpha) / 2`
({forward}`TauCeti.SpinCStructure.selfDualPartTwoFormBundle_apply`): the model self-dual part
descended to the associated bundle. -/
def selfDualPartTwoFormBundle (s : SpinCStructure F E 4) (x : X) :
    s.twoFormBundle hQ b x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.continuousLinearMap
    ((2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ +
      (hodgeStar o hQ b).toContinuousLinearEquiv.toContinuousLinearMap))
    (fun g α ↦ by simp [smul_add, smul_comm g (2⁻¹ : ℝ), hodgeStar_smul]) x

/-- *The self-dual part* is $`P^+ \alpha = (\alpha + \star\alpha) / 2`. -/
theorem selfDualPartTwoFormBundle_apply (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.selfDualPartTwoFormBundle o hQ b x α =
      (2⁻¹ : ℝ) • (α + s.hodgeStarTwoFormBundle o hQ b x α) := by
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  simp only [selfDualPartTwoFormBundle, AssociatedBundle.continuousLinearMap_mk,
    hodgeStarTwoFormBundle_mk, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [AssociatedBundle.mk_smul_scalar, AssociatedBundle.mk_add]

/-- *The self-dual part in a frame*: $`P^+ [p, \alpha] = [p, (\alpha + \star\alpha) / 2]`. -/
@[simp]
theorem selfDualPartTwoFormBundle_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : TwoFormModel hQ b) :
    s.selfDualPartTwoFormBundle o hQ b x (AssociatedBundle.mk SpinC p α) =
      AssociatedBundle.mk SpinC p ((2⁻¹ : ℝ) • (α + hodgeStar o hQ b α)) :=
  AssociatedBundle.continuousLinearMap_mk _ _ p α

/-- *The self-dual part is self-dual*: $`\star P^+ \alpha = P^+ \alpha`. -/
@[simp]
theorem hodgeStarTwoFormBundle_selfDualPartTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.hodgeStarTwoFormBundle o hQ b x (s.selfDualPartTwoFormBundle o hQ b x α) =
      s.selfDualPartTwoFormBundle o hQ b x α := by
  rw [selfDualPartTwoFormBundle_apply, map_smul, map_add,
    hodgeStarTwoFormBundle_hodgeStarTwoFormBundle]
  exact congrArg ((2⁻¹ : ℝ) • ·) (add_comm _ _)

/-- *The self-dual part fixes exactly the self-dual vectors*: $`P^+ \alpha = \alpha` if and only if
$`\star\alpha = \alpha`. -/
theorem selfDualPartTwoFormBundle_eq_self_iff (s : SpinCStructure F E 4) {x : X}
    {α : s.twoFormBundle hQ b x} :
    s.selfDualPartTwoFormBundle o hQ b x α = α ↔ s.hodgeStarTwoFormBundle o hQ b x α = α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := hodgeStarTwoFormBundle_selfDualPartTwoFormBundle (o := o) s α
    rwa [h] at h'
  · rw [selfDualPartTwoFormBundle_apply, h, ← two_smul ℝ α, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- *The self-dual part is a projection*: $`P^+ (P^+ \alpha) = P^+ \alpha`. -/
@[simp]
theorem selfDualPartTwoFormBundle_selfDualPartTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.selfDualPartTwoFormBundle o hQ b x (s.selfDualPartTwoFormBundle o hQ b x α) =
      s.selfDualPartTwoFormBundle o hQ b x α :=
  (selfDualPartTwoFormBundle_eq_self_iff s).2 (hodgeStarTwoFormBundle_selfDualPartTwoFormBundle s α)

/-- *The self-dual part absorbs the Hodge star*: $`P^+ (\star\alpha) = P^+ \alpha`. -/
@[simp]
theorem selfDualPartTwoFormBundle_hodgeStarTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.selfDualPartTwoFormBundle o hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) =
      s.selfDualPartTwoFormBundle o hQ b x α := by
  rw [selfDualPartTwoFormBundle_apply, selfDualPartTwoFormBundle_apply,
    hodgeStarTwoFormBundle_hodgeStarTwoFormBundle (o := o) s α]
  exact congrArg ((2⁻¹ : ℝ) • ·) (add_comm _ _)

/-- *The self-dual part kills exactly the anti-self-dual vectors*: $`P^+ \alpha = 0` if and only if
$`\star\alpha = -\alpha`. -/
theorem selfDualPartTwoFormBundle_eq_zero_iff (s : SpinCStructure F E 4) {x : X}
    {α : s.twoFormBundle hQ b x} :
    s.selfDualPartTwoFormBundle o hQ b x α = 0 ↔ s.hodgeStarTwoFormBundle o hQ b x α = -α := by
  rw [selfDualPartTwoFormBundle_apply, smul_eq_zero, or_iff_right (inv_ne_zero two_ne_zero),
    add_eq_zero_iff_eq_neg']

/-! ### The Hodge star of the fibres -/

variable [∀ x, Fact (finrank ℝ (E x) = 4)]

/-- The dimension {name}`Fact` makes the fibres finite-dimensional. -/
local instance (priority := 100) finiteDimensional_hodgeStarFiber (x : X) :
    FiniteDimensional ℝ (E x) := .of_fact_finrank_eq_succ 3

/-- The dimension of the fibre `E x`, in the form taken by the Hodge star of two-forms. -/
local notation "hklE" x =>
  (Eq.symm (Fact.out : finrank ℝ (E x) = 4) : 2 + 2 = finrank ℝ (E x))

/-- The Hodge star of two-forms on the fibre `E x`, for the orientation induced by `s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure F E 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x) (hklE x)

/-- *The bundle map is the Hodge star of the fibre*: through
$`\bigwedge^2 E(x) \simeq \Lambda^2_s x`, the Hodge star of $`\Lambda^2_s` is the Hodge star of
$`\bigwedge^2 E(x)` for the orientation of {lean}`E x` induced by {lean}`s` from {lean}`o`. -/
@[simp]
theorem hodgeStarTwoFormBundle_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) :
    s.hodgeStarTwoFormBundle o hQ b x (s.twoFormEquiv hQ b x α) =
      s.twoFormEquiv hQ b x (⋆[s, x] α) := by
  let p : s.P x := Classical.arbitrary _
  rw [twoFormEquiv_apply s p, twoFormEquiv_apply s p, hodgeStarTwoFormBundle_mk]
  congr 1
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [toExteriorPower_hodgeStar, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, map_vectorFrame_hodgeStar]

/-- *The self-dual vectors of $`\Lambda^2_s` are the self-dual forms of the fibre*:
$`\star [\alpha] = [\alpha]` if and only if $`\alpha \in \Lambda^+_x`. -/
theorem hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff (s : SpinCStructure F E 4) {x : X}
    {α : ⋀[ℝ]^2 (E x)} :
    s.hodgeStarTwoFormBundle o hQ b x (s.twoFormEquiv hQ b x α) = s.twoFormEquiv hQ b x α ↔
      α ∈ s.selfDualForms o b x := by
  rw [hodgeStarTwoFormBundle_twoFormEquiv, (s.twoFormEquiv hQ b x).injective.eq_iff,
    mem_selfDualForms_iff]

/-- *The self-dual part of $`\Lambda^2_s` is the self-dual part of the fibre*: through
$`\bigwedge^2 E(x) \simeq \Lambda^2_s x`, $`P^+` is $`\alpha \mapsto (\alpha + \star\alpha) / 2` for
the Hodge star of $`\bigwedge^2 E(x)`. -/
@[simp]
theorem selfDualPartTwoFormBundle_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) :
    s.selfDualPartTwoFormBundle o hQ b x (s.twoFormEquiv hQ b x α) =
      s.twoFormEquiv hQ b x ((2⁻¹ : ℝ) • (α + ⋆[s, x] α)) := by
  rw [selfDualPartTwoFormBundle_apply, hodgeStarTwoFormBundle_twoFormEquiv, map_smul, map_add]

/-- *The self-dual part takes values in the self-dual forms*: read on $`\bigwedge^2 E(x)`,
$`P^+ \beta` lies in $`\Lambda^+_x`. -/
theorem twoFormEquiv_symm_selfDualPartTwoFormBundle_mem_selfDualForms
    (s : SpinCStructure F E 4) {x : X} (β : s.twoFormBundle hQ b x) :
    (s.twoFormEquiv hQ b x).symm (s.selfDualPartTwoFormBundle o hQ b x β) ∈
      s.selfDualForms o b x := by
  rw [← hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff (hQ := hQ),
    LinearEquiv.apply_symm_apply]
  exact hodgeStarTwoFormBundle_selfDualPartTwoFormBundle s β

end TauCeti.SpinCStructure

/-! ### Smoothness -/

namespace TauCeti.SpinCStructure

open TwoFormModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

/-- *The Hodge star is a smooth bundle map*: $`x \mapsto \star` is a $`C^n` section of the bundle
$`\operatorname{Hom} (\Lambda^2_s, \Lambda^2_s)`, for every {lean}`n`, in the charts of the
associated bundles. -/
theorem contMDiff_hodgeStarTwoFormBundle (s : SpinCStructure F E 4) :
    ContMDiff IB (IB.prod 𝓘(ℝ, TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b)) n
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b) x
        (s.hodgeStarTwoFormBundle o hQ b x)) :=
  AssociatedBundle.contMDiff_continuousLinearMap _ _

/-- *The self-dual part is a smooth bundle map*: $`x \mapsto P^+` is a $`C^n` section of the bundle
$`\operatorname{Hom} (\Lambda^2_s, \Lambda^2_s)`, for every {lean}`n`. -/
theorem contMDiff_selfDualPartTwoFormBundle (s : SpinCStructure F E 4) :
    ContMDiff IB (IB.prod 𝓘(ℝ, TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b)) n
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b) x
        (s.selfDualPartTwoFormBundle o hQ b x)) :=
  AssociatedBundle.contMDiff_continuousLinearMap _ _

end TauCeti.SpinCStructure

section Smooth

open TauCeti TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {s : SpinCStructure F E 4} {f : M → X} {α : ∀ m, s.twoFormBundle hQ b (f m)}

/-- *The Hodge star preserves smooth sections*: for a $`C^n` family {lean}`α` of two-vectors over a
base map, $`\star\alpha` is a $`C^n` family of two-vectors. -/
theorem ContMDiff.hodgeStarTwoFormBundle
    (hα : ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, α m⟩ : TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.hodgeStarTwoFormBundle o hQ b (f m) (α m)⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) :=
  hα.associatedBundleContinuousLinearMap _ _

/-- *The self-dual part preserves smooth sections*: for a $`C^n` family {lean}`α` of two-vectors
over a base map, $`(\alpha + \star\alpha) / 2` is a $`C^n` family of two-vectors. -/
theorem ContMDiff.selfDualPartTwoFormBundle
    (hα : ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, α m⟩ : TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.selfDualPartTwoFormBundle o hQ b (f m) (α m)⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) :=
  hα.associatedBundleContinuousLinearMap _ _

end Smooth
