/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.QuadraticTwoForm
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Bilinear
public import TauCeti.Topology.VectorBundle.SpinStructure.TwoForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic two-form of a $`\operatorname{Spin}^c` structure as a smooth bundle map

Let $`s` be a $`\operatorname{Spin}^c` structure of rank four on a real vector bundle $`E \to X`
with fibre inner products, with positive half-spinor bundle
$`W^+ = \operatorname{halfSpinorBundle}(s, o, hQ, b, \rho, h\rho, 1)` and bundle of two-vectors
$`\Lambda^2_s = P \times_{\operatorname{Spin}^c(4)} \textstyle\bigwedge^2 V`
({name}`TauCeti.SpinCStructure.twoFormBundle`), whose fibres are identified with
$`\textstyle\bigwedge^2 E(x)` ({name}`TauCeti.SpinCStructure.twoFormEquiv`). On every fibre the
quadratic two-form $`q_x : W^+_x \to \textstyle\bigwedge^2 E(x)`
({name}`TauCeti.SpinCStructure.quadraticTwoForm`) is the model map $`q(\psi) = \tau(\psi\psi^*) / 4`
read in a frame; it is the term $`q(\Psi)` of the curvature equation $`F_A^+ = q(\Psi) + \eta` of
the Seiberg–Witten equations. This file shows that $`\psi \mapsto q(\psi)` sends smooth sections of
$`W^+` to smooth sections of $`\Lambda^2_s`, so that the curvature equation is an equation between
smooth sections of one bundle.

*The model.* On the model positive half-spinors $`S^+`, the quadratic two-form is a
$`\operatorname{Spin}^c(4)`-equivariant map $`S^+ \to \textstyle\bigwedge^2 V`,
$`q(g \psi) = \pi(g) q(\psi)` ({forward}`Orientation.HalfSpinModel.quadraticTwoFormHom`), by the
equivariance of $`q` on the model half-spinors
({name}`Orientation.HalfSpinModel.quadraticTwoForm_toPositiveHalfSpinors_smul`). Its real
polarization $`q'(\psi, \varphi) = q(\psi + \varphi) - q(\psi) - q(\varphi)`, which is the real
derivative of $`q` ({name}`TauCeti.SeibergWitten.hasFDerivAt_quadraticTwoForm`), is a real-bilinear
map $`S^+ \times S^+ \to \textstyle\bigwedge^2 V`
({forward}`Orientation.HalfSpinModel.quadraticTwoFormPolarL`), equivariant in the same way
({forward}`Orientation.HalfSpinModel.quadraticTwoFormPolarL_smul_smul`). Since $`q` is smooth
({name}`TauCeti.SeibergWitten.contDiff_quadraticTwoForm`), so is the equivariant map
({forward}`Orientation.HalfSpinModel.contDiff_quadraticTwoFormHom`).

*The bundle maps.* An equivariant map of model fibres descends to the associated bundles
({name}`TauCeti.AssociatedBundle.map`). Through the identification of $`\textstyle\bigwedge^2 E(x)`
with $`\Lambda^2_s x`, the descent of the model $`q` is $`q_x`
({forward}`TauCeti.SpinCStructure.twoFormEquiv_quadraticTwoForm`). An equivariant bilinear map
descends to a fibrewise bilinear map ({name}`TauCeti.AssociatedBundle.bilinearMap`); the descended
polarization $`q' : W^+ \times W^+ \to \Lambda^2_s`
({forward}`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle`) is the model map in every frame,
$`q' [p, \psi] [p, \varphi] = [p, q'(\psi, \varphi)]`, and it is the polarization of $`q_x`:

* $`q'_x(\psi, \varphi) = q'_x(\varphi, \psi)`
  ({forward}`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_comm`);
* $`q'_x(\psi, \psi) = 2 q_x(\psi)`
  ({forward}`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_self`);
* $`q_x(\psi + \varphi) = q_x(\psi) + q_x(\varphi) + q'_x(\psi, \varphi)`
  ({forward}`TauCeti.SpinCStructure.quadraticTwoForm_add`).

*Smoothness.* A smooth equivariant map of model fibres induces a smooth map of associated bundles
({name}`ContMDiff.associatedBundleTotalSpaceMap`), so $`q(\psi)` is a $`C^n` section of
$`\Lambda^2_s` for a $`C^n` section $`\psi` of $`W^+` ({forward}`ContMDiff.quadraticTwoForm`, with
the local versions {forward}`ContMDiffWithinAt.quadraticTwoForm`,
{forward}`ContMDiffAt.quadraticTwoForm` and {forward}`ContMDiffOn.quadraticTwoForm`). In every
associated chart the descended polarization is the constant model map, so it is a $`C^n` section of
the bundle $`\operatorname{Hom} (W^+, \operatorname{Hom} (W^+, \Lambda^2_s))` for every $`n`
({forward}`TauCeti.SpinCStructure.contMDiff_quadraticTwoFormPolarBundle`), and it sends $`C^n`
sections $`\Psi` and $`\psi` of $`W^+` to the $`C^n` section $`q'(\Psi, \psi)` of $`\Lambda^2_s`
({forward}`ContMDiff.quadraticTwoFormPolarBundle`): this is the term of the linearization of the
curvature equation at a smooth spinor $`\Psi`. As for the Clifford map
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap")}`TauCeti.SpinCStructure.contMDiff_cliffordRestrictionTwoFormBundle`),
smoothness is measured in the charts of the associated bundles, which are those of the principal
bundle $`P`; no smoothness of $`P` itself is used.

## Main definitions

* {forward}`Orientation.HalfSpinModel.quadraticTwoFormHom`: the model quadratic two-form as an
  equivariant map $`S^+ \to \textstyle\bigwedge^2 V`.
* {forward}`Orientation.HalfSpinModel.quadraticTwoFormPolarL`: its polarization as a continuous
  real-bilinear map $`S^+ \times S^+ \to \textstyle\bigwedge^2 V`.
* {forward}`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle`: the polarization
  $`W^+_x \to \operatorname{Hom}_{\mathbb{R}}(W^+_x, \Lambda^2_s(x))` on the fibres of the
  half-spinor bundle.

## Main results

* {forward}`Orientation.HalfSpinModel.quadraticTwoFormPolarL_smul_smul`: the model polarization is
  equivariant.
* {forward}`TauCeti.SpinCStructure.twoFormEquiv_quadraticTwoForm`: $`q_x` is the descent of the
  model $`q`.
* {forward}`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_self`,
  {forward}`TauCeti.SpinCStructure.quadraticTwoForm_add`: the descended polarization is the
  polarization of $`q_x`.
* {forward}`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_comm`: it is symmetric.
* {forward}`ContMDiff.quadraticTwoForm`: $`q` sends $`C^n` sections of $`W^+` to $`C^n` sections of
  $`\Lambda^2_s`.
* {forward}`TauCeti.SpinCStructure.contMDiff_quadraticTwoFormPolarBundle`: the descended
  polarization is a $`C^n` section of the iterated Hom bundle.
* {forward}`ContMDiff.quadraticTwoFormPolarBundle`: the descended polarization preserves $`C^n`
  sections.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §§10.7 and 10.9.
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension {name}`Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_smoothQuadraticSpace : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

/-! ### The model quadratic two-form and its polarization -/

namespace Orientation.HalfSpinModel

open TauCeti.SeibergWitten TauCeti.SpinCStructure.TwoFormModel

variable (o hQ b ρ hρ) in
/-- *The polarization of the model quadratic two-form* $`(\psi, \varphi) \mapsto q'(\psi, \varphi)`
on the model positive half-spinors, as a continuous real-bilinear map with values in the model
two-vectors: the polarization {name}`TauCeti.SeibergWitten.quadraticTwoFormPolar` read through
{name}`toPositiveHalfSpinors`. -/
def quadraticTwoFormPolarL :
    o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
      o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] TauCeti.SpinCStructure.TwoFormModel hQ b :=
  let e : o.HalfSpinModel hQ b ρ hρ 1 →ₗ[ℝ] positiveHalfSpinors o ρ :=
    (toPositiveHalfSpinors o hQ b ρ hρ).toLinearEquiv.toLinearMap.restrictScalars ℝ
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun ψ φ ↦ (toExteriorPower (hQ := hQ) (b := b)).symm
        (quadraticTwoFormPolar o ρ hkl (e ψ) (e φ) : ⋀[ℝ]^2 V))
      (fun _ _ _ ↦ by simp only [map_add, add_apply, Submodule.coe_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_apply, Submodule.coe_smul])
      (fun _ _ _ ↦ by simp only [map_add, Submodule.coe_add])
      (fun _ _ _ ↦ by simp only [map_smul, Submodule.coe_smul]))

/-- The model polarization is $`q'(\psi, \varphi)`, read through {name}`toPositiveHalfSpinors`. -/
theorem quadraticTwoFormPolarL_apply_apply (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormPolarL o hQ b ρ hρ ψ φ = (toExteriorPower (hQ := hQ) (b := b)).symm
      (quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)
        (toPositiveHalfSpinors o hQ b ρ hρ φ) : ⋀[ℝ]^2 V) :=
  (rfl)

/-- The model polarization is $`q'(\psi, \varphi)`, read through {name}`toPositiveHalfSpinors`. -/
@[simp]
theorem toExteriorPower_quadraticTwoFormPolarL_apply_apply (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    toExteriorPower (quadraticTwoFormPolarL o hQ b ρ hρ ψ φ) =
      (quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)
        (toPositiveHalfSpinors o hQ b ρ hρ φ) : ⋀[ℝ]^2 V) := by
  rw [quadraticTwoFormPolarL_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- *$`\operatorname{Spin}^c` equivariance of the model polarization*:
$`q'(g \psi, g \varphi) = g q'(\psi, \varphi)` for $`g \in \operatorname{Spin}^c(4)`, acting on the
two-vectors through its rotation. -/
theorem quadraticTwoFormPolarL_smul_smul (g : SpinC) (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormPolarL o hQ b ρ hρ (g • ψ) (g • φ) =
      g • quadraticTwoFormPolarL o hQ b ρ hρ ψ φ := by
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [toExteriorPower_quadraticTwoFormPolarL_apply_apply, toExteriorPower_smul,
    toExteriorPower_quadraticTwoFormPolarL_apply_apply,
    quadraticTwoFormPolar_toPositiveHalfSpinors_smul]

/-- On the diagonal the model polarization is $`2 q`. -/
theorem toExteriorPower_quadraticTwoFormPolarL_self (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    toExteriorPower (quadraticTwoFormPolarL o hQ b ρ hρ ψ ψ) =
      (2 : ℝ) • (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V) := by
  rw [toExteriorPower_quadraticTwoFormPolarL_apply_apply, quadraticTwoFormPolar_self,
    Submodule.coe_smul]

variable (o hQ b ρ hρ) in
/-- *The model quadratic two-form* $`\psi \mapsto q(\psi)` on the model positive half-spinors, with
values in the model two-vectors, as a $`\operatorname{Spin}^c(4)`-equivariant map:
$`q(g \psi) = g q(\psi)`, with $`g` acting on the two-vectors through its rotation. It is
{name}`TauCeti.SeibergWitten.quadraticTwoForm` read through {name}`toPositiveHalfSpinors`. -/
def quadraticTwoFormHom :
    o.HalfSpinModel hQ b ρ hρ 1 →[SpinC] TauCeti.SpinCStructure.TwoFormModel hQ b where
  toFun ψ := (toExteriorPower (hQ := hQ) (b := b)).symm
    (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V)
  map_smul' g ψ := by
    apply (toExteriorPower (hQ := hQ) (b := b)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, id_eq, toExteriorPower_smul,
      LinearIsometryEquiv.apply_symm_apply, quadraticTwoForm_toPositiveHalfSpinors_smul]

/-- The model quadratic two-form is $`q(\psi)`, read through {name}`toPositiveHalfSpinors`. -/
theorem quadraticTwoFormHom_apply (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormHom o hQ b ρ hρ ψ = (toExteriorPower (hQ := hQ) (b := b)).symm
      (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V) :=
  (rfl)

/-- The model quadratic two-form is $`q(\psi)`, read through {name}`toPositiveHalfSpinors`. -/
@[simp]
theorem toExteriorPower_quadraticTwoFormHom_apply (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    toExteriorPower (quadraticTwoFormHom o hQ b ρ hρ ψ) =
      (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V) := by
  rw [quadraticTwoFormHom_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The model quadratic two-form is a smooth map of the underlying real vector spaces. -/
theorem contDiff_quadraticTwoFormHom {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticTwoFormHom o hQ b ρ hρ) :=
  ((toExteriorPower (hQ := hQ) (b := b)).symm.toLinearIsometry.comp
    (Submodule.subtypeₗᵢ _)).toContinuousLinearMap.contDiff.comp
      ((contDiff_quadraticTwoForm o ρ hkl).comp
        ((toPositiveHalfSpinors o hQ b ρ hρ).toContinuousLinearEquiv.contDiff.restrict_scalars ℝ))

end Orientation.HalfSpinModel

/-! ### The quadratic two-form and its polarization on the half-spinor bundle -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel TwoFormModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b ρ hρ) in
/-- *The polarization of the quadratic two-form on the half-spinor bundle*
$`W^+_x \to \operatorname{Hom}_{\mathbb{R}}(W^+_x, \Lambda^2_s(x))` of a $`\operatorname{Spin}^c`
structure of rank four: the model polarization $`(\psi, \varphi) \mapsto q'(\psi, \varphi)`
descended to the associated bundles, so that $`q' [p, \psi] [p, \varphi] = [p, q'(\psi, \varphi)]`
in every frame $`p` ({forward}`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_mk`). Through
{name}`twoFormEquiv` it is the polarization of $`q_x`
({forward}`TauCeti.SpinCStructure.quadraticTwoForm_add`). -/
def quadraticTwoFormPolarBundle (s : SpinCStructure F E 4) (x : X) :
    s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ]
      s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.bilinearMap (quadraticTwoFormPolarL o hQ b ρ hρ)
    quadraticTwoFormPolarL_smul_smul x

/-- *The polarization in a frame*: $`q' [p, \psi] [p, \varphi] = [p, q'(\psi, \varphi)]`. -/
@[simp]
theorem quadraticTwoFormPolarBundle_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.quadraticTwoFormPolarBundle o hQ b ρ hρ x (AssociatedBundle.mk SpinC p ψ)
        (AssociatedBundle.mk SpinC p φ) =
      AssociatedBundle.mk SpinC p (quadraticTwoFormPolarL o hQ b ρ hρ ψ φ) :=
  AssociatedBundle.bilinearMap_mk (quadraticTwoFormPolarL o hQ b ρ hρ)
    quadraticTwoFormPolarL_smul_smul p ψ φ

/-- *The polarization of $`q_x` is symmetric*: $`q'_x(\psi, \varphi) = q'_x(\varphi, \psi)`. -/
theorem quadraticTwoFormPolarBundle_comm (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ =
      s.quadraticTwoFormPolarBundle o hQ b ρ hρ x φ ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 φ
  rw [quadraticTwoFormPolarBundle_mk, quadraticTwoFormPolarBundle_mk,
    quadraticTwoFormPolarL_apply_apply, quadraticTwoFormPolarL_apply_apply,
    SeibergWitten.quadraticTwoFormPolar_comm]

/-- *The polarization of $`q_x` on the diagonal*: $`q'_x(\psi, \psi) = 2 q_x(\psi)`, through the
identification of $`\textstyle\bigwedge^2 E(x)` with $`\Lambda^2_s x`. -/
@[simp]
theorem quadraticTwoFormPolarBundle_self (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ ψ =
      (2 : ℝ) • s.twoFormEquiv hQ b x (s.quadraticTwoForm o hQ b ρ hρ x ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  apply (s.twoFormEquiv hQ b x).symm.injective
  rw [map_smul, LinearEquiv.symm_apply_apply, quadraticTwoFormPolarBundle_mk, twoFormEquiv_symm_mk,
    toExteriorPower_quadraticTwoFormPolarL_self, quadraticTwoForm_mk, map_smul]

/-- *Real polarization of $`q_x`*:
$`q_x(\psi + \varphi) = q_x(\psi) + q_x(\varphi) + q'_x(\psi, \varphi)`, through the identification
of $`\textstyle\bigwedge^2 E(x)` with $`\Lambda^2_s x`. -/
theorem quadraticTwoForm_add (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (ψ + φ) =
      s.quadraticTwoForm o hQ b ρ hρ x ψ + s.quadraticTwoForm o hQ b ρ hρ x φ +
        (s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 φ
  rw [← AssociatedBundle.mk_add, quadraticTwoForm_mk, quadraticTwoForm_mk, quadraticTwoForm_mk,
    quadraticTwoFormPolarBundle_mk, twoFormEquiv_symm_mk,
    toExteriorPower_quadraticTwoFormPolarL_apply_apply, map_add,
    SeibergWitten.quadraticTwoForm_add, Submodule.coe_add, Submodule.coe_add, map_add, map_add]

/-- *The quadratic two-form as an associated map*: through the identification of
$`\textstyle\bigwedge^2 E(x)` with $`\Lambda^2_s x`, $`q_x` is the map of associated bundles induced
by the equivariant model map {name}`Orientation.HalfSpinModel.quadraticTwoFormHom`. -/
theorem twoFormEquiv_quadraticTwoForm (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.twoFormEquiv hQ b x (s.quadraticTwoForm o hQ b ρ hρ x ψ) =
      AssociatedBundle.map (quadraticTwoFormHom o hQ b ρ hρ) ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  apply (s.twoFormEquiv hQ b x).symm.injective
  rw [LinearEquiv.symm_apply_apply, AssociatedBundle.map_mk, twoFormEquiv_symm_mk,
    quadraticTwoForm_mk, toExteriorPower_quadraticTwoFormHom_apply]

section Smooth

variable {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

/-- *The polarization of the quadratic two-form is a smooth bundle map*: $`x \mapsto q'_x` is a
$`C^n` section of the bundle $`\operatorname{Hom} (W^+, \operatorname{Hom} (W^+, \Lambda^2_s))`, for
every {lean}`n`, in the charts of the associated bundles. -/
theorem contMDiff_quadraticTwoFormPolarBundle (s : SpinCStructure F E 4) :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] TwoFormModel hQ b)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] TwoFormModel hQ b) x
          (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x)) :=
  AssociatedBundle.contMDiff_bilinearMap _ _

end Smooth

end TauCeti.SpinCStructure

/-! ### Smooth sections -/

section Smooth

open TauCeti TauCeti.SpinCStructure Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {s : SpinCStructure F E 4} {f : M → X} {ψ φ : ∀ m, s.halfSpinorBundle o hQ b ρ hρ 1 (f m)}
  {t : Set M} {m₀ : M}

/-- *The polarization of the quadratic two-form preserves smooth sections*: for $`C^n` families
{lean}`ψ` and {lean}`φ` of positive half-spinors over a common base map, $`q'(\psi, \varphi)` is a
$`C^n` family of two-vectors. -/
theorem ContMDiff.quadraticTwoFormPolarBundle
    (hψ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))))
    (hφ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, φ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.quadraticTwoFormPolarBundle o hQ b ρ hρ (f m) (ψ m) (φ m)⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) :=
  hψ.associatedBundleBilinearMap _ _ hφ

/-- *The quadratic two-form preserves families $`C^n` within a set at a point*: if a family
{lean}`ψ` of positive half-spinors over a base map is $`C^n` within {lean}`t` at {lean}`m₀`, so is
the family $`q(\psi)` of two-vectors. -/
theorem ContMDiffWithinAt.quadraticTwoForm
    (hψ : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))) t m₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) t m₀ := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    hψ.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ)
      contDiff_quadraticTwoFormHom.contMDiff.contMDiffAt

/-- *The quadratic two-form preserves families $`C^n` at a point.* -/
theorem ContMDiffAt.quadraticTwoForm
    (hψ : ContMDiffAt IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))) m₀) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) m₀ := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    ContMDiffAt.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ)
      contDiff_quadraticTwoFormHom.contMDiff.contMDiffAt hψ

/-- *The quadratic two-form preserves families $`C^n` on a set.* -/
theorem ContMDiffOn.quadraticTwoForm
    (hψ : ContMDiffOn IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))) t) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) t := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    hψ.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ) contDiff_quadraticTwoFormHom.contMDiff

/-- *The quadratic two-form preserves smooth sections*: for a $`C^n` family {lean}`ψ` of positive
half-spinors over a base map, $`q(\psi)` is a $`C^n` family of two-vectors. In particular $`q` sends
$`C^n` sections of $`W^+` to $`C^n` sections of $`\Lambda^2_s`. -/
theorem ContMDiff.quadraticTwoForm
    (hψ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    ContMDiff.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ)
      contDiff_quadraticTwoFormHom.contMDiff hψ

end Smooth
