/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.QuadraticTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Bilinear
public import TauCeti.Topology.VectorBundle.SpinStructure.TwoForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clifford map of a $`\operatorname{Spin}^c` structure as a smooth bundle map

Let $`s` be a $`\operatorname{Spin}^c` structure of rank four on a real vector bundle $`E \to X`
with fibre inner products, with positive half-spinor bundle $`W^+`
({name}`TauCeti.SpinCStructure.halfSpinorBundle` with label $`\varepsilon = 1`) and bundle
of two-vectors $`\Lambda^2_s = P \times_{\operatorname{Spin}^c(4)} \textstyle\bigwedge^2 V`
({name}`TauCeti.SpinCStructure.twoFormBundle`), whose fibres are identified with
$`\textstyle\bigwedge^2 E(x)` ({name}`TauCeti.SpinCStructure.twoFormEquiv`). On every fibre the
Clifford map $`C_x : \textstyle\bigwedge^2 E(x) \to \operatorname{End}_{\mathbb{C}}(W^+_x)`,
$`\alpha \mapsto C(i\alpha) = i\, c_2(\alpha)` ({name}`TauCeti.SpinCStructure.cliffordRestriction`),
is the model Clifford map read in a frame. This file assembles these fibre maps into one bundle map
and proves that it is smooth.

*The model.* On the model, $`(\alpha, \psi) \mapsto C(i\alpha)\, \psi` is a real-bilinear map
$`\textstyle\bigwedge^2 V \times S^+ \to S^+`
({forward}`Orientation.HalfSpinModel.cliffordRestrictionL`), and it is
$`\operatorname{Spin}^c(4)`-equivariant, $`C(i\, \pi(g)\, \alpha)(g \psi) = g\,(C(i\alpha)\, \psi)`
({forward}`Orientation.HalfSpinModel.cliffordRestrictionL_smul_smul`), because $`g = [s, z]` acts on
the whole Clifford module by the unitary $`z \rho(s)`, which intertwines Clifford multiplication
with the rotation of $`s`
({name}`Orientation.HalfSpinModel.cliffordRestriction_map_toPositiveHalfSpinors_smul`).

*The bundle map.* An equivariant bilinear map of model fibres descends to the associated bundles
({name}`TauCeti.AssociatedBundle.bilinearMap`). The descended map
$`C : \Lambda^2_s \to \operatorname{Hom}_{\mathbb{R}} (W^+, W^+)`
({forward}`TauCeti.SpinCStructure.cliffordRestrictionTwoFormBundle`) is the model map in every
frame, $`C[p, \alpha][p, \psi] = [p, C(i\alpha)\, \psi]`, and on each fibre it is the Clifford map
$`C_x` through the identification of $`\textstyle\bigwedge^2 E(x)` with $`\Lambda^2_s x`
({forward}`TauCeti.SpinCStructure.cliffordRestrictionTwoFormBundle_twoFormEquiv`).

*Smoothness.* In every associated chart the descended map is the constant model map, so it is a
$`C^n` section of the bundle $`\operatorname{Hom} (\Lambda^2_s, \operatorname{Hom} (W^+, W^+))` for
every $`n` ({forward}`TauCeti.SpinCStructure.contMDiff_cliffordRestrictionTwoFormBundle`), and it
sends $`C^n` sections $`\alpha` of $`\Lambda^2_s` and $`\psi` of $`W^+` to the $`C^n` section
$`C(i\alpha)\, \psi` of $`W^+` ({forward}`ContMDiff.cliffordRestrictionTwoFormBundle`). Smoothness
is measured in the charts of the associated bundles, which are those of the principal bundle $`P`;
no smoothness of $`P` itself is used, and when $`P` is a smooth principal bundle these charts form
the smooth vector bundle structures of $`\Lambda^2_s` and $`W^+`.

## Main definitions

* {forward}`Orientation.HalfSpinModel.cliffordRestrictionL`: the model Clifford map as a continuous
  real bilinear map $`\textstyle\bigwedge^2 V \times S^+ \to S^+`.
* {forward}`TauCeti.SpinCStructure.cliffordRestrictionTwoFormBundle`: the Clifford map
  $`\Lambda^2_s x \to \operatorname{Hom}_{\mathbb{R}} (W^+_x, W^+_x)` on the fibres of the bundle of
  two-vectors.

## Main results

* {forward}`Orientation.HalfSpinModel.cliffordRestrictionL_smul_smul`: the model map is equivariant.
* {forward}`TauCeti.SpinCStructure.cliffordRestrictionTwoFormBundle_twoFormEquiv`: the bundle map is
  the Clifford map $`C_x` on each fibre.
* {forward}`TauCeti.SpinCStructure.contMDiff_cliffordRestrictionTwoFormBundle`: the bundle map is a
  $`C^n` section of the iterated Hom bundle.
* {forward}`ContMDiff.cliffordRestrictionTwoFormBundle`: the bundle map preserves $`C^n` sections.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §10.7.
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
local instance finiteDimensional_smoothCliffordSpace : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The model Clifford map -/

namespace Orientation.HalfSpinModel

open TauCeti.SeibergWitten TauCeti.SpinCStructure.TwoFormModel

variable (o hQ b ρ hρ) in
/-- *The model Clifford map* $`(\alpha, \psi) \mapsto C(i\alpha)\, \psi = i\, c_2(\alpha)\, \psi` on
the model two-vectors and the model positive half-spinors, as a continuous real-bilinear map: the
Clifford map {name}`TauCeti.SeibergWitten.cliffordRestriction` read through
{name}`toPositiveHalfSpinors`. -/
def cliffordRestrictionL :
    TauCeti.SpinCStructure.TwoFormModel hQ b →L[ℝ]
      o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1 :=
  let e := (toPositiveHalfSpinors o hQ b ρ hρ).symm.toContinuousLinearEquiv
  LinearMap.toContinuousLinearMap
    (ContinuousLinearMap.restrictScalarsₗ ℂ _ _ ℝ ℝ ∘ₗ
      e.conjContinuousAlgEquiv.toAlgEquiv.toLinearMap.restrictScalars ℝ ∘ₗ
        cliffordRestriction o ρ ∘ₗ
          (toExteriorPower (hQ := hQ) (b := b)).toLinearEquiv.toLinearMap)

/-- The model Clifford map is $`C(i\alpha)\, \psi`, read through {name}`toPositiveHalfSpinors`. -/
theorem cliffordRestrictionL_apply_apply (α : TauCeti.SpinCStructure.TwoFormModel hQ b)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    cliffordRestrictionL o hQ b ρ hρ α ψ = (toPositiveHalfSpinors o hQ b ρ hρ).symm
      (cliffordRestriction o ρ (toExteriorPower α) (toPositiveHalfSpinors o hQ b ρ hρ ψ)) :=
  (rfl)

/-- The model Clifford map is $`C(i\alpha)\, \psi`, read through {name}`toPositiveHalfSpinors`. -/
@[simp]
theorem toPositiveHalfSpinors_cliffordRestrictionL_apply_apply
    (α : TauCeti.SpinCStructure.TwoFormModel hQ b) (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    toPositiveHalfSpinors o hQ b ρ hρ (cliffordRestrictionL o hQ b ρ hρ α ψ) =
      cliffordRestriction o ρ (toExteriorPower α) (toPositiveHalfSpinors o hQ b ρ hρ ψ) := by
  rw [cliffordRestrictionL_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- *$`\operatorname{Spin}^c` equivariance of the model Clifford map*:
$`C(i\, \pi(g)\, \alpha)(g \psi) = g\,(C(i\alpha)\, \psi)` for $`g \in \operatorname{Spin}^c(4)`
with rotation $`\pi(g)`. -/
theorem cliffordRestrictionL_smul_smul (g : SpinC) (α : TauCeti.SpinCStructure.TwoFormModel hQ b)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    cliffordRestrictionL o hQ b ρ hρ (g • α) (g • ψ) =
      g • cliffordRestrictionL o hQ b ρ hρ α ψ := by
  apply (toPositiveHalfSpinors o hQ b ρ hρ).injective
  rw [toPositiveHalfSpinors_cliffordRestrictionL_apply_apply, toExteriorPower_smul,
    cliffordRestriction_map_toPositiveHalfSpinors_smul,
    ← toPositiveHalfSpinors_cliffordRestrictionL_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

end Orientation.HalfSpinModel

/-! ### The Clifford map on the bundle of two-vectors -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b ρ hρ) in
/-- *The Clifford map on the bundle of two-vectors*
$`\Lambda^2_s x \to \operatorname{Hom}_{\mathbb{R}} (W^+_x, W^+_x)` of a $`\operatorname{Spin}^c`
structure of rank four: the model Clifford map $`(\alpha, \psi) \mapsto C(i\alpha)\, \psi` descended
to the associated bundles, so that $`C[p, \alpha][p, \psi] = [p, C(i\alpha)\, \psi]` in every frame
$`p` ({forward}`TauCeti.SpinCStructure.cliffordRestrictionTwoFormBundle_mk`). Through
{name}`twoFormEquiv` it is the Clifford map $`C_x` of the fibre
({forward}`TauCeti.SpinCStructure.cliffordRestrictionTwoFormBundle_twoFormEquiv`). -/
def cliffordRestrictionTwoFormBundle (s : SpinCStructure F E 4) (x : X) :
    s.twoFormBundle hQ b x →L[ℝ]
      s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.halfSpinorBundle o hQ b ρ hρ 1 x :=
  AssociatedBundle.bilinearMap (cliffordRestrictionL o hQ b ρ hρ)
    cliffordRestrictionL_smul_smul x

/-- *The Clifford map in a frame*: $`C[p, \alpha][p, \psi] = [p, C(i\alpha)\, \psi]`. -/
@[simp]
theorem cliffordRestrictionTwoFormBundle_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : TwoFormModel hQ b) (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.cliffordRestrictionTwoFormBundle o hQ b ρ hρ x (AssociatedBundle.mk SpinC p α)
        (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p (cliffordRestrictionL o hQ b ρ hρ α ψ) :=
  AssociatedBundle.bilinearMap_mk (cliffordRestrictionL o hQ b ρ hρ)
    cliffordRestrictionL_smul_smul p α ψ

/-- *The bundle map is the Clifford map of the fibre*: for a two-vector {lean}`α` of {lean}`E x`,
the bundle map at the class of {lean}`α` in $`\Lambda^2_s x` is $`C_x(\alpha) = C(i\alpha)`. -/
@[simp]
theorem cliffordRestrictionTwoFormBundle_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestrictionTwoFormBundle o hQ b ρ hρ x (s.twoFormEquiv hQ b x α) ψ =
      s.cliffordRestriction o hQ b ρ hρ x α ψ := by
  let p : s.P x := Classical.arbitrary _
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 ψ
  rw [twoFormEquiv_apply s p, cliffordRestrictionTwoFormBundle_mk, cliffordRestriction_mk]
  congr 1
  rw [cliffordRestrictionL_apply_apply, LinearIsometryEquiv.apply_symm_apply]

section Smooth

variable {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

/-- *The Clifford map is a smooth bundle map*: $`x \mapsto C_x` is a $`C^n` section of the bundle
$`\operatorname{Hom} (\Lambda^2_s, \operatorname{Hom} (W^+, W^+))`, for every {lean}`n`, in the
charts of the associated bundles. -/
theorem contMDiff_cliffordRestrictionTwoFormBundle (s : SpinCStructure F E 4) :
    ContMDiff IB (IB.prod 𝓘(ℝ, TwoFormModel hQ b →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1) x
          (s.cliffordRestrictionTwoFormBundle o hQ b ρ hρ x)) :=
  AssociatedBundle.contMDiff_bilinearMap _ _

end Smooth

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
  {ψ : ∀ m, s.halfSpinorBundle o hQ b ρ hρ 1 (f m)}

/-- *The Clifford map preserves smooth sections*: for $`C^n` families {lean}`α` of two-vectors and
{lean}`ψ` of positive half-spinors over a common base map, $`C(i\alpha)\, \psi` is a $`C^n` family
of positive half-spinors. -/
theorem ContMDiff.cliffordRestrictionTwoFormBundle
    (hα : ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, α m⟩ : TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))))
    (hψ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, s.cliffordRestrictionTwoFormBundle o hQ b ρ hρ (f m) (α m) (ψ m)⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))) :=
  hα.associatedBundleBilinearMap _ _ hψ

end Smooth
