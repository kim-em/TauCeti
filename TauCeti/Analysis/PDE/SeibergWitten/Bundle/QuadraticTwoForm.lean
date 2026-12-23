/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Naturality
public import TauCeti.Topology.VectorBundle.SpinStructure.TwoForm
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Clifford map and the quadratic two-form on the half-spinors of a $`\mathrm{Spin}^c` structure

Let $`s` be a $`\mathrm{Spin}^c` structure on a real vector bundle $`E \to X` of rank four with
fibre inner products, and let $`W^+ = \operatorname{halfSpinorBundle}(s, o, hQ, b, \rho, h\rho, 1)`
be its positive half-spinor bundle ({name}`TauCeti.SpinCStructure.halfSpinorBundle`). Pointwise on a
model Hermitian Clifford module, the curvature equation $`F_A^+ = q(\psi) + \eta` of the
Seiberg–Witten equations uses two maps:

* the Clifford map $`C : \alpha \mapsto C(i\alpha) = i c_2(\alpha)` from two-forms to endomorphisms
  of the positive half-spinors ({name}`TauCeti.SeibergWitten.cliffordRestriction`);
* the quadratic two-form $`q(\psi) = C^{-1} Q_0(\psi)`, a self-dual two-form with
  $`C(q(\psi)) = Q_0(\psi)`, where $`Q_0(\psi) = \psi\psi^* - (\|\psi\|^2 / 2) \operatorname{Id}`
  ({name}`TauCeti.SeibergWitten.quadraticTwoForm`).

This file assembles them into fibrewise maps of the bundles of a $`\mathrm{Spin}^c` structure:

* {forward}`TauCeti.SpinCStructure.cliffordRestriction`: the real-linear map
  $`C_x : \bigwedge^2 E(x) \to \operatorname{End}_{\mathbb{C}}(W^+_x)`;
* {forward}`TauCeti.SpinCStructure.quadraticTwoForm`: the real-quadratic map
  $`q_x : W^+_x \to \bigwedge^2 E(x)`.

A point $`p` of the principal bundle over $`x` is a unitary frame $`[p, -] : S^+ \simeq W^+_x` and
gives the linear isometry $`\kappa_p : E x \simeq V` ({name}`TauCeti.SpinCStructure.vectorFrame`).
In this frame $`C_x` is $`C` transported by $`\bigwedge^2 \kappa_p` and $`[p, -]`
({forward}`TauCeti.SpinCStructure.cliffordRestriction_mk`), and $`q_x` is $`q` transported by
$`[p, -]^{-1}` and $`\bigwedge^2 \kappa_p^{-1}`
({forward}`TauCeti.SpinCStructure.quadraticTwoForm_mk`). Neither depends on $`p`. Changing $`p` to
$`p \cdot g` changes the spinor frame by the half-spin representation of $`g` and the vector frame
by its rotation, and $`C` and $`q` are equivariant for this pair
({forward}`Orientation.HalfSpinModel.cliffordRestriction_map_toPositiveHalfSpinors_smul`,
{forward}`Orientation.HalfSpinModel.quadraticTwoForm_toPositiveHalfSpinors_smul`), because $`[s, z]`
acts on the whole Clifford module by the unitary $`z \rho(s)`, which intertwines Clifford
multiplication with the rotation of $`s` ({name}`TauCeti.SeibergWitten.cliffordRestriction_map`,
{name}`TauCeti.SeibergWitten.quadraticTwoForm_positiveHalfSpinorsEquiv`). So is the real
polarization $`q'` of $`q`
({forward}`Orientation.HalfSpinModel.quadraticTwoFormPolar_toPositiveHalfSpinors_smul`).

The pointwise algebra of $`C` and $`q` then holds on every fibre: $`C_x(q_x(\psi)) = Q_0(\psi)`, so
$`C_x(q_x(\psi)) \psi = (\|\psi\|^2 / 2) \psi`; $`q_x(c \psi) = |c|^2 q_x(\psi)`, so $`q_x` is
invariant under unit phases, which is the invariance $`q(u \psi) = q(\psi)` under gauge
transformations $`u : X \to U(1)`; $`\|q_x(\psi)\|^2 = \|\psi\|^4 / 8`; each $`C_x(\alpha)` is
self-adjoint and trace free; and on the wedge of orthogonal vectors $`C_x(a \land b) = i c(a) c(b)`
is a product of Clifford multiplications ({name}`TauCeti.SpinCStructure.cliffordMul`).

Both maps are natural for equivalences $`\varphi : s \simeq t` of $`\mathrm{Spin}^c` structures on
$`E`, which keep the frames of $`E`: the isomorphism $`[p, \psi] \mapsto [\varphi p, \psi]` of
positive half-spinor bundles satisfies $`C_x(\alpha) (\varphi \psi) = \varphi (C_x(\alpha) \psi)`
and $`q_x(\varphi \psi) = q_x(\psi)`
({forward}`TauCeti.OrthonormalFrameLift.Equiv.cliffordRestriction_associatedContinuousLinearEquiv`,
{forward}`TauCeti.OrthonormalFrameLift.Equiv.quadraticTwoForm_associatedContinuousLinearEquiv`). So
the quadratic term $`q(\psi)` of the curvature equation $`F_A^+ = q(\psi) + \eta` is the same
two-form in two equivalent $`\mathrm{Spin}^c` structures.

The self-dual subbundle of $`\bigwedge^2 E` for the orientation chosen by $`s` is not constructed
here. The smoothness of $`C_x` and $`q_x` along smooth sections is in
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap` and
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothQuadraticTwoForm`.

## Main definitions

* {forward}`Orientation.HalfSpinModel.toPositiveHalfSpinors`: the model half-spinors $`S^+` as the
  positive half-spinors of the model Clifford module.
* {forward}`TauCeti.SpinCStructure.cliffordRestriction`: the Clifford map $`C_x` on the fibre over
  $`x`.
* {forward}`TauCeti.SpinCStructure.quadraticTwoForm`: the quadratic two-form $`q_x` on the fibre
  over $`x`.

## Main results

* {forward}`TauCeti.SpinCStructure.cliffordRestriction_mk`,
  {forward}`TauCeti.SpinCStructure.quadraticTwoForm_mk`: $`C_x` and $`q_x` in every frame.
* {forward}`TauCeti.SpinCStructure.cliffordRestriction_eq_conj`: $`C_x(\alpha)` is the model
  $`C(i \bigwedge^2 \kappa_p \alpha)` conjugated by the unitary frame $`[p, -]`.
* {forward}`TauCeti.SpinCStructure.cliffordRestriction_quadraticTwoForm`:
  $`C_x(q_x(\psi)) = Q_0(\psi)`.
* {forward}`TauCeti.SpinCStructure.quadraticTwoForm_smul_of_norm_eq_one`: $`q_x(u \psi) = q_x(\psi)`
  for $`|u| = 1`.
* {forward}`TauCeti.SpinCStructure.norm_quadraticTwoForm_sq`: $`\|q_x(\psi)\|^2 = \|\psi\|^4 / 8`.
* {forward}`TauCeti.SpinCStructure.cliffordRestriction_ιMulti_apply_of_inner_eq_zero`:
  $`C_x(a \land b) \psi = i c(a) c(b) \psi` for $`\langle a, b \rangle = 0`.
* {forward}`TauCeti.OrthonormalFrameLift.Equiv.cliffordRestriction_associatedContinuousLinearEquiv`,
  {forward}`TauCeti.OrthonormalFrameLift.Equiv.quadraticTwoForm_associatedContinuousLinearEquiv`:
  equivalences of $`\mathrm{Spin}^c` structures intertwine $`C_x` and preserve $`q_x`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§4.1.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-! ### Equivariance on the model half-spinors -/

namespace Orientation.HalfSpinModel

open TauCeti.SpinCStructure (vectorRepresentation vectorRepresentation_apply
  vectorRepresentationIsometryEquiv coe_vectorRepresentationIsometryEquiv
  vectorRepresentationIsometryEquiv_toLinearMap orientation_map_vectorRepresentationIsometryEquiv)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

variable (o hQ b ρ hρ) in
/-- The model positive half-spinors $`S^+` as the positive half-spinors of the model Clifford
module, the domain of the Clifford map {name}`TauCeti.SeibergWitten.cliffordRestriction`. -/
def toPositiveHalfSpinors : o.HalfSpinModel hQ b ρ hρ 1 ≃ₗᵢ[ℂ] positiveHalfSpinors o ρ :=
  toEigenspace.trans (LinearIsometryEquiv.ofEq _ _ (positiveHalfSpinors_eq_eigenspace o ρ).symm)

/-- {name}`toPositiveHalfSpinors` does not change the underlying vector of {lean}`W`. -/
@[simp]
theorem coe_toPositiveHalfSpinors (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    (toPositiveHalfSpinors o hQ b ρ hρ ψ : W) = toEigenspace ψ :=
  (rfl)

/-- $`g \in \mathrm{Spin}^c(4)` acts on the whole Clifford module by a unitary $`U` which
intertwines Clifford multiplication with its rotation $`f`, an orientation-preserving isometry of
{lean}`V`, and restricts to its action on $`S^+`. For $`g = [s, z]`, $`U = z \rho(s)`. -/
private theorem exists_intertwiner (g : SpinC) :
    ∃ (f : V ≃ₗᵢ[ℝ] V) (U : W ≃ₗᵢ[ℂ] W) (ho : o.map (Fin 4) f.toLinearEquiv = o)
      (hU : ∀ v, U.toLinearEquiv.toLinearMap ∘ₗ ρ (ι Q v) =
        ρ (ι Q (f v)) ∘ₗ U.toLinearEquiv.toLinearMap),
      f.toLinearMap = vectorRepresentation hQ b g ∧
      ∀ ψ : o.HalfSpinModel hQ b ρ hρ 1, toPositiveHalfSpinors o hQ b ρ hρ (g • ψ) =
        positiveHalfSpinorsEquiv o ρ o ρ U.toLinearEquiv (comp_chirality_eq_chirality_comp ho hU)
          (toPositiveHalfSpinors o hQ b ρ hρ ψ) := by
  obtain ⟨⟨s, z⟩, hx⟩ := spinCGroup.mk_surjective Q (b.ne_zero_of_neg_norm_sq hQ)
    (b.realSpinCGroupHom hQ hpos (b.ne_zero_of_neg_norm_sq hQ) g)
  let f := vectorRepresentationIsometryEquiv hQ b g
  -- The rotation of `g` is the vector action of `s`.
  have hA (v : V) : f v = spinVectorAction Q s v := by
    simp only [f, coe_vectorRepresentationIsometryEquiv, vectorRepresentation_apply,
      LinearEquiv.coe_toLinearMap, ← hx, spinCGroup.toSpecialOrthogonal_mk,
      coe_spinToSpecialOrthogonal_apply]
  -- `ρ(s)` is unitary, since `s* s = 1`.
  have hs (w : W) : ‖ρ s w‖ = ‖w‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
      inner_map_apply_map_apply_of_mem_spinGroup hρ s.property]
  let li : W →ₗᵢ[ℂ] W :=
    { toLinearMap := (z : ℂ) • ρ s
      norm_map' w := by rw [LinearMap.smul_apply, norm_smul, Circle.norm_coe, one_mul, hs] }
  let U : W ≃ₗᵢ[ℂ] W := li.toLinearIsometryEquiv rfl
  have ho : o.map (Fin 4) f.toLinearEquiv = o :=
    orientation_map_vectorRepresentationIsometryEquiv hQ b o g
  have hU (v : V) : U.toLinearEquiv.toLinearMap ∘ₗ ρ (ι Q v) =
      ρ (ι Q (f v)) ∘ₗ U.toLinearEquiv.toLinearMap := by
    -- `ι (s v) s = s ι v` in the Clifford algebra.
    ext w
    have h := LinearMap.congr_fun (congrArg ρ (ι_spinVectorAction_apply_mul Q s v)) w
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h
    simp [U, li, hA, h, -ι_spinVectorAction_apply]
  refine ⟨f, U, ho, hU, vectorRepresentationIsometryEquiv_toLinearMap hQ b g,
    fun ψ ↦ Subtype.ext ?_⟩
  rw [coe_toPositiveHalfSpinors, toEigenspace_smul, realSpinCHalfSpinSmoothHom_apply o hQ b ρ 1
    (b.ne_zero_of_neg_norm_sq hQ), ← hx]
  simp [U, li]

/-- *Clifford equivariance of the Clifford map on the model half-spinors*:
$`g \in \mathrm{Spin}^c(4)` intertwines $`C(i\alpha)` with $`C(i \bigwedge^2 \pi(g) \alpha)`, where
$`\pi(g)` is its rotation of {lean}`V`:
$`C(i \bigwedge^2 \pi(g) \alpha) (g \cdot \psi) = g \cdot (C(i\alpha) \psi)`. -/
theorem cliffordRestriction_map_toPositiveHalfSpinors_smul (g : SpinC) (α : ⋀[ℝ]^2 V)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    SeibergWitten.cliffordRestriction o ρ (exteriorPower.map 2 (vectorRepresentation hQ b g) α)
        (toPositiveHalfSpinors o hQ b ρ hρ (g • ψ)) =
      toPositiveHalfSpinors o hQ b ρ hρ (g • (toPositiveHalfSpinors o hQ b ρ hρ).symm
        (SeibergWitten.cliffordRestriction o ρ α (toPositiveHalfSpinors o hQ b ρ hρ ψ))) := by
  obtain ⟨f, U, ho, hU, hf, he⟩ := exists_intertwiner (o := o) (hρ := hρ) g
  have h := SeibergWitten.cliffordRestriction_map ho hU α
  rw [hf] at h
  rw [h, he, he]
  simp

/-- *$`\mathrm{Spin}^c` equivariance of the quadratic two-form on the model half-spinors*:
$`q(g \cdot \psi) = \bigwedge^2 \pi(g) q(\psi)`, where $`\pi(g)` is the rotation of {lean}`V` by
$`g \in \mathrm{Spin}^c(4)`. -/
theorem quadraticTwoForm_toPositiveHalfSpinors_smul (g : SpinC)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    (SeibergWitten.quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ (g • ψ)) :
        ⋀[ℝ]^2 V) =
      exteriorPower.map 2 (vectorRepresentation hQ b g)
        (SeibergWitten.quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)) := by
  obtain ⟨f, U, ho, hU, hf, he⟩ := exists_intertwiner (o := o) (hρ := hρ) g
  have h := SeibergWitten.quadraticTwoForm_positiveHalfSpinorsEquiv ho hU hkl hkl
    (toPositiveHalfSpinors o hQ b ρ hρ ψ)
  rw [hf] at h
  rw [he, h]

/-- *$`\mathrm{Spin}^c` equivariance of the polarization of the quadratic two-form on the model
half-spinors*: $`q'(g \cdot \psi, g \cdot \varphi) = \bigwedge^2 \pi(g) q'(\psi, \varphi)`, where
$`\pi(g)` is the rotation of {lean}`V` by $`g \in \mathrm{Spin}^c(4)`. -/
theorem quadraticTwoFormPolar_toPositiveHalfSpinors_smul (g : SpinC)
    (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    (SeibergWitten.quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ (g • ψ))
        (toPositiveHalfSpinors o hQ b ρ hρ (g • φ)) : ⋀[ℝ]^2 V) =
      exteriorPower.map 2 (vectorRepresentation hQ b g)
        (SeibergWitten.quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)
          (toPositiveHalfSpinors o hQ b ρ hρ φ)) := by
  obtain ⟨f, U, ho, hU, hf, he⟩ := exists_intertwiner (o := o) (hρ := hρ) g
  have h := SeibergWitten.quadraticTwoFormPolar_positiveHalfSpinorsEquiv ho hU hkl hkl
    (toPositiveHalfSpinors o hQ b ρ hρ ψ) (toPositiveHalfSpinors o hQ b ρ hρ φ)
  rw [hf] at h
  rw [he, he, h]

end Orientation.HalfSpinModel

/-! ### The Clifford map and the quadratic two-form on the fibres -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

variable (o hQ b ρ hρ) in
/-- *The Clifford map* $`C_x : \bigwedge^2 E(x) \to \operatorname{End}_{\mathbb{C}}(W^+_x)` on the
positive half-spinors of a $`\mathrm{Spin}^c` structure of rank four: in a frame $`p` it is the
Clifford map $`\alpha \mapsto C(i\alpha) = i c_2(\alpha)` of the model
({name}`TauCeti.SeibergWitten.cliffordRestriction`) applied to $`\bigwedge^2 \kappa_p \alpha`
({forward}`TauCeti.SpinCStructure.cliffordRestriction_mk`), which does not depend on $`p`. It is
defined in a chosen frame. -/
def cliffordRestriction (s : SpinCStructure F E 4) (x : X) :
    ⋀[ℝ]^2 (E x) →ₗ[ℝ]
      (s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℂ] s.halfSpinorBundle o hQ b ρ hρ 1 x) :=
  let p : s.P x := Classical.arbitrary _
  let e := ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
    (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).toContinuousLinearEquiv
  (e.conjContinuousAlgEquiv.toAlgEquiv.toLinearMap.restrictScalars ℝ) ∘ₗ
    SeibergWitten.cliffordRestriction o ρ ∘ₗ exteriorPower.map 2 (s.vectorFrame b p).toLinearMap

/-- *The Clifford map in a frame*:
$`C_x(\alpha) [p, \psi] = [p, C(i \bigwedge^2 \kappa_p \alpha) \psi]` for every point {lean}`p` of
the principal bundle over {lean}`x`. -/
@[simp]
theorem cliffordRestriction_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x) (α : ⋀[ℝ]^2 (E x))
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.cliffordRestriction o hQ b ρ hρ x α (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p ((toPositiveHalfSpinors o hQ b ρ hρ).symm
        (SeibergWitten.cliffordRestriction o ρ
          (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap α)
          (toPositiveHalfSpinors o hQ b ρ hρ ψ))) := by
  simp only [cliffordRestriction, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    AlgEquiv.toLinearMap_apply, ContinuousAlgEquiv.coe_toAlgEquiv,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, LinearIsometryEquiv.coe_symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm, Function.comp_apply,
    AssociatedBundle.mkLinearIsometryEquiv_apply]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  rw [AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk]
  obtain ⟨g, hg⟩ : ∃ g, PrincipalBundle.division SpinC p₀ p = g := ⟨_, rfl⟩
  obtain rfl : op g • p₀ = p := hg ▸ PrincipalBundle.smul_division p₀ p
  rw [hg, map_vectorFrame_eq_comp hQ s p₀ g, LinearMap.comp_apply,
    cliffordRestriction_map_toPositiveHalfSpinors_smul, LinearIsometryEquiv.symm_apply_apply,
    AssociatedBundle.mk_smul]

/-- *The Clifford map as a conjugate*: for every point {lean}`p` of the principal bundle over
{lean}`x`, $`C_x(\alpha)` is the model $`C(i \bigwedge^2 \kappa_p \alpha)` conjugated by the unitary
frame $`[p, -] : S^+ \simeq W^+_x`. -/
theorem cliffordRestriction_eq_conj (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : ⋀[ℝ]^2 (E x)) :
    s.cliffordRestriction o hQ b ρ hρ x α =
      ContinuousLinearEquiv.conjContinuousAlgEquiv
        ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
          (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).toContinuousLinearEquiv
        (SeibergWitten.cliffordRestriction o ρ
          (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap α)) := by
  ext ψ
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 ψ
  simp [cliffordRestriction_mk]

variable (o hQ b ρ hρ) in
/-- *The quadratic two-form* $`q_x : W^+_x \to \bigwedge^2 E(x)` on the positive half-spinors of a
$`\mathrm{Spin}^c` structure of rank four: in a frame $`p` it is $`\bigwedge^2 \kappa_p^{-1}`
applied to the quadratic two-form $`q(\psi) = C^{-1} Q_0(\psi)` of the model
({name}`TauCeti.SeibergWitten.quadraticTwoForm`)
({forward}`TauCeti.SpinCStructure.quadraticTwoForm_mk`), which does not depend on $`p`. It is
real-quadratic, not linear. It is defined in a chosen frame. -/
def quadraticTwoForm (s : SpinCStructure F E 4) (x : X)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) : ⋀[ℝ]^2 (E x) :=
  let p : s.P x := Classical.arbitrary _
  exteriorPower.map 2 (s.vectorFrame b p).symm.toLinearMap
    (SeibergWitten.quadraticTwoForm o ρ hkl
      (toPositiveHalfSpinors o hQ b ρ hρ
        ((AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).symm ψ)))

/-- *The quadratic two-form in a frame*: $`q_x [p, \psi] = \bigwedge^2 \kappa_p^{-1} q(\psi)` for
every point {lean}`p` of the principal bundle over {lean}`x`. -/
@[simp]
theorem quadraticTwoForm_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.quadraticTwoForm o hQ b ρ hρ x (AssociatedBundle.mk SpinC p ψ) =
      exteriorPower.map 2 (s.vectorFrame b p).symm.toLinearMap
        (SeibergWitten.quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)) := by
  simp only [quadraticTwoForm]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  rw [AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk]
  obtain ⟨g, hg⟩ : ∃ g, PrincipalBundle.division SpinC p₀ p = g := ⟨_, rfl⟩
  obtain rfl : op g • p₀ = p := hg ▸ PrincipalBundle.smul_division p₀ p
  rw [hg, quadraticTwoForm_toPositiveHalfSpinors_smul, ← LinearMap.comp_apply,
    ← exteriorPower.map_comp]
  congr 2
  ext v
  -- `κ_{p₀}⁻¹ ∘ π(g) = κ_{p₀ • g}⁻¹`, since `κ_{p₀} = π(g) ∘ κ_{p₀ • g}`.
  simp only [LinearMap.comp_apply, vectorRepresentation_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]
  rw [LinearIsometryEquiv.symm_apply_eq, vectorFrame_eq_toSpecialOrthogonal_vectorFrame_smul s p₀ g,
    LinearIsometryEquiv.apply_symm_apply]

/-! ### The pointwise algebra on the fibres -/

/-- *$`q_x` is homogeneous of degree two for the real structure*: $`q_x(c \psi) = |c|^2 q_x(\psi)`.
-/
theorem quadraticTwoForm_smul (s : SpinCStructure F E 4) {x : X} (c : ℂ)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (c • ψ) = ‖c‖ ^ 2 • s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [← AssociatedBundle.mk_smul_scalar, quadraticTwoForm_mk, quadraticTwoForm_mk,
    LinearIsometryEquiv.map_smul, SeibergWitten.quadraticTwoForm_smul, Submodule.coe_smul,
    map_smul]

/-- *$`q_x` is invariant under unit phases*: $`q_x(u \psi) = q_x(\psi)` when $`|u| = 1`. Applied
fibrewise, this is the invariance $`q(u \psi) = q(\psi)` under every gauge transformation
$`u : X \to U(1)`. -/
theorem quadraticTwoForm_smul_of_norm_eq_one (s : SpinCStructure F E 4) {x : X} {u : ℂ}
    (hu : ‖u‖ = 1) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (u • ψ) = s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  rw [quadraticTwoForm_smul, hu, one_pow, one_smul]

/-- $`q_x(0) = 0`. -/
@[simp]
theorem quadraticTwoForm_zero (s : SpinCStructure F E 4) {x : X} :
    s.quadraticTwoForm o hQ b ρ hρ x 0 = 0 := by
  simpa using s.quadraticTwoForm_smul (o := o) (hQ := hQ) (b := b) (hρ := hρ) (x := x) 0 0

/-- $`q_x(-\psi) = q_x(\psi)`. -/
@[simp]
theorem quadraticTwoForm_neg (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (-ψ) = s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  simpa using s.quadraticTwoForm_smul_of_norm_eq_one (u := -1) (by simp) ψ

/-- *$`C_x(q_x(\psi)) = Q_0(\psi)`*: in complex rank two, $`q_x(\psi)` is the two-form that the
Clifford map sends to the trace-free part
$`Q_0(\psi) = \psi\psi^* - (\|\psi\|^2 / 2) \operatorname{Id}` of $`\psi\psi^*`
({name}`TauCeti.SeibergWitten.quadraticEnd`). -/
theorem cliffordRestriction_quadraticTwoForm (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (s : SpinCStructure F E 4) {x : X} (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x (s.quadraticTwoForm o hQ b ρ hρ x ψ) =
      SeibergWitten.quadraticEnd ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  -- In the frame `p`, both sides are the model identity `C(q(ψ)) = Q₀(ψ)`, transported by the
  -- unitary frame `[p, -]`.
  rw [quadraticTwoForm_mk, cliffordRestriction_eq_conj s p,
    LinearIsometryEquiv.toLinearEquiv_symm, exteriorPower.map_map_symm,
    SeibergWitten.cliffordRestriction_quadraticTwoForm o hQ hkl hρ h₂,
    ← SeibergWitten.quadraticEnd_linearIsometryEquiv_apply]
  simp

/-- *$`C_x(q_x(\psi)) \psi = (\|\psi\|^2 / 2) \psi`* in complex rank two: {lean}`ψ` is an
eigenvector of the endomorphism $`C_x(q_x(\psi))`. This is the identity that turns the curvature
term of the Weitzenböck formula into $`\|\psi\|^4 / 4`. -/
theorem cliffordRestriction_quadraticTwoForm_apply_self
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x (s.quadraticTwoForm o hQ b ρ hρ x ψ) ψ =
      ((‖ψ‖ : ℂ) ^ 2 / 2) • ψ := by
  rw [cliffordRestriction_quadraticTwoForm h₂, SeibergWitten.quadraticEnd_apply_self]

/-- *$`q_x(\psi)` vanishes exactly when {lean}`ψ` does*, in complex rank two. -/
theorem quadraticTwoForm_eq_zero_iff (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (s : SpinCStructure F E 4) {x : X} {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} :
    s.quadraticTwoForm o hQ b ρ hρ x ψ = 0 ↔ ψ = 0 := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [quadraticTwoForm_mk, ← AssociatedBundle.mk_zero (G := SpinC) p,
    (AssociatedBundle.mk_bijective p).injective.eq_iff,
    (exteriorPower.map_injective_field (s.vectorFrame b p).symm.injective).eq_iff' (map_zero _),
    Submodule.coe_eq_zero, SeibergWitten.quadraticTwoForm_eq_zero_iff o hQ hkl hρ h₂,
    LinearIsometryEquiv.map_eq_zero_iff]

/-- *The norm of the quadratic two-form*: $`\|q_x(\psi)\|^2 = \|\psi\|^4 / 8` in complex rank two,
for the inner product of two-forms induced by the fibre metric of {lean}`E`. -/
theorem norm_quadraticTwoForm_sq (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖s.quadraticTwoForm o hQ b ρ hρ x ψ‖ ^ 2 = ‖ψ‖ ^ 4 / 8 := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [quadraticTwoForm_mk, exteriorPower.norm_map_linearIsometryEquiv,
    AssociatedBundle.norm_mk, ← (toPositiveHalfSpinors o hQ b ρ hρ).norm_map, Submodule.norm_coe,
    SeibergWitten.norm_quadraticTwoForm_sq o hQ hkl hρ h₂]

/-- *$`C_x(\alpha)` is self-adjoint*, for the Hermitian metric of the half-spinor bundle. -/
theorem isSelfAdjoint_cliffordRestriction (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) : IsSelfAdjoint (s.cliffordRestriction o hQ b ρ hρ x α) := by
  let p : s.P x := Classical.arbitrary _
  rw [cliffordRestriction_eq_conj s p]
  exact (SeibergWitten.isSelfAdjoint_cliffordRestriction o hρ _).map
    ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
      (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).conjStarAlgEquiv

/-- *$`C_x(\alpha)` is trace free.* -/
@[simp]
theorem trace_cliffordRestriction (s : SpinCStructure F E 4) {x : X} (α : ⋀[ℝ]^2 (E x)) :
    LinearMap.trace ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 x)
      (s.cliffordRestriction o hQ b ρ hρ x α) = 0 := by
  let p : s.P x := Classical.arbitrary _
  rw [cliffordRestriction_eq_conj s p]
  exact (LinearMap.trace_conj' _ ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
    (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).toLinearEquiv).trans
    (SeibergWitten.trace_cliffordRestriction o ρ hQ _)

/-- *On the wedge of orthogonal vectors the Clifford map is a product of Clifford multiplications*:
$`C_x(u \land w) \psi = i c(u) c(w) \psi` when {lean}`⟪u, w⟫_ℝ = 0`, where $`c(w) : W^+_x \to W^-_x`
and $`c(u) : W^-_x \to W^+_x` are Clifford multiplication
({name}`TauCeti.SpinCStructure.cliffordMul`).
-/
theorem cliffordRestriction_ιMulti_apply_of_inner_eq_zero (s : SpinCStructure F E 4) {x : X}
    {u w : E x} (h : ⟪u, w⟫_ℝ = 0) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x (exteriorPower.ιMulti ℝ 2 ![u, w]) ψ =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x w ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordRestriction_mk, cliffordMul_mk, cliffordMul_mk, ← AssociatedBundle.mk_smul_scalar,
    exteriorPower.map_apply_ιMulti_two]
  congr 1
  apply (toPositiveHalfSpinors o hQ b ρ hρ).injective
  apply Subtype.ext
  have h' : ⟪s.vectorFrame b p u, s.vectorFrame b p w⟫_ℝ = 0 := by
    rw [LinearIsometryEquiv.inner_map_map, h]
  rw [LinearIsometryEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv,
    SeibergWitten.coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ h']
  simp [map_mul]

end TauCeti.SpinCStructure

/-! ### Equivalences of $`\mathrm{Spin}^c` structures -/

namespace TauCeti.OrthonormalFrameLift.Equiv

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {s t : SpinCStructure F E 4}

/-- *Equivalences of $`\mathrm{Spin}^c` structures intertwine the Clifford maps*: the isomorphism
$`[p, \psi] \mapsto [\varphi p, \psi]` of positive half-spinor bundles induced by an equivalence
$`\varphi : s \simeq t` ({name}`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`)
satisfies $`C_x(\alpha) (\varphi \psi) = \varphi (C_x(\alpha) \psi)` for every
$`\alpha \in \bigwedge^2 E(x)`. -/
@[simp]
theorem cliffordRestriction_associatedContinuousLinearEquiv (φ : s.Equiv t) {x : X}
    (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    t.cliffordRestriction o hQ b ρ hρ x α
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x ψ) =
      φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x
        (s.cliffordRestriction o hQ b ρ hρ x α ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.cliffordRestriction_mk, SpinCStructure.cliffordRestriction_mk,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk, vectorFrame_toEquiv]

/-- *Equivalences of $`\mathrm{Spin}^c` structures preserve the quadratic two-form*: for the
isomorphism $`[p, \psi] \mapsto [\varphi p, \psi]` of positive half-spinor bundles induced by an
equivalence $`\varphi : s \simeq t`, $`q_x(\varphi \psi) = q_x(\psi)` in $`\bigwedge^2 E(x)`. -/
@[simp]
theorem quadraticTwoForm_associatedContinuousLinearEquiv (φ : s.Equiv t) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    t.quadraticTwoForm o hQ b ρ hρ x
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x ψ) =
      s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.quadraticTwoForm_mk, SpinCStructure.quadraticTwoForm_mk, vectorFrame_toEquiv]

end TauCeti.OrthonormalFrameLift.Equiv
