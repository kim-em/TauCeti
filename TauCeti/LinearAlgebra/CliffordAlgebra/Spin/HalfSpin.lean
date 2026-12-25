/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.HalfSpinor
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.EvenUnitary
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The half-spin representations of $`\operatorname{Spin}(4)` and $`\operatorname{Spin}^c(4)`

Let $`V` be an oriented real inner product space of dimension four, $`Q(v) = -\|v\|^2`, and let $`W`
be a complex vector space with a real algebra map
$`\rho : \operatorname{CliffordAlgebra}(Q) \to \operatorname{End}_{\mathbb{C}}(W)`. The chirality
element $`\Gamma` ({name}`CliffordAlgebra.chirality`) commutes with every even Clifford element, so
the even subalgebra, and with it the Spin group $`\operatorname{spinGroup}(Q)`, acts on each
eigenspace $`W^{\varepsilon}` of $`\Gamma`; for $`\varepsilon = \pm1` these are the half-spinors
$`W^{\pm}`, and $`\varepsilon = 1` is {name}`CliffordAlgebra.positiveHalfSpinors`. Twisting by a
unit complex scalar gives the action $`(s, z) \mapsto z \rho(s)` of
$`\operatorname{Spin}(4) \times U(1)`. As $`(-1, -1)` acts trivially, it descends to the half-spin
representations $`\rho^{\pm}([s, z]) = z \rho^{\pm}(s)` of
$`\operatorname{Spin}^c(4) = (\operatorname{Spin}(4) \times U(1)) / \{\pm(1, 1)\}`
({name}`CliffordAlgebra.spinCGroup`), the structure group of the spinor bundles of a
$`\operatorname{Spin}^c` four-manifold.

When $`W^{\varepsilon}` has complex dimension two, $`\rho(x^* x) = \det(\rho x)` on
$`W^{\varepsilon}` for every even $`x`
({name}`CliffordAlgebra.evenHalfSpinAction_reverseEven_mul_self`), so every Spin element acts with
determinant one, and $`[s, z]` acts with determinant $`z^2`, the determinant character of
$`\operatorname{Spin}^c(4)` ({name}`CliffordAlgebra.spinCGroup.det`): the determinant line of
$`W^{\pm}` is the square of the twisting circle. If $`W` is moreover a Hermitian Clifford module,
the generators acting skew-adjointly, both representations are unitary.

Clifford multiplication $`c(v) : W^{\varepsilon} \to W^{-\varepsilon}`
({name}`CliffordAlgebra.halfSpinCliffordMul`) is equivariant:
$`\rho^{-\varepsilon}(s) c(v) = c(s v) \rho^{\varepsilon}(s)`, where $`s v` is the rotation action
of $`s` on $`V` ({name}`CliffordAlgebra.spinVectorAction`). The circle factor of $`[s, z]` scales
both sides alike and does not act on vectors, so $`\operatorname{Spin}^c(4)` acts on vectors through
its rotation {name}`CliffordAlgebra.spinCGroup.toSpecialOrthogonal`. This is the equivariance that
lets Clifford multiplication by cotangent vectors be defined on the associated spinor bundles
$`W^{\pm}` of a $`\operatorname{Spin}^c` structure.

A conjugate-linear map $`j : W \to W'` commuting with Clifford multiplication, such as the
quaternionic structure of the spinors, commutes with the Spin action, and since it conjugates the
circle factor it intertwines $`\rho^{\varepsilon}(x)` with
$`\rho'^{\varepsilon}(\operatorname{chargeConj}(x))`, where
$`\operatorname{chargeConj}([s, z]) = [s, z^{-1}]` is charge conjugation of
$`\operatorname{Spin}^c(4)` ({name}`CliffordAlgebra.spinCGroup.chargeConj`). So $`j` identifies the
complex conjugate of the spinor bundles of a $`\operatorname{Spin}^c` structure with the spinor
bundles of its charge conjugate. This is the equivariance by which charge conjugation of spinors,
$`(A, \psi) \mapsto (\operatorname{conj}(A), j \psi)`, is defined on the associated bundles.

## Main definitions

* {forward}`CliffordAlgebra.halfSpinRep`: the representation of $`\operatorname{spinGroup}(Q)` on
  the $`\varepsilon`-eigenspace of $`\Gamma`, restricting
  {name}`CliffordAlgebra.evenHalfSpinAction`.
* {forward}`CliffordAlgebra.spinCHalfSpinRep`: the representation $`(s, z) \mapsto z \rho(s)` of
  $`\operatorname{spinGroup}(Q) \times \operatorname{Circle}` on that eigenspace.
* {forward}`CliffordAlgebra.spinCGroupHalfSpinRep`: its descent $`[s, z] \mapsto z \rho(s)` to the
  quotient $`\operatorname{spinCGroup}(Q, hQ_0) = \operatorname{Spin}^c(4)`.

## Main results

* {forward}`CliffordAlgebra.det_halfSpinRep`: Spin elements act on a two-dimensional
  $`W^{\varepsilon}` with determinant one.
* {forward}`CliffordAlgebra.inner_map_apply_map_apply_of_mem_spinGroup`,
  {forward}`CliffordAlgebra.inner_halfSpinRep_apply_halfSpinRep_apply`: on a Hermitian Clifford
  module the Spin action is unitary.
* {forward}`CliffordAlgebra.spinCHalfSpinRep_negOne_neg_one`: $`(-1, -1)` acts trivially, so the
  twisted action descends to $`\operatorname{Spin}^c(4)`.
* {forward}`CliffordAlgebra.halfSpinRep_comp_halfSpinCliffordMul`,
  {forward}`CliffordAlgebra.spinCHalfSpinRep_comp_halfSpinCliffordMul`: Clifford multiplication
  $`W^{\varepsilon} \to W^{-\varepsilon}` intertwines the half-spin representations of
  $`\operatorname{Spin}(4)` and of $`\operatorname{Spin}^c(4)`, with $`\operatorname{Spin}(4)`
  acting on vectors by rotation.
* {forward}`CliffordAlgebra.map_coe_halfSpinRep_apply`,
  {forward}`CliffordAlgebra.map_coe_spinCGroupHalfSpinRep_apply`: a conjugate-linear map commuting
  with Clifford multiplication commutes with the Spin action and intertwines the half-spin
  representations of $`\operatorname{Spin}^c(4)` with their composites with charge conjugation.
* {forward}`CliffordAlgebra.det_spinCHalfSpinRep`: $`(s, z)` acts with determinant $`z^2`, and
  {forward}`CliffordAlgebra.inner_spinCHalfSpinRep_apply_spinCHalfSpinRep_apply`: the twisted action
  is unitary.
* {forward}`CliffordAlgebra.spinCGroupHalfSpinRep_comp_halfSpinCliffordMul` (pointwise in $`W`:
  {forward}`CliffordAlgebra.ι_apply_spinCGroupHalfSpinRep_apply`),
  {forward}`CliffordAlgebra.det_spinCGroupHalfSpinRep` and
  {forward}`CliffordAlgebra.inner_spinCGroupHalfSpinRep_apply_spinCGroupHalfSpinRep_apply`: the
  descended representations of $`\operatorname{Spin}^c(4)` are Clifford equivariant over its
  rotation, have determinant the determinant character, and are unitary.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §5 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

namespace CliffordAlgebra

open Module Module.End
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))

section Module

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (ε : ℂ)

/-- *The half-spin representation of the Spin group* on the {lean}`ε`-eigenspace of $`\Gamma`, the
restriction of the Clifford action along
$`\operatorname{spinGroup}(Q) \subseteq \operatorname{even}(Q)`. -/
def halfSpinRep : Representation ℂ (spinGroup Q) (eigenspace (ρ (chirality Q o)) ε) :=
  (evenHalfSpinAction o ρ ε).toMonoidHom.comp (spinGroupToEven Q)

/-- {name}`halfSpinRep` is {name}`evenHalfSpinAction` at the Spin element, viewed as an even
element. -/
theorem halfSpinRep_apply (s : spinGroup Q) :
    halfSpinRep o ρ ε s = evenHalfSpinAction o ρ ε (spinGroupToEven Q s) :=
  (rfl)

/-- {name}`halfSpinRep` is the restriction of the Clifford action. -/
@[simp]
theorem coe_halfSpinRep_apply (s : spinGroup Q) (ψ : eigenspace (ρ (chirality Q o)) ε) :
    (halfSpinRep o ρ ε s ψ : W) = ρ s ψ := by
  simp [halfSpinRep]

/-- *The half-spin representation of $`\operatorname{Spin}^c(4)`*, before passing to the quotient by
$`\{\pm(1, 1)\}`: $`(s, z)` acts on the {lean}`ε`-eigenspace of $`\Gamma` by $`z \rho(s)`. It is
trivial on $`(-1, -1)` ({forward}`CliffordAlgebra.spinCHalfSpinRep_negOne_neg_one`), and descends to
{forward}`CliffordAlgebra.spinCGroupHalfSpinRep`. -/
def spinCHalfSpinRep :
    Representation ℂ (spinGroup Q × Circle) (eigenspace (ρ (chirality Q o)) ε) where
  toFun p := (p.2 : ℂ) • halfSpinRep o ρ ε p.1
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Circle.coe_mul, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_comm]

/-- $`(s, z)` acts by $`z \rho(s)`. -/
@[simp]
theorem spinCHalfSpinRep_apply (s : spinGroup Q) (z : Circle) :
    spinCHalfSpinRep o ρ ε (s, z) = (z : ℂ) • halfSpinRep o ρ ε s :=
  (rfl)

/-- *The twisted action descends to $`\operatorname{Spin}^c(4)`*: the central element $`(-1, -1)` of
{lean}`spinGroup Q × Circle` acts trivially. -/
theorem spinCHalfSpinRep_negOne_neg_one (hQ₀ : Q ≠ 0) :
    spinCHalfSpinRep o ρ ε (spinGroup.negOne Q hQ₀, -1) = 1 := by
  ext ψ
  simp

/-- *Clifford equivariance of the half-spin representations*: Clifford multiplication
$`W^{\varepsilon} \to W^{-\varepsilon}` intertwines the half-spin representations when
$`\operatorname{Spin}(4)` acts on vectors by its rotation action,
$`\rho^{-\varepsilon}(s) c(v) = c(s v) \rho^{\varepsilon}(s)`. -/
theorem halfSpinRep_comp_halfSpinCliffordMul (s : spinGroup Q) (v : V) :
    halfSpinRep o ρ (-ε) s ∘ₗ halfSpinCliffordMul o ρ ε v =
      halfSpinCliffordMul o ρ ε (spinVectorAction Q s v) ∘ₗ halfSpinRep o ρ ε s := by
  ext ψ
  simp only [LinearMap.comp_apply, coe_halfSpinRep_apply, coe_halfSpinCliffordMul_apply_apply,
    ← mul_apply_eq_comp, ← map_mul, ι_spinVectorAction_apply_mul]

/-- *Clifford equivariance of the $`\operatorname{Spin}^c(4)` half-spin representations*: $`(s, z)`
acts on vectors through the rotation action of $`s` alone, and Clifford multiplication
$`W^{\varepsilon} \to W^{-\varepsilon}` intertwines the twisted half-spin representations,
$`\rho^{-\varepsilon}(s, z) c(v) = c(s v) \rho^{\varepsilon}(s, z)`. -/
theorem spinCHalfSpinRep_comp_halfSpinCliffordMul (p : spinGroup Q × Circle) (v : V) :
    spinCHalfSpinRep o ρ (-ε) p ∘ₗ halfSpinCliffordMul o ρ ε v =
      halfSpinCliffordMul o ρ ε (spinVectorAction Q p.1 v) ∘ₗ spinCHalfSpinRep o ρ ε p := by
  obtain ⟨s, z⟩ := p
  rw [spinCHalfSpinRep_apply, spinCHalfSpinRep_apply, LinearMap.smul_comp, LinearMap.comp_smul,
    halfSpinRep_comp_halfSpinCliffordMul]

variable (hQ₀ : Q ≠ 0)

/-- *The half-spin representation of $`\operatorname{Spin}^c(4)`* on the {lean}`ε`-eigenspace of
$`\Gamma`: $`[s, z]` acts by $`z \rho(s)`. It is the descent of
{name}`CliffordAlgebra.spinCHalfSpinRep` to the quotient {lean}`CliffordAlgebra.spinCGroup Q hQ₀` of
{lean}`spinGroup Q × Circle` by $`\{1, (-1, -1)\}`. -/
def spinCGroupHalfSpinRep :
    Representation ℂ (spinCGroup Q hQ₀) (eigenspace (ρ (chirality Q o)) ε) :=
  spinCGroup.lift Q hQ₀ (spinCHalfSpinRep o ρ ε) (spinCHalfSpinRep_negOne_neg_one o ρ ε hQ₀)

/-- $`[s, z]` acts by $`z \rho(s)`. -/
@[simp]
theorem spinCGroupHalfSpinRep_mk (p : spinGroup Q × Circle) :
    spinCGroupHalfSpinRep o ρ ε hQ₀ (spinCGroup.mk Q hQ₀ p) = spinCHalfSpinRep o ρ ε p :=
  spinCGroup.lift_mk ..

/-- On $`\operatorname{Spin}(4) \subseteq \operatorname{Spin}^c(4)` the representation restricts to
the half-spin representation of the Spin group. -/
@[simp]
theorem spinCGroupHalfSpinRep_ofSpin (s : spinGroup Q) :
    spinCGroupHalfSpinRep o ρ ε hQ₀ (spinCGroup.ofSpin Q hQ₀ s) = halfSpinRep o ρ ε s := by
  simp [spinCGroup.ofSpin_apply]

/-- The circle $`U(1) \subseteq \operatorname{Spin}^c(4)` acts by scalars. -/
@[simp]
theorem spinCGroupHalfSpinRep_ofCircle (z : Circle) :
    spinCGroupHalfSpinRep o ρ ε hQ₀ (spinCGroup.ofCircle Q hQ₀ z) = (z : ℂ) • 1 := by
  simp [spinCGroup.ofCircle_apply]

/-- *Clifford equivariance of the half-spin representations of $`\operatorname{Spin}^c(4)`*:
Clifford multiplication $`W^{\varepsilon} \to W^{-\varepsilon}` intertwines them when
$`\operatorname{Spin}^c(4)` acts on vectors through its rotation $`[s, z] \mapsto \pi(s)`,
$`\rho^{-\varepsilon}(x) c(v) = c(\pi(x) v) \rho^{\varepsilon}(x)`. -/
theorem spinCGroupHalfSpinRep_comp_halfSpinCliffordMul (x : spinCGroup Q hQ₀) (v : V) :
    spinCGroupHalfSpinRep o ρ (-ε) hQ₀ x ∘ₗ halfSpinCliffordMul o ρ ε v =
      halfSpinCliffordMul o ρ ε ((spinCGroup.toSpecialOrthogonal Q hQ₀ x : V ≃ₗ[ℝ] V) v) ∘ₗ
        spinCGroupHalfSpinRep o ρ ε hQ₀ x := by
  obtain ⟨p, rfl⟩ := spinCGroup.mk_surjective Q hQ₀ x
  rw [spinCGroupHalfSpinRep_mk, spinCGroupHalfSpinRep_mk,
    spinCGroup.toSpecialOrthogonal_mk, coe_spinToSpecialOrthogonal_apply,
    spinCHalfSpinRep_comp_halfSpinCliffordMul]

/-- *Clifford equivariance of $`\operatorname{Spin}^c(4)`, read pointwise in {lean}`W`*: for
$`\psi \in W^{\varepsilon}`,
$`c(\pi(x) v) (\rho^{\varepsilon}(x) \psi) = \rho^{-\varepsilon}(x) (c(v) \psi)`. -/
theorem ι_apply_spinCGroupHalfSpinRep_apply (x : spinCGroup Q hQ₀) (v : V)
    (ψ : eigenspace (ρ (chirality Q o)) ε) :
    ρ (ι Q ((spinCGroup.toSpecialOrthogonal Q hQ₀ x : V ≃ₗ[ℝ] V) v))
        (spinCGroupHalfSpinRep o ρ ε hQ₀ x ψ) =
      spinCGroupHalfSpinRep o ρ (-ε) hQ₀ x (halfSpinCliffordMul o ρ ε v ψ) := by
  have h := LinearMap.congr_fun (spinCGroupHalfSpinRep_comp_halfSpinCliffordMul o ρ ε hQ₀ x v) ψ
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, coe_halfSpinCliffordMul_apply_apply]

section Conjugation

variable {W' : Type*} [AddCommGroup W'] [Module ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'} {j : W →ₛₗ[starRingEnd ℂ] W'}
  (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) {ε' : ℂ}
include hj

/-- *A conjugate-linear Clifford intertwiner commutes with the Spin action*: if
$`j(c(v) w) = c(v)(j w)` for all vectors $`v`, then $`j (\rho(s) \psi) = \rho'(s) (j \psi)` on
half-spinors, for every $`s \in \operatorname{Spin}(4)`. Here {lean}`ψ'` is {lean}`j ψ`, read in an
eigenspace of the chirality element of the target
({name}`CliffordAlgebra.map_mem_eigenspace_chirality`). -/
theorem map_coe_halfSpinRep_apply (s : spinGroup Q) {ψ : eigenspace (ρ (chirality Q o)) ε}
    {ψ' : eigenspace (ρ' (chirality Q o)) ε'} (hψ : j ψ = ψ') :
    j (halfSpinRep o ρ ε s ψ) = halfSpinRep o ρ' ε' s ψ' := by
  simpa [← hψ] using map_apply_of_forall_ιₛₗ (fun r ↦ Complex.conj_ofReal r) hj
    (s : CliffordAlgebra Q) ψ

/-- *Charge conjugation of spinors intertwines the half-spin representations of
$`\operatorname{Spin}^c(4)` with their charge conjugates*: for a conjugate-linear map {lean}`j`
commuting with Clifford multiplication,
$`j(\rho(x) \psi) = \rho'(\operatorname{chargeConj}(x))(j \psi)`, where
$`\operatorname{chargeConj}([s, z]) = [s, z^{-1}]` is charge conjugation of
$`\operatorname{Spin}^c(4)` ({name}`CliffordAlgebra.spinCGroup.chargeConj`). At $`x = [s, z]` both
sides are $`z^{-1} \rho'(s) (j \psi)`, since $`\operatorname{conj}(z) = z^{-1}` on the circle. Hence
a quaternionic structure {lean}`j` of the spinors, which commutes with Clifford multiplication,
identifies the complex conjugate of the spinor bundle of a $`\operatorname{Spin}^c` structure with
the spinor bundle of its charge conjugate. Here {lean}`ψ'` is {lean}`j ψ`, read in an eigenspace of
the chirality element of the target ({name}`CliffordAlgebra.map_mem_eigenspace_chirality`). -/
theorem map_coe_spinCGroupHalfSpinRep_apply (x : spinCGroup Q hQ₀)
    {ψ : eigenspace (ρ (chirality Q o)) ε} {ψ' : eigenspace (ρ' (chirality Q o)) ε'}
    (hψ : j ψ = ψ') :
    j (spinCGroupHalfSpinRep o ρ ε hQ₀ x ψ) =
      spinCGroupHalfSpinRep o ρ' ε' hQ₀ (spinCGroup.chargeConj Q hQ₀ x) ψ' := by
  obtain ⟨⟨s, z⟩, rfl⟩ := spinCGroup.mk_surjective Q hQ₀ x
  have h := map_coe_halfSpinRep_apply o ρ ε hj s hψ
  rw [coe_halfSpinRep_apply, coe_halfSpinRep_apply] at h
  simp [map_smulₛₗ, h, ← Circle.coe_inv_eq_conj]

end Conjugation

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

/-- *Spin elements act with determinant one* on an eigenspace of $`\Gamma` of complex dimension two:
the half-spin representations of $`\operatorname{Spin}(4)` take values in the special linear group.
-/
@[simp]
theorem det_halfSpinRep (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (s : spinGroup Q) : LinearMap.det (halfSpinRep o ρ ε s) = 1 := by
  have : Nontrivial (eigenspace (ρ (chirality Q o)) ε) :=
    Module.nontrivial_of_finrank_eq_succ h₂
  -- `s* s = 1` for `s ∈ Spin`, so `1 = det (ρ s) • 1` on `W^ε`.
  have h := evenHalfSpinAction_reverseEven_mul_self o ρ ε hQ h₂ (spinGroupToEven Q s)
  rw [reverseEven_spinGroupToEven_mul_self, map_one, ← halfSpinRep_apply] at h
  exact (smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ (eigenspace _ ε)))
    ((one_smul ℂ _).trans h)).symm

/-- *The twisted action has determinant $`z^2`*: $`(s, z)` acts on an eigenspace of $`\Gamma` of
complex dimension two with determinant $`z^2`. So the determinant line of $`W^{\pm}` is the square
of the twisting circle. -/
theorem det_spinCHalfSpinRep (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (s : spinGroup Q) (z : Circle) :
    LinearMap.det (spinCHalfSpinRep o ρ ε (s, z)) = (z : ℂ) ^ 2 := by
  rw [spinCHalfSpinRep_apply, LinearMap.det_smul, h₂, det_halfSpinRep o ρ ε hQ h₂, mul_one]

/-- *The determinant of the half-spin representations of $`\operatorname{Spin}^c(4)` is the
determinant character*: on an eigenspace of $`\Gamma` of complex dimension two, {lean}`x` acts with
determinant $`\det x`, which is $`z^2` at $`x = [s, z]`. -/
theorem det_spinCGroupHalfSpinRep (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (x : spinCGroup Q hQ₀) :
    LinearMap.det (spinCGroupHalfSpinRep o ρ ε hQ₀ x) = (spinCGroup.det Q hQ₀ x : ℂ) := by
  obtain ⟨⟨s, z⟩, rfl⟩ := spinCGroup.mk_surjective Q hQ₀ x
  rw [spinCGroupHalfSpinRep_mk, det_spinCHalfSpinRep o ρ ε hQ h₂, spinCGroup.det_mk,
    Circle.coe_pow]

end Module

section Hermitian

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} (ε : ℂ)

omit [Fact (finrank ℝ V = 4)] in
/-- *Spin elements act unitarily* on a Hermitian Clifford module, whose generators act
skew-adjointly: $`\langle \rho(s) w, \rho(s) w' \rangle = \langle w, w' \rangle`, since
{lean}`s* s = 1`. -/
theorem inner_map_apply_map_apply_of_mem_spinGroup
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {s : CliffordAlgebra Q}
    (hs : s ∈ spinGroup Q) (w w' : W) :
    ⟪ρ s w, ρ s w'⟫_ℂ = ⟪w, w'⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, adjoint_map_eq_map_star hρ, ← mul_apply_eq_comp,
    ← map_mul, spinGroup.star_mul_self_of_mem hs, map_one, one_apply_eq_self]

/-- *The half-spin representations are unitary* on a Hermitian Clifford module, whose generators act
skew-adjointly: $`\langle \rho(s) \psi, \rho(s) \chi \rangle = \langle \psi, \chi \rangle`. -/
theorem inner_halfSpinRep_apply_halfSpinRep_apply
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (s : spinGroup Q)
    (ψ χ : eigenspace (ρ (chirality Q o)) ε) :
    ⟪halfSpinRep o ρ ε s ψ, halfSpinRep o ρ ε s χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_halfSpinRep_apply, coe_halfSpinRep_apply,
    inner_map_apply_map_apply_of_mem_spinGroup hρ s.property]

/-- *The twisted half-spin representations are unitary* on a Hermitian Clifford module. -/
theorem inner_spinCHalfSpinRep_apply_spinCHalfSpinRep_apply
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (p : spinGroup Q × Circle)
    (ψ χ : eigenspace (ρ (chirality Q o)) ε) :
    ⟪spinCHalfSpinRep o ρ ε p ψ, spinCHalfSpinRep o ρ ε p χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  obtain ⟨s, z⟩ := p
  rw [spinCHalfSpinRep_apply, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left,
    inner_smul_right, inner_halfSpinRep_apply_halfSpinRep_apply o ε hρ, ← mul_assoc,
    Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow, one_mul]

/-- *The half-spin representations of $`\operatorname{Spin}^c(4)` are unitary* on a Hermitian
Clifford module. -/
theorem inner_spinCGroupHalfSpinRep_apply_spinCGroupHalfSpinRep_apply
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (hQ₀ : Q ≠ 0)
    (x : spinCGroup Q hQ₀) (ψ χ : eigenspace (ρ (chirality Q o)) ε) :
    ⟪spinCGroupHalfSpinRep o ρ ε hQ₀ x ψ, spinCGroupHalfSpinRep o ρ ε hQ₀ x χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  obtain ⟨p, rfl⟩ := spinCGroup.mk_surjective Q hQ₀ x
  rw [spinCGroupHalfSpinRep_mk, inner_spinCHalfSpinRep_apply_spinCHalfSpinRep_apply o ε hρ]

end Hermitian

end CliffordAlgebra
