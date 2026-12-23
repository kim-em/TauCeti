/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Module.Hom
public import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Kahler
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.CircleLift
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.UnitaryLift
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Basic
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.HalfSpin
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical $`\operatorname{Spin}^c` lift of the unitary group

Let $`V` be an oriented real inner product space of dimension four with an orthogonal complex
structure $`J`, and let $`\omega` be its Kähler form. Let $`W` be a complex Clifford module,
$`c(v) = \rho(\iota(Q, v))` with $`Q(v) = -\|v\|^2`, and let $`W^+` be its positive half-spinors
(the $`1`-eigenspace of the chirality element $`\Gamma`). When $`J` induces the orientation $`o` and
$`W` is nontrivial, the $`-2i`-eigenspace of $`c_2(\omega)` in $`W^+` is nonzero (Taubes's canonical
line $`\mathbb{C} u_0` when $`W^+` has complex dimension two) and the $`2i`-eigenspace is its
complement.

An almost Hermitian four-manifold carries a canonical $`\operatorname{Spin}^c` structure, with
spinor bundle $`W^+ = \Lambda^{0,0} \oplus \Lambda^{0,2}` and determinant line $`K^{-1}`. At the
level of structure groups it is the canonical homomorphism $`U(2) \to \operatorname{Spin}^c(4)`
lifting $`U(2) \subseteq \operatorname{SO}(4)`, and this file constructs it. The rotations commuting
with $`J` form the unitary group $`U(V, J)` ({name}`TauCeti.AlmostComplexStructure.unitaryGroup`).
The elements of $`\operatorname{Spin}^c(4)` acting trivially on the $`-2i`-eigenspace of
$`c_2(\omega)` in $`W^+` form a subgroup
({forward}`TauCeti.SeibergWitten.canonicalLineFixingSubgroup`), and for any nontrivial complex
Clifford module $`W` (no Hermitian structure, finite dimensionality, or rank-two assumption is
needed) the rotation homomorphism $`\operatorname{Spin}^c(4) \to \operatorname{SO}(4)` maps this
subgroup isomorphically onto $`U(V, J)`:

* Its rotations commute with $`J`. On the $`-2i`-eigenspace Clifford multiplication turns $`J` into
  $`i`, $`c(J v) u = i c(v) u`
  ({name}`TauCeti.AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply`). Clifford
  equivariance then gives $`c(A J v) u = c(J A v) u`, and $`c(w) u \ne 0` for $`w \ne 0` and
  $`u \ne 0`.
* It meets the kernel of the rotation homomorphism trivially, since that kernel is the twisting
  circle $`U(1) \subseteq \operatorname{Spin}^c(4)`, which acts on the $`-2i`-eigenspace by scalars.
* It maps onto $`U(V, J)`. Any nonzero $`-2i`-eigenvector $`u \in W^+` generates a four-dimensional
  $`\operatorname{Cl}(Q)`-invariant submodule
  $`\operatorname{span}\{u, c(e_0) c(e_2) u, c(e_0) u, c(e_2) u\}` whose positive half-spinors have
  dimension two. Comparing the determinant character on that submodule with the action of the
  quaternionic frame lift {name}`OrthonormalBasis.spinCUnitary` shows that
  {name}`OrthonormalBasis.spinCUnitary` of $`e` applied to $`g` acts on $`u` by a square root of
  unity, hence fixes $`u` since every element of $`U(2)` is a square
  ({forward}`TauCeti.SeibergWitten.spinCUnitary_mem_canonicalLineFixingSubgroup`).

The inverse isomorphism is the canonical lift {forward}`TauCeti.SeibergWitten.unitaryLift`. Its
determinant character is the scalar by which any element fixing the $`-2i`-eigenspace acts on the
$`2i`-eigenspace
({forward (full := TauCeti.SeibergWitten.spinCGroupHalfSpinRep_apply_eq_det_smul_of_mem_canonicalLineFixingSubgroup_of_bivectorExterior)}`spinCGroupHalfSpinRep_apply_eq_det_smul_of_mem_canonicalLineFixingSubgroup_of_bivectorExterior`),
proved via the same four-dimensional invariant submodule with no dimension or orientation assumption
on $`W`. For a unitary frame $`(e_0, e_1, e_2, e_3)`, the canonical lift of the rotations of the
complex line $`\langle e_2, e_3\rangle` is the $`\operatorname{Spin}^c` lift
{name}`CliffordAlgebra.spinCCircle` of the rotations of that oriented plane
({forward}`TauCeti.SeibergWitten.unitaryLift_toSpecialOrthogonal_spinCCircle`).

*Charge conjugation.* A conjugate-linear isomorphism $`j : W \to W'` of Clifford modules commuting
with Clifford multiplication, such as the quaternionic structure of the spinors, exchanges the
$`-2i`- and $`2i`-eigenspaces of $`c_2(\omega)` and intertwines $`x` with its charge conjugate
{name}`CliffordAlgebra.spinCGroup.chargeConj` applied to $`x`. So if $`x` fixes the
$`-2i`-eigenspace of $`W^+`, its charge conjugate fixes the $`2i`-eigenspace of $`W'^+` and acts on
the $`-2i`-eigenspace of $`W'^+` by $`(\det x)^{-1}`. When $`J` induces the orientation $`o` and
$`W^+` has complex dimension two (so $`W'^+` decomposes into these two lines), this is the
representation-level form of the identification of the conjugate of the canonical
$`\operatorname{Spin}^c` structure, with positive spinors $`\Lambda^{0,0} \oplus \Lambda^{0,2}`,
with its twist by the canonical line $`K = (\Lambda^{0,2})^{-1}`.

*The frame model and complex determinant.* Reading $`V` as $`\mathbb{C}^2` through the complex
coordinates of a unitary frame $`e` ({name}`OrthonormalBasis.complexCoords`), which are the
coordinates of the complex basis $`(e_0, e_2)` of $`(V, J)`
({name}`TauCeti.AlmostComplexStructure.basisOfOrthonormalBasisFinFour_equivFun_apply`), a rotation
in $`U(V, J)` is a unitary matrix, identifying $`U(V, J)` with $`U(2)`
({name}`TauCeti.AlmostComplexStructure.unitaryGroupFrameEquiv`). Through it the canonical lift is
the explicit quaternionic lift {name}`OrthonormalBasis.spinCUnitary` of $`U(2)`
({forward}`TauCeti.SeibergWitten.unitaryLift_eq_spinCUnitary`), which needs no spin module.
Consequently, the determinant character of the canonical lift is the complex determinant of $`A` as
a $`\mathbb{C}`-linear map of $`(V, J)` ({forward}`TauCeti.SeibergWitten.det_unitaryLift`): at the
level of structure groups, the determinant line of the canonical $`\operatorname{Spin}^c` structure
is the anticanonical line $`K^{-1} = \Lambda^2_{\mathbb{C}}(T X, J)`.

On the negative half-spinors, Clifford multiplication on $`u` in the $`-2i`-eigenspace intertwines
$`A` with the action of its canonical lift
({forward}`TauCeti.SeibergWitten.spinCGroupHalfSpinRep_unitaryLift_halfSpinCliffordMul`). On the
positive half-spinors, the canonical lift sends $`c(v) c(w) u` to $`c(A v) c(A w) u`
({forward}`TauCeti.SeibergWitten.coe_spinCGroupHalfSpinRep_unitaryLift_apply_of_coe_eq`). With the
formula for $`c(v) c(w) u` in {module}`TauCeti.LinearAlgebra.CliffordAlgebra.Kahler`
({name}`TauCeti.AlmostComplexStructure.ι_apply_ι_apply_of_bivectorExterior_apply`), this gives the
Clifford algebra behind the splitting $`W^+ = \Lambda^{0,0} \oplus \Lambda^{0,2}` of the canonical
$`\operatorname{Spin}^c` structure.

*Continuity.* For the quotient topology on $`\operatorname{Spin}^c(4)` and the topology of
$`U(V, J)` as a subgroup of the linear automorphisms of $`V`, the canonical lift is continuous
({forward}`TauCeti.SeibergWitten.continuous_unitaryLift`). For any complex Clifford module $`W`
(with no topology on $`W`), each cyclic subspace $`\rho(\operatorname{Cl}(Q)) \psi` is
finite-dimensional, so the equations $`x \psi = \psi` cut out a closed subgroup
({forward}`TauCeti.SeibergWitten.isClosed_canonicalLineFixingSubgroup`), hence compact since
$`\operatorname{Spin}^c(4)` is. The rotation homomorphism is continuous and $`U(V, J)` is Hausdorff,
so its restriction to the subgroup is a homeomorphism onto $`U(V, J)`, whose inverse is the
canonical lift. Continuity is the hypothesis needed to extend principal bundles along the canonical
lift as a homomorphism of structure groups.

## Main definitions

* {forward}`TauCeti.SeibergWitten.canonicalLineFixingSubgroup` (with arguments o, ρ, J, hQ₀): the
  elements of $`\operatorname{Spin}^c(4)` acting trivially on the $`-2i`-eigenspace of
  $`c_2(\omega)` in $`W^+`.
* {forward}`TauCeti.SeibergWitten.canonicalLineFixingSubgroupEquiv`: the rotation homomorphism, as
  an isomorphism of that subgroup onto $`U(V, J)`.
* {forward}`TauCeti.SeibergWitten.unitaryLift`: the canonical lift
  $`U(V, J) \to \operatorname{Spin}^c(4)`.
* {forward}`TauCeti.SeibergWitten.canonicalLineFixingSubgroupContinuousMulEquiv`: the rotation
  homomorphism, as an isomorphism of topological groups from that subgroup onto $`U(V, J)`.
* {forward}`TauCeti.SeibergWitten.unitaryLiftContinuousMonoidHom`: the canonical lift as a
  continuous homomorphism.

## Main results

* {forward}`TauCeti.SeibergWitten.isClosed_canonicalLineFixingSubgroup`: the subgroup fixing the
  canonical eigenspace is closed in $`\operatorname{Spin}^c(4)`.
* {forward}`TauCeti.SeibergWitten.spinCUnitary_mem_canonicalLineFixingSubgroup` and
  {forward}`TauCeti.SeibergWitten.spinCCircle_mem_canonicalLineFixingSubgroup`: the quaternionic
  frame lift {name}`OrthonormalBasis.spinCUnitary` of $`e` and the plane lift
  {name (full := CliffordAlgebra.spinCCircle)}`spinCCircle` on $`\langle e_2, e_3\rangle` fix the
  canonical eigenspace.
* {forward}`TauCeti.SeibergWitten.realSpinCGroupHom_unitarySpinCLift_mem_canonicalLineFixingSubgroup`:
  so does the coordinate lift {name}`TauCeti.unitarySpinCLift` of $`U(\mathbb{R}^4, J_0)`, read on
  $`V` through a frame carrying $`J_0` to $`J`.
* {forward (full := TauCeti.SeibergWitten.toSpecialOrthogonal_mem_unitaryGroup_of_mem_canonicalLineFixingSubgroup)}`toSpecialOrthogonal_mem_unitaryGroup_of_mem_canonicalLineFixingSubgroup`,
  {forward (full := TauCeti.SeibergWitten.eq_one_of_mem_canonicalLineFixingSubgroup_of_toSpecialOrthogonal_eq_one)}`eq_one_of_mem_canonicalLineFixingSubgroup_of_toSpecialOrthogonal_eq_one`
  and
  {forward (full := TauCeti.SeibergWitten.exists_mem_canonicalLineFixingSubgroup_toSpecialOrthogonal_eq_of_mem_unitaryGroup)}`exists_mem_canonicalLineFixingSubgroup_toSpecialOrthogonal_eq_of_mem_unitaryGroup`:
  the three steps combined in {forward}`TauCeti.SeibergWitten.canonicalLineFixingSubgroupEquiv`.
* {forward}`TauCeti.SeibergWitten.toSpecialOrthogonal_unitaryLift` and
  {forward}`TauCeti.SeibergWitten.eq_unitaryLift_iff`: the canonical lift lifts
  $`U(V, J) \subseteq \operatorname{SO}(4)`, and is the unique such lift fixing the canonical
  eigenspace.
* {forward (full := TauCeti.SeibergWitten.spinCGroupHalfSpinRep_apply_eq_det_smul_of_mem_canonicalLineFixingSubgroup_of_bivectorExterior)}`spinCGroupHalfSpinRep_apply_eq_det_smul_of_mem_canonicalLineFixingSubgroup_of_bivectorExterior`:
  an element fixing the $`-2i`-eigenspace acts on the $`2i`-eigenspace by its determinant character.
* {forward}`TauCeti.SeibergWitten.spinCGroupHalfSpinRep_unitaryLift_halfSpinCliffordMul` and
  {forward}`TauCeti.SeibergWitten.coe_spinCGroupHalfSpinRep_unitaryLift_apply_of_coe_eq`: the action
  of the canonical lift on $`c(v) u` in $`W^-` and $`c(v) c(w) u` in $`W^+`.
* {forward}`TauCeti.SeibergWitten.unitaryLift_unitaryGroupFrameEquiv`,
  {forward}`TauCeti.SeibergWitten.unitaryLift_eq_spinCUnitary`,
  {forward}`TauCeti.SeibergWitten.unitaryLift_toSpecialOrthogonal_spinCCircle`, and
  {forward}`TauCeti.SeibergWitten.det_unitaryLift`: identification with
  {name}`OrthonormalBasis.spinCUnitary` of $`e` and
  {name (full := CliffordAlgebra.spinCCircle)}`spinCCircle`, and equality of the determinant
  character with the complex determinant.
* {forward}`TauCeti.SeibergWitten.continuous_unitaryLift`: the canonical lift is continuous.
* {forward (full := TauCeti.SeibergWitten.spinCGroupHalfSpinRep_chargeConj_apply_eq_self_of_mem_canonicalLineFixingSubgroup)}`spinCGroupHalfSpinRep_chargeConj_apply_eq_self_of_mem_canonicalLineFixingSubgroup`
  and
  {forward (full := TauCeti.SeibergWitten.spinCGroupHalfSpinRep_chargeConj_apply_eq_inv_det_smul_of_mem_canonicalLineFixingSubgroup)}`spinCGroupHalfSpinRep_chargeConj_apply_eq_inv_det_smul_of_mem_canonicalLineFixingSubgroup`:
  for a conjugate-linear Clifford intertwiner $`j : W \to W'`, the charge conjugate of an element
  fixing the $`-2i`-eigenspace of $`W^+` fixes the $`2i`-eigenspace of $`W'^+` and acts on the
  $`-2i`-eigenspace of $`W'^+` by the inverse determinant character.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open CliffordAlgebra Module Module.End
open scoped RealInnerProductSpace

namespace TauCeti.SeibergWitten

open AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- The rank-four hypothesis supplies finite dimensionality for the Kähler action. -/
local instance finiteDimensionalUnitaryLift : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-! ### The subgroup of $`\operatorname{Spin}^c(4)` fixing the canonical eigenspace -/

section FixingSubgroup

variable {J : AlmostComplexStructure V}

variable (o ρ J) in
/-- *The subgroup fixing the canonical eigenspace*: the elements of $`\operatorname{Spin}^c(4)`
acting trivially on the $`-2i`-eigenspace of $`c_2(\omega)` in the positive half-spinors (Taubes's
canonical line $`\mathbb{C} u_0` when {lean}`J` induces {lean}`o` and $`W^+` has complex dimension
two). -/
def canonicalLineFixingSubgroup (hQ₀ : Q ≠ 0) : Subgroup (spinCGroup Q hQ₀) where
  carrier := {x | ∀ ψ : eigenspace (ρ (chirality Q o)) 1,
    ρ (bivectorExterior Q J.kahlerForm) ψ = (-2 * Complex.I) • (ψ : W) →
      spinCGroupHalfSpinRep o ρ 1 hQ₀ x ψ = ψ}
  mul_mem' {x y} hx hy ψ hψ := by
    rw [map_mul, mul_apply_eq_comp, hy ψ hψ, hx ψ hψ]
  one_mem' ψ _ := by simp
  inv_mem' {x} hx ψ hψ := by
    conv_lhs => rw [← hx ψ hψ]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- Membership in the subgroup fixing the canonical eigenspace. -/
theorem mem_canonicalLineFixingSubgroup_iff {hQ₀ : Q ≠ 0} {x : spinCGroup Q hQ₀} :
    x ∈ canonicalLineFixingSubgroup o ρ J hQ₀ ↔
      ∀ ψ : eigenspace (ρ (chirality Q o)) 1,
        ρ (bivectorExterior Q J.kahlerForm) ψ = (-2 * Complex.I) • (ψ : W) →
          spinCGroupHalfSpinRep o ρ 1 hQ₀ x ψ = ψ :=
  Iff.rfl

variable (o ρ J) in
/-- *The subgroup fixing the canonical eigenspace is closed* in $`\operatorname{Spin}^c(4)` with its
quotient topology, with no topology assumed on {lean}`W`: it is an intersection of spinor
stabilizers, each closed by {name}`CliffordAlgebra.isClosed_stabilizer_spinCGroupHalfSpinRep`. -/
theorem isClosed_canonicalLineFixingSubgroup (hQ₀ : Q ≠ 0) :
    IsClosed (canonicalLineFixingSubgroup o ρ J hQ₀ : Set (spinCGroup Q hQ₀)) := by
  have hcarrier : (canonicalLineFixingSubgroup o ρ J hQ₀ : Set (spinCGroup Q hQ₀)) =
      ⋂ ψ : eigenspace (ρ (chirality Q o)) 1,
        ⋂ (_ : ρ (bivectorExterior Q J.kahlerForm) ψ = (-2 * Complex.I) • (ψ : W)),
          {x | spinCGroupHalfSpinRep o ρ 1 hQ₀ x ψ = ψ} := by
    ext x
    simp only [SetLike.mem_coe, mem_canonicalLineFixingSubgroup_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hcarrier]
  exact isClosed_iInter fun ψ ↦ isClosed_iInter fun _ ↦
    isClosed_stabilizer_spinCGroupHalfSpinRep o ρ 1 hQ₀ ψ

/-- A relation $`c(w) \psi = \mu c(v) \psi` in {lean}`W` on a positive half-spinor {lean}`ψ` is the
same relation between the half-spin Clifford multiplications $`W^+ \to W^-` by {lean}`w` and
{lean}`v`. -/
private theorem halfSpinCliffordMul_apply_eq_smul {ψ : eigenspace (ρ (chirality Q o)) 1} {μ : ℂ}
    {v w : V} (h : ρ (ι Q w) ψ = μ • ρ (ι Q v) ψ) :
    halfSpinCliffordMul o ρ 1 w ψ = μ • halfSpinCliffordMul o ρ 1 v ψ :=
  Subtype.ext (by simpa using h)

/-- An element of $`\operatorname{Spin}^c(4)` whose rotation commutes with {lean}`J` preserves each
relation $`c(J v) \psi = \mu c(v) \psi`. -/
private theorem ι_apply_apply_spinCGroupHalfSpinRep {hQ₀ : Q ≠ 0} {x : spinCGroup Q hQ₀}
    (hx : spinCGroup.toSpecialOrthogonal Q hQ₀ x ∈ J.unitaryGroup Q) {μ : ℂ}
    {ψ : eigenspace (ρ (chirality Q o)) 1} (hψ : ∀ v, ρ (ι Q (J v)) ψ = μ • ρ (ι Q v) ψ)
    (v : V) :
    ρ (ι Q (J v)) (spinCGroupHalfSpinRep o ρ 1 hQ₀ x ψ) =
      μ • ρ (ι Q v) (spinCGroupHalfSpinRep o ρ 1 hQ₀ x ψ) := by
  obtain ⟨w, rfl⟩ := (spinCGroup.toSpecialOrthogonal Q hQ₀ x : V ≃ₗ[ℝ] V).surjective v
  rw [← AlmostComplexStructure.mem_unitaryGroup_iff.1 hx w, ι_apply_spinCGroupHalfSpinRep_apply,
    ι_apply_spinCGroupHalfSpinRep_apply, halfSpinCliffordMul_apply_eq_smul (hψ w), map_smul,
    Submodule.coe_smul]

/-- The vector $`x \psi` of {lean}`W` depends only on the vector {lean}`ψ` of {lean}`W`, not on the
eigenspace of the chirality in which {lean}`ψ` is regarded. -/
private theorem coe_spinCGroupHalfSpinRep_apply_congr {hQ₀ : Q ≠ 0} (x : spinCGroup Q hQ₀)
    {ε ε' : ℂ} (h : ε = ε') {ψ : eigenspace (ρ (chirality Q o)) ε}
    {ψ' : eigenspace (ρ (chirality Q o)) ε'} (hψ : (ψ : W) = ψ') :
    (spinCGroupHalfSpinRep o ρ ε hQ₀ x ψ : W) = spinCGroupHalfSpinRep o ρ ε' hQ₀ x ψ' := by
  subst h
  rw [Subtype.ext hψ]

/-- If {lean}`x` fixes a nonzero $`-2i`-eigenvector of $`c_2(\omega)` in $`W^+`, its rotation
commutes with {lean}`J`. -/
private theorem toSpecialOrthogonal_mem_unitaryGroup_of_fixed_ne_zero
    {e : OrthonormalBasis (Fin 4) ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) {hQ₀ : Q ≠ 0}
    {x : spinCGroup Q hQ₀} {u : eigenspace (ρ (chirality Q o)) 1} (hu₀ : (u : W) ≠ 0)
    (hu : ρ (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • (u : W))
    (hxu : spinCGroupHalfSpinRep o ρ 1 hQ₀ x u = u) :
    spinCGroup.toSpecialOrthogonal Q hQ₀ x ∈ J.unitaryGroup Q := by
  have hcl := AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply hQ h₀ h₂ hu
  rw [AlmostComplexStructure.mem_unitaryGroup_iff]
  intro v
  have h1 := ι_apply_spinCGroupHalfSpinRep_apply o ρ 1 hQ₀ x (J v) u
  have h2 := ι_apply_spinCGroupHalfSpinRep_apply o ρ 1 hQ₀ x v u
  rw [hxu] at h1 h2
  rw [halfSpinCliffordMul_apply_eq_smul (ψ := u) (hcl v), map_smul, Submodule.coe_smul,
    ← h2] at h1
  exact map_ι_apply_left_injective ρ (fun w hw ↦ by simpa [hQ] using hw) hu₀
    (h1.trans (hcl _).symm)

/-- *The $`\operatorname{Spin}^c` lift of the rotations of the complex line
$`\langle e_2, e_3\rangle` fixes the canonical eigenspace.* In the complex orientation,
$`c_2(\omega) = 2 c(e_0) c(e_1)` on $`W^+`, so on the $`-2i`-eigenspace $`c(e_0) c(e_1)` acts by
$`-i`, where {name}`spinCCircle` has weight one; in the opposite orientation, $`c_2(\omega)`
vanishes on $`W^+`, so the $`-2i`-eigenspace is zero. -/
@[simp]
theorem spinCCircle_mem_canonicalLineFixingSubgroup {e : OrthonormalBasis (Fin 4) ℝ V}
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hQ₀ : Q ≠ 0)
    (z : Circle) :
    spinCCircle Q hQ₀ (e 2) (e 3) (e.isOrtho_apply hQ (by decide))
      (e.map_apply_mul_map_apply hQ 2 3) z ∈ canonicalLineFixingSubgroup o ρ J hQ₀ := by
  intro ψ hψ
  rcases e.toBasis.orientation_eq_or_eq_neg o with he | hne
  · rw [AlmostComplexStructure.bivectorExterior_kahlerForm hQ h₀ h₂, map_add, LinearMap.add_apply,
      map_ι_mul_ι_two_three_apply e hQ ρ he.symm ψ.property, one_smul] at hψ
    have h : ρ (ι Q (e 0) * ι Q (e 1)) ψ = -Complex.I • (ψ : W) := by
      linear_combination (norm := module) (2⁻¹ : ℂ) • hψ
    exact Subtype.ext
      (coe_spinCGroupHalfSpinRep_one_spinCCircle_apply_of_eq_neg_I_smul hQ₀ e hQ he.symm ρ z h)
  · have h0 : ψ = 0 := Subtype.ext
      (eq_zero_of_bivectorExterior_apply_of_orientation_eq_neg hQ h₀ h₂ hne (by simp) hψ)
    simp [h0]

section InvariantSubmodule

/-- The half-spin representation on {lean}`e.canonicalSubmodule u` agrees with that on {lean}`W`. -/
private theorem coe_spinCGroupHalfSpinRep_canonicalSubmoduleAlgHom
    {e : OrthonormalBasis (Fin 4) ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hQ₀ : Q ≠ 0)
    {u : W} (hu : ρ (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • u)
    (x : spinCGroup Q hQ₀)
    (ψ : eigenspace (canonicalSubmoduleAlgHom hQ h₀ h₂ hu (chirality Q o)) 1)
    (ψ' : eigenspace (ρ (chirality Q o)) 1)
    (hψ : ((ψ : e.canonicalSubmodule (ρ := ρ) u) : W) = ψ') :
    ((spinCGroupHalfSpinRep o (canonicalSubmoduleAlgHom hQ h₀ h₂ hu) 1 hQ₀ x ψ :
        e.canonicalSubmodule (ρ := ρ) u) : W) =
      (spinCGroupHalfSpinRep o ρ 1 hQ₀ x ψ' : W) := by
  obtain ⟨⟨s, z⟩, rfl⟩ := spinCGroup.mk_surjective Q hQ₀ x
  rw [spinCGroupHalfSpinRep_mk, spinCGroupHalfSpinRep_mk, spinCHalfSpinRep_apply,
    spinCHalfSpinRep_apply, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
    Submodule.coe_smul, Submodule.coe_smul, coe_halfSpinRep_apply, coe_halfSpinRep_apply,
    coe_canonicalSubmoduleAlgHom_apply, hψ]

/-- An element $`x \in \operatorname{Spin}^c(4)` whose rotation commutes with {lean}`J` scales a
nonzero $`-2i`-eigenvector $`u \in W^+(o)` by some complex scalar $`c`. -/
private theorem exists_smul_of_mem_unitaryGroup {e : OrthonormalBasis (Fin 4) ℝ V}
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hQ₀ : Q ≠ 0)
    {u : eigenspace (ρ (chirality Q o)) 1} (hu₀ : (u : W) ≠ 0)
    (hu : ρ (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • (u : W))
    {x : spinCGroup Q hQ₀}
    (hx : spinCGroup.toSpecialOrthogonal Q hQ₀ x ∈ J.unitaryGroup Q) :
    ∃ c : ℂ, (spinCGroupHalfSpinRep o ρ 1 hQ₀ x u : W) = c • (u : W) := by
  let B := canonicalSubmodulePositiveBasis hQ h₀ h₂ hu₀ hu
  have hB0 := coe_canonicalSubmodulePositiveBasis_zero hQ h₀ h₂ hu₀ hu
  have hB1 := coe_canonicalSubmodulePositiveBasis_one hQ h₀ h₂ hu₀ hu
  set c := B.repr (spinCGroupHalfSpinRep o (canonicalSubmoduleAlgHom hQ h₀ h₂ hu) 1 hQ₀ x (B 0)) 0
  set d := B.repr (spinCGroupHalfSpinRep o (canonicalSubmoduleAlgHom hQ h₀ h₂ hu) 1 hQ₀ x (B 0)) 1
  have hxu_eq : (spinCGroupHalfSpinRep o ρ 1 hQ₀ x u : W) =
      c • (u : W) + d • ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u) := by
    rw [← coe_spinCGroupHalfSpinRep_canonicalSubmoduleAlgHom hQ h₀ h₂ hQ₀ hu x (B 0) u hB0,
      ← B.sum_repr (spinCGroupHalfSpinRep o _ 1 hQ₀ x (B 0)), Fin.sum_univ_two]
    simp [B, hB0, hB1, c, d]
  have hxu_ω : ρ (bivectorExterior Q J.kahlerForm) (spinCGroupHalfSpinRep o ρ 1 hQ₀ x u) =
      (-2 * Complex.I) • (spinCGroupHalfSpinRep o ρ 1 hQ₀ x u : W) := by
    have hcl := ι_apply_apply_spinCGroupHalfSpinRep hx
      (AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply hQ h₀ h₂ hu)
    simpa [mul_assoc] using
      AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply
        hQ h₀ h₂ (h₀ ▸ hcl (e 0)) (h₂ ▸ hcl (e 2))
  have hb₁ω : ρ (bivectorExterior Q J.kahlerForm) (ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u)) =
      (2 * Complex.I) • ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u) := by
    simpa using
      bivectorExterior_kahlerForm_apply_ι_apply_ι_apply_of_bivectorExterior_apply hQ h₀ h₂ hu
  have hb₁ne := e.map_ι_apply_map_ι_apply_ne_zero hQ ρ 0 2 hu₀
  rw [hxu_eq, map_add, map_smul, map_smul, hu, hb₁ω] at hxu_ω
  have hd : d = 0 := by
    have h2 : (4 * Complex.I * d) • ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u) = 0 := by
      linear_combination (norm := module) hxu_ω
    simpa [hb₁ne, Complex.I_ne_zero] using smul_eq_zero.1 h2
  exact ⟨c, by simpa [hd] using hxu_eq⟩

/-- Any $`x \in \operatorname{Spin}^c(4)` whose rotation commutes with {lean}`J` scales a nonzero
$`-2i`-eigenvector $`u \in W^+(o)` by some $`c : \mathbb{C}`, scales $`c(e_0) c(e_2) u` by
$`c \cdot \det g` (where $`g` is the matrix of the rotation in the frame {lean}`e`), and satisfies
$`c^2 \cdot \det g = \det x`. -/
private theorem exists_smul_and_det_of_mem_unitaryGroup {e : OrthonormalBasis (Fin 4) ℝ V}
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hQ₀ : Q ≠ 0)
    {u : eigenspace (ρ (chirality Q o)) 1} (hu₀ : (u : W) ≠ 0)
    (hu : ρ (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • (u : W))
    {x : spinCGroup Q hQ₀}
    (hx : spinCGroup.toSpecialOrthogonal Q hQ₀ x ∈ J.unitaryGroup Q) :
    let g := (AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂).symm ⟨_, hx⟩
    ∃ c : ℂ,
      (spinCGroupHalfSpinRep o ρ 1 hQ₀ x u : W) = c • (u : W) ∧
      (spinCGroupHalfSpinRep o ρ 1 hQ₀ x ⟨ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u),
          map_ι_apply_map_ι_apply_mem_eigenspace_chirality o u.property _ _⟩ : W) =
        (c * (g : Matrix (Fin 2) (Fin 2) ℂ).det) • ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u) ∧
      c ^ 2 * (g : Matrix (Fin 2) (Fin 2) ℂ).det = (spinCGroup.det Q hQ₀ x : ℂ) := by
  intro g
  let ρM := canonicalSubmoduleAlgHom hQ h₀ h₂ hu
  let B := canonicalSubmodulePositiveBasis hQ h₀ h₂ hu₀ hu
  have hM₂ : finrank ℂ (eigenspace (ρM (chirality Q o)) 1) = 2 := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have hB0 := coe_canonicalSubmodulePositiveBasis_zero hQ h₀ h₂ hu₀ hu
  have hB1 := coe_canonicalSubmodulePositiveBasis_one hQ h₀ h₂ hu₀ hu
  obtain ⟨c, hxu⟩ := exists_smul_of_mem_unitaryGroup hQ h₀ h₂ hQ₀ hu₀ hu hx
  have hAg : spinCGroup.toSpecialOrthogonal Q hQ₀ x =
      AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂ g :=
    (congrArg Subtype.val ((AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂).apply_symm_apply
      ⟨_, hx⟩)).symm
  have hb₁pos := map_ι_apply_map_ι_apply_mem_eigenspace_chirality o u.property (e 0) (e 2)
  have hxb₁ : (spinCGroupHalfSpinRep o ρ 1 hQ₀ x
      ⟨ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u), hb₁pos⟩ : W) =
      (c * (g : Matrix (Fin 2) (Fin 2) ℂ).det) • ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u) := by
    have h1 := ι_apply_spinCGroupHalfSpinRep_apply o ρ 1 hQ₀ x (e 2) u
    have h2 := ι_apply_spinCGroupHalfSpinRep_apply o ρ (-1) hQ₀ x (e 0)
      (halfSpinCliffordMul o ρ 1 (e 2) u)
    rw [coe_spinCGroupHalfSpinRep_apply_congr x (neg_neg (1 : ℂ))
      (ψ' := ⟨ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u), hb₁pos⟩) (by simp)] at h2
    rw [← h2, ← h1, hxu, map_smul, map_smul, hAg,
      ι_apply_ι_apply_unitaryGroupFrameEquiv hQ h₀ h₂ hu g, smul_smul]
  have hT0 : spinCGroupHalfSpinRep o ρM 1 hQ₀ x (B 0) = c • B 0 := by
    ext
    simpa [B, hB0] using (coe_spinCGroupHalfSpinRep_canonicalSubmoduleAlgHom
      hQ h₀ h₂ hQ₀ hu x (B 0) u hB0).trans hxu
  have hT1 : spinCGroupHalfSpinRep o ρM 1 hQ₀ x (B 1) =
      (c * (g : Matrix (Fin 2) (Fin 2) ℂ).det) • B 1 := by
    ext
    simpa [B, hB1] using (coe_spinCGroupHalfSpinRep_canonicalSubmoduleAlgHom
      hQ h₀ h₂ hQ₀ hu x (B 1) ⟨_, hb₁pos⟩ hB1).trans hxb₁
  have hdetM := det_spinCGroupHalfSpinRep o ρM 1 hQ₀ hQ hM₂ x
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two] at hdetM
  simp only [LinearMap.toMatrix_apply, hT0, hT1, map_smul, B.repr_self, Finsupp.single_eq_same,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne zero_ne_one,
    Finsupp.single_eq_of_ne one_ne_zero, mul_zero, sub_zero] at hdetM
  exact ⟨c, hxu, hxb₁, by linear_combination hdetM⟩

end InvariantSubmodule

/-- *The quaternionic frame lift fixes the canonical eigenspace* on every complex Clifford module
{lean}`W`, with no dimension, orientation, or Hermitian assumption: on any nonzero
$`-2i`-eigenvector of $`c_2(\omega)` in $`W^+`, {name}`OrthonormalBasis.spinCUnitary` of $`e`
applied to $`h` acts by a square root of unity, and every element of $`U(2)` is a square. -/
@[simp]
theorem spinCUnitary_mem_canonicalLineFixingSubgroup {e : OrthonormalBasis (Fin 4) ℝ V}
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hQ₀ : Q ≠ 0)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    e.spinCUnitary hQ hQ₀ g ∈ canonicalLineFixingSubgroup o ρ J hQ₀ := by
  obtain ⟨h, rfl⟩ := Matrix.UnitaryGroup.isSquare g
  intro u hu
  by_cases hu₀ : (u : W) = 0
  · have h0 : u = 0 := Subtype.ext hu₀
    simp [h0]
  have hrot := e.toSpecialOrthogonal_spinCUnitary_eq_unitaryGroupFrameEquiv hQ hQ₀ h₀ h₂ h
  have hx : spinCGroup.toSpecialOrthogonal Q hQ₀ (e.spinCUnitary hQ hQ₀ h) ∈ J.unitaryGroup Q :=
    hrot ▸ (AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂ h).property
  obtain ⟨c, hcu, -, hdet⟩ :=
    exists_smul_and_det_of_mem_unitaryGroup hQ h₀ h₂ hQ₀ hu₀ hu hx
  have hg : (AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂).symm ⟨_, hx⟩ = h := by
    apply (AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂).injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext hrot
  rw [hg, e.det_spinCUnitary hQ hQ₀, Matrix.UnitaryGroup.coe_detCircle] at hdet
  have hdet0 : (h : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [← Matrix.UnitaryGroup.coe_detCircle]
    exact Circle.coe_ne_zero _
  have hc2 : c ^ 2 = 1 := (mul_eq_right₀ hdet0).1 hdet
  have hcu' : spinCGroupHalfSpinRep o ρ 1 hQ₀ (e.spinCUnitary hQ hQ₀ h) u = c • u :=
    Subtype.ext hcu
  rw [map_mul, map_mul, mul_apply_eq_comp, hcu', map_smul, hcu', smul_smul, ← sq, hc2, one_smul]

/-- *The unitary lift of $`\mathbb{R}^4` fixes the canonical eigenspace of the model.* Let {lean}`J`
be the complex structure of {lean}`V` corresponding to {lean}`J₀` under the frame {lean}`b`. Then,
read on {lean}`V` through {lean}`b`, the coordinate lift {forward_lean}`TauCeti.unitarySpinCLift g`
acts trivially on the $`-2i`-eigenspace of $`c_2(\omega)` in the positive half-spinors of every
complex Clifford module, Taubes's canonical line. -/
theorem realSpinCGroupHom_unitarySpinCLift_mem_canonicalLineFixingSubgroup
    {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
    (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
    (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (b : OrthonormalBasis (Fin 4) ℝ V)
    (hJ : ∀ w, J (b.repr.symm w) =
      b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w)) (hQ₀ : Q ≠ 0)
    (g : Subgroup.centralizer {J₀}) :
    b.realSpinCGroupHom hQ (nondegenerate_realCliffordForm 4 0).ne_zero hQ₀
        (unitarySpinCLift hJ₀ e h₀ h₂ g) ∈
      canonicalLineFixingSubgroup o ρ J hQ₀ := by
  rw [realSpinCGroupHom_unitarySpinCLift hJ₀ e h₀ h₂ hQ hQ₀ b g]
  exact spinCUnitary_mem_canonicalLineFixingSubgroup hQ (by simp [hJ, h₀]) (by simp [hJ, h₂]) hQ₀ _

/-- *Every unitary rotation lifts to the subgroup fixing the canonical eigenspace*, on every complex
Clifford module {lean}`W`: in any unitary frame $`e`, the quaternionic lift
{name}`OrthonormalBasis.spinCUnitary` of $`e` provides the lift. -/
theorem exists_mem_canonicalLineFixingSubgroup_toSpecialOrthogonal_eq_of_mem_unitaryGroup
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (hQ₀ : Q ≠ 0)
    {A : TauCeti.QuadraticMap.specialOrthogonalGroup Q} (hA : A ∈ J.unitaryGroup Q) :
    ∃ x ∈ canonicalLineFixingSubgroup o ρ J hQ₀, spinCGroup.toSpecialOrthogonal Q hQ₀ x = A := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  set g := (AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂).symm ⟨A, hA⟩
  refine ⟨e.spinCUnitary hQ hQ₀ g,
    spinCUnitary_mem_canonicalLineFixingSubgroup hQ h₀ h₂ hQ₀ g, ?_⟩
  rw [e.toSpecialOrthogonal_spinCUnitary_eq_unitaryGroupFrameEquiv hQ hQ₀ h₀ h₂ g]
  exact congrArg Subtype.val
    ((AlmostComplexStructure.unitaryGroupFrameEquiv hQ h₀ h₂).apply_symm_apply ⟨A, hA⟩)

/-- *The determinant character is the action on the $`2i`-eigenspace.* An element {lean}`x` of
$`\operatorname{Spin}^c(4)` fixing the $`-2i`-eigenspace of $`c_2(\omega)` in $`W^+` acts on the
$`2i`-eigenspace of $`c_2(\omega)` in $`W^+` by its determinant character $`\det x`, on every
complex Clifford module {lean}`W` (when {lean}`J` induces the orientation {lean}`o`, these two
eigenspaces are complementary in $`W^+`). -/
theorem
    spinCGroupHalfSpinRep_apply_eq_det_smul_of_mem_canonicalLineFixingSubgroup_of_bivectorExterior
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (hQ₀ : Q ≠ 0)
    {x : spinCGroup Q hQ₀} (hx : x ∈ canonicalLineFixingSubgroup o ρ J hQ₀)
    {β : eigenspace (ρ (chirality Q o)) 1}
    (hβ : ρ (bivectorExterior Q J.kahlerForm) β = (2 * Complex.I) • (β : W)) :
    spinCGroupHalfSpinRep o ρ 1 hQ₀ x β = (spinCGroup.det Q hQ₀ x : ℂ) • β := by
  by_cases hβ₀ : (β : W) = 0
  · have h0 : β = 0 := Subtype.ext hβ₀
    simp [h0]
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  let u : eigenspace (ρ (chirality Q o)) 1 :=
    ⟨ρ (ι Q (e 0)) (ρ (ι Q (e 2)) β),
      map_ι_apply_map_ι_apply_mem_eigenspace_chirality o β.property _ _⟩
  have hu_coe : (u : W) = ρ (ι Q (e 0)) (ρ (ι Q (e 2)) β) := rfl
  have hu₀ : (u : W) ≠ 0 := e.map_ι_apply_map_ι_apply_ne_zero hQ ρ 0 2 hβ₀
  have hu : ρ (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • (u : W) := by
    simpa [hu_coe] using
      bivectorExterior_kahlerForm_apply_ι_apply_ι_apply_of_bivectorExterior_apply hQ h₀ h₂ hβ
  have hxu : spinCGroupHalfSpinRep o ρ 1 hQ₀ x u = u := hx u hu
  have hxA := toSpecialOrthogonal_mem_unitaryGroup_of_fixed_ne_zero hQ h₀ h₂ hu₀ hu hxu
  obtain ⟨c, hcu, hcb₁, hdet⟩ :=
    exists_smul_and_det_of_mem_unitaryGroup hQ h₀ h₂ hQ₀ hu₀ hu hxA
  have hc : c = 1 := by
    have h1 : (c - 1) • (u : W) = 0 := by rw [sub_smul, ← hcu, hxu, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hu₀)
  have hnegβ : ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u) = -(β : W) := by
    rw [hu_coe, e.map_ι_apply_map_ι_apply_comm hQ ρ (i := 2) (j := 0) (by decide), map_neg,
      e.map_ι_apply_map_ι_apply hQ ρ, e.map_ι_apply_map_ι_apply hQ ρ, neg_neg]
  have hsub : (⟨ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u),
      map_ι_apply_map_ι_apply_mem_eigenspace_chirality o u.property _ _⟩ :
      eigenspace (ρ (chirality Q o)) 1) = -β := Subtype.ext hnegβ
  rw [hc, one_pow, one_mul] at hdet
  rw [hc, one_mul, hdet, hsub, map_neg, Submodule.coe_neg, hnegβ, smul_neg] at hcb₁
  exact Subtype.ext (neg_injective hcb₁)

end FixingSubgroup

/-! ### Charge conjugation -/

section ChargeConjugation

open scoped ComplexConjugate

variable {J : AlmostComplexStructure V} {W' : Type*} [AddCommGroup W'] [Module ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'} (j : W ≃ₗ⋆[ℂ] W')
  (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))

include hj in
/-- A conjugate-linear Clifford intertwiner $`j : W \simeq W'` carries a positive half-spinor of
{lean}`W'` in the {lean}`μ`-eigenspace of $`c_2(\omega)` back to a positive half-spinor of {lean}`W`
in the {lean}`conj μ`-eigenspace. -/
private theorem exists_symm_apply_eq_of_bivectorExterior_apply {μ : ℂ}
    {β : eigenspace (ρ' (chirality Q o)) 1}
    (hβ : ρ' (bivectorExterior Q J.kahlerForm) β = μ • (β : W')) :
    ∃ ψ : eigenspace (ρ (chirality Q o)) 1, (ψ : W) = j.symm β ∧
      ρ (bivectorExterior Q J.kahlerForm) ψ = conj μ • (ψ : W) := by
  have hj' : ∀ v w, j.symm (ρ' (ι Q v) w) = ρ (ι Q v) (j.symm w) := fun v w ↦ by
    rw [j.symm_apply_eq, hj, j.apply_symm_apply]
  have hmem := map_mem_eigenspace_chirality (fun r ↦ Complex.conj_ofReal r)
    (U := j.symm.toLinearMap) hj' β.property
  rw [map_one] at hmem
  refine ⟨⟨j.symm β, hmem⟩, rfl, ?_⟩
  have h := map_apply_of_forall_ιₛₗ (fun r ↦ Complex.conj_ofReal r)
    (U := j.symm.toLinearMap) hj' (bivectorExterior Q J.kahlerForm) β
  simp only [LinearEquiv.coe_toLinearMap, hβ, map_smulₛₗ] at h
  exact h.symm

include hj in
/-- *The charge conjugate of an element fixing the $`-2i`-eigenspace fixes the $`2i`-eigenspace.*
Let $`j : W \to W'` be a conjugate-linear isomorphism of Clifford modules commuting with Clifford
multiplication. If $`x \in \operatorname{Spin}^c(4)` fixes the $`-2i`-eigenspace of $`c_2(\omega)`
in $`W^+`, then its charge conjugate {name}`CliffordAlgebra.spinCGroup.chargeConj` applied to $`x`
fixes the $`2i`-eigenspace of $`c_2(\omega)` in $`W'^+`: {lean}`j` exchanges the two eigenspaces and
intertwines {lean}`x` with its charge conjugate (when {lean}`J` induces the orientation {lean}`o`,
these two eigenspaces are complementary in $`W^+` and $`W'^+`). -/
theorem spinCGroupHalfSpinRep_chargeConj_apply_eq_self_of_mem_canonicalLineFixingSubgroup
    (hQ₀ : Q ≠ 0) {x : spinCGroup Q hQ₀} (hx : x ∈ canonicalLineFixingSubgroup o ρ J hQ₀)
    {β : eigenspace (ρ' (chirality Q o)) 1}
    (hβ : ρ' (bivectorExterior Q J.kahlerForm) β = (2 * Complex.I) • (β : W')) :
    spinCGroupHalfSpinRep o ρ' 1 hQ₀ (spinCGroup.chargeConj Q hQ₀ x) β = β := by
  obtain ⟨ψ, hψj, hψ⟩ := exists_symm_apply_eq_of_bivectorExterior_apply j hj hβ
  have hψ' : ρ (bivectorExterior Q J.kahlerForm) ψ = (-2 * Complex.I) • (ψ : W) := by
    simpa [map_ofNat] using hψ
  refine Subtype.ext ?_
  rw [← map_coe_spinCGroupHalfSpinRep_apply o ρ 1 hQ₀ (j := j.toLinearMap) hj x (ψ := ψ) (ψ' := β)
    (by simp [hψj]), hx ψ hψ']
  simp [hψj]

include hj in
/-- *The charge conjugate of an element fixing the $`-2i`-eigenspace acts on the $`-2i`-eigenspace
by the inverse determinant.* Let $`j : W \to W'` be a conjugate-linear isomorphism of Clifford
modules commuting with Clifford multiplication. If $`x \in \operatorname{Spin}^c(4)` fixes the
$`-2i`-eigenspace of $`c_2(\omega)` in $`W^+`, then {name}`CliffordAlgebra.spinCGroup.chargeConj`
applied to $`x` acts on the $`-2i`-eigenspace of $`c_2(\omega)` in $`W'^+` by $`(\det x)^{-1}`, the
conjugate of the scalar $`\det x` by which {lean}`x` acts on the $`2i`-eigenspace of $`W^+`. By
{name}`spinCGroupHalfSpinRep_chargeConj_apply_eq_self_of_mem_canonicalLineFixingSubgroup`, it fixes
the $`2i`-eigenspace of $`W'^+`. When {lean}`J` induces the orientation {lean}`o` and $`W^+` has
complex dimension two (so $`W'^+` is the direct sum of these two eigenlines), the charge conjugate
of the canonical lift acts on $`W'^+` as on $`K \oplus \Lambda^{0,0}`, with
$`K = (\Lambda^{0,2})^{-1}`: the canonical representation $`\Lambda^{0,0} \oplus \Lambda^{0,2}`
tensored with $`K`. -/
theorem spinCGroupHalfSpinRep_chargeConj_apply_eq_inv_det_smul_of_mem_canonicalLineFixingSubgroup
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (hQ₀ : Q ≠ 0)
    {x : spinCGroup Q hQ₀} (hx : x ∈ canonicalLineFixingSubgroup o ρ J hQ₀)
    {u : eigenspace (ρ' (chirality Q o)) 1}
    (hu : ρ' (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • (u : W')) :
    spinCGroupHalfSpinRep o ρ' 1 hQ₀ (spinCGroup.chargeConj Q hQ₀ x) u =
      (((spinCGroup.det Q hQ₀ x)⁻¹ : Circle) : ℂ) • u := by
  obtain ⟨ψ, hψj, hψ⟩ := exists_symm_apply_eq_of_bivectorExterior_apply j hj hu
  have hψ' : ρ (bivectorExterior Q J.kahlerForm) ψ = (2 * Complex.I) • (ψ : W) := by
    simpa [map_ofNat] using hψ
  refine Subtype.ext ?_
  rw [← map_coe_spinCGroupHalfSpinRep_apply o ρ 1 hQ₀ (j := j.toLinearMap) hj x (ψ := ψ) (ψ' := u)
    (by simp [hψj]),
    spinCGroupHalfSpinRep_apply_eq_det_smul_of_mem_canonicalLineFixingSubgroup_of_bivectorExterior
      hQ hJ hQ₀ hx hψ']
  simp [hψj, ← Circle.coe_inv_eq_conj]

end ChargeConjugation

/-! ### The canonical lift -/

section Lift

variable [Nontrivial W] {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
  (ho : J.orientation Fact.out = o) (hQ₀ : Q ≠ 0)

include hQ hJ ho in
/-- *An element fixing the canonical eigenspace rotates {lean}`V` complex linearly*: its rotation
commutes with {lean}`J`. -/
theorem toSpecialOrthogonal_mem_unitaryGroup_of_mem_canonicalLineFixingSubgroup
    {x : spinCGroup Q hQ₀} (hx : x ∈ canonicalLineFixingSubgroup o ρ J hQ₀) :
    spinCGroup.toSpecialOrthogonal Q hQ₀ x ∈ J.unitaryGroup Q := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  obtain ⟨u, hu₀, hu⟩ := exists_ne_zero_bivectorExterior_apply (ρ := ρ) hQ hJ ho
  exact toSpecialOrthogonal_mem_unitaryGroup_of_fixed_ne_zero hQ h₀ h₂ hu₀ hu (hx u hu)

include hQ hJ ho in
/-- *Only the identity fixes the canonical eigenspace and acts trivially on {lean}`V`*: the kernel
of the rotation homomorphism is the twisting circle, which acts on the canonical eigenspace by
scalars. -/
theorem eq_one_of_mem_canonicalLineFixingSubgroup_of_toSpecialOrthogonal_eq_one
    {x : spinCGroup Q hQ₀} (hx : x ∈ canonicalLineFixingSubgroup o ρ J hQ₀)
    (h1 : spinCGroup.toSpecialOrthogonal Q hQ₀ x = 1) : x = 1 := by
  have hQn : Q.Nondegenerate := QuadraticForm.nondegenerate_of_eq_neg_norm_sq hQ
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  -- The kernel of the rotation homomorphism is the twisting circle.
  obtain ⟨w, rfl⟩ : ∃ w : Circle, spinCGroup.ofCircle Q hQ₀ w = x := by
    obtain ⟨⟨s, z⟩, rfl⟩ := spinCGroup.mk_surjective Q hQ₀ x
    rw [spinCGroup.toSpecialOrthogonal_mk] at h1
    rcases (mem_ker_spinToSpecialOrthogonal_iff Q hQn s).1 h1 with rfl | rfl
    · exact ⟨z, by rw [← spinCGroup.ofSpin_mul_ofCircle, map_one, one_mul]⟩
    · exact ⟨-1 * z, by rw [← spinCGroup.ofSpin_mul_ofCircle, spinCGroup.ofSpin_negOne, map_mul]⟩
  -- It acts on a nonzero vector of the canonical eigenspace by `w`.
  obtain ⟨u, hu₀, hu⟩ := exists_ne_zero_bivectorExterior_apply (ρ := ρ) hQ hJ ho
  have h := congrArg Subtype.val (hx u hu)
  rw [spinCGroupHalfSpinRep_ofCircle, LinearMap.smul_apply, one_apply_eq_self,
    Submodule.coe_smul] at h
  have hw : (w : ℂ) = 1 := by
    have h' : ((w : ℂ) - 1) • (u : W) = 0 := by rw [sub_smul, h, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hu₀)
  rw [Circle.coe_eq_one.1 hw, map_one]

/-- *The subgroup fixing the canonical eigenspace is the unitary group*: the rotation homomorphism
$`\operatorname{Spin}^c(4) \to \operatorname{SO}(4)` restricts to an isomorphism from the subgroup
fixing the canonical eigenspace onto the rotations commuting with {lean}`J`. -/
def canonicalLineFixingSubgroupEquiv :
    canonicalLineFixingSubgroup o ρ J hQ₀ ≃* J.unitaryGroup Q :=
  MulEquiv.ofBijective (((spinCGroup.toSpecialOrthogonal Q hQ₀).comp
      (canonicalLineFixingSubgroup o ρ J hQ₀).subtype).codRestrict (J.unitaryGroup Q)
        fun x ↦ toSpecialOrthogonal_mem_unitaryGroup_of_mem_canonicalLineFixingSubgroup
          hQ hJ ho hQ₀ x.property) <| by
    refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ Subtype.ext ?_, fun A ↦ ?_⟩
    · exact eq_one_of_mem_canonicalLineFixingSubgroup_of_toSpecialOrthogonal_eq_one hQ hJ ho
        hQ₀ x.property (congrArg Subtype.val hx)
    · obtain ⟨x, hx, hxA⟩ :=
        exists_mem_canonicalLineFixingSubgroup_toSpecialOrthogonal_eq_of_mem_unitaryGroup
          (ρ := ρ) hQ hJ hQ₀ A.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxA⟩

/-- The isomorphism {name}`canonicalLineFixingSubgroupEquiv` is the rotation homomorphism. -/
@[simp]
theorem coe_canonicalLineFixingSubgroupEquiv_apply
    (x : canonicalLineFixingSubgroup o ρ J hQ₀) :
    (canonicalLineFixingSubgroupEquiv hQ hJ ho hQ₀ x :
      TauCeti.QuadraticMap.specialOrthogonalGroup Q) = spinCGroup.toSpecialOrthogonal Q hQ₀ x :=
  (rfl)

variable (ρ) in
/-- *The canonical $`\operatorname{Spin}^c` lift of the unitary group*
$`U(V, J) \to \operatorname{Spin}^c(4)`: the inverse of the rotation homomorphism on the subgroup
fixing the canonical eigenspace. It lifts the inclusion $`U(V, J) \subseteq \operatorname{SO}(4)`
({forward}`toSpecialOrthogonal_unitaryLift`) and is characterized among such lifts by acting
trivially on the canonical eigenspace ({forward}`eq_unitaryLift_iff`); its determinant character is
the scalar by which it acts on the complementary $`2i`-eigenspace
({name}`spinCGroupHalfSpinRep_apply_eq_det_smul_of_mem_canonicalLineFixingSubgroup_of_bivectorExterior`).
-/
def unitaryLift : J.unitaryGroup Q →* spinCGroup Q hQ₀ :=
  (canonicalLineFixingSubgroup o ρ J hQ₀).subtype.comp
    (canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀).symm.toMonoidHom

/-- The canonical lift fixes the canonical eigenspace. -/
@[simp]
theorem unitaryLift_mem_canonicalLineFixingSubgroup (A : J.unitaryGroup Q) :
    unitaryLift ρ hQ hJ ho hQ₀ A ∈ canonicalLineFixingSubgroup o ρ J hQ₀ :=
  ((canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀).symm A).property

/-- *The canonical lift lifts the inclusion $`U(V, J) \subseteq \operatorname{SO}(4)`*: the rotation
of {lean}`unitaryLift ρ hQ hJ ho hQ₀ A` is {lean}`A`. -/
@[simp]
theorem toSpecialOrthogonal_unitaryLift (A : J.unitaryGroup Q) :
    spinCGroup.toSpecialOrthogonal Q hQ₀ (unitaryLift ρ hQ hJ ho hQ₀ A) = A :=
  congrArg Subtype.val
    ((canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀).apply_symm_apply A)

/-- *Characterization of the canonical lift*: {lean}`x` is the canonical lift of {lean}`A` exactly
when it fixes the canonical eigenspace and has rotation {lean}`A`. -/
theorem eq_unitaryLift_iff {x : spinCGroup Q hQ₀} {A : J.unitaryGroup Q} :
    x = unitaryLift ρ hQ hJ ho hQ₀ A ↔
      x ∈ canonicalLineFixingSubgroup o ρ J hQ₀ ∧ spinCGroup.toSpecialOrthogonal Q hQ₀ x = A := by
  refine ⟨fun h ↦ h ▸ ⟨unitaryLift_mem_canonicalLineFixingSubgroup hQ hJ ho hQ₀ A,
    toSpecialOrthogonal_unitaryLift hQ hJ ho hQ₀ A⟩, fun ⟨hx, hxA⟩ ↦ ?_⟩
  have h := (canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀).symm_apply_apply ⟨x, hx⟩
  have hA : canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀ ⟨x, hx⟩ = A :=
    Subtype.ext hxA
  rw [hA] at h
  exact (congrArg Subtype.val h).symm

/-- An element fixing the canonical eigenspace is the canonical lift of its rotation. -/
@[simp]
theorem unitaryLift_toSpecialOrthogonal_of_mem_canonicalLineFixingSubgroup {x : spinCGroup Q hQ₀}
    (hx : x ∈ canonicalLineFixingSubgroup o ρ J hQ₀) :
    unitaryLift ρ hQ hJ ho hQ₀
        ⟨spinCGroup.toSpecialOrthogonal Q hQ₀ x,
          toSpecialOrthogonal_mem_unitaryGroup_of_mem_canonicalLineFixingSubgroup
            hQ hJ ho hQ₀ hx⟩ = x :=
  ((eq_unitaryLift_iff hQ hJ ho hQ₀).2 ⟨hx, rfl⟩).symm

/-- *The canonical lift acts on the negative half-spinors as {lean}`A` acts on {lean}`V`.* For
{lean}`u` in the canonical eigenspace, the map $`v \mapsto c(v) u` from {lean}`V` to the negative
half-spinors intertwines {lean}`A` with the action of its canonical lift. -/
theorem spinCGroupHalfSpinRep_unitaryLift_halfSpinCliffordMul
    {u : eigenspace (ρ (chirality Q o)) 1}
    (hu : ρ (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • (u : W))
    (A : J.unitaryGroup Q) (v : V) :
    spinCGroupHalfSpinRep o ρ (-1) hQ₀ (unitaryLift ρ hQ hJ ho hQ₀ A)
        (halfSpinCliffordMul o ρ 1 v u) =
      halfSpinCliffordMul o ρ 1
        (((A : TauCeti.QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V) v) u := by
  have hxu := unitaryLift_mem_canonicalLineFixingSubgroup (ρ := ρ) hQ hJ ho hQ₀ A u hu
  have h := ι_apply_spinCGroupHalfSpinRep_apply o ρ 1 hQ₀ (unitaryLift ρ hQ hJ ho hQ₀ A) v u
  rw [hxu, toSpecialOrthogonal_unitaryLift] at h
  exact Subtype.ext (by simpa using h.symm)

/-- *The canonical lift on products $`c(v) c(w) u`*: for {lean}`u` in the canonical eigenspace, the
canonical lift of {lean}`A` sends the positive half-spinor $`c(v) c(w) u` to $`c(A v) c(A w) u`. -/
theorem coe_spinCGroupHalfSpinRep_unitaryLift_apply_of_coe_eq
    {u : eigenspace (ρ (chirality Q o)) 1}
    (hu : ρ (bivectorExterior Q J.kahlerForm) u = (-2 * Complex.I) • (u : W))
    (A : J.unitaryGroup Q) {v w : V} {φ : eigenspace (ρ (chirality Q o)) 1}
    (hφ : (φ : W) = ρ (ι Q v) (ρ (ι Q w) u)) :
    (spinCGroupHalfSpinRep o ρ 1 hQ₀ (unitaryLift ρ hQ hJ ho hQ₀ A) φ : W) =
      ρ (ι Q (((A : TauCeti.QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V) v))
        (ρ (ι Q (((A : TauCeti.QuadraticMap.specialOrthogonalGroup Q) : V ≃ₗ[ℝ] V) w)) u) := by
  have h := ι_apply_spinCGroupHalfSpinRep_apply o ρ (-1) hQ₀
    (unitaryLift ρ hQ hJ ho hQ₀ A) v (halfSpinCliffordMul o ρ 1 w u)
  rw [toSpecialOrthogonal_unitaryLift,
    spinCGroupHalfSpinRep_unitaryLift_halfSpinCliffordMul hQ hJ ho hQ₀ hu A,
    coe_halfSpinCliffordMul_apply_apply] at h
  rw [h]
  exact coe_spinCGroupHalfSpinRep_apply_congr _ (neg_neg 1).symm (by simp [hφ])

end Lift

/-! ### The frame model, complex determinant, and circle lift -/

section FrameModel

open scoped _root_.Matrix
open AlmostComplexStructure (unitaryGroupFrameEquiv complexCoords_unitaryGroupFrameEquiv_apply)

variable [Nontrivial W] {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)

/-- *The frame model of the canonical lift.* The canonical lift of
$`\operatorname{unitaryGroupFrameEquiv}(g)` is {name}`OrthonormalBasis.spinCUnitary` of $`e` applied
to $`g`: in the complex coordinates of any unitary frame {lean}`e`, {name}`unitaryLift` agrees with
the quaternionic lift {name}`OrthonormalBasis.spinCUnitary` of $`U(2)`, which needs no spin module.
-/
theorem unitaryLift_unitaryGroupFrameEquiv {e : OrthonormalBasis (Fin 4) ℝ V}
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (ho : J.orientation Fact.out = o) (hQ₀ : Q ≠ 0)
    (g : Matrix.unitaryGroup (Fin 2) ℂ) :
    unitaryLift ρ hQ (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) ho hQ₀
        (unitaryGroupFrameEquiv hQ h₀ h₂ g) =
      e.spinCUnitary hQ hQ₀ g :=
  ((eq_unitaryLift_iff (ρ := ρ) hQ _ ho hQ₀).2
    ⟨spinCUnitary_mem_canonicalLineFixingSubgroup hQ h₀ h₂ hQ₀ g,
      e.toSpecialOrthogonal_spinCUnitary_eq_unitaryGroupFrameEquiv hQ hQ₀ h₀ h₂ g⟩).symm

/-- *The canonical lift in a unitary frame.* The canonical lift of a rotation {lean}`A` in
$`U(V, J)` is the frame model {lean}`e.spinCUnitary` of its matrix
{lean}`(unitaryGroupFrameEquiv hQ h₀ h₂).symm A` in the complex coordinates of {lean}`e`. -/
theorem unitaryLift_eq_spinCUnitary {e : OrthonormalBasis (Fin 4) ℝ V}
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (ho : J.orientation Fact.out = o) (hQ₀ : Q ≠ 0)
    (A : J.unitaryGroup Q) :
    unitaryLift ρ hQ (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) ho hQ₀ A =
      e.spinCUnitary hQ hQ₀ ((unitaryGroupFrameEquiv hQ h₀ h₂).symm A) := by
  rw [← unitaryLift_unitaryGroupFrameEquiv (ρ := ρ) hQ h₀ h₂ ho hQ₀, MulEquiv.apply_symm_apply]

/-- *The canonical lift restricts to {name}`spinCCircle` on the complex line
$`\langle e_2, e_3\rangle`*: the canonical lift of the rotation of $`\langle e_2, e_3\rangle` by
{lean}`z` is $`\operatorname{spinCCircle}(z)`, the $`\operatorname{Spin}^c` lift of the rotations of
that oriented plane. -/
theorem unitaryLift_toSpecialOrthogonal_spinCCircle {e : OrthonormalBasis (Fin 4) ℝ V}
    (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (ho : J.orientation Fact.out = o) (hQ₀ : Q ≠ 0)
    (z : Circle) :
    unitaryLift ρ hQ (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) ho hQ₀
        ⟨spinCGroup.toSpecialOrthogonal Q hQ₀ (spinCCircle Q hQ₀ (e 2) (e 3)
            (e.isOrtho_apply hQ (by decide)) (e.map_apply_mul_map_apply hQ 2 3) z),
          toSpecialOrthogonal_mem_unitaryGroup_of_mem_canonicalLineFixingSubgroup
            hQ (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) ho hQ₀
            (spinCCircle_mem_canonicalLineFixingSubgroup (ρ := ρ) hQ h₀ h₂ hQ₀ z)⟩ =
      spinCCircle Q hQ₀ (e 2) (e 3) (e.isOrtho_apply hQ (by decide))
        (e.map_apply_mul_map_apply hQ 2 3) z :=
  unitaryLift_toSpecialOrthogonal_of_mem_canonicalLineFixingSubgroup (ρ := ρ)
    hQ (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) ho hQ₀
    (spinCCircle_mem_canonicalLineFixingSubgroup hQ h₀ h₂ hQ₀ z)

/-- *The determinant character of the canonical lift is the complex determinant.* The canonical
$`\operatorname{Spin}^c` lift of a unitary rotation {lean}`A` of $`(V, J)` has determinant character
$`\det_{\mathbb{C}} A`, the determinant of {lean}`A` as a $`\mathbb{C}`-linear map of the complex
vector space $`(V, J)`. At the level of structure groups, this says that the determinant line of the
canonical $`\operatorname{Spin}^c` structure of an almost Hermitian four-manifold is the
anticanonical line $`K^{-1} = \Lambda^2_{\mathbb{C}}(T X, J)`. -/
theorem det_unitaryLift (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (ho : J.orientation Fact.out = o)
    (hQ₀ : Q ≠ 0) (A : J.unitaryGroup Q) :
    letI := J.complexModule
    (spinCGroup.det Q hQ₀ (unitaryLift ρ hQ hJ ho hQ₀ A) : ℂ) =
      LinearMap.det
        (AlmostComplexStructure.isComplexLinearMap_of_mem_unitaryGroup
            A.property).toComplexLinearMap := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  let := J.complexModule
  have := J.complexModule_isScalarTower
  set g := (unitaryGroupFrameEquiv hQ h₀ h₂).symm A
  let C := (AlmostComplexStructure.basisOfOrthonormalBasisFinFour h₀ h₂).equivFun
  rw [unitaryLift_eq_spinCUnitary (ρ := ρ) hQ h₀ h₂ ho hQ₀ A, e.det_spinCUnitary hQ hQ₀,
    Matrix.UnitaryGroup.coe_detCircle, ← Matrix.det_mulVecLin, ← LinearMap.det_conj _ C.symm]
  congr 1
  refine LinearMap.ext fun v ↦ C.injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, IsComplexLinearMap.toComplexLinearMap_apply,
    Matrix.mulVecLin_apply]
  rw [AlmostComplexStructure.basisOfOrthonormalBasisFinFour_equivFun_apply,
    AlmostComplexStructure.basisOfOrthonormalBasisFinFour_equivFun_apply]
  have hAg : (unitaryGroupFrameEquiv hQ h₀ h₂ g :
      TauCeti.QuadraticMap.specialOrthogonalGroup Q) = A :=
    congrArg Subtype.val ((unitaryGroupFrameEquiv hQ h₀ h₂).apply_symm_apply A)
  rw [← hAg]
  exact (complexCoords_unitaryGroupFrameEquiv_apply hQ h₀ h₂ g v).symm

end FrameModel

/-! ### Continuity of the canonical lift -/

section Continuity

variable [Nontrivial W] {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
  (ho : J.orientation Fact.out = o) (hQ₀ : Q ≠ 0)

/-- *The subgroup fixing the canonical eigenspace is the unitary group, as a topological group*: the
rotation homomorphism, as an isomorphism of topological groups from the subgroup of
$`\operatorname{Spin}^c(4)` fixing the canonical eigenspace onto $`U(V, J)`. Its underlying group
isomorphism is {name}`canonicalLineFixingSubgroupEquiv`. -/
def canonicalLineFixingSubgroupContinuousMulEquiv :
    canonicalLineFixingSubgroup o ρ J hQ₀ ≃ₜ* J.unitaryGroup Q :=
  have hneg : (-Q).PosDef := fun v hv ↦ by simpa [hQ] using pow_pos (norm_pos_iff.2 hv) 2
  have : CompactSpace (spinCGroup Q hQ₀) :=
    spinCGroup.compactSpace_of_posDef_or_negDef Q hQ₀ (Or.inr hneg)
  have : CompactSpace (canonicalLineFixingSubgroup o ρ J hQ₀) :=
    isCompact_iff_compactSpace.mp
      (isClosed_canonicalLineFixingSubgroup o ρ J hQ₀).isCompact
  have hc : Continuous (canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀) :=
    (((spinCGroup.continuous_toSpecialOrthogonal Q hQ₀).comp continuous_subtypeVal).subtype_mk _)
  { canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀ with
    continuous_toFun := hc
    continuous_invFun := hc.continuous_symm_of_equiv_compact_to_t2
      (f := (canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀).toEquiv) }

/-- The continuous isomorphism {name}`canonicalLineFixingSubgroupContinuousMulEquiv` is the rotation
homomorphism, as {name}`canonicalLineFixingSubgroupEquiv` is. -/
@[simp]
theorem canonicalLineFixingSubgroupContinuousMulEquiv_apply
    (x : canonicalLineFixingSubgroup o ρ J hQ₀) :
    canonicalLineFixingSubgroupContinuousMulEquiv hQ hJ ho hQ₀ x =
      canonicalLineFixingSubgroupEquiv hQ hJ ho hQ₀ x :=
  (rfl)

/-- The inverse of {name}`canonicalLineFixingSubgroupContinuousMulEquiv` is the inverse of
{name}`canonicalLineFixingSubgroupEquiv`. -/
@[simp]
theorem canonicalLineFixingSubgroupContinuousMulEquiv_symm_apply (A : J.unitaryGroup Q) :
    (canonicalLineFixingSubgroupContinuousMulEquiv (ρ := ρ) hQ hJ ho hQ₀).symm A =
      (canonicalLineFixingSubgroupEquiv (ρ := ρ) hQ hJ ho hQ₀).symm A :=
  (rfl)

/-- *The canonical lift is continuous*: $`U(V, J) \to \operatorname{Spin}^c(4)` is the inverse of
the continuous isomorphism {name}`canonicalLineFixingSubgroupContinuousMulEquiv`, followed by the
inclusion. -/
@[fun_prop]
theorem continuous_unitaryLift : Continuous (unitaryLift ρ hQ hJ ho hQ₀) :=
  continuous_subtypeVal.comp
    (canonicalLineFixingSubgroupContinuousMulEquiv (ρ := ρ) hQ hJ ho hQ₀).symm.continuous

variable (ρ) in
/-- *The canonical $`\operatorname{Spin}^c` lift of the unitary group, as a continuous homomorphism*
from $`U(V, J)` to $`\operatorname{Spin}^c(4)`. Continuity is what extending a principal bundle
along this structure group homomorphism requires. -/
def unitaryLiftContinuousMonoidHom : J.unitaryGroup Q →ₜ* spinCGroup Q hQ₀ where
  toMonoidHom := unitaryLift ρ hQ hJ ho hQ₀
  continuous_toFun := continuous_unitaryLift hQ hJ ho hQ₀

/-- The bundled continuous canonical lift is the canonical lift. -/
@[simp]
theorem unitaryLiftContinuousMonoidHom_apply (A : J.unitaryGroup Q) :
    unitaryLiftContinuousMonoidHom ρ hQ hJ ho hQ₀ A = unitaryLift ρ hQ hJ ho hQ₀ A :=
  (rfl)

end Continuity

end TauCeti.SeibergWitten
