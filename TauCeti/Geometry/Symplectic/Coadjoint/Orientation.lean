/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel
public import TauCeti.Geometry.Symplectic.AlmostComplex.Pi
public import TauCeti.Geometry.Symplectic.Coadjoint
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Geometry.Symplectic.Transport
import TauCeti.Data.SignType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kirillov–Kostant–Souriau orientation at a torus point

Let $`L` be a finite-dimensional real Lie algebra with a separating invariant bilinear form $`B` and
a root-plane decomposition $`L = t + \sum E_i`
({forward_lean}`TauCeti.IsRootPlaneDecomposition B t α E J`): on the plane $`E_i` every $`H \in t`
acts by $`\alpha_i(H) J_i`, for a $`B`-skew rotation $`J_i` with
$`J_i^2 = -1`, and $`B` is positive definite on each plane. For $`p \in t` let $`\nu = B p`. This
file computes the symplectic orientation of the Kirillov–Kostant–Souriau form
$`\omega_{\nu}([A], [C]) = \nu([A, C])` on the algebraic tangent model $`L / L_{\nu}` of the
coadjoint orbit through $`\nu` ({name}`Module.Dual.kksSymplecticForm`), rather than assuming that it
is a complex orientation.

* *The tangent model is the sum of the planes moved by $`p`.* The map $`u \mapsto [\sum u_i]` from
  the product of the planes $`E_i` with $`\alpha_i(p) \ne 0` to $`L / L_{\nu}` is a linear
  isomorphism ({name}`TauCeti.IsRootPlaneDecomposition.tangentModelEquiv`), in which the KKS form is
  $`\omega_{\nu}(u, v) = \sum \alpha_i(p) B(J_i u_i, v_i)`
  ({name}`TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv`). These algebraic facts hold
  over any linearly ordered field and are proved in
  {module}`TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel`.
* *The chamber complex structure.* Rotating the plane $`E_i` by
  $`\operatorname{sign}(\alpha_i(p)) J_i` defines an almost complex structure $`J_p` on
  $`L / L_{\nu}` ({forward}`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure`,
  {forward}`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk`). On each plane it reads
  $`p` only through the sign of $`\alpha_i(p)`, that is, through the Weyl chamber of $`p`.
* *The KKS form is compatible with it.* For $`u` in the product of the planes,
  $`\omega_{\nu}(u, J_p u) = \sum |\alpha_i(p)| B(u_i, u_i)`
  ({name}`TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv_sign_smul`), which is positive
  for $`u \ne 0` ({forward}`TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`), and
  $`\omega_{\nu}` is $`J_p`-invariant
  ({forward}`TauCeti.IsRootPlaneDecomposition.compatible_chamberComplexStructure`). Hence the KKS
  orientation of the tangent model is the complex orientation of $`J_p`
  ({forward}`TauCeti.IsRootPlaneDecomposition.orientation_kksSymplecticForm`).

So the KKS orientation is a complex orientation, but for the structure that turns each plane in the
direction of the sign of its root at $`p`. The fixed rotations $`J_i` of the decomposition give it
exactly on the planes with $`\alpha_i(p) > 0`, and in particular everywhere when $`p` lies in the
positive chamber of the decomposition, $`\alpha_i(p) > 0` for every plane that $`p` moves
({forward}`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk_of_pos`); on a plane with
$`\alpha_i(p) < 0` the KKS form tames $`-J_i` instead
({forward}`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk_of_neg`). This is the general
form, for every root-plane decomposition, of the computation for $`U(n)` in
{module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.Unitary`, where at
$`\langle\operatorname{diag}(s), \cdot\rangle` the KKS form is compatible with the structure turning
the root plane of each pair $`(j, k)` with $`s_k < s_j` by $`z \mapsto i z`
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Unitary")}`TauCeti.compatible_unitaryRootComplexStructure`).
For the projective space $`\mathbb{C}P^n`, an orbit of $`U(n + 1)` on a wall of the Weyl chamber,
the comparison with the complex orientation of the manifold is made in
{module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Orientation`.

## Main definitions

* {forward}`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure`: the almost complex structure
  $`J_p = \bigoplus \operatorname{sign}(\alpha_i(p)) J_i` on the tangent model.

## Main results

* {forward}`TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`,
  {forward}`TauCeti.IsRootPlaneDecomposition.compatible_chamberComplexStructure`: the KKS form tames
  $`J_p` and is compatible with it.
* {forward}`TauCeti.IsRootPlaneDecomposition.orientation_kksSymplecticForm`: the KKS orientation is
  the complex orientation of $`J_p`.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (the symplectic form of a coadjoint orbit).
* M. Audin, _Torus Actions on Symplectic Manifolds_, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits of compact groups and their complex structures).
-/

public section

open Module

namespace TauCeti

namespace IsRootPlaneDecomposition

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [Fintype ι]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : (i : ι) → Module.End ℝ (E i)}

/-! ### The chamber complex structure -/

/-- The rotation $`\operatorname{sign}(\alpha_i(p)) J_i` of a plane $`E_i` with
$`\alpha_i(p) \ne 0`. -/
private noncomputable def chamberPlaneRotation (hD : IsRootPlaneDecomposition B t α E J) (p : t)
    (i : {i // α i p ≠ 0}) : AlmostComplexStructure (E i) where
  toLinearMap := (SignType.sign (α i p) : ℝ) • J i
  square_neg := by
    ext v : 1
    simp [← mul_smul, coe_sign_mul_coe_sign_of_ne_zero i.property, (hD.isRootPlane i).apply_apply]

omit [FiniteDimensional ℝ L] [Fintype ι] in
/-- The plane rotation $`\operatorname{sign}(\alpha_i(p)) J_i` applied to a vector of $`E_i`. -/
private theorem chamberPlaneRotation_apply (hD : IsRootPlaneDecomposition B t α E J) (p : t)
    (i : {i // α i p ≠ 0}) (v : E i) :
    hD.chamberPlaneRotation p i v = (SignType.sign (α i p) : ℝ) • J i v :=
  rfl

/-- The rotation $`u \mapsto (\operatorname{sign}(\alpha_i(p)) J_i u_i)_i` of the product of the
planes with $`\alpha_i(p) \ne 0`. -/
private noncomputable def chamberRotation (hD : IsRootPlaneDecomposition B t α E J) (p : t) :
    AlmostComplexStructure ((i : {i // α i p ≠ 0}) → E i) :=
  AlmostComplexStructure.pi (hD.chamberPlaneRotation p)

/-- *The chamber complex structure* $`J_p` on the algebraic tangent model $`L / L_{\nu}` of the
coadjoint orbit through $`\nu = B p`, for $`p \in t` and a separating invariant form: it rotates the
class of a vector $`v` of a plane $`E_i` with $`\alpha_i(p) \ne 0` by
$`\operatorname{sign}(\alpha_i(p)) J_i`
({forward}`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk`). The KKS form tames it
({forward}`TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`). -/
noncomputable def chamberComplexStructure (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    AlmostComplexStructure (L ⧸ (lieAnnihilator ℝ L (B p)).toSubmodule) :=
  (hD.chamberRotation p).transport (hD.tangentModelEquiv hB hsep p)

/-- The chamber complex structure read in the planes: it rotates {lean}`u` to
$`(\operatorname{sign}(\alpha_i(p)) J_i u_i)_i`. -/
theorem chamberComplexStructure_tangentModelEquiv (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    (u : (i : {i // α i p ≠ 0}) → E i) :
    hD.chamberComplexStructure hB hsep p (hD.tangentModelEquiv hB hsep p u) =
      hD.tangentModelEquiv hB hsep p fun i ↦ (SignType.sign (α i p) : ℝ) • J i (u i) := by
  rw [chamberComplexStructure, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply]
  congr 1
  funext i
  rw [chamberRotation, AlmostComplexStructure.pi_apply, chamberPlaneRotation_apply]

/-- *The chamber complex structure on a root plane.* For a vector {lean}`v` of a plane $`E_i` with
$`\alpha_i(p) \ne 0`, $`J_p [v] = [\operatorname{sign}(\alpha_i(p)) J_i v]`. -/
theorem chamberComplexStructure_mk (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {i : ι} (hi : α i p ≠ 0)
    (v : E i) :
    hD.chamberComplexStructure hB hsep p (Submodule.Quotient.mk (v : L)) =
      Submodule.Quotient.mk ((SignType.sign (α i p) : ℝ) • (J i v : L)) := by
  classical
  rw [← hD.tangentModelEquiv_single hB hsep p ⟨i, hi⟩ v,
    chamberComplexStructure_tangentModelEquiv,
    funext (Pi.apply_single (fun (j : {i // α i p ≠ 0}) w ↦ (SignType.sign (α j p) : ℝ) • J j w)
      (by simp) ⟨i, hi⟩ v),
    tangentModelEquiv_single, Submodule.coe_smul]

/-- On a plane $`E_i` with $`\alpha_i(p) > 0`, the chamber complex structure is the rotation $`J_i`:
$`J_p [v] = [J_i v]`. -/
theorem chamberComplexStructure_mk_of_pos (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {i : ι} (hi : 0 < α i p)
    (v : E i) :
    hD.chamberComplexStructure hB hsep p (Submodule.Quotient.mk (v : L)) =
      Submodule.Quotient.mk (J i v : L) := by
  rw [hD.chamberComplexStructure_mk hB hsep p hi.ne' v, sign_pos hi, SignType.coe_one, one_smul]

/-- On a plane $`E_i` with $`\alpha_i(p) < 0`, the chamber complex structure is the reversed
rotation $`-J_i`: $`J_p [v] = [-J_i v]`. -/
theorem chamberComplexStructure_mk_of_neg (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {i : ι} (hi : α i p < 0)
    (v : E i) :
    hD.chamberComplexStructure hB hsep p (Submodule.Quotient.mk (v : L)) =
      Submodule.Quotient.mk (-(J i v : L)) := by
  rw [hD.chamberComplexStructure_mk hB hsep p hi.ne v, sign_neg hi, SignType.coe_neg_one,
    neg_one_smul]

/-- *The KKS form tames the chamber complex structure.* For $`p \in t` and a separating invariant
form, $`\omega_{\nu}(x, J_p x) > 0` for every nonzero $`x` of the tangent model $`L / L_{\nu}`,
$`\nu = B p`: in the planes, $`\omega_{\nu}(u, J_p u) = \sum |\alpha_i(p)| B(u_i, u_i)`. -/
theorem tames_chamberComplexStructure (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    (Dual.kksSymplecticForm (B p)).Tames (hD.chamberComplexStructure hB hsep p) := by
  intro x hx
  obtain ⟨u, rfl⟩ := (hD.tangentModelEquiv hB hsep p).surjective x
  rw [chamberComplexStructure_tangentModelEquiv, Dual.kksSymplecticForm_toBilinForm]
  exact hD.kksForm_tangentModelEquiv_sign_smul_pos hB hsep p fun hu ↦ hx (by rw [hu, map_zero])

/-- *The KKS form is compatible with the chamber complex structure.* For $`p \in t` and a separating
invariant form, the KKS form of $`\nu = B p` is invariant under $`J_p`,
$`\omega_{\nu}(J_p x, J_p y) = \omega_{\nu}(x, y)`, and tames it
({name}`TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`). -/
theorem compatible_chamberComplexStructure (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    (Dual.kksSymplecticForm (B p)).Compatible (hD.chamberComplexStructure hB hsep p) := by
  rw [SymplecticForm.compatible_iff, SymplecticForm.invariant_iff]
  refine ⟨fun x y ↦ ?_, hD.tames_chamberComplexStructure hB hsep p⟩
  obtain ⟨u, rfl⟩ := (hD.tangentModelEquiv hB hsep p).surjective x
  obtain ⟨v, rfl⟩ := (hD.tangentModelEquiv hB hsep p).surjective y
  simp only [chamberComplexStructure_tangentModelEquiv, Dual.kksSymplecticForm_toBilinForm,
    kksForm_tangentModelEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul,
    (hD.isRootPlane i).apply_map_map (J i (u i)) (v i)]
  linear_combination
    α i p * B (J i (u i)) (v i) * coe_sign_mul_coe_sign_of_ne_zero (α := ℝ) i.property

/-- *The KKS orientation at a torus point.* For $`p \in t` and a separating invariant form, the
symplectic orientation of the KKS form on the tangent model $`L / L_{\nu}`, $`\nu = B p`, is the
complex orientation of the chamber complex structure
$`J_p = \bigoplus \operatorname{sign}(\alpha_i(p)) J_i`. -/
theorem orientation_kksSymplecticForm (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {k : ℕ}
    (hk : finrank ℝ (L ⧸ (lieAnnihilator ℝ L (B p)).toSubmodule) = k) :
    (Dual.kksSymplecticForm (B p)).orientation hk =
      (hD.chamberComplexStructure hB hsep p).orientation hk :=
  (AlmostComplexStructure.orientation_eq_of_tames
    (hD.tames_chamberComplexStructure hB hsep p) hk).symm

end IsRootPlaneDecomposition

end TauCeti
