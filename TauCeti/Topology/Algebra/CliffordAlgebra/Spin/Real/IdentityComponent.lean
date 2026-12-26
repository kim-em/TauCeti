/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Connected
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.OneOne
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinorNorm
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The image of $`\operatorname{Spin}(p, q)` is the identity component of $`\operatorname{SO}(p, q)`

For a nondegenerate quadratic form $`Q` on a finite-dimensional real vector space, the image of the
Spin group in $`\operatorname{SO}(Q)` is the kernel of the spinor norm, which over $`\mathbb{R}` is
the norm-sign character
$`\operatorname{SO}(Q) \to \mathbb{R}^\times / (\mathbb{R}^\times)^2 \cong \{\pm 1\}`. Since the
positive reals are open in $`\mathbb{R}^x`, this kernel is an open subgroup, so it contains the
identity component of $`\operatorname{SO}(Q)`. Conversely the image of the identity component of the
Spin group is connected, and the kernel $`\{\pm 1\}` of the Spin action is mapped to $`1`; so
whenever these two generate the Spin group, the image is exactly the identity component.

This holds in every real signature $`(p, q)` with $`p + q \ge 2`:

* if $`2 \le p` or $`2 \le q`, then $`\operatorname{Spin}(p, q)` is path-connected
  ({name}`CliffordAlgebra.pathConnectedSpace_realCliffordSpinGroup`), more generally the Spin group
  of any real form that is definite on some plane;
* $`\operatorname{Spin}(1, 1)` has two components, but every element is $`\pm1` times a hyperbolic
  rotation, and the hyperbolic rotations form its identity component
  ({name}`CliffordAlgebra.connectedComponentOfOne_realCliffordSpinGroup_one_one`).

Thus the identity component $`\operatorname{SO}_0(p, q)` is both the image of
$`\operatorname{Spin}(p, q)` and the kernel of the norm-sign character. In the positive definite
signature the Spin action is moreover onto $`\operatorname{SO}(Q)`
({name}`CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef`), while in an indefinite
signature the spinor norm is onto
({name (scope := "TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.SpinorNorm")}`CliffordAlgebra.spinorNorm_surjective_of_indefinite`),
so there $`\operatorname{SO}_0(p, q)` is a proper subgroup of $`\operatorname{SO}(p, q)`.

For $`\operatorname{SO}(p, q)` the statements use the coordinate topology that
{forward_lean}`Fin (p + q) → ℝ` gives it, which is the topology $`\operatorname{SO}(p, q)` carries
by instance resolution.

## Main results

* {forward}`CliffordAlgebra.range_spinToSpecialOrthogonal_eq_connectedComponentOfOne_of_isOrtho`,
  {forward}`CliffordAlgebra.ker_spinorNorm_eq_connectedComponentOfOne_of_isOrtho`: for a real form
  that is definite on some plane, the image of Spin and the spinor kernel are the identity component
  of $`\operatorname{SO}(Q)`.
* {forward}`CliffordAlgebra.range_spinToSpecialOrthogonal_realCliffordForm_eq_connectedComponentOfOne`:
  the image of $`\operatorname{Spin}(p, q)` is the identity component $`\operatorname{SO}_0(p, q)`
  as soon as $`p + q \ge 2`.
* {forward}`CliffordAlgebra.ker_spinorNorm_realCliffordForm_eq_connectedComponentOfOne`: the
  norm-sign kernel of $`\operatorname{SO}(p, q)` is its identity component as soon as
  $`p + q \ge 2`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §2.
-/

public section

namespace CliffordAlgebra

open TauCeti

section IsOrtho

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {Q : QuadraticForm ℝ V}

/-- *The image of Spin is the identity component of $`\operatorname{SO}(Q)`* for a nondegenerate
real quadratic form with two orthogonal vectors whose norms are nonzero of the same sign. -/
theorem range_spinToSpecialOrthogonal_eq_connectedComponentOfOne_of_isOrtho
    (hQ : Q.Nondegenerate) {e f : V} (hef : Q.IsOrtho e f) (h : 0 < Q e * Q f) :
    (spinToSpecialOrthogonal Q).range =
      Subgroup.connectedComponentOfOne (QuadraticMap.specialOrthogonalGroup Q) := by
  -- The topology of the Spin group does not depend on one on `V`; the module topology serves.
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have := pathConnectedSpace_spinGroup_of_isOrtho hef h
  exact range_spinToSpecialOrthogonal_eq_connectedComponentOfOne Q hQ (by simp)

/-- *The spinor kernel of $`\operatorname{SO}(Q)` is its identity component* for a nondegenerate
real quadratic form with two orthogonal vectors whose norms are nonzero of the same sign. -/
theorem ker_spinorNorm_eq_connectedComponentOfOne_of_isOrtho
    (hQ : Q.Nondegenerate) {e f : V} (hef : Q.IsOrtho e f) (h : 0 < Q e * Q f) :
    (spinorNorm Q hQ).ker =
      Subgroup.connectedComponentOfOne (QuadraticMap.specialOrthogonalGroup Q) := by
  rw [← range_spinToSpecialOrthogonal_eq_ker_spinorNorm Q hQ,
    range_spinToSpecialOrthogonal_eq_connectedComponentOfOne_of_isOrtho hQ hef h]

end IsOrtho

/-- $`\operatorname{Spin}(1, 1)` is generated by its identity component, the hyperbolic rotations,
and the kernel $`\{\pm 1\}` of its action. -/
private theorem connectedComponentOfOne_sup_ker_realCliffordSpinGroup_one_one :
    Subgroup.connectedComponentOfOne (realCliffordSpinGroup 1 1) ⊔
      (spinToSpecialOrthogonal (realCliffordForm 1 1)).ker = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨⟨ζ, t⟩, rfl⟩ := realCliffordSpinOneOneEquiv.surjective x
  have hx : realCliffordSpinOneOneEquiv (ζ, t) =
      realCliffordSpinOneOneEquiv (1, t) * realCliffordSpinOneOneEquiv (ζ, 1) := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  rw [hx]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [connectedComponentOfOne_realCliffordSpinGroup_one_one, realCliffordSpinOneOneEquiv_one_mk]
    exact ⟨t, rfl⟩
  · exact mem_ker_spinToSpecialOrthogonal_of_coe_eq_algebraMap _ _ (r := ((ζ : ℝˣ) : ℝ))
      (by simp [coe_realCliffordSpinOneOneEquiv_apply])

/-- $`\operatorname{Spin}(p, q)` is generated by its identity component and the kernel $`\{\pm 1\}`
of its action as soon as $`p + q \ge 2`. -/
private theorem connectedComponentOfOne_sup_ker_realCliffordSpinGroup {p q : ℕ}
    (h : 2 ≤ p + q) :
    Subgroup.connectedComponentOfOne (realCliffordSpinGroup p q) ⊔
      (spinToSpecialOrthogonal (realCliffordForm p q)).ker = ⊤ := by
  rcases (by omega : 2 ≤ p ∨ 2 ≤ q ∨ (p = 1 ∧ q = 1)) with hpq | hpq | ⟨rfl, rfl⟩
  · have := pathConnectedSpace_realCliffordSpinGroup (q := q) (Or.inl hpq)
    simp
  · have := pathConnectedSpace_realCliffordSpinGroup (p := p) (Or.inr hpq)
    simp
  · exact connectedComponentOfOne_sup_ker_realCliffordSpinGroup_one_one

/-- *The image of $`\operatorname{Spin}(p, q)` is the identity component
$`\operatorname{SO}_0(p, q)`* as soon as $`p + q \ge 2`, for the coordinate topology on
$`\operatorname{SO}(p, q)`. -/
theorem range_spinToSpecialOrthogonal_realCliffordForm_eq_connectedComponentOfOne {p q : ℕ}
    (h : 2 ≤ p + q) :
    (spinToSpecialOrthogonal (realCliffordForm p q)).range =
      Subgroup.connectedComponentOfOne
        (QuadraticMap.specialOrthogonalGroup (realCliffordForm p q)) := by
  -- The range is open for the subspace topology from the linear automorphisms, hence for the
  -- coordinate topology, which is at least as fine.
  obtain ⟨U, hU, hUrange⟩ := isOpen_induced_iff.mp (isOpen_range_spinToSpecialOrthogonal _
    (nondegenerate_realCliffordForm p q))
  refine MonoidHom.range_eq_connectedComponentOfOne (continuous_spinToSpecialOrthogonal_pi _) ?_
    (connectedComponentOfOne_sup_ker_realCliffordSpinGroup h)
  rw [← hUrange]
  exact hU.preimage (QuadraticMap.continuous_coe_specialOrthogonalGroup_pi _)

/-- *The norm-sign kernel of $`\operatorname{SO}(p, q)` is its identity component* as soon as
$`p + q \ge 2`, for the coordinate topology on $`\operatorname{SO}(p, q)`. -/
theorem ker_spinorNorm_realCliffordForm_eq_connectedComponentOfOne {p q : ℕ} (h : 2 ≤ p + q) :
    (spinorNorm (realCliffordForm p q) (nondegenerate_realCliffordForm p q)).ker =
      Subgroup.connectedComponentOfOne
        (QuadraticMap.specialOrthogonalGroup (realCliffordForm p q)) := by
  rw [← range_spinToSpecialOrthogonal_eq_ker_spinorNorm,
    range_spinToSpecialOrthogonal_realCliffordForm_eq_connectedComponentOfOne h]

end CliffordAlgebra
