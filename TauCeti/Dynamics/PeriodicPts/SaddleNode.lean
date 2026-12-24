/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The signs of the fixed points at a saddle-node bifurcation

Let $`E` be a finite-dimensional real normed space and $`\varphi_{\tau}`, $`\tau \in [0, 1]`, a
homotopy of continuous self-maps of $`E`. A _saddle-node bifurcation_ on an open set
$`U \subseteq E` ({forward}`ContinuousMap.Homotopy.IsSaddleNode`) is the situation in which
$`\varphi_0` has no fixed point in $`U`, while the fixed points of $`\varphi_1` in $`U` are two
distinct points $`p` and $`q`, and no fixed point of $`\varphi_{\tau}` leaves a compact subset of
$`U` in between. This is how a pair of fixed points is born along a generic family of maps, at a
fixed point with eigenvalue $`1`; read backwards, the pair dies.

The fixed-point index ({name}`ContinuousMap.fixedPointIndex`) of $`\varphi_{\tau}` on $`U` does not
depend on $`\tau` ({name}`ContinuousMap.fixedPointIndex_eq_of_homotopy`). It vanishes at
$`\tau = 0`, where there is no fixed point, and at $`\tau = 1` it is the signed count of the
nondegenerate fixed points ({name}`ContinuousMap.localFixedPointIndex_eq_sign_det`). So the
derivatives $`P` and $`Q` of $`\varphi_1` at $`p` and $`q`, with $`1 - P` and $`1 - Q` invertible,
satisfy

$`\operatorname{sign} \det (1 - P) + \operatorname{sign} \det (1 - Q) = 0`

({forward}`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_add_sign_det_one_sub`): the two
fixed points born together have opposite signs
({forward}`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_eq_neg`).

The same argument for the second iterates $`\varphi_{\tau}^2` reads the signs of $`\det (1 + P)` and
$`\det (1 + Q)`. If the second iterates also undergo a saddle-node bifurcation creating the same two
points (that is, the composite of $`H` with itself satisfies
{forward}`ContinuousMap.Homotopy.IsSaddleNode`), then their derivatives $`P^2` and $`Q^2` satisfy
$`\operatorname{sign} \det (1 - P^2) + \operatorname{sign} \det (1 - Q^2) = 0`. Since
$`\det (1 - P^2) = \det (1 - P) \det (1 + P)` ({name}`ContinuousLinearMap.det_one_sub_comp_self`)
and the signs of $`\det (1 - P)` and $`\det (1 - Q)` are opposite, the two points have the same sign
of $`\det (1 + \cdot)` ({forward}`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_add_eq`). The
second iterates undergo such a bifurcation as soon as every point of $`U` fixed by some
$`\varphi_{\tau}^2` is fixed by $`\varphi_{\tau}`, that is, when no point of $`U` has least period
two along the homotopy ({forward}`ContinuousMap.Homotopy.IsSaddleNode.comp_self`); this is a
sufficient condition, not a consequence.

For a periodic orbit of an area-preserving surface map these signs are the untwisted determinant
signs of the orbit tori of the new fixed points, which
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SaddleNode` reads off. The
family $`x \mapsto x + x^2 + 1 - 2\tau` of maps of the line is a saddle-node bifurcation, creating
the fixed points $`1` and $`-1`
({name (scope := "TauCeti.Examples.Dynamics.PeriodicPts.SaddleNode")}`TauCeti.Examples.SaddleNode.isSaddleNode_saddleNodeHomotopy`).

## Main definitions

* {forward}`ContinuousMap.Homotopy.IsSaddleNode`: a homotopy of self-maps undergoing a saddle-node
  bifurcation on an open set.

## Main results

* {forward}`ContinuousMap.Homotopy.IsSaddleNode.fixedPointIndex_right_eq_zero`: the fixed-point
  index of $`\varphi_1` on $`U` is zero.
* {forward}`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_add_sign_det_one_sub`: the index
  identity $`\operatorname{sign} \det (1 - P) + \operatorname{sign} \det (1 - Q) = 0`.
* {forward}`ContinuousMap.Homotopy.IsSaddleNode.comp_self`: without points of period two, the second
  iterates undergo a saddle-node bifurcation creating the same points.
* {forward}`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_eq_neg`: the fixed points born at a
  saddle-node bifurcation have opposite signs.
* {forward}`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_add_eq`: when the second iterates also
  undergo a saddle-node bifurcation creating the same points, they have the same sign of
  $`\det (1 + \cdot)`.

## References

* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VII, §5.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Set TopologicalSpace

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)}

/-- A homotopy {lean}`H` of continuous self-maps $`\varphi_{\tau}` of {lean}`E` undergoes a
*saddle-node bifurcation* on the open set {lean}`U`, creating the fixed points {lean}`p` and
{lean}`q` of {lean}`φ₁`, when

* the points $`(\tau, z)` of $`[0, 1] \times U` with $`\varphi_{\tau} z = z` form a compact set, so
  that no fixed point escapes through the boundary of {lean}`U`;
* {lean}`φ₀` has no fixed point in {lean}`U`;
* the fixed points of {lean}`φ₁` in {lean}`U` are exactly {lean}`p` and {lean}`q`, with $`p \ne q`.
-/
structure IsSaddleNode (H : φ₀.Homotopy φ₁) (U : Opens E) (p q : E) : Prop where
  isCompact : IsCompact {x : unitInterval × U | H (x.1, (x.2 : E)) = x.2}
  setOf_left : {z | z ∈ U ∧ φ₀ z = z} = ∅
  setOf_right : {z | z ∈ U ∧ φ₁ z = z} = {p, q}
  ne : p ≠ q

namespace IsSaddleNode

variable {H : φ₀.Homotopy φ₁} {U : Opens E} {p q : E}

/-- The new fixed points {lean}`p` and {lean}`q` lie in {lean}`U`. -/
theorem mem_and_mem (hH : H.IsSaddleNode U p q) : p ∈ U ∧ q ∈ U :=
  ⟨((Set.ext_iff.1 hH.setOf_right p).2 (by simp)).1,
    ((Set.ext_iff.1 hH.setOf_right q).2 (by simp)).1⟩

/-- The new points {lean}`p` and {lean}`q` are fixed by {lean}`φ₁`. -/
theorem apply_and_apply (hH : H.IsSaddleNode U p q) : φ₁ p = p ∧ φ₁ q = q :=
  ⟨((Set.ext_iff.1 hH.setOf_right p).2 (by simp)).2,
    ((Set.ext_iff.1 hH.setOf_right q).2 (by simp)).2⟩

/-- No point of {lean}`U` is fixed by {lean}`φ₀`. -/
theorem apply_left_ne (hH : H.IsSaddleNode U p q) {z : E} (hz : z ∈ U) : φ₀ z ≠ z :=
  fun h ↦ (Set.ext_iff.1 hH.setOf_left z).1 ⟨hz, h⟩

/-- *A saddle-node bifurcation without points of period two is one for the second iterates.* If no
point of {lean}`U` has least period two along the homotopy, that is, every point of {lean}`U` fixed
by $`\varphi_{\tau}^2` is fixed by $`\varphi_{\tau}`, then the second iterates $`\varphi_{\tau}^2`
undergo a saddle-node bifurcation on {lean}`U` creating the same points. -/
theorem comp_self (hH : H.IsSaddleNode U p q)
    (h : ∀ (t : unitInterval) (z : E), z ∈ U → H (t, H (t, z)) = z → H (t, z) = z) :
    (H.comp H).IsSaddleNode U p q where
  isCompact := by
    convert hH.isCompact using 1
    ext x
    refine ⟨fun hx ↦ h x.1 x.2 x.2.property
      (by simpa only [Set.mem_ofPred_eq, comp_apply] using hx), fun hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_ofPred_eq, comp_apply, hx]
  setOf_left := by
    rw [← hH.setOf_left]
    ext z
    exact and_congr_right fun hz ↦ ⟨fun hz' ↦ by simpa using h 0 z hz (by simpa using hz'),
      fun hz' ↦ by simp [hz']⟩
  setOf_right := by
    rw [← hH.setOf_right]
    ext z
    exact and_congr_right fun hz ↦ ⟨fun hz' ↦ by simpa using h 1 z hz (by simpa using hz'),
      fun hz' ↦ by simp [hz']⟩
  ne := hH.ne

end IsSaddleNode

end Basic

namespace IsSaddleNode

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {H : φ₀.Homotopy φ₁} {U : Opens E} {p q : E}

/-- The fixed-point index of {lean}`φ₁` on {lean}`U` is zero, the index of {lean}`φ₀`, which has no
fixed point there. -/
theorem fixedPointIndex_right_eq_zero (hH : H.IsSaddleNode U p q) :
    (φ₁.comp U.subtypeVal).fixedPointIndex = 0 := by
  rw [← ContinuousMap.fixedPointIndex_eq_of_homotopy (H.compContinuousMap U.subtypeVal)
    hH.isCompact]
  exact ContinuousMap.fixedPointIndex_eq_zero_of_forall_ne _ fun z ↦ hH.apply_left_ne z.property

/-- *The index identity at a saddle-node bifurcation.* The derivatives {lean}`P` and {lean}`Q` of
{lean}`φ₁` at the new fixed points {lean}`p` and {lean}`q`, with $`1 - P` and $`1 - Q` invertible,
satisfy $`\operatorname{sign} \det (1 - P) + \operatorname{sign} \det (1 - Q) = 0`. -/
theorem sign_det_one_sub_add_sign_det_one_sub (hH : H.IsSaddleNode U p q) {P Q : E →L[ℝ] E}
    (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q) (hP' : (1 - P).det ≠ 0)
    (hQ' : (1 - Q).det ≠ 0) :
    (SignType.sign (1 - P).det : ℤ) + SignType.sign (1 - Q).det = 0 := by
  classical
  obtain ⟨hpU, hqU⟩ := hH.mem_and_mem
  obtain ⟨hp, hq⟩ := hH.apply_and_apply
  have hG := hH.fixedPointIndex_right_eq_zero.symm
  -- The fixed points of `φ₁` in `U` are `p` and `q`.
  have h₁ : {z | φ₁.comp U.subtypeVal z = z} = ↑({⟨p, hpU⟩, ⟨q, hqU⟩} : Finset U) := by
    ext z
    simpa [Subtype.ext_iff] using Set.ext_iff.1 hH.setOf_right z
  rw [ContinuousMap.fixedPointIndex_eq_sum_localFixedPointIndex _ (h₁ ▸ Finset.finite_toSet _)]
    at hG
  simp only [h₁, Finset.finite_toSet_toFinset] at hG
  rw [Finset.sum_pair (by simpa [Subtype.ext_iff] using hH.ne),
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) (x := ⟨p, hpU⟩) hp
      (.of_forall fun _ ↦ by simp) hP hP',
    ContinuousMap.localFixedPointIndex_eq_sign_det (φ := φ₁) (x := ⟨q, hqU⟩) hq
      (.of_forall fun _ ↦ by simp) hQ hQ'] at hG
  exact hG.symm

/-- *The fixed points born at a saddle-node bifurcation have opposite signs*: with the
derivatives of {name}`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_sub_add_sign_det_one_sub`,
{lean}`SignType.sign (1 - Q).det = -SignType.sign (1 - P).det`. -/
theorem sign_det_one_sub_eq_neg (hH : H.IsSaddleNode U p q) {P Q : E →L[ℝ] E}
    (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q) (hP' : (1 - P).det ≠ 0)
    (hQ' : (1 - Q).det ≠ 0) :
    SignType.sign (1 - Q).det = -SignType.sign (1 - P).det := by
  have h := hH.sign_det_one_sub_add_sign_det_one_sub hP hQ hP' hQ'
  -- Signs are determined by their values in `ℤ`.
  exact (by decide : ∀ a b : SignType, (a : ℤ) + b = 0 → b = -a) _ _ h

/-- *The fixed points born at a saddle-node bifurcation of the maps and of their second iterates
have the same sign of $`\det (1 + \cdot)`.* If the second iterates $`\varphi_{\tau}^2` also undergo
a saddle-node bifurcation on {lean}`U` creating {lean}`p` and {lean}`q`, as happens for instance
when no point of {lean}`U` has least period two along the homotopy
({name}`ContinuousMap.Homotopy.IsSaddleNode.comp_self`), then the derivatives {lean}`P` and
{lean}`Q` of {lean}`φ₁` at {lean}`p` and {lean}`q`, nondegenerate as fixed points of $`\varphi_1^2`
($`1 - P^2` and $`1 - Q^2` invertible), have
{lean}`SignType.sign (1 + Q).det = SignType.sign (1 + P).det`. -/
theorem sign_det_one_add_eq (hH : H.IsSaddleNode U p q) (hH₂ : (H.comp H).IsSaddleNode U p q)
    {P Q : E →L[ℝ] E} (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q)
    (hP' : (1 - P ∘L P).det ≠ 0) (hQ' : (1 - Q ∘L Q).det ≠ 0) :
    SignType.sign (1 + Q).det = SignType.sign (1 + P).det := by
  obtain ⟨hp, hq⟩ := hH.apply_and_apply
  -- The index identity for the second iterates, whose derivatives at `p` and `q` are `P²`, `Q²`.
  have h₂ := hH₂.sign_det_one_sub_add_sign_det_one_sub
    (hP.comp_self_of_apply_eq hp) (hQ.comp_self_of_apply_eq hq) hP' hQ'
  replace hP' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP'
  rw [ContinuousLinearMap.det_one_sub_comp_self, ContinuousLinearMap.det_one_sub_comp_self,
    sign_mul, sign_mul, hH.sign_det_one_sub_eq_neg hP hQ hP'
      (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ')] at h₂
  -- With `a = sign det (1 - P) ≠ 0`, the identity reads `a b - a c = 0`, so `c = b`.
  exact (by decide : ∀ a b c : SignType, a ≠ 0 →
    ((a * b : SignType) : ℤ) + (-a * c : SignType) = 0 → c = b) _ _ _ (sign_ne_zero.2 hP') h₂

end IsSaddleNode

end ContinuousMap.Homotopy
