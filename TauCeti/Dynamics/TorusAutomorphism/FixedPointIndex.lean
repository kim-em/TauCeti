/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Zeta
public import TauCeti.Dynamics.TorusAutomorphism
public import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
public import TauCeti.Topology.Homotopy.Homotopic.Translation
import TauCeti.Topology.Instances.AddCircle.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed-point index of a linear map of a torus

Let $`p > 0` and let an integer matrix $`A` act on the torus $`T^n`, that is
{forward_lean}`ι → AddCircle p` by $`x \mapsto A \cdot x` ({name}`Matrix.smulVecHom`). This file
computes Dold's fixed-point index {name}`ContinuousMap.globalFixedPointIndex` of this map and of its
iterates, degenerate ones included.

*Degenerate maps.* If $`\det (1 - A) = 0`, the map induced by $`1 - A` is not surjective
({name}`Matrix.smulVecHom_addCircle_surjective_iff`); for a point $`c` outside its image, the affine
map $`x \mapsto A \cdot x + c` has no fixed point, since $`A \cdot x + c = x` says
$`c = (1 - A) \cdot x`. It is homotopic to $`x \mapsto A \cdot x` through the translations by a path
from $`0` to $`c`, so the index of $`x \mapsto A \cdot x` is $`0 = \det (1 - A)`
({forward}`Matrix.globalFixedPointIndex_smulVecHom_eq_zero`). The fixed points of
$`x \mapsto A \cdot x` are then not isolated: they contain a circle, and no count of them is
defined.

*Nondegenerate maps.* For $`A \in \operatorname{GL}(\iota, \mathbb{Z})` with $`\det (1 - A) \ne 0`,
every fixed point is nondegenerate and has the sign $`\operatorname{sgn} \det (1 - A)`, and there
are $`|\det (1 - A)|` of them, so the index, which is then the signed count of the fixed points
({name}`TauCeti.globalFixedPointIndex_eq_finsum_sign_det`), is $`\det (1 - A)`.

So for every $`A \in \operatorname{GL}(\iota, \mathbb{Z})` the index of $`x \mapsto A \cdot x` is
$`\det (1 - A)` ({forward}`AddCircle.globalFixedPointIndex_generalLinearGroup_smul`), which is its
Lefschetz number ({name}`Matrix.lefschetzNumber_smulVecHom`), as the Lefschetz–Hopf theorem for
compact Euclidean neighbourhood retracts (in the namespace {name}`ContinuousMap`:
{name (scope := "TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Hopf") (full := ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract)}`intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract`)
also shows. Applied to the iterates, the map of $`A^n`, the fixed-point index zeta function
$`\exp\left(\sum_n i(f^n) t^n / n\right)` of $`x \mapsto A \cdot x` is its Lefschetz zeta function
$`\exp\left(\sum_n \det(1 - A^n) t^n / n\right)`
({name (scope := "TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Hopf")}`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`).
Since the fixed-point index zeta function is a homotopy invariant
({name}`ContinuousMap.fixedPointIndexZeta_eq_of_homotopic`), the same holds for every continuous
self-map of the torus homotopic to $`x \mapsto A \cdot x`. For the identity of a torus of positive
dimension, all of whose points are degenerate fixed points, it is $`1`
({forward}`AddCircle.fixedPointIndexZeta_id`).

Through the comparison of the orbit zeta function of a perturbation with the fixed-point index zeta
function
({name (scope := "TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.FixedPointIndex")}`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`),
this computes the specialized orbit zeta function of the mapping torus of every diffeomorphism of a
torus with nondegenerate periodic points which is homotopic to a linear map, such as a generic
Hamiltonian perturbation of the identity of the two-torus, for which it is $`1`.

## Main results

* {forward}`Matrix.globalFixedPointIndex_smulVecHom_eq_zero`: if $`\det (1 - A) = 0`, the
  fixed-point index of $`x \mapsto A \cdot x` is $`0`.
* {forward}`AddCircle.globalFixedPointIndex_generalLinearGroup_smul`,
  {forward}`AddCircle.globalFixedPointIndex_iterate_generalLinearGroup_smul`: for
  $`A \in \operatorname{GL}(\iota, \mathbb{Z})`, the fixed-point index of the $`n`-th iterate of
  $`x \mapsto A \cdot x` is $`\det (1 - A^n)`.
* {forward}`AddCircle.fixedPointIndexZeta_id`: for the identity of a torus of positive dimension it
  is $`1`.

## References

* A. Dold, _Fixed point indices of iterated maps_, Invent. Math. 74 (1983), 419–435.
* R. F. Brown, _The Lefschetz Fixed Point Theorem_, Scott, Foresman and Co., 1971, Chapter VIII
  (the fixed-point index and the Lefschetz–Hopf theorem).
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158, Lemma 3.1 (the zeta function of a symplectic map of a surface).
-/

public section

noncomputable section

open Function TauCeti
open scoped Manifold

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)]

/-- *The fixed-point index of a degenerate linear map of a torus.* If {lean}`det (1 - A) = 0`, the
map $`x \mapsto A \cdot x` of the torus {lean}`ι → AddCircle p` has fixed-point index $`0`: for a
point $`c` outside the image of $`1 - A`, it is homotopic to the map $`x \mapsto A \cdot x + c`,
which has no fixed points. -/
theorem globalFixedPointIndex_smulVecHom_eq_zero {A : Matrix ι ι ℤ} (hA : (1 - A).det = 0) :
    (A.smulVecHom (AddCircle p)).toContinuousMap.globalFixedPointIndex = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, (1 - A).smulVecHom (AddCircle p) x ≠ c := by
    simpa [Surjective] using (smulVecHom_addCircle_surjective_iff p (1 - A)).not.2 (not_not.2 hA)
  -- The translation by `c` is homotopic to the identity, the torus being path connected.
  have h := (PathConnectedSpace.joined 0 c).homotopic_id_addRight.symm.comp
    (ContinuousMap.Homotopic.refl (A.smulVecHom (AddCircle p)).toContinuousMap)
  rw [ContinuousMap.id_comp] at h
  rw [← ContinuousMap.globalFixedPointIndex_eq_of_homotopic h]
  refine ContinuousMap.globalFixedPointIndex_eq_zero_of_forall_ne _ fun x hx ↦ hc x ?_
  -- A fixed point `A • x + c = x` of the affine map would give `(1 - A) • x = c`.
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
    ContinuousAddMonoidHom.coe_toContinuousMap] at hx
  simpa [smulVecHom_sub_apply] using sub_eq_of_eq_add' hx.symm

end Matrix

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- *The fixed-point index of a toral automorphism.* For
$`A \in \operatorname{GL}(\iota, \mathbb{Z})`, the map $`x \mapsto A \cdot x` of the torus
{lean}`ι → AddCircle p` has fixed-point index $`\det (1 - A)`. When $`\det (1 - A) \ne 0` this is
the signed count of its fixed points; when $`\det (1 - A) = 0` its fixed points are not isolated,
and the index is $`0`. -/
theorem globalFixedPointIndex_generalLinearGroup_smul (A : GL ι ℤ) :
    (⟨fun y ↦ A • y, continuous_const_smul A⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).globalFixedPointIndex =
      (1 - (A : Matrix ι ι ℤ)).det := by
  by_cases hA : (1 - (A : Matrix ι ι ℤ)).det = 0
  · rw [hA, ← Matrix.globalFixedPointIndex_smulVecHom_eq_zero p hA,
      continuousMap_eq_smulVecHom (f := ⟨fun y ↦ A • y, continuous_const_smul A⟩) rfl,
      ContinuousAddMonoidHom.toContinuousMap_eq_ofClass]
  · -- Every fixed point is nondegenerate, so the index is the signed count of the fixed points.
    have := IsEuclideanNeighborhoodRetract.of_isManifold (M := ι → AddCircle p)
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    rw [globalFixedPointIndex_eq_finsum_sign_det (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      fun x hx ↦ (isNondegenerateFixedPt_generalLinearGroup_smul_iff p A hx).2 hA]
    exact finsum_sign_det_id_sub_fixedPointDerivative_generalLinearGroup_smul p A

/-- *The fixed-point indices of the iterates of a toral automorphism.* For
$`A \in \operatorname{GL}(\iota, \mathbb{Z})`, the {lean}`n`-th iterate of the map
$`x \mapsto A \cdot x` of the torus {lean}`ι → AddCircle p` has fixed-point index $`\det (1 - A^n)`,
whether or not its fixed points are isolated. -/
theorem globalFixedPointIndex_iterate_generalLinearGroup_smul (A : GL ι ℤ) (n : ℕ) :
    (⟨(fun y ↦ A • y)^[n], (continuous_const_smul A).iterate n⟩ :
        C(ι → AddCircle p, ι → AddCircle p)).globalFixedPointIndex =
      (1 - (A : Matrix ι ι ℤ) ^ n).det := by
  have h : (⟨(fun y ↦ A • y)^[n], (continuous_const_smul A).iterate n⟩ :
      C(ι → AddCircle p, ι → AddCircle p)) = ⟨fun y ↦ (A ^ n) • y, continuous_const_smul _⟩ :=
    ContinuousMap.ext fun y ↦ by simp only [ContinuousMap.coe_mk, smul_iterate]
  rw [h, globalFixedPointIndex_generalLinearGroup_smul, Units.val_pow_eq_pow_val]

omit [Fintype ι] [DecidableEq ι] in
/-- *The fixed-point index zeta function of the identity of a torus is $`1`.* On a torus
{lean}`ι → AddCircle p` of positive dimension, every point is a degenerate fixed point of every
iterate of the identity, and every index $`i(id^n) = \det (1 - 1) = 0` vanishes. So the dynamical
zeta function of a perturbation of the identity with nondegenerate periodic points is $`1`, and no
product over the degenerate periodic orbits of the identity is involved. -/
theorem fixedPointIndexZeta_id [Finite ι] [Nonempty ι] (k : Type*) [CommRing k] [Algebra ℚ k] :
    (ContinuousMap.id (ι → AddCircle p)).fixedPointIndexZeta k = 1 := by
  classical
  have := Fintype.ofFinite ι
  have h : ContinuousMap.id (ι → AddCircle p) =
      ⟨fun y ↦ (1 : GL ι ℤ) • y, continuous_const_smul _⟩ :=
    ContinuousMap.ext fun y ↦ (one_smul _ y).symm
  simp_rw [h, ContinuousMap.fixedPointIndexZeta_def, ContinuousMap.coe_mk,
    globalFixedPointIndex_iterate_generalLinearGroup_smul]
  simp only [Matrix.GeneralLinearGroup.coe_one, one_pow, sub_self, Matrix.det_zero, Int.cast_zero]
  -- Every coefficient `i(idⁿ) / n` vanishes, and `exp` has constant coefficient `1`.
  have h0 : PowerSeries.mk (fun _ : ℕ ↦ (0 : k)) = 0 := PowerSeries.ext fun _ ↦ by simp
  simp [h0, PowerSeries.subst_zero_eq_C_constantCoeff]

end AddCircle
