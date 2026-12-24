/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.Topology.Instances.AddCircle.Cover
import TauCeti.Geometry.Manifold.Instances.AddCircle.Cover
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The circle $`\operatorname{AddCircle}(p)` as the unit circle of $`\mathbb{C}`

For a positive real $`p`, Mathlib's map
{forward_lean (ns := AddCircle)}`AddCircle.toCircle : AddCircle p → Circle` sends the class of $`t`
to $`\exp(2\pi i t / p)` on the unit circle $`S^1 \subseteq \mathbb{C}`, and is a homeomorphism
({name}`AddCircle.homeomorphCircle`). Here $`\operatorname{AddCircle}(p)` carries the smooth
structure whose charts are local real lifts ({name}`AddCircle.instIsManifold`), and {name}`Circle`
carries Mathlib's smooth structure as the unit sphere of $`\mathbb{C}`, modelled on
{lean}`EuclideanSpace ℝ (Fin 1)`. This file shows that the two smooth structures agree:
{forward_lean (ns := AddCircle)}`toCircle` is an analytic diffeomorphism
({forward}`AddCircle.diffeomorphCircle`, a $`C^n` diffeomorphism
$`\operatorname{AddCircle}(p) \to \operatorname{Circle}` for every smoothness exponent $`n`).
Followed by the standard coordinates $`\mathbb{C} \cong \mathbb{R}^2`, it identifies
$`\operatorname{AddCircle}(p)` with the unit circle of the Euclidean plane
({forward}`AddCircle.diffeomorphSphere`), the case $`n = 1` of the spheres
$`S^n = \operatorname{sphere}(0, 1) \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \operatorname{Fin}(n + 1))`.

Composed with the quotient map $`\mathbb{R} \to \operatorname{AddCircle}(p)`, the map
{forward_lean (ns := AddCircle)}`toCircle` is the rescaled standard parametrization
$`t \mapsto \exp(2\pi i t / p)` of the circle ({name}`AddCircle.toCircle_apply_mk`). This
parametrization is analytic and its differential never vanishes, because its velocity
$`(2\pi / p)\, i \exp(2\pi i t / p)` in $`\mathbb{C}` is nonzero. By the inverse function theorem it
is therefore a local diffeomorphism, and since the quotient map is a local diffeomorphism, so is
{forward_lean (ns := AddCircle)}`toCircle`. Being bijective, it is a diffeomorphism.

Through this identification, the power map $`z \mapsto z^k` of the circle, $`k \ne 0`, is the
covering $`\operatorname{AddCircle}(k) \to \operatorname{AddCircle}(1)` of the circle of length $`k`
onto the circle of length $`1` ({name}`AddCircle.coverMap`) read through
{forward_lean (ns := AddCircle)}`toCircle` on both sides. It is therefore an analytic local
diffeomorphism ({forward}`Circle.isLocalDiffeomorph_pow`).

This identification lets the time form $`dt_p` of $`\operatorname{AddCircle}(p)` and the angular
form $`d\theta` of the unit circle be compared, which is done in
{module -checked}`TauCeti.Geometry.Manifold.DeRham.Circle`.

## Main declarations

* {forward}`AddCircle.contMDiff_toCircle`: {forward_lean (ns := AddCircle)}`toCircle` is $`C^n` for
  every $`n`.
* {forward}`AddCircle.diffeomorphCircle` applied to $`p` and $`n`:
  {forward_lean (ns := AddCircle)}`toCircle` as a $`C^n` diffeomorphism from
  $`\operatorname{AddCircle}(p)` to $`\operatorname{Circle}`.
* {forward}`AddCircle.diffeomorphSphere` applied to $`p` and $`n`: the $`C^n` diffeomorphism from
  $`\operatorname{AddCircle}(p)` to the unit circle of $`\mathbb{R}^2` sending the class of $`t` to
  $`(\cos(2\pi t / p), \sin(2\pi t / p))`.
* {forward}`AddCircle.diffeomorphSphere_neg`: {forward}`AddCircle.diffeomorphSphere` carries
  $`\theta \mapsto -\theta` to the reflection $`(x, y) \mapsto (x, -y)`.
* {forward}`AddCircle.toCircle_coverMap`: through {forward_lean (ns := AddCircle)}`toCircle`, the
  covering $`\operatorname{AddCircle}(k) \to \operatorname{AddCircle}(1)` is the power map
  $`z \mapsto z^k`.
* {forward}`Circle.isLocalDiffeomorph_pow`: for $`k \ne 0`, the power map $`z \mapsto z^k` of the
  circle is a $`C^n` local diffeomorphism.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 4 (the inverse function theorem for manifolds and
  local diffeomorphisms) and Chapter 21 (smooth covering maps).
-/

public section

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff Real

namespace AddCircle

attribute [local instance] finrank_real_complex_fact'

variable (p : ℝ) [Fact (0 < p)]

omit [Fact (0 < p)] in
/-- The rescaled standard parametrization $`t \mapsto \exp(2\pi i t / p)` of the unit circle is
analytic. -/
private theorem contMDiff_circleExp_const_mul (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ) (𝓡 1) n fun t : ℝ ↦ Circle.exp (2 * π / p * t) :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

/-- The rescaled standard parametrization $`t \mapsto \exp(2\pi i t / p)` of the unit circle has
injective differential at every point: it is {name}`Circle.exp`, whose differential is injective,
after multiplication by $`2\pi / p \ne 0`. -/
private theorem injective_mfderiv_circleExp_const_mul (t : ℝ) :
    Injective (mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ ↦ Circle.exp (2 * π / p * s)) t) := by
  set c : ℝ := 2 * π / p
  have hc : c ≠ 0 := div_ne_zero (by positivity) (Fact.out : 0 < p).ne'
  have hd : mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ ↦ Circle.exp (c * s)) t =
      (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (c * t)).comp (c • ContinuousLinearMap.id ℝ ℝ) :=
    ((contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero).hasMFDerivAt.comp t
      ((hasFDerivAt_id t).const_mul c).hasMFDerivAt).mfderiv
  rw [hd]
  -- The composite acts as `Circle.exp`'s differential after multiplication by `c`.
  exact (injective_mfderiv_circleExp (c * t)).comp (smul_right_injective ℝ hc)

/-- The map {lean}`toCircle : AddCircle p → Circle` is $`C^n` for every {lean}`n`. -/
theorem contMDiff_toCircle (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ) (𝓡 1) n (toCircle : AddCircle p → Circle) := by
  rw [← (isLocalDiffeomorph_coe p n).contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl]
  -- Read on `ℝ`, `toCircle` is the rescaled parametrization `t ↦ exp (2π i t / p)`.
  exact (contMDiff_circleExp_const_mul p n).congr toCircle_apply_mk

/-- The map {lean}`toCircle : AddCircle p → Circle` is a $`C^n` local diffeomorphism for every
$`n \ge 1`: its lift $`t \mapsto \exp(2\pi i t / p)` has nowhere vanishing differential. -/
private theorem isLocalDiffeomorph_toCircle {n : ℕ∞ω} (hn : 1 ≤ n) :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) n (toCircle : AddCircle p → Circle) := by
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact isLocalDiffeomorphAt_of_eqOn_comp (s := univ) isOpen_univ (mem_univ t)
    (ModelWithCorners.isInteriorPoint_iff.mpr (by simp)) hn
    (fun s _ ↦ toCircle_apply_mk s) (contMDiff_circleExp_const_mul p n).contMDiffOn
    (injective_mfderiv_circleExp_const_mul p t) (by simp) (isLocalDiffeomorph_coe p n t)

/-- The inverse of the homeomorphism {lean}`toCircle : AddCircle p ≃ₜ Circle` is $`C^n` for every
{lean}`n`: it is the inverse of the analytic diffeomorphism built from the bijective local
diffeomorphism {name}`toCircle`. -/
private theorem contMDiff_homeomorphCircle_symm (n : ℕ∞ω) :
    ContMDiff (𝓡 1) 𝓘(ℝ) n (homeomorphCircle (Fact.out : 0 < p).ne').symm := by
  have hbij : Bijective (toCircle : AddCircle p → Circle) :=
    funext (homeomorphCircle_apply (Fact.out : 0 < p).ne') ▸ (homeomorphCircle _).bijective
  have hf := isLocalDiffeomorph_toCircle p (n := ω) le_top
  have hD : ⇑(homeomorphCircle (Fact.out : 0 < p).ne').symm =
      (hf.diffeomorphOfBijective hbij).symm := by
    funext y
    refine hbij.injective ?_
    rw [← homeomorphCircle_apply (Fact.out : 0 < p).ne', Homeomorph.apply_symm_apply]
    exact ((congrFun (hf.coe_diffeomorphOfBijective hbij) _).symm.trans
      ((hf.diffeomorphOfBijective hbij).apply_symm_apply y)).symm
  rw [hD]
  exact (hf.diffeomorphOfBijective hbij).symm.contMDiff.of_le le_top

/-- The *identification of {lean}`AddCircle p` with the unit circle* $`S^1 \subseteq \mathbb{C}`, as
a $`C^n` diffeomorphism: the map {name}`toCircle`, sending the class of $`t` to
$`\exp(2\pi i t / p)`. Its underlying homeomorphism is Mathlib's {name}`AddCircle.homeomorphCircle`.
-/
def diffeomorphCircle (n : ℕ∞ω) : AddCircle p ≃ₘ^n⟮𝓘(ℝ), 𝓡 1⟯ Circle where
  toEquiv := (homeomorphCircle (Fact.out : 0 < p).ne').toEquiv
  contMDiff_toFun := by
    rw [Homeomorph.coe_toEquiv, funext (homeomorphCircle_apply _)]
    exact contMDiff_toCircle p n
  contMDiff_invFun := contMDiff_homeomorphCircle_symm p n

/-- The underlying map of {lean}`diffeomorphCircle p n` is {name}`AddCircle.toCircle`. -/
@[simp]
theorem coe_diffeomorphCircle (n : ℕ∞ω) : ⇑(diffeomorphCircle p n) = toCircle :=
  funext (homeomorphCircle_apply _)

/-- The inverse of {lean}`diffeomorphCircle p n` is the inverse of the homeomorphism
{name}`AddCircle.homeomorphCircle`. In particular it does not depend on {lean}`n`. -/
@[simp]
theorem coe_diffeomorphCircle_symm (n : ℕ∞ω) :
    ⇑(diffeomorphCircle p n).symm = (homeomorphCircle (Fact.out : 0 < p).ne').symm := (rfl)

/-- The diffeomorphism {lean}`diffeomorphCircle p n` sends the class of {lean}`t` to
$`\exp(2\pi i t / p)`. -/
theorem diffeomorphCircle_apply_mk (n : ℕ∞ω) (t : ℝ) :
    diffeomorphCircle p n t = Circle.exp (2 * π / p * t) := by
  rw [coe_diffeomorphCircle, toCircle_apply_mk]

/-- The underlying homeomorphism of {lean}`diffeomorphCircle p n` is
{name}`AddCircle.homeomorphCircle`. -/
@[simp]
theorem toHomeomorph_diffeomorphCircle (n : ℕ∞ω) :
    (diffeomorphCircle p n).toHomeomorph = homeomorphCircle (Fact.out : 0 < p).ne' := (rfl)

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- The *identification of {lean}`AddCircle p` with the unit circle of $`\mathbb{R}^2`*, as a $`C^n`
diffeomorphism: {name}`AddCircle.diffeomorphCircle` followed by the standard coordinates
$`z \mapsto (re z, im z)` of $`\mathbb{C}`, so the class of $`t` goes to
$`(\cos(2\pi t / p), \sin(2\pi t / p))` ({forward}`AddCircle.coe_diffeomorphSphere_mk`). -/
def diffeomorphSphere (n : ℕ∞ω) :
    AddCircle p ≃ₘ^n⟮𝓘(ℝ), 𝓡 1⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  -- `Circle` is by definition the unit sphere of `ℂ`, with the same smooth structure, as in
  -- `TauCeti.EuclideanSpace.sphereIsometryEquivCircle`.
  (diffeomorphCircle p n).trans (Complex.orthonormalBasisOneI.repr.unitSphereDiffeomorph n)

/-- The diffeomorphism {lean}`diffeomorphSphere p n` sends {lean}`θ` to the coordinates of
$`\operatorname{toCircle}(\theta) \in \mathbb{C}`. -/
@[simp]
theorem coe_diffeomorphSphere_apply (n : ℕ∞ω) (θ : AddCircle p) :
    (diffeomorphSphere p n θ : EuclideanSpace ℝ (Fin 2)) =
      Complex.orthonormalBasisOneI.repr (toCircle θ : ℂ) := by
  rw [← coe_diffeomorphCircle p n]
  -- The value of the composite is that of the linear isometry at `diffeomorphCircle p n θ`, read
  -- in `ℂ` through the identification of `Circle` with the unit sphere of `ℂ`.
  exact LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply (n := 1) (k := 1) (m := n) _ _

/-- The diffeomorphism {lean}`diffeomorphSphere p n` sends the class of {lean}`t` to
$`(\cos(2\pi t / p), \sin(2\pi t / p))`. -/
theorem coe_diffeomorphSphere_mk (n : ℕ∞ω) (t : ℝ) :
    (diffeomorphSphere p n t : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * π / p * t), Real.sin (2 * π / p * t)] := by
  rw [coe_diffeomorphSphere_apply, toCircle_apply_mk,
    ← TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_apply,
    TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp]

/-- The diffeomorphism {lean}`diffeomorphSphere p n` carries the reflection
$`\theta \mapsto -\theta` of {lean}`AddCircle p` to the reflection $`(x, y) \mapsto (x, -y)` of the
unit circle of $`\mathbb{R}^2`, the restriction of the diagonal reflection
{lean}`TauCeti.orthogonalDiagonalReflection ℝ (1 : Fin 2)`. -/
theorem diffeomorphSphere_neg (n : ℕ∞ω) (θ : AddCircle p) :
    diffeomorphSphere p n (-θ) =
      orthogonalToDiffSphere 1 n (orthogonalDiagonalReflection ℝ 1) (diffeomorphSphere p n θ) := by
  ext i : 2
  simp only [orthogonalToDiffSphere_apply, LinearIsometryEquiv.unitSphereDiffHom_apply,
    LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, coe_diffeomorphSphere_apply,
    toCircle_neg]
  fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply, Matrix.mulVec_diagonal]

/-- The underlying homeomorphism of {lean}`diffeomorphSphere p n` is
{name}`AddCircle.homeomorphCircle` followed by the inverse of the identification
{name}`TauCeti.EuclideanSpace.sphereHomeomorphCircle` of the unit circle of $`\mathbb{R}^2` with
{name}`Circle`. -/
@[simp]
theorem toHomeomorph_diffeomorphSphere (n : ℕ∞ω) :
    (diffeomorphSphere p n).toHomeomorph = (homeomorphCircle (Fact.out : 0 < p).ne').trans
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm :=
  Homeomorph.ext fun θ ↦ Subtype.ext <| by
    rw [Diffeomorph.coe_toHomeomorph, coe_diffeomorphSphere_apply, Homeomorph.trans_apply,
      TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_apply, homeomorphCircle_apply]

/-- The inverse of {lean}`diffeomorphSphere p n` sends a point of the unit circle of $`\mathbb{R}^2`
to the class whose image under {name}`toCircle` is the corresponding point of {name}`Circle`. -/
@[simp]
theorem diffeomorphSphere_symm_apply (n : ℕ∞ω)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (diffeomorphSphere p n).symm x = (homeomorphCircle (Fact.out : 0 < p).ne').symm
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle x) := by
  rw [← Diffeomorph.coe_toHomeomorph, Diffeomorph.symm_toHomeomorph,
    toHomeomorph_diffeomorphSphere, Homeomorph.symm_trans_apply, Homeomorph.symm_symm]

/-- Read through {name}`toCircle` on both circles, the covering
$`\operatorname{AddCircle}(k) \to \operatorname{AddCircle}(1)` of the circle of length {lean}`k`
onto the circle of length $`1` is the power map $`z \mapsto z^k` of {name}`Circle`. -/
theorem toCircle_coverMap {k : ℕ} (hk : k ≠ 0) (h : (k : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ))
    (x : AddCircle (k : ℝ)) : toCircle (coverMap h x) = toCircle x ^ k := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [← toCircle_nsmul, coverMap_coe, ← coe_nsmul, toCircle_apply_mk, toCircle_apply_mk,
    nsmul_eq_mul]
  congr 1
  field_simp

end AddCircle

namespace Circle

/-- *The power maps of the circle are local diffeomorphisms.* For $`k \ne 0`, the map
$`z \mapsto z^k` of the unit circle $`S^1 \subseteq \mathbb{C}` is a $`C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_pow {k : ℕ} (hk : k ≠ 0) (n : ℕ∞ω) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) n fun z : Circle ↦ z ^ k := by
  have : Fact (0 < (k : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)⟩
  have h : (k : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := ⟨k, by simp⟩
  have hpow : (fun z : Circle ↦ z ^ k) = AddCircle.diffeomorphCircle 1 n ∘
      AddCircle.coverMap h ∘ (AddCircle.diffeomorphCircle (k : ℝ) n).symm := by
    funext z
    obtain ⟨x, rfl⟩ : ∃ x, AddCircle.diffeomorphCircle (k : ℝ) n x = z :=
      ⟨_, (AddCircle.diffeomorphCircle (k : ℝ) n).apply_symm_apply z⟩
    rw [Function.comp_apply, Function.comp_apply, Diffeomorph.symm_apply_apply,
      AddCircle.coe_diffeomorphCircle, AddCircle.coe_diffeomorphCircle,
      AddCircle.toCircle_coverMap hk]
  rw [hpow]
  exact fun z ↦ ((AddCircle.diffeomorphCircle (k : ℝ) n).symm.isLocalDiffeomorph z).comp
    (hg := (AddCircle.isLocalDiffeomorph_coverMap h n _).comp
      (hg := (AddCircle.diffeomorphCircle 1 n).isLocalDiffeomorph _))

end Circle
